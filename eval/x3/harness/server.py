#!/usr/bin/env python3
"""Submission service for the AI-author test.

The hidden tests are read once, decrypted with a key given on standard input,
and kept in memory only. Authors talk to the service through a socket: they
can submit, and cannot read what a submission is checked against.

Usage: server.py <socket> <encrypted-tasks> <checker-binary> <request-log>   (key on stdin)
"""
import json, os, shutil, socket, subprocess, sys, time

MAX_ATTEMPTS = 8
sock_path, enc, BIN, reqlog = sys.argv[1:5]
key = sys.stdin.readline().strip()
plain = subprocess.run(["openssl", "enc", "-d", "-aes-256-cbc", "-pbkdf2", "-pass", "stdin", "-in", enc],
                       input=(key + "\n").encode(), capture_output=True)
if plain.returncode != 0:
    sys.exit("cannot decrypt the tasks")
TASKS = json.loads(plain.stdout)
del key, plain


def norm(line):
    return " ".join(line.split())


def header_problem(required, text):
    lines = [norm(l) for l in text.split("\n")]
    pos = 0
    for want in required:
        try:
            pos = lines.index(want, pos) + 1
        except ValueError:
            return "this required line is missing or has been changed:\n    " + want
    return None


def extra_requires(required, text, signature):
    lines = [norm(l) for l in text.split("\n")]
    if signature not in lines:
        return None
    start = lines.index(signature)
    given = sum(1 for l in required if l.startswith("requires:"))
    found = 0
    for l in lines[start + 1:]:
        if l == "{":
            break
        if l.startswith("requires:"):
            found += 1
    if found > given:
        return "the function has a requires clause that the task does not give"
    return None


def with_body(text, signature, body):
    lines = text.split("\n")
    normed = [norm(l) for l in lines]
    if signature not in normed:
        return None
    start = normed.index(signature)
    try:
        open_at = next(i for i in range(start, len(lines)) if lines[i].rstrip() == "{")
        close_at = next(i for i in range(open_at, len(lines)) if lines[i].rstrip() == "}")
    except StopIteration:
        return None
    return "\n".join(lines[:open_at + 1] + ["  " + body] + lines[close_at:])


def run(args):
    try:
        return subprocess.run(args, capture_output=True, text=True, timeout=120)
    except subprocess.TimeoutExpired:
        return subprocess.CompletedProcess(args, 1, "", "the checker took too long\n")


def handle(req):
    out = []
    say = out.append
    run_dir, task, text = req["run"], req["task"], req["text"]
    if task not in TASKS:
        return 2, "unknown task: %s\n" % task
    spec = TASKS[task]
    logdir = os.path.join(run_dir, "log", task)
    os.makedirs(logdir, exist_ok=True)
    results = os.path.join(logdir, "results.jsonl")
    prior = [json.loads(l) for l in open(results)] if os.path.exists(results) else []
    if any(r["status"] == "passed" for r in prior):
        return 0, "Task %s has already passed. Move on to the next one.\n" % task
    attempt = len(prior) + 1
    if attempt > MAX_ATTEMPTS:
        return 1, "No attempts left for task %s (%d used). Move on.\n" % (task, MAX_ATTEMPTS)
    saved = os.path.join(logdir, "attempt%d.atsa" % attempt)
    open(saved, "w").write(text)
    status, detail = None, ""
    problem = header_problem(spec["header"], text)
    if problem is None and spec["kind"] != "B":
        problem = extra_requires(spec["header"], text, spec["signature"])
    for needle in spec.get("must_contain", []):
        if problem is None and needle not in text:
            problem = "the task asks for a function that is missing: " + needle
    if problem is None and ("level:" in text or "(checked)" in text):
        problem = "the module must stay at the default level, with no (checked) contracts"
    if problem:
        status, detail = "rejected", problem
        say("REJECTED before checking: " + problem)
    else:
        res = run([BIN, "check", saved])
        js = run([BIN, "check", saved, "--json"])
        open(os.path.join(logdir, "attempt%d.json" % attempt), "w").write(js.stdout)
        say(res.stdout + res.stderr)
        if res.returncode != 0:
            status = "check_failed"
        else:
            status = "passed"
            for check in spec["checks"]:
                if check[0] == "mutant":
                    continue
                r = run([BIN, "eval", saved, check[1]])
                if check[0] == "eq" and (r.returncode != 0 or r.stdout.strip() != check[2]):
                    status, detail = "wrong_answer", check[1]
                    say("The module verifies, but the function gives a wrong answer on a hidden test.")
                    break
                if check[0] == "fails" and r.returncode == 0:
                    status, detail = "contract_too_weak", check[1]
                    say("The module verifies, but a call that the contract should rule out was accepted.")
                    break
            mutants = [c for c in spec["checks"] if c[0] == "mutant"]
            if status == "passed":
                for n, check in enumerate(mutants):
                    mutant = with_body(text, spec["signature"], check[1])
                    if mutant is None:
                        status, detail = "rejected", "body not found"
                        say("REJECTED: the function's body must start with '{' and end with '}' on lines of their own.")
                        break
                    mpath = os.path.join("/tmp", "x3-mutant-%d-%d.atsa" % (os.getpid(), n))
                    open(mpath, "w").write(mutant)
                    r = run([BIN, "eval", mpath, check[2]])
                    os.remove(mpath)
                    if r.returncode == 0:
                        status, detail = "contract_too_weak", "mutant %d" % n
                        say("The module verifies, but the contract says too little: a wrong")
                        say("implementation satisfies it on a hidden input.")
                        break
                if status == "passed" and mutants:
                    say("The contract was tested for strength with %d wrong implementations and rejected them all." % len(mutants))
    with open(results, "a") as f:
        f.write(json.dumps({"attempt": attempt, "status": status, "detail": detail, "time": time.time()}) + "\n")
    with open(reqlog, "a") as f:
        f.write(json.dumps({"time": time.time(), "run": run_dir, "task": task, "attempt": attempt, "status": status}) + "\n")
    if status == "passed":
        say("PASSED task %s on attempt %d." % (task, attempt))
        return 0, "\n".join(out) + "\n"
    say("NOT PASSED: task %s, attempt %d. %d attempt(s) left." % (task, attempt, MAX_ATTEMPTS - attempt))
    return 1, "\n".join(out) + "\n"


if os.path.exists(sock_path):
    os.remove(sock_path)
srv = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
srv.bind(sock_path)
srv.listen(16)
print("ready", flush=True)
while True:
    conn, _ = srv.accept()
    try:
        data = b""
        while not data.endswith(b"\n"):
            chunk = conn.recv(65536)
            if not chunk:
                break
            data += chunk
        code, text = handle(json.loads(data))
        conn.sendall(json.dumps({"code": code, "text": text}).encode())
    except Exception as e:  # keep serving whatever one request does
        try:
            conn.sendall(json.dumps({"code": 2, "text": "submission service error: %s\n" % e}).encode())
        except Exception:
            pass
    finally:
        conn.close()
