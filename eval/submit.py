#!/usr/bin/env python3
"""Submit a solution to a task in the AI-author test.

Usage: ./submit <task-id> <file>

Every submission is logged with its attempt number, so the number of checker
runs a task took is recorded and does not depend on anyone's own account.
"""
import json
import os
import shutil
import subprocess
import sys
import time

MAX_ATTEMPTS = 8
RUN = os.path.dirname(os.path.abspath(__file__))
HIDDEN = os.environ.get("ATTESA_EVAL_HIDDEN", "/root/.attesa-eval")
BIN = os.path.join(HIDDEN, "attesa")


def norm(line):
    return " ".join(line.split())


def header_problem(required, text):
    """The required lines must appear, unchanged and in order."""
    lines = [norm(l) for l in text.split("\n")]
    pos = 0
    for want in required:
        try:
            pos = lines.index(want, pos) + 1
        except ValueError:
            return "this required line is missing or has been changed:\n    " + want
    return None


def extra_requires(required, text, signature):
    """Adding a requires clause to the target function weakens its contract."""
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
    """The file with the target function's body replaced: used to test whether
    a wrong implementation could satisfy the author's contract."""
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


def main():
    if len(sys.argv) != 3:
        print(__doc__)
        return 2
    task, path = sys.argv[1], sys.argv[2]
    tasks = json.load(open(os.path.join(HIDDEN, "tasks.json")))
    if task not in tasks:
        print("unknown task:", task)
        return 2
    if not os.path.exists(path):
        print("no such file:", path)
        return 2
    spec = tasks[task]
    logdir = os.path.join(RUN, "log", task)
    os.makedirs(logdir, exist_ok=True)
    results = os.path.join(logdir, "results.jsonl")
    prior = [json.loads(l) for l in open(results)] if os.path.exists(results) else []
    if any(r["status"] == "passed" for r in prior):
        print("Task %s has already passed. Move on to the next one." % task)
        return 0
    attempt = len(prior) + 1
    if attempt > MAX_ATTEMPTS:
        print("No attempts left for task %s (%d used). Move on." % (task, MAX_ATTEMPTS))
        return 1
    saved = os.path.join(logdir, "attempt%d.atsa" % attempt)
    shutil.copyfile(path, saved)
    text = open(saved).read()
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
        print("REJECTED before checking: " + problem)
    else:
        out = subprocess.run([BIN, "check", saved], capture_output=True, text=True)
        js = subprocess.run([BIN, "check", saved, "--json"], capture_output=True, text=True)
        open(os.path.join(logdir, "attempt%d.json" % attempt), "w").write(js.stdout)
        print(out.stdout + out.stderr)
        if out.returncode != 0:
            status = "check_failed"
        else:
            status = "passed"
            for check in spec["checks"]:
                r = subprocess.run([BIN, "eval", saved, check[1]], capture_output=True, text=True)
                if check[0] == "mutant":
                    continue
                if check[0] == "eq" and (r.returncode != 0 or r.stdout.strip() != check[2]):
                    status, detail = "wrong_answer", check[1]
                    print("The module verifies, but the function gives a wrong answer on a hidden test.")
                    break
                if check[0] == "fails" and r.returncode == 0:
                    status, detail = "contract_too_weak", check[1]
                    print("The module verifies, but a call that the contract should rule out was accepted.")
                    break
            # Contract strength: swap in a wrong body and run it on an input
            # where it gives the wrong answer. A contract that says enough is
            # broken by that run. One that says too little lets it through.
            if status == "passed":
                for n, check in enumerate(c for c in spec["checks"] if c[0] == "mutant"):
                    mutant = with_body(text, spec["signature"], check[1])
                    if mutant is None:
                        continue
                    mpath = os.path.join(logdir, "attempt%d.mutant%d.atsa" % (attempt, n))
                    open(mpath, "w").write(mutant)
                    r = subprocess.run([BIN, "eval", mpath, check[2]], capture_output=True, text=True)
                    os.remove(mpath)
                    if r.returncode == 0:
                        status, detail = "contract_too_weak", "mutant %d" % n
                        print("The module verifies, but the contract says too little: a wrong")
                        print("implementation satisfies it on a hidden input.")
                        break

    with open(results, "a") as f:
        f.write(json.dumps({"attempt": attempt, "status": status, "detail": detail, "time": time.time()}) + "\n")
    left = MAX_ATTEMPTS - attempt
    if status == "passed":
        print("PASSED task %s on attempt %d." % (task, attempt))
        return 0
    print("NOT PASSED: task %s, attempt %d. %d attempt(s) left." % (task, attempt, left))
    return 1


if __name__ == "__main__":
    sys.exit(main())
