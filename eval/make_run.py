#!/usr/bin/env python3
"""Build the directories for an AI-author test run.

Usage: make_run.py <attesa-binary> <guide.md> <out-dir> <hidden-dir> <groups> [<task-set-dir>]

<groups> is the number of authors. Tasks are dealt out in turn, so each author
gets a similar mix. Each author's directory holds the guide, the task
descriptions, starter files and a submit script. The checker binary, the
required headers and the hidden tests go in <hidden-dir>, outside it.
"""
import json
import os
import shutil
import stat
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


def norm(line):
    return " ".join(line.split())


def main():
    binary, guide, out, hidden, groups = sys.argv[1:6]
    groups = int(groups)
    here = sys.argv[6] if len(sys.argv) > 6 else HERE
    meta = json.load(open(os.path.join(here, "hidden.json")))
    desc = json.load(open(os.path.join(here, "descriptions.json")))
    os.makedirs(hidden, exist_ok=True)
    shutil.copyfile(binary, os.path.join(hidden, "attesa"))
    os.chmod(os.path.join(hidden, "attesa"), 0o755)
    tasks = {}
    ids = sorted(meta)
    for i, tid in enumerate(ids):
        src = open(os.path.join(here, "reference", tid + ".atsa")).read().split("\n")
        begin, end = src.index("// HEADER-BEGIN"), src.index("// HEADER-END")
        header = src[begin + 1:end]
        required = [norm(l) for l in header if norm(l)]
        signature = next(l for l in required if l.startswith("pub fn "))
        starter = "module task\n\n" + "\n".join(header) + "\n{\n  // your code here\n}\n"
        given = os.path.join(here, "starters", tid + ".atsa")
        if os.path.exists(given):
            starter = open(given).read()
            if meta[tid].get("required") == "starter":
                # Every line of the starter must survive: only additions are allowed.
                required = [norm(l) for l in starter.split("\n") if norm(l) and norm(l) != "module task"]
        tasks[tid] = {
            "kind": meta[tid]["kind"],
            "header": required,
            "signature": signature,
            "checks": meta[tid]["checks"],
            "must_contain": meta[tid].get("must_contain", []),
        }
        run = os.path.join(out, "run%d" % (i % groups + 1))
        os.makedirs(os.path.join(run, "tasks"), exist_ok=True)
        os.makedirs(os.path.join(run, "work"), exist_ok=True)
        open(os.path.join(run, "work", tid + ".atsa"), "w").write(starter)
        if tid in desc:
            body = desc[tid] + "\n"
        elif meta[tid]["kind"] == "A":
            body = (
                "The contract is given. Write the body so that the checker proves it.\n"
                "You may add `decreases` and loop `invariant` clauses, local variables and\n"
                "helper functions. You may not change the given lines, add a `requires`\n"
                "clause to the function, or change the module's level.\n"
            )
        else:
            body = desc[tid] + "\n\nThe given lines must stay unchanged; add your own clauses after them.\n"
        md = "# Task %s: %s\n\n%s\nStarter file: `work/%s.atsa`\n\nThese lines must stay unchanged:\n\n```\n%s\n```\n" % (
            tid, meta[tid]["title"], body, tid, "\n".join(header))
        open(os.path.join(run, "tasks", tid + ".md"), "w").write(md)
    for g in range(1, groups + 1):
        run = os.path.join(out, "run%d" % g)
        shutil.copyfile(guide, os.path.join(run, "guide.md"))
        dest = os.path.join(run, "submit")
        shutil.copyfile(os.path.join(HERE, "submit.py"), dest)
        os.chmod(dest, os.stat(dest).st_mode | stat.S_IEXEC)
    json.dump(tasks, open(os.path.join(hidden, "tasks.json"), "w"), indent=1)
    print("built %d tasks for %d authors in %s" % (len(ids), groups, out))


if __name__ == "__main__":
    main()
