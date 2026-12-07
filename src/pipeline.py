#!/usr/bin/env python3
"""Run everything for n = 1..N (default 11).

  1. enumerate presentations            -> data/presN.txt
  2. classify with GAP (two passes)     -> results/classN.txt
  3. fill in the hard cases from hard/hard.txt
  4. summarise                          -> results/summary.md

  GAP=/path/to/gap python3 src/pipeline.py [N] [jobs]
"""
import os, subprocess, sys
here = os.path.dirname(os.path.abspath(__file__))
root = os.path.dirname(here)
os.chdir(root)
N = int(sys.argv[1]) if len(sys.argv) > 1 else 11
jobs = sys.argv[2] if len(sys.argv) > 2 else "8"
# the enumeration is pure Python and about three times faster under pypy3
import shutil
PY = os.environ.get("PYPY") or shutil.which("pypy3") or sys.executable
os.makedirs("data", exist_ok=True)
os.makedirs("results", exist_ok=True)
hard = {}
for l in open("hard/hard.txt"):
    if l.strip() and not l.startswith("#"):
        hard[l.split(" | ")[0]] = l
for n in range(1, N + 1):
    pres = f"data/pres{n}.txt"
    if not os.path.exists(pres):
        with open(pres, "w") as f:
            subprocess.run([PY, f"{here}/enumerate.py", str(n)], stdout=f, check=True)
    lines = [l.strip() for l in open(pres) if l.strip()]
    out = f"results/class{n}.txt"
    if not lines:
        open(out, "w").close()
        continue
    # pass 1: cheap limits
    subprocess.run([sys.executable, f"{here}/run.py", pres, "results/_p1.txt", "100000", "6", jobs], check=True)
    res = {l.split(" | ")[0]: l for l in open("results/_p1.txt")}
    unk = [p for p in lines if " | UNKNOWN | " in res[p]]
    if unk:
        # pass 2: larger coset table, deeper low-index search
        open("results/_unk.txt", "w").write("\n".join(unk) + "\n")
        subprocess.run([sys.executable, f"{here}/run.py", "results/_unk.txt", "results/_p2.txt", "4000000", "10", jobs], check=True)
        for l in open("results/_p2.txt"):
            res[l.split(" | ")[0]] = l
    for p in lines:
        if " | UNKNOWN | " in res[p] and p in hard:
            res[p] = hard[p]
    with open(out, "w") as f:
        for p in lines:
            f.write(res[p])
    for t in ("_p1.txt", "_p2.txt", "_unk.txt"):
        if os.path.exists(f"results/{t}"):
            os.remove(f"results/{t}")
    left = sum(" | UNKNOWN | " in res[p] for p in lines)
    print(f"n={n}: {len(lines)} presentations, {left} unresolved", flush=True)
subprocess.run([sys.executable, f"{here}/summarize.py", str(N)], check=True)
