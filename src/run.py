#!/usr/bin/env python3
"""Driver: run the GAP classifier on a file of presentations, in parallel.

  run.py infile outfile [maxcosets] [maxindex] [jobs]

The input is split into `jobs` interleaved parts, one GAP process each; the
output lines are put back in input order.  Set $GAP to the gap executable.
"""
import subprocess, sys, os, tempfile
GAP = os.environ.get("GAP", "gap")
here = os.path.dirname(os.path.abspath(__file__))
infile, outfile = sys.argv[1], sys.argv[2]
maxcosets = sys.argv[3] if len(sys.argv) > 3 else "100000"
maxindex = sys.argv[4] if len(sys.argv) > 4 else "6"
jobs = int(sys.argv[5]) if len(sys.argv) > 5 else 1
lines = [l.strip() for l in open(infile) if l.strip()]
tmp = tempfile.mkdtemp(prefix="relcomp")
procs = []
for j in range(jobs):
    part = lines[j::jobs]
    if not part:
        continue
    pin, pout = f"{tmp}/in{j}", f"{tmp}/out{j}"
    open(pin, "w").write("\n".join(part) + "\n")
    env = dict(os.environ, RC_IN=pin, RC_OUT=pout, RC_MAXCOSETS=maxcosets, RC_MAXINDEX=maxindex)
    procs.append((j, pout, subprocess.Popen([GAP, "-q", "-o", "4g", f"{here}/classify.g"],
                                            stdin=subprocess.DEVNULL, env=env)))
res = {}
for j, pout, p in procs:
    if p.wait() != 0:
        sys.exit(f"GAP job {j} failed")
    for l in open(pout):
        res[l.split(" | ")[0]] = l
missing = [l for l in lines if l not in res]
if missing:
    sys.exit(f"{len(missing)} presentations without a result, e.g. {missing[0]}")
with open(outfile, "w") as f:
    for l in lines:
        f.write(res[l])
