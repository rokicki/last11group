#!/usr/bin/env python3
"""Write results/summary.md from results/class*.txt."""
import os, sys
here = os.path.dirname(os.path.abspath(__file__))
os.chdir(os.path.dirname(here))
N = int(sys.argv[1]) if len(sys.argv) > 1 else 11
rows = {}
for n in range(1, N + 1):
    rows[n] = []
    if os.path.exists(f"results/class{n}.txt"):
        for l in open(f"results/class{n}.txt"):
            f = [x.strip() for x in l.rstrip("\n").split(" | ")]
            rows[n].append(f)
out = []
out.append("# Results\n")
out.append("f(n) = largest order of a finite group with a presentation of total relator length n.\n")
out.append("| n | presentations | finite | infinite | unresolved | f(n) | attained by |")
out.append("|---|---|---|---|---|---|---|")
best = 1
for n in range(1, N + 1):
    fin = [f for f in rows[n] if f[1] == "FINITE"]
    inf = sum(f[1] == "INFINITE" for f in rows[n])
    unk = sum(f[1] == "UNKNOWN" for f in rows[n])
    if fin:
        top = max(fin, key=lambda f: int(f[2]))
        m, who = int(top[2]), ", ".join(sorted(f[0].replace(" ", ",") for f in fin if int(f[2]) == int(top[2]))[:3])
    else:
        m, who = 1, "(empty presentation)"
    out.append(f"| {n} | {len(rows[n])} | {len(fin)} | {inf} | {unk} | {m} | `{who}` |")
out.append("")
out.append("How infiniteness was proved (all n together):\n")
kinds = {}
for n in rows:
    for f in rows[n]:
        if f[1] == "INFINITE":
            k = " ".join(f[5].split()[:2]) if f[5].startswith("LIS") else f[5].split()[0]
            kinds[k] = kinds.get(k, 0) + 1
out.append("| proof | presentations |")
out.append("|---|---|")
names = {"AB": "infinite abelianisation", "DS": "derived subgroup has infinite abelianisation"}
for k in sorted(kinds, key=lambda k: (k[:3], int(k.split()[1]) if " " in k else 0)):
    label = names.get(k, f"subgroup of index {k.split()[1]} with infinite abelianisation" if k.startswith("LIS") else k)
    out.append(f"| {label} | {kinds[k]} |")
out.append("")
out.append("## Groups by the shortest length at which they appear\n")
out.append("Groups are told apart by order and small-group id where GAP has one, otherwise by order and structure description.\n")
out.append("| relators | length | order | id | structure |")
out.append("|---|---|---|---|---|")
seen = set()
for n in range(1, N + 1):
    new = {}
    for f in rows[n]:
        if f[1] != "FINITE":
            continue
        key = (int(f[2]), f[3]) if "?" not in f[3] else (int(f[2]), f[4])
        if key in seen or int(f[2]) == 1:
            continue
        new.setdefault(key, f)
    for key in sorted(new, key=lambda k: (k[0], str(k[1]))):
        f = new[key]
        out.append(f"| `{f[0].replace(' ', ',')}` | {n} | {f[2]} | {f[3]} | {f[4]} |")
        seen.add(key)
open("results/summary.md", "w").write("\n".join(out) + "\n")
print(f"wrote results/summary.md ({len(seen)} groups)")
