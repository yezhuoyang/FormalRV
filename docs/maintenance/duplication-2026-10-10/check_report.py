"""Sanity checks on INVENTORY.md: word count, table column consistency, and that every repository path
cited with a line number exists."""
import os
import re

J = "D:/formalrv_work/soundness-20261010/job3/"
ROOT = "C:/Users/yezhu/GitRepos/FormalRV/"
t = open(J + "INVENTORY.md", encoding="utf-8").read()
words = t.split()
print("words:", len(words), " excluding table bars and rules:", len([w for w in words if not re.fullmatch(r"[|:\-]+", w)]))
tables, cur = [], []
for ln in t.splitlines():
    if ln.startswith("|"):
        cur.append(ln)
    elif cur:
        tables.append(cur)
        cur = []
if cur:
    tables.append(cur)
bad = 0
for tb in tables:
    counts = {r.count("|") for r in tb}
    if len(counts) != 1:
        bad += 1
        print("COLUMN MISMATCH", sorted(counts), tb[0][:70])
        for r in tb:
            if r.count("|") != tb[0].count("|"):
                print("    ", r[:150])
print(len(tables), "tables;", bad, "with inconsistent bar counts")
# cited files: `X/Y.lean` or `X/Y.lean:NN`
missing = set()
for m in re.finditer(r"`([A-Za-z0-9_./{}, …-]+?\.(?:lean|py|ml|md|json|ps1|tsv|txt))(?::[0-9, ]+)?`", t):
    p = m.group(1)
    if "{" in p or "…" in p or "*" in p or " " in p:
        continue
    cands = [ROOT + "FormalRV/" + p, ROOT + p, ROOT + "scripts/checks/" + p, ROOT + "scripts/" + p, J + p, J + "raw/" + p]
    if not any(os.path.exists(c) for c in cands):
        missing.add(p)
print("cited paths not found as written (short forms are expected here):")
for p in sorted(missing):
    print("   ", p)
