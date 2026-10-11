"""Category 6 (extension): duplicated DEFINITIONS -- the same `def`/`abbrev`/`structure`/`inductive`
name with an identical normalised text (header and body, whitespace collapsed) in two or more files.
check_duplicate_theorems.py looks at theorem/lemma only; a duplicated definition is what makes the
lemmas about it un-shareable."""
import collections
import json
import re
import sys

sys.path.insert(0, "D:/formalrv_work/soundness-20261010/job3")
import corpus as C

files = C.lean_files()
c = C.db()
status = {r[0]: (r[1], r[2]) for r in c.execute("select module, status, in_full_build from modules")}
DEF = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*(def|abbrev|structure|inductive)\s+([^\s(:{\[⦃]+)", re.M)
NEXT = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*(?:def|abbrev|structure|inductive|theorem|lemma|instance|namespace|end|section|example|open|variable|syntax|macro|elab|set_option|#\w+|attribute|mutual|deriving)\b", re.M)
where = collections.defaultdict(list)
for p, t in files.items():
    for m in DEF.finditer(t):
        nx = NEXT.search(t, m.end())
        body = t[m.start(): nx.start() if nx else len(t)]
        norm = re.sub(r"\s+", " ", body).strip()
        if len(norm) < 40:
            continue
        where[(m.group(2).split(".")[-1], norm)].append((p, t[:m.start()].count("\n") + 1, m.group(1)))
rows = []
for (name, norm), occ in where.items():
    fs = sorted({p for p, _, _ in occ})
    if len(fs) < 2:
        continue
    all_ex = all(f.startswith("FormalRV/Examples/") or status.get(C.module_of(f), ("", 0))[0] in ("generated", "example") for f in fs)
    all_audit = all(f.startswith("FormalRV/Audit/") for f in fs)
    cls = "example-boilerplate" if all_ex else ("audit-twin" if all_audit else "general")
    rows.append(dict(name=name, n=len(fs), kind=occ[0][2], cls=cls, chars=len(norm), sites=[f"{p}:{l}" for p, l, _ in occ], text=norm[:300]))
rows.sort(key=lambda r: (r["cls"], -r["n"] * r["chars"]))
json.dump(rows, open(C.JOB + "/raw/cat6_duplicate_definitions.json", "w", encoding="utf-8"), indent=1, ensure_ascii=False)
cc = collections.Counter(r["cls"] for r in rows)
sites = collections.Counter()
chars = collections.Counter()
for r in rows:
    sites[r["cls"]] += r["n"]
    chars[r["cls"]] += (r["n"] - 1) * r["chars"]
print("identical definition groups:", len(rows), {k: (v, sites[k], chars[k]) for k, v in cc.items()}, "(groups, sites, removable chars)")
with open(C.JOB + "/raw/cat6_duplicate_definitions.tsv", "w", encoding="utf-8") as f:
    f.write("class\tn\tkind\tname\tchars\tsites\n")
    for r in rows:
        f.write(f"{r['cls']}\t{r['n']}\t{r['kind']}\t{r['name']}\t{r['chars']}\t{' | '.join(r['sites'])}\n")
for cls in ("general", "audit-twin"):
    print("==", cls)
    for r in [r for r in rows if r["cls"] == cls][:45]:
        s = [x.replace("FormalRV/", "").replace(".lean", "") for x in r["sites"]]
        print(f"  {r['n']}x {r['kind'][:5]:5} {r['name'][:30]:30} {r['chars']:5}ch  " + " | ".join(s[:3]) + (" …" if len(s) > 3 else ""))
