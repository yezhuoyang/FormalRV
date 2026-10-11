"""Category 6: classify the IDENTICAL duplicate-theorem groups of scripts/check_duplicate_theorems.py.

Classes
  example-boilerplate : every site is under FormalRV/Examples, or a module the code map marks generated/example
  local-constants     : the statement's project constants are defined in the duplicate files themselves
                        (the DEFINITIONS are duplicated too: whole-file clones; the lemma follows the definition)
  audit-twin          : every site under FormalRV/Audit (per-paper copies)
  general             : at least one site in a general layer and the constants are shared definitions
Proposed home: the module that defines the statement's constants -- among the defining modules of the
identifiers in the statement, the one latest in the import order (it imports the others)."""
import collections
import importlib.util
import json
import os
import re
import sys

sys.path.insert(0, "D:/formalrv_work/soundness-20261010/job3")
import corpus as C

spec = importlib.util.spec_from_file_location("dups", C.ROOT + "/scripts/check_duplicate_theorems.py")
dups = importlib.util.module_from_spec(spec)
spec.loader.exec_module(dups)
os.chdir(C.ROOT)
where = dups.collect("FormalRV")
c = C.db()

# declaration index: last name component -> set of modules (defs/structures/inductives/abbrevs)
defmods = collections.defaultdict(set)
for name, kind, module in c.execute("select name, kind, module from decls where kind in ('def','abbrev','structure','inductive','class','opaque')"):
    defmods[name.split(".")[-1]].add(module)
status = {r[0]: (r[1], r[2]) for r in c.execute("select module, status, in_full_build from modules")}
imports_cache = {}


def trans_imports(mod):
    if mod in imports_cache:
        return imports_cache[mod]
    seen, todo = set(), [mod]
    while todo:
        m = todo.pop()
        for (d,) in c.execute("select dst from edges where src=?", (m,)):
            if d not in seen:
                seen.add(d)
                todo.append(d)
    imports_cache[mod] = seen
    return seen


rows = []
for name, occ in where.items():
    files = sorted({p for p, _ in occ})
    if len(files) < 2:
        continue
    norms = [dups.normalise(s) for _, s in occ]
    t = dups.tier(norms)
    if t == "DISTINCT":
        continue
    mods = [C.module_of(f) for f in files]
    stmt = norms[0]
    ids = set(re.findall(r"[A-Za-z_][A-Za-z0-9_'?!]*(?:\.[A-Za-z_][A-Za-z0-9_'?!]*)*", stmt))
    lasts = {i.split(".")[-1] for i in ids}
    const_mods, local_consts = set(), set()
    for l in lasts:
        ms = defmods.get(l)
        if not ms or len(l) < 3:
            continue
        inside = ms & set(mods)
        outside = ms - set(mods)
        if inside and not outside:
            local_consts.add(l)
        elif len(outside) <= 3:
            const_mods |= outside
    areas = collections.Counter(f.split("/")[1] for f in files)
    all_examples = all(f.startswith("FormalRV/Examples/") or status.get(C.module_of(f), ("", 0))[0] in ("generated", "example") for f in files)
    all_audit = all(f.startswith("FormalRV/Audit/") for f in files)
    if all_examples:
        cls = "example-boilerplate"
    elif local_consts and len(local_consts) >= max(1, len([l for l in lasts if l in defmods]) // 2):
        cls = "local-constants"
    elif all_audit:
        cls = "audit-twin"
    else:
        cls = "general"
    # proposed home
    general = [m for m in const_mods if m.split(".")[1] not in ("Examples", "Audit", "Targets")]
    home = ""
    if general:
        # latest in import order among the general candidates that every duplicate site can import
        # (i.e. that every site already imports transitively, or that imports nothing from the sites)
        usable = [m for m in general if all(m in trans_imports(s) or m == s for s in mods)]
        pool = usable or general
        home = max(pool, key=lambda m: len(trans_imports(m)))
    # are the proofs textually identical too?
    proofs = set()
    for p, s in occ:
        txt = C.lean_files(strip=False).get(p, "")
        k = txt.find(s.strip()[:80])
        proofs.add(re.sub(r"\s+", " ", txt[k + len(s): k + len(s) + 400]) if k >= 0 else p)
    rows.append(dict(tier=t, n=len(files), name=name, files=files, cls=cls, areas=dict(areas), statement=stmt[:400],
                     local_consts=sorted(local_consts)[:8], const_modules=sorted(const_mods)[:8], home=home,
                     in_build=sum(1 for m in mods if status.get(m, ("", 0))[1]), same_proof_prefix=len(proofs) == 1))
json.dump(rows, open(C.JOB + "/raw/cat6_duplicate_groups.json", "w", encoding="utf-8"), indent=1, ensure_ascii=False)
ident = [r for r in rows if r["tier"] == "IDENTICAL"]
sim = [r for r in rows if r["tier"] == "SIMILAR"]
print("IDENTICAL", len(ident), "SIMILAR", len(sim))
for label, rs in (("IDENTICAL", ident), ("SIMILAR", sim)):
    cc = collections.Counter(r["cls"] for r in rs)
    sites = collections.Counter()
    for r in rs:
        sites[r["cls"]] += r["n"]
    print(label, {k: (v, sites[k]) for k, v in cc.items()}, "(groups, sites)")
with open(C.JOB + "/raw/cat6_identical_classified.tsv", "w", encoding="utf-8") as f:
    f.write("class\tn\tname\tproposed_home\tareas\tlocal_consts\tfiles\n")
    for r in sorted(ident, key=lambda r: (r["cls"], -r["n"], r["name"])):
        f.write(f"{r['cls']}\t{r['n']}\t{r['name']}\t{r['home']}\t{r['areas']}\t{','.join(r['local_consts'])}\t{' | '.join(r['files'])}\n")
real = sorted([r for r in ident if r["cls"] in ("general", "audit-twin")], key=lambda r: (-r["n"], r["name"]))
print(len(real), "real groups")
for r in real[:70]:
    print(f"{r['n']:2}x {r['cls'][:7]:7} {r['name'][:40]:40} home={r['home'].replace('FormalRV.','')[:52]:52} {r['areas']} proofSame={r['same_proof_prefix']}")
