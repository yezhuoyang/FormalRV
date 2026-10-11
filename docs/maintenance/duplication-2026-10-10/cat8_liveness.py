"""Category 8, part 3: who names each module outside every build target.

Levels (a module inherits the strongest level of any module that imports it, transitively):
  script : named by a script, CI workflow, OCaml source or VM file -- by module name, by path, by
           `Folder/Stem`, or by a quoted bare stem (scripts build module names at run time);
  doc    : named by a Markdown or JSON file -- by module name or path anywhere, by `Stem.lean` or a
           backticked `Stem` in a file of the module's own folder, or (when the stem is unique in the
           tree) by `Stem.lean` / `Stem` anywhere;
  none   : named by nothing found.
"""
import collections
import json
import os
import re
import sys

sys.path.insert(0, "D:/formalrv_work/soundness-20261010/job3")
import corpus as C

S = "D:/formalrv_work/soundness-20261010/scratch/"
status = json.load(open(S + "outside_status.json", encoding="utf-8"))
c = C.db()
mods = {r[0]: dict(r) for r in c.execute("select * from modules")}
outside = sorted(m for m, i in mods.items() if not i["in_full_build"])
ot = C.other_texts()
is_script = lambda p: p.startswith(("scripts/", "ftq_vm/", ".github/", "compiler/")) or p.endswith((".py", ".ps1", ".sh", ".yml", ".ml", ".toml"))
scripts = {p: t for p, t in ot.items() if is_script(p)}
docs = {p: t for p, t in ot.items() if not is_script(p)}
big_s = "\n".join(scripts.values())
big_d = "\n".join(docs.values())
by_folder = collections.defaultdict(str)
for p, t in docs.items():
    by_folder[os.path.dirname(p)] += "\n" + t
stem_count = collections.Counter(m.split(".")[-1] for m in mods)


def direct(m):
    path = mods[m]["path"]
    stem = m.split(".")[-1]
    folder = os.path.dirname(path)
    fs = os.path.basename(folder) + "/" + stem
    if m in big_s or path in big_s or path[:-5] in big_s or fs in big_s:
        return "script"
    # a quoted bare stem: enough when the stem is unique in the tree; otherwise the same script must
    # also name the module's folder
    quoted = re.compile(r"['\"]" + re.escape(stem) + r"(?:\.lean)?['\"]")
    fname = os.path.basename(folder)
    for sp, st in scripts.items():
        if stem in st and quoted.search(st) and (stem_count[stem] == 1 or fname in st):
            return "script"
    if m in big_d or path in big_d or path[:-5] in big_d or fs in big_d:
        return "doc"
    local = by_folder.get(folder, "")
    pat = re.compile(r"(?<![A-Za-z0-9_])" + re.escape(stem) + r"(?:\.lean|`)")
    if pat.search(local):
        return "doc"
    if stem_count[stem] == 1 and pat.search(big_d):
        return "doc"
    return "none"


imp = collections.defaultdict(set)
for s, d in c.execute("select src,dst from edges"):
    imp[d].add(s)
dl = {m: direct(m) for m in outside}
rank = {"none": 0, "doc": 1, "script": 2}


def level(m):
    best, seen, todo = dl[m], {m}, [m]
    while todo:
        x = todo.pop()
        for y in imp.get(x, ()):
            if y not in seen and y in dl:
                seen.add(y)
                todo.append(y)
                if rank[dl[y]] > rank[best]:
                    best = dl[y]
    return best


rows = []
for m in outside:
    rows.append(dict(module=m, lines=mods[m]["lines"], size=os.path.getsize(C.ROOT + "/" + mods[m]["path"]), build=status.get(m, "(new)"),
                     named_directly=dl[m], named=level(m), importers=mods[m]["importers"], component=mods[m]["component"]))
json.dump(rows, open(C.JOB + "/raw/cat8_outside_modules_liveness.json", "w", encoding="utf-8"), indent=0)
for lvl in ("script", "doc", "none"):
    sel = [r for r in rows if r["named"] == lvl]
    print(f"{lvl:6}: {len(sel):5} modules, {sum(r['lines'] for r in sel):7} lines, {sum(r['size'] for r in sel)/1e6:5.2f} MB, over 500 lines: "
          f"{sum(1 for r in sel if r['lines'] > 500)}; build {dict(collections.Counter(r['build'] for r in sel))}")
none = [r for r in rows if r["named"] == "none"]
with open(C.JOB + "/raw/cat8_outside_unreferenced_strict.txt", "w", encoding="utf-8") as f:
    for r in none:
        f.write(f"{r['module']}\t{r['lines']}\t{r['build']}\t{r['component']}\n")
print(collections.Counter(".".join(r["module"].split(".")[1:3]) for r in none).most_common(12))
print("FAILED and named by nothing:", sorted(r["module"].replace("FormalRV.", "") for r in none if r["build"] == "FAILED"))
failed = [r for r in rows if r["build"] == "FAILED"]
for r in sorted(failed, key=lambda r: r["named"]):
    print(f"   {r['named']:6} (direct {r['named_directly']:6}) {r['module'].replace('FormalRV.','')}")
lane = [r for r in rows if r["component"] == "Algorithm examples: off-root compile-certificate lane"]
print("off-root lane:", len(lane), collections.Counter(r["named"] for r in lane), collections.Counter(r["build"] for r in lane), sum(r["lines"] for r in lane), "lines")
