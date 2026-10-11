"""Category 1: every program-IR declaration in the tree (not only the four layers the ratchet scans),
with its definition line, user count (Lean files naming it, excluding the defining file), importers of
the defining module, and whether the ratchet sees it."""
import json
import re
import sys

sys.path.insert(0, "D:/formalrv_work/soundness-20261010/job3")
import corpus as C

DECL_RE = re.compile(
    r"^\s*(?:inductive|abbrev|structure)\s+"
    r"(\w*(?:Prog|Program|Stmt|Instr)\w*|\w*Sym[N]?|Circ|GCirc|BaseCom|BaseUCom|Com|UCom|Gate|EGate|GExpr|Rot|Cmd|\w*Cmd)\b",
    re.M,
)
LAYERS = {"PPM": ("FormalRV/PPM/", "FormalRV/Descent/"), "QEC": ("FormalRV/QEC/",), "System": ("FormalRV/System/",),
          "Codegen": ("FormalRV/Codegen/",)}


def layer_of(p):
    for k, pre in LAYERS.items():
        if p.startswith(pre):
            return k
    return ""


files = C.lean_files()
c = C.db()
rows = []
for p, t in sorted(files.items()):
    for m in DECL_RE.finditer(t):
        name = m.group(1)
        line = t[: m.start(1)].count("\n") + 1
        kind = m.group(0).split()[0]
        rows.append(dict(name=name, kind=kind, path=p, line=line, scanned_layer=layer_of(p)))

# user counts (one pass per distinct name)
names = sorted({r["name"] for r in rows})
pats = {n: re.compile(r"(?<![A-Za-z0-9_'])" + re.escape(n) + r"(?![A-Za-z0-9_'])") for n in names}
hits = {n: set() for n in names}
for p, t in files.items():
    for n in names:
        if n in t and pats[n].search(t):
            hits[n].add(p)
for r in rows:
    mod = C.module_of(r["path"])
    info = C.modinfo(c, mod) or {}
    r["name_users"] = len(hits[r["name"]] - {r["path"]})
    r["importers"] = len(C.importers(c, mod))
    r["trans_importers"] = len(C.trans_importers(c, mod))
    r["in_full_build"] = info.get("in_full_build")
    r["status"] = info.get("status")
json.dump(rows, open(C.JOB + "/raw/cat1_program_irs.json", "w"), indent=1)
with open(C.JOB + "/raw/cat1_program_irs.tsv", "w", encoding="utf-8") as f:
    f.write("name\tkind\tfile:line\tscanned_layer\tname_users\tdirect_importers\ttransitive_importers\tin_build\tstatus\n")
    for r in sorted(rows, key=lambda r: (r["scanned_layer"] == "", r["scanned_layer"], r["path"], r["line"])):
        f.write(f"{r['name']}\t{r['kind']}\t{r['path']}:{r['line']}\t{r['scanned_layer'] or '-'}\t{r['name_users']}\t"
                f"{r['importers']}\t{r['trans_importers']}\t{r['in_full_build']}\t{r['status']}\n")
print(len(rows), "declarations;", sum(1 for r in rows if r["scanned_layer"]), "inside the scanned layers")
for r in sorted(rows, key=lambda r: (r["scanned_layer"] == "", r["scanned_layer"], r["path"], r["line"])):
    print(f"{r['scanned_layer'] or '-':7} {r['name']:34} {r['path']}:{r['line']}  users={r['name_users']} imp={r['importers']}/{r['trans_importers']} build={r['in_full_build']}")
