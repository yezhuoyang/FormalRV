"""Category 4: Lean cost/count functions, grouped by the IR they measure.

A function is a `def`/`abbrev` whose last name component matches Cost|Count|Resource|Depth|Footprint|Runtime|
Qubits|Width|Peak|Volume|Tcount|Toffoli (as a whole camel-case word) and whose signature takes one of the
program IRs as an argument.  The IR is read off the signature (first IR type that appears before the
top-level `:=`).  Definitions that take no IR (closed formulas, per-paper constants) are listed separately."""
import collections
import json
import re
import sys

sys.path.insert(0, "D:/formalrv_work/soundness-20261010/job3")
import corpus as C

files = C.lean_files()
c = C.db()
DEF = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial)\s+)*(def|abbrev)\s+([^\s(:{\[⦃]+)", re.M)
NAME = re.compile(r"(Cost|Count|Resource|Depth|Footprint|Runtime|Qubits|Width|Peak|Volume|Tcount|TCount|Toffoli|Spacetime|Duration)", re.I)
BRIEF = re.compile(r"(Cost|Count|Resource|Depth|Footprint|Runtime)")
IRS = [
    ("Circ (.prog)", r"\bCirc\b(?!\s*\.)"),
    ("QParamPPMAST (.qppm)", r"\bQParamPPMAST\b"),
    ("SysProg (.sysprog)", r"\bSysProg\b"),
    ("QECProg kernel", r"\bQEC(?:Prog|Stmt)\b"),
    ("QecProgS/QecProg (older QEC)", r"\bQec(?:ProgS|StmtS|Prog|Stmt)\b|\bPhysProgS\b|\bLSProg\b"),
    ("PPMProg/PPMStmt (older PPM)", r"\bPPM(?:Prog|Stmt|Sym)\b"),
    ("Rot/RotProg", r"\bRot(?:Prog|Sym|NProg|Layer)?\b(?!\s*\.)"),
    ("BaseCom/Com", r"\b(?:BaseCom|Com)\b(?!\s*\.)"),
    ("BaseUCom/UCom", r"\b(?:BaseUCom|UCom)\b(?!\s*\.)"),
    ("EGate", r"\bEGate\b"),
    ("Gate", r"(?<![A-Za-z_])Gate\b(?!\s*\.)"),
    ("QParamQEC Prog/Stmt (.qec)", r"(?<![A-Za-z_])(?:Prog|Stmt)\b(?!\s*\.)"),
    ("List Event / Trace", r"\bList\s+Event\b|\bTrace\b"),
    ("CostExpr / GExpr (symbolic)", r"\bCostExpr\b"),
]
rows = []
for p, t in sorted(files.items()):
    for m in DEF.finditer(t):
        name = m.group(2)
        last = name.split(".")[-1]
        if not NAME.search(last):
            continue
        seg = t[m.end(): m.end() + 1200]
        sig = seg.split(":=", 1)[0]
        # cut at a pattern-matching bar
        sig = re.split(r"\n\s*\|", sig, 1)[0]
        ir = ""
        for label, rx in IRS:
            if re.search(rx, sig):
                ir = label
                break
        res = sig.rsplit(":", 1)[-1].strip() if ":" in sig else ""
        res = " ".join(res.split())[:60]
        rows.append(dict(name=name, kind=m.group(1), path=p, line=t[:m.start()].count("\n") + 1, ir=ir or "(no IR argument)",
                         result=res, brief=bool(BRIEF.search(last)), area=p.split("/")[1]))
# users
names = sorted({r["name"].split(".")[-1] for r in rows})
pats = {n: re.compile(r"(?<![A-Za-z0-9_'])" + re.escape(n) + r"(?![A-Za-z0-9_'])") for n in names}
use = {n: set() for n in names}
for p, t in files.items():
    for n in names:
        if n in t and pats[n].search(t):
            use[n].add(p)
for r in rows:
    r["users"] = len(use[r["name"].split(".")[-1]] - {r["path"]})
    r["in_build"] = (C.modinfo(c, C.module_of(r["path"])) or {}).get("in_full_build")
json.dump(rows, open(C.JOB + "/raw/cat4_cost_functions.json", "w", encoding="utf-8"), indent=1, ensure_ascii=False)
with open(C.JOB + "/raw/cat4_cost_functions.tsv", "w", encoding="utf-8") as f:
    f.write("ir\tname\tresult\tfile:line\tusers(name)\tin_build\n")
    for r in sorted(rows, key=lambda r: (r["ir"], r["area"], r["path"], r["line"])):
        f.write(f"{r['ir']}\t{r['name']}\t{r['result']}\t{r['path']}:{r['line']}\t{r['users']}\t{r['in_build']}\n")
print(len(rows), "defs in", len({r["path"] for r in rows}), "files; brief's name set:",
      sum(1 for r in rows if r["brief"]), "in", len({r["path"] for r in rows if r["brief"]}), "files")
byir = collections.Counter(r["ir"] for r in rows)
for k, v in byir.most_common():
    ar = collections.Counter(r["area"] for r in rows if r["ir"] == k)
    print(f"{v:5} {k:34} {dict(ar.most_common(7))}")
print()
for label, _ in IRS:
    sel = [r for r in rows if r["ir"] == label and r["area"] not in ("Examples", "Audit")]
    print("==", label, len(sel), "(outside Examples/Audit)")
    for r in sorted(sel, key=lambda r: -r["users"])[:16]:
        print(f"   {r['name'][:38]:38} -> {r['result'][:26]:26} {r['path'].replace('FormalRV/','')}:{r['line']} u={r['users']} b={r['in_build']}")
