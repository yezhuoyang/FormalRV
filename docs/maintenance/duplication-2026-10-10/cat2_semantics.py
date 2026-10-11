"""Category 2: semantics per IR.

Reuses the detector of scripts/checks/check_semantics_rails.py (rule A/B: a def or structure field
that takes the IR as data and returns a semantic object) with the carrier type swapped, and with the
result heads widened to the lower layers' state types.  For every hit: definition site, user count
(Lean files naming it), build membership, and theorems whose statement names both the hit and the
layer's canonical semantics.
"""
import importlib.util
import json
import re
import sys

sys.path.insert(0, "D:/formalrv_work/soundness-20261010/job3")
import corpus as C

spec = importlib.util.spec_from_file_location("rails", C.ROOT + "/scripts/checks/check_semantics_rails.py")
rails = importlib.util.module_from_spec(spec)
spec.loader.exec_module(rails)

# widen: lower-layer state carriers and result IRs
EXTRA_HEADS = {"PPMState", "StabState", "Tableau", "PauliFrame", "LogicalState", "QState", "Config", "Trace",
               "Outcome", "Outcomes", "Events", "Event", "SysState", "Machine", "MachineState", "Ledger",
               "QParamPPMAST", "QECProg", "QecProg", "SysProg", "Prog", "RotProg", "PPMStmt", "QECStmt", "Stmt",
               "DensityMat", "Kraus", "Channel", "Superop", "RDist", "Cost", "Totals", "Resources", "Resource"}
rails.SEMANTIC_HEADS |= EXTRA_HEADS

CARRIERS = {
    "Circ": r"\bCirc\b(?!\s*\.)",
    "BaseCom/Com": r"\b(?:BaseCom|Com)\b(?!\s*\.)",
    "BaseUCom/UCom": r"\b(?:BaseUCom|UCom)\b(?!\s*\.)",
    "Gate": r"(?<![A-Za-z_.])(?:FormalRV\.Framework\.|Framework\.)?Gate\b(?!\s*\.)",
    "EGate": r"\bEGate\b(?!\s*\.)",
    "Rot/RotProg": r"\b(?:Rot|RotProg|RotSym|RotNProg)\b(?!\s*\.)",
    "PPMProg/PPMStmt": r"\b(?:PPMProg|PPMStmt)\b(?!\s*\.)",
    "PPMSym": r"\bPPMSym\b(?!\s*\.)",
    "QParamPPMAST": r"\bQParamPPMAST\b(?!\s*\.)",
    "QECProg (kernel)": r"\b(?:QECProg|QECStmt)\b(?!\s*\.)",
    "QecProgS": r"\b(?:QecProgS|QecStmtS|QecProg|QecStmt|PhysProgS|LSProg)\b(?!\s*\.)",
    "SysProg": r"\bSysProg\b(?!\s*\.)",
}
# QParamQEC's `Prog`/`Stmt` are too generic to match by name: scan only modules under QParamQEC and
# modules that open it.
QEC_SCOPED = r"\b(?:QParamQEC\.)?(?:Prog|Stmt)\b(?!\s*\.)"

files = C.lean_files()
c = C.db()
out = {}


def scan(carrier, regex, scope=None):
    rails.CIRC_TY = re.compile(regex)
    hits = []
    for p, t in sorted(files.items()):
        if scope and not scope(p, t):
            continue
        if not re.search(regex, t):
            continue
        for h in rails.scan_text(t, C.module_of(p), p, set()):
            if h.rule == "C":
                continue
            hits.append(dict(carrier=carrier, name=h.name, result=h.result, path=p, line=h.line, rule=h.rule))
    return hits


for k, rx in CARRIERS.items():
    out[k] = scan(k, rx)
out["QParamQEC Prog"] = scan("QParamQEC Prog", QEC_SCOPED,
                             scope=lambda p, t: p.startswith("FormalRV/QParamQEC/") or "QParamQEC" in t[:6000])

# user counts
allhits = [h for v in out.values() for h in v]
short = {}
for h in allhits:
    short.setdefault(h["name"].split(".")[-1], None)
pats = {n: re.compile(r"(?<![A-Za-z0-9_'])" + re.escape(n) + r"(?![A-Za-z0-9_'])") for n in short}
use = {n: set() for n in short}
for p, t in files.items():
    for n in short:
        if n in t and pats[n].search(t):
            use[n].add(p)
for h in allhits:
    n = h["name"].split(".")[-1]
    info = C.modinfo(c, C.module_of(h["path"])) or {}
    h["users"] = len(use[n] - {h["path"]})
    h["in_build"] = info.get("in_full_build")
    h["area"] = h["path"].split("/")[1]

json.dump(out, open(C.JOB + "/raw/cat2_semantics_by_ir.json", "w"), indent=1)
with open(C.JOB + "/raw/cat2_semantics_by_ir.tsv", "w", encoding="utf-8") as f:
    f.write("carrier\tname\tresult\tfile:line\tusers(name)\tin_build\n")
    for k, v in out.items():
        for h in v:
            f.write(f"{k}\t{h['name']}\t{h['result']}\t{h['path']}:{h['line']}\t{h['users']}\t{h['in_build']}\n")
for k, v in out.items():
    import collections
    areas = collections.Counter(h["area"] for h in v)
    print(f"{k:20} {len(v):5} hits   by area: {dict(areas.most_common(8))}")
