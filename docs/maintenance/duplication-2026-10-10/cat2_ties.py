"""Category 2, part 2: for each named semantics, the theorems whose STATEMENT names both it and a
canonical semantics of the same IR (a tie), and theorems that state a disagreement.
Statement = text from the `theorem`/`lemma` keyword to the first `:=`."""
import json
import re
import sys

sys.path.insert(0, "D:/formalrv_work/soundness-20261010/job3")
import corpus as C

files = C.lean_files()
TH = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*(theorem|lemma)\s+([^\s(:{\[⦃]+)", re.M)

stmts = []  # (path, line, name, statement)
for p, t in files.items():
    ms = list(TH.finditer(t))
    for i, m in enumerate(ms):
        end = ms[i + 1].start() if i + 1 < len(ms) else len(t)
        seg = t[m.end():min(end, m.end() + 4000)]
        k = seg.find(":=")
        st = seg if k < 0 else seg[:k]
        stmts.append((p, t[:m.start()].count("\n") + 1, m.group(2), st))
print(len(stmts), "theorem statements")


def w(n):
    return re.compile(r"(?<![A-Za-z0-9_'])" + re.escape(n) + r"(?![A-Za-z0-9_'])")


# rail -> list of canonical names to look for alongside
PAIRS = {
    # Circ rails vs the canonical path
    "toBaseComFF": ["toBaseCom"], "denoteU": ["toBaseCom", "circUnitary?", "uc_eval"], "circUnitary?": ["toBaseCom"],
    "applyNat": ["toBaseCom", "c_eval", "uc_eval", "denote", "toGate"], "runAt": ["denote", "toBaseCom"],
    "runOn": ["denote", "toBaseCom", "runAt"], "runOnC": ["denote", "runAt"],
    "dSem": ["denote", "toBaseCom", "c_eval"], "dSemR": ["dSem", "toBaseCom", "c_eval"],
    "toGate": ["toBaseCom", "applyNat", "toGate?"], "toGate?": ["toBaseCom"], "toEGate": ["toBaseCom", "dSem", "denote"],
    "denoteShorProgram": ["toBaseCom", "c_eval", "probability_of_success"], "denoteProbU": ["toBaseCom", "denoteU"],
    "toPPM?": ["toBaseCom", "denote", "lower"], "toPPMI?": ["toPPM?", "toBaseCom"], "toPPMH?": ["toPPM?", "toBaseCom"],
    "toPPMNE?": ["toPPM?"], "lowerPooled": ["lower"], "lowerIn": ["lower"], "rots?": ["toBaseCom", "denote", "applyNat"],
    "rotsI?": ["rots?"], "rotsH?": ["rots?"], "toPPMSym": ["toPPM?", "lower", "toQParamPPMAST"],
    "toQParamPPMAST": ["toBaseCom", "groundDenote", "ppmDenote", "compileK", "lower"],
    "toPPMPending": ["toQParamPPMAST"], "compileK": ["toQParamPPMAST", "groundDenote", "toBaseCom", "compile", "compileKW"],
    "compileKW": ["compileK", "compile"], "compilePPM": ["toQParamPPMAST", "compileK"],
    "denoteP": ["QParamPPMAST.denote", "denote"],
    # QParamPPMAST semantics
    "groundDenote": ["ppmDenote", "toBaseCom", "c_eval", "denoteExact", "toBaseComVia"],
    "ppmDenote": ["toBaseCom", "toBaseComVia", "groundDenote"], "denoteExact": ["ppmDenote", "groundDenote"],
    "toBaseComVia": ["ppmDenote", "toBaseCom"], "events": ["denote", "ppmDenote", "groundDenote"],
    # BaseCom / UCom
    "nd_eval": ["c_eval"], "krausList": ["c_eval"], "comUnitary": ["c_eval", "uc_eval"], "evalLin": ["c_eval"],
    "uc_eval": ["c_eval"], "comMat": ["c_eval", "uc_eval"],
    # Gate / EGate
    "Gate.toUCom": ["applyNat", "uc_eval"], "toUCom": ["applyNat", "uc_eval"], "gateCom": ["toUCom", "applyNat", "c_eval", "toBaseCom"],
    "EGate.toCom": ["applyNat", "c_eval"], "toCom": ["applyNat", "c_eval"], "lowerEGate": ["applyNat", "toCom"],
    "gateRots": ["applyNat", "toUCom", "uc_eval"],
    # Rot / PPM
    "progDenote": ["denote", "run"], "stmtDenote": ["denote"], "seqDenote": ["denote"], "denoteProg": ["denote"],
    "lowerFlat": ["denote", "progDenote"], "gadgetDenote": ["run", "denote"],
    # QEC
    "compileK ": ["exec"], "lowerProg": ["compileK", "exec"],
}
out = {}
for rail, canon in PAIRS.items():
    r = rail.strip()
    wr = w(r.split(".")[-1])
    hits = []
    for p, ln, name, st in stmts:
        if r.split(".")[-1] in st and wr.search(st):
            for cn in canon:
                if cn in st and w(cn).search(st):
                    hits.append((cn, name, f"{p}:{ln}"))
    by = {}
    for cn, name, loc in hits:
        by.setdefault(cn, []).append((name, loc))
    out[r] = {cn: dict(count=len(v), first=v[:4]) for cn, v in by.items()}
json.dump(out, open(C.JOB + "/raw/cat2_ties.json", "w"), indent=1)
for r, v in out.items():
    print(f"{r}:")
    for cn, d in v.items():
        print(f"    with {cn}: {d['count']}  e.g. " + "; ".join(f"{n} ({l.replace('FormalRV/','')})" for n, l in d["first"][:2]))
    if not v:
        print("    (no theorem statement names it with any of: " + ", ".join(canon) + ")")
