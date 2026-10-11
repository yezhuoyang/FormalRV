"""Category 3: triple-like definitions.

A. every def/abbrev/structure whose name contains `Triple` (case-insensitive), with its full header+body;
B. every `def ... : Prop :=` whose body both quantifies over a state and applies an evaluator
   (`c_eval`, `uc_eval`, `toBaseCom`, `ppmDenote`, `groundDenote`, `.denote`, `run`) -- the shape
   `forall rho, P rho -> Q (eval C rho)` or `exists C, lower c = some C /\\ ...` under another name.
For each: users (Lean files naming it outside the defining file) and rule-like theorems
(theorem names beginning with the definition's name or containing `_seq`/`_conseq`/`_skip`/`_frame` and
naming it in the statement)."""
import json
import re
import sys

sys.path.insert(0, "D:/formalrv_work/soundness-20261010/job3")
import corpus as C

files = C.lean_files()
c = C.db()
DEF = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*(def|abbrev|structure)\s+([^\s(:{\[⦃]+)", re.M)
NEXT = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*(?:def|abbrev|structure|theorem|lemma|inductive|instance|namespace|end|section|example|open|variable)\b", re.M)
EVAL = re.compile(r"\bc_eval\b|\buc_eval\b|toBaseCom\b|ppmDenote\b|groundDenote\b|\.denote\b|denoteExact\b|toBaseComFF\b|circUnitary\?")
A, B = [], []
for p, t in sorted(files.items()):
    for m in DEF.finditer(t):
        name = m.group(2)
        nx = NEXT.search(t, m.end())
        body = t[m.start(): nx.start() if nx else m.start() + 3000][:3000]
        line = t[:m.start()].count("\n") + 1
        last = name.split(".")[-1]
        if re.search(r"triple", last, re.I) and last not in ("triples", "tripleIndex", "ladderTriples"):
            A.append(dict(name=name, kind=m.group(1), path=p, line=line, text=body.strip()))
            continue
        if m.group(1) != "def":
            continue
        head = body.split(":=", 1)
        if len(head) < 2:
            continue
        sig, rhs = head
        if not re.search(r":\s*Prop\s*$", sig.strip()):
            continue
        if EVAL.search(rhs) and re.search(r"∀\s*\(?\s*(?:ρ|rho|σ|ψ|s|st)\b", rhs) and ("→" in rhs):
            B.append(dict(name=name, kind="def", path=p, line=line, text=body.strip()[:1500]))

allnames = sorted({d["name"].split(".")[-1] for d in A + B})
pats = {n: re.compile(r"(?<![A-Za-z0-9_'])" + re.escape(n) + r"(?![A-Za-z0-9_'])") for n in allnames}
use = {n: set() for n in allnames}
for p, t in files.items():
    for n in allnames:
        if n in t and pats[n].search(t):
            use[n].add(p)
TH = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected)\s+)*(?:theorem|lemma)\s+([^\s(:{\[⦃]+)", re.M)
for d in A + B:
    n = d["name"].split(".")[-1]
    d["users"] = len(use[n] - {d["path"]})
    d["user_areas"] = {}
    for u in use[n] - {d["path"]}:
        k = u.split("/")[1]
        d["user_areas"][k] = d["user_areas"].get(k, 0) + 1
    info = C.modinfo(c, C.module_of(d["path"])) or {}
    d["in_build"] = info.get("in_full_build")
    # rules proved in the defining file and its namespace
    rules = []
    t = files[d["path"]]
    for m in TH.finditer(t):
        tn = m.group(1)
        seg = t[m.end(): m.end() + 1500]
        st = seg.split(":=", 1)[0]
        if pats[n].search(tn) or (pats[n].search(st) and re.search(r"skip|seq|conseq|frame|weaken|strengthen|mono|comp|loop|for|ite|call|while|and|or", tn, re.I)):
            rules.append(tn)
    d["rules_in_file"] = rules
json.dump(dict(named_triples=A, triple_shaped=B), open(C.JOB + "/raw/cat3_hoare.json", "w"), indent=1, ensure_ascii=False)
print("A (named *Triple*):", len(A), " B (triple-shaped Prop defs):", len(B))
for d in A:
    print(f"A {d['name']:28} {d['path'].replace('FormalRV/','')}:{d['line']} users={d['users']} {d['user_areas']} build={d['in_build']} rules={len(d['rules_in_file'])}: {', '.join(d['rules_in_file'][:8])}")
print()
import collections
print(collections.Counter(d["path"].split("/")[1] for d in B))
for d in B:
    if d["path"].split("/")[1] in ("Examples", "Audit"):
        continue
    print(f"B {d['name']:34} {d['path'].replace('FormalRV/','')}:{d['line']} users={d['users']} build={d['in_build']}")
