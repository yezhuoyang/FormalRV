#!/usr/bin/env python3
"""check_one_semantics.py -- THE CONSOLIDATION GATE.

A refactor that removes a duplication is worth nothing if the NEXT session adds it back.  Lean
theorems can pin the duplicates that exist TODAY (`FormalRV/QParamSpec/QParam/QParamBridge.lean` does exactly
that); they cannot notice a SECOND definition appearing tomorrow.  This script does.

For each concept it lists the DEFINITION SITES in the tree (every Lean file under FormalRV/, and
for the listing evaluators the sources under ftq_vm/) and compares them with the baseline
`scripts/checks/one_semantics_baseline.txt`:

  * a site that is not in the baseline is a NEW COPY: exit 1;
  * a baseline line whose site no longer exists is STALE: exit 1, so the baseline only shrinks;
  * a concept's PIN theorems (the alias theorems that tie its copies to the home) must exist.

  concept                 home, or what a site is
  ----------------------- ---------------------------------------------------------------
  band projector          FormalRV/QParamSpec/QParam/QParamMeaning.lean  `padBand`
  |+>/|-> projector       FormalRV/QParamSpec/QParam/QParamMeaning.lean  `pmProj` / `pmMat`
  Born read-off           FormalRV/QParamSpec/QParam/QParamMeaning.lean  `bandReadsProb`
  band -> wires           FormalRV/QParamSpec/QParam/QParamAst.lean      `Band.wires`
  Hoare triple            FormalRV/QParamSpec/Hoare.lean          `Triple`, the ONLY home; a site is a
                          triple-like definition that is NOT defined from it
  cost of <IR>            one cost function beside each syntax; a site is a `def` named
                          `…cost…`/`…count…`/`…depth…` that takes the IR and returns a quantity
  listing evaluator       ftq_vm/ocaml/resource_vm.ml, the evaluator of RECORD; a site is anything that
                          runs or admits a `.sysprog`/`.qec` listing (a Lean `run`/`exec`/`admits` over
                          the listing types, an entry point of a source under ftq_vm/), and its baseline
                          line must say which it is: record, oracle, model, interpreter or driver

(Until 2026-10-10 a concept passed as soon as ONE pin theorem existed, whatever the number of
extra sites, so a new copy was not refused; the scan covered `QParamSpec` and `Examples` only.  The
spec interpreters, once reported here, are a piece of `check_spec_one_home.py`.)

EXIT 0 = every site is in the baseline and every pin exists.  EXIT 1 = a new copy, a stale line, or
a vanished pin.

Run:  python scripts/checks/check_one_semantics.py            # the gate
      python scripts/checks/check_one_semantics.py --list     # every site, by concept
"""
from __future__ import annotations

import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ratchet

BASELINE = "scripts/checks/one_semantics_baseline.txt"
HOME = "HOME"


def site_of(rel: str, name: str) -> str:
    return f"{ratchet.module_of(rel)}::{name}"


# ── concepts found by one regex over the text of a definition ────────────────────────
# The regex that finds a DEFINITION (group 1 is its name), and the alias theorems that legitimise
# the copies that exist.
TEXT_CONCEPTS = [
    {
        "key": "band-projector",
        "name": "band projector (fold of single-wire pads)",
        # a definition whose body folds `proj`/`pad_u` over a wire list
        "def_re": re.compile(
            r"^\s*(?:noncomputable\s+)?def\s+(\w+)[^\n]*\n(?:[^\n]*\n){0,3}?[^\n]*"
            r"(?:foldl|List\.prod|\.prod)[^\n]*(?:BaseUCom\.proj|pad_u|proj\s+\w+\s+dim)",
            re.M),
        "needs": ("foldl", ".prod"),
        "pinned_by": ["bandProj_eq_padBand", "djRecProj_eq", "grover_readsProb_eq",
                      "bandProj_recWires"],
    },
    {
        "key": "pm-projector",
        "name": "|+>/|-> projector",
        "def_re": re.compile(
            r"^\s*(?:noncomputable\s+)?def\s+(\w*(?:[Mm]inusProj|[Pp]lusProj|pmProj|pmMat)\w*)",
            re.M),
        "needs": ("inusProj", "lusProj", "pmProj", "pmMat"),
        "pinned_by": ["minusProj_is_pmProj", "dj_minusProj_eq_pad_is_the_core_lemma",
                      "pmMat_true_is_djs_cell"],
    },
    {
        "key": "born-readoff",
        "name": "Born read-off (trace of a projector against rho)",
        "def_re": re.compile(
            r"^\s*(?:noncomputable\s+)?def\s+(\w*(?:[Pp]rob|readsProb|ReadsProb)\w*)[^\n]*\n"
            r"(?:[^\n]*\n){0,2}?[^\n]*Matrix\.trace",
            re.M),
        "needs": ("Matrix.trace",),
        "pinned_by": ["grover_readsProb_eq", "dj_probAllRecordsZero_is_bandReadsProb",
                      "dj_probAllRecordsZero_eq"],
    },
    {
        # ⚠ MATCH THE SIGNATURE, NOT THE NAME.  A first version of this row matched any def whose
        # name contained "wire" and reported NINE sites -- `wireExprs`, `dischargeWire`,
        # `wireBitAt`, `wireParams` ... none of which map a Band to wires.  A gate that cries wolf
        # is a gate that gets ignored, so the pattern is the TYPE: `... Band -> List Nat`.
        # (`[^\n:]*:` and not `[^\n]*:`: the same lines match, and a generated line with thousands
        # of colons is read once instead of once per colon -- that form took 104 s on the tree.)
        "key": "band-wires",
        "name": "band -> wire list  (Band -> List Nat)",
        "def_re": re.compile(
            r"^\s*(?:noncomputable\s+)?def\s+([\w'.]+)[^\n:]*:[^\n]*\bBand\s*(?:→|->)\s*List\s+Nat",
            re.M),
        "needs": ("Band",),
        "pinned_by": ["recWires_nodup", "dj_c_band_is_offset", "c_band_ne_q_band"],
    },
]


def text_sites(concept) -> dict[str, str]:
    sites = {}
    for rel in ratchet.lean_files():
        txt = ratchet.raw(rel)
        if not any(word in txt for word in concept["needs"]):
            continue
        for m in concept["def_re"].finditer(txt):
            sites.setdefault(site_of(rel, m.group(1)), f"{rel}:{ratchet.line_of(txt, m.start(1))}")
    return sites


# ── Hoare triples ────────────────────────────────────────────────────────────────────
# The one Hoare logic is `FormalRV.QParamSpec.Hoare.Triple` (`∀ ρ, P ρ → Q (c_eval C ρ)`), with its
# rules.  A site is a triple-like definition that is not defined from it:
#   (named)  a `def`/`abbrev`/`structure`/`inductive` into `Prop` whose name has the word `Triple`;
#   (shaped) a `def … : Prop` whose body quantifies a state and applies an evaluator to it.
# A definition whose body applies `Triple` is an instance of the one logic and is not a site.
# The shape cannot tell a triple from a relation between two commands; the baseline says which is which.
# Owner decision of 2026-10-10: `Hoare.Triple` is the only triple.  The call-memory `Triple` is a
# different judgment and will be renamed; until then it is a baseline line, and `triple_home_ok`
# refuses a second line marked HOME.
HOARE_HOME = "FormalRV.QParamSpec.Hoare::Triple"
ANY_DECL = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*" + ratchet.MODIFIERS + r"(def|abbrev|structure|inductive)\s+([^\s(:{\[⦃]+)", re.M)
NEXT_DECL = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*" + ratchet.MODIFIERS
    + r"(?:def|abbrev|structure|theorem|lemma|inductive|instance|namespace|end|section|example|open|variable)\b",
    re.M)
TRIPLE_WORD = re.compile(r"Triple(?![a-z])")
INTO_PROP = re.compile(r":\s*Prop\s*$")
EVALUATOR = re.compile(r"\bc_eval\b|\buc_eval\b|toBaseCom\b|ppmDenote\b|groundDenote\b|\.denote\b|denoteExact\b"
                       r"|toBaseComFF\b|circUnitary\?")
STATE_BINDER = re.compile(r"∀\s*\(?\s*(?:ρ|rho|σ|ψ|s|st)\b")
USES_TRIPLE = re.compile(r"(?<![A-Za-z0-9_'.])(?:Hoare\.)?Triple(?![A-Za-z0-9_'])")


def triples_in(body: str, rel: str) -> dict[str, str]:
    sites = {}
    decls = list(ANY_DECL.finditer(body))
    # In a module that declares a `Triple` of its own, the name does not mean the Hoare one.
    own = any(m.group(2) == "Triple" for m in decls) and site_of(rel, "Triple") != HOARE_HOME
    for m in decls:
        kind, name = m.group(1), m.group(2)
        nxt = NEXT_DECL.search(body, m.end())
        text = body[m.start(): nxt.start() if nxt else m.start() + 3000][:3000]
        sig, _, rhs = text.partition(":=")
        named = bool(TRIPLE_WORD.search(name.split(".")[-1])) and (kind in ("structure", "inductive")
                                                                   or bool(INTO_PROP.search(sig.strip())))
        shaped = (kind == "def" and bool(INTO_PROP.search(sig.strip())) and bool(EVALUATOR.search(rhs))
                  and bool(STATE_BINDER.search(rhs)) and "→" in rhs)
        if not (named or shaped):
            continue
        site = site_of(rel, name)
        if site != HOARE_HOME and not own and USES_TRIPLE.search(rhs):
            continue                                   # defined from the one triple
        sites.setdefault(site, f"{rel}:{ratchet.line_of(body, m.start())}")
    return sites


def triple_home_ok(base: dict[str, str]) -> bool:
    """The baseline marks exactly one triple as HOME, and it is `Hoare.Triple`."""
    homes = sorted(site for site, role in base.items() if role.startswith(HOME))
    if homes == [HOARE_HOME]:
        return True
    print(f"FAIL [Hoare triple] the only home is {HOARE_HOME}; the baseline marks {homes or 'none'} as HOME")
    return False


def triple_sites() -> dict[str, str]:
    sites = {}
    for rel in ratchet.lean_files():
        txt = ratchet.raw(rel)
        if "Triple" in txt or ("Prop" in txt and EVALUATOR.search(txt)):
            sites.update(triples_in(ratchet.code(rel), rel))
    return sites


# ── cost functions per IR ────────────────────────────────────────────────────────────
# One cost function beside each syntax; `FormalRV/Resource/` holds theorems about them, not second
# definitions.  A site is a `def`/`abbrev` whose name has `cost`, `count` or `depth`, that takes
# the IR as data and returns a quantity (not a `Prop`, a `Bool`, text, or the IR again).  An IR is
# tried in this order and a definition is filed under the first one it takes.
COST_NAME = re.compile(r"cost|count|depth", re.I)
NOT_A_QUANTITY = {"Prop", "Bool", "String", "Type", "Unit", "Decidable"}
IRS = [(name, re.compile(rx)) for name, rx in [
    ("Circ", r"\bCirc\b(?!\s*\.)"),
    ("QParamPPMAST", r"\bQParamPPMAST\b(?!\s*\.)"),
    ("SysProg", r"\bSysProg\b(?!\s*\.)"),
    ("QECProg", r"\bQEC(?:Prog|Stmt)\b(?!\s*\.)"),
    ("QecProgS", r"\b(?:Qec(?:ProgS|StmtS|Prog|Stmt)|PhysProgS|PhysStmtS|LSProg)\b(?!\s*\.)"),
    ("PPMProg", r"\bPPM(?:Prog|Stmt|Sym)\b(?!\s*\.)"),
    ("Rot", r"\bRot(?:Prog|NProg|Layer|Sym)?\b(?!\s*\.)"),
    ("BaseUCom", r"\b(?:BaseUCom|UCom)\b(?!\s*\.)"),
    ("BaseCom", r"\b(?:BaseCom|Com)\b(?!\s*\.)"),
    ("EGate", r"\bEGate\b(?!\s*\.)"),
    ("Gate", r"(?<![A-Za-z_.])Gate\b(?!\s*\.)"),
    ("Prog", r"(?<![A-Za-z_])(?:Prog|Stmt)\b(?!\s*\.)"),          # `QParamQEC.Syntax` and the pass IRs
]]


def costs_in(body: str, rel: str) -> dict[str, dict[str, str]]:
    """{IR: {site: where}} of the cost functions defined in one file's code."""
    out: dict[str, dict[str, str]] = {}
    for m in ratchet.DECL.finditer(body):
        name = m.group(2)
        if m.group(1) == "instance" or not COST_NAME.search(name.split(".")[-1]):
            continue
        binders, ty, _ = ratchet.split_header(body[m.end(): m.end() + 3000])
        if not ty.strip():
            continue
        segs = ratchet.split_arrows(ty)
        result = " ".join(segs[-1].split())
        if ratchet.peel(result) in NOT_A_QUANTITY:
            continue
        for ir, type_re in IRS:
            if ratchet.takes(type_re, binders, segs[:-1]):
                if not type_re.search(result):
                    out.setdefault(ir, {}).setdefault(site_of(rel, name), f"{rel}:{ratchet.line_of(body, m.start())}")
                break
    return out


def cost_sites() -> dict[str, dict[str, str]]:
    out: dict[str, dict[str, str]] = {ir: {} for ir, _ in IRS}
    for rel in ratchet.lean_files():
        if COST_NAME.search(ratchet.raw(rel)):
            for ir, sites in costs_in(ratchet.code(rel), rel).items():
                out[ir].update(sites)
    return out


# ── listing evaluators ───────────────────────────────────────────────────────────────
# What runs or admits a `.sysprog` or kernel `.qec` listing and reports its resources.  A Lean site
# is a `def` named `run`, `exec`, `execute`, `interpret`, `simulate` or `admits` that takes a listing
# type as data (`admits` is the verdict of the VM model `FormalRV/System/VM.lean`); a site outside
# Lean is a top-level entry point of that name in a source under ftq_vm/ (tests and fixtures
# excluded).
#
# Owner decision of 2026-10-10: the OCaml VM is the evaluator of record; the Python evaluators are
# test-only oracles; `System/VM.lean` is a model, kept only if tied to the interpreters the proofs
# use.  So every baseline line of this concept begins with its ROLE, and a line without one is
# refused: a new evaluator cannot be recorded without saying what it is.
EVALUATOR_OF_RECORD = "ftq_vm/ocaml/resource_vm.ml::interpret"
EVALUATOR_ROLES = {
    "record": "the evaluator of record: the paper verdicts are its output.  Exactly one.",
    "oracle": "a second evaluator kept for tests only; no result is quoted from it.",
    "model": "a Lean model of the machine that no listing is run through.",
    "interpreter": "a Lean interpreter that proofs are stated on.",
    "driver": "launches, audits or tests an evaluator; evaluates nothing itself.",
}
EVAL_NAME = re.compile(r"^(?:run|exec|execute|interpret|simulate|admits)$")
LISTING_TYPE = re.compile(r"\b(?:SysProg|SysOp|SysFile|Event|QECOp|QECProg|Trace)\b(?!\s*\.)")
PY_ENTRY = re.compile(r"^def\s+(execute|interpret|run|run_\w+|simulate\w*)\s*\(", re.M)
ML_ENTRY = re.compile(r"^let\s+(?:rec\s+)?(execute|interpret|run|run_\w+|simulate\w*)\b", re.M)
VM_TREE = "ftq_vm"


def evaluators_in(body: str, rel: str) -> dict[str, str]:
    sites = {}
    for m in ratchet.DECL.finditer(body):
        if m.group(1) != "def" or not EVAL_NAME.match(m.group(2).split(".")[-1]):
            continue
        binders, ty, _ = ratchet.split_header(body[m.end(): m.end() + 3000])
        if ty.strip() and ratchet.takes(LISTING_TYPE, binders, ratchet.split_arrows(ty)[:-1]):
            sites.setdefault(site_of(rel, m.group(2)), f"{rel}:{ratchet.line_of(body, m.start())}")
    return sites


def entry_points(text: str, rel: str) -> dict[str, str]:
    pattern = PY_ENTRY if rel.endswith(".py") else ML_ENTRY
    return {f"{rel}::{m.group(1)}": f"{rel}:{ratchet.line_of(text, m.start())}" for m in pattern.finditer(text)}


def evaluator_roles_ok(base: dict[str, str]) -> tuple[bool, dict[str, int]]:
    """Every evaluator line of the baseline carries a role, and `record` is the OCaml VM alone."""
    ok, counts = True, {role: 0 for role in EVALUATOR_ROLES}
    for site, note in sorted(base.items()):
        role = (note.split() or [""])[0].rstrip(":")
        if role not in EVALUATOR_ROLES:
            print(f"FAIL [listing evaluator] {site} has no role in the baseline ({note[:40]!r}): "
                  f"begin its note with one of {', '.join(EVALUATOR_ROLES)}")
            ok = False
            continue
        counts[role] += 1
        if role == "record" and site != EVALUATOR_OF_RECORD:
            print(f"FAIL [listing evaluator] {site} is marked `record`; the evaluator of record is {EVALUATOR_OF_RECORD}")
            ok = False
    if ok and counts["record"] != 1:
        print(f"FAIL [listing evaluator] {EVALUATOR_OF_RECORD} must be in the baseline with the role `record`")
        ok = False
    return ok, counts


def evaluator_sites() -> dict[str, str]:
    sites = {}
    for rel in ratchet.lean_files():
        txt = ratchet.raw(rel)
        if LISTING_TYPE.search(txt):
            sites.update(evaluators_in(ratchet.code(rel), rel))
    for rel, _full in ratchet.walk(VM_TREE, (".py", ".ml")):
        if os.path.basename(rel).startswith("test_") or "/tests/" in rel or "/fixtures/" in rel:
            continue
        sites.update(entry_points(ratchet.raw(rel), rel))
    return sites


# ── the gate ─────────────────────────────────────────────────────────────────────────
def all_theorem_names() -> set[str]:
    names: set[str] = set()
    pat = re.compile(r"^\s*(?:theorem|lemma)\s+([\w'.]+)", re.M)
    for rel in ratchet.lean_files():
        names.update(pat.findall(ratchet.raw(rel)))
    return names


def selftest() -> int:
    """⚠ A GATE THAT CANNOT FAIL PROVES NOTHING.  Every detector is run on a sample it must catch
    and on one it must leave alone, so `RESULT: PASS` means the checks ran -- not that they no-oped."""
    bad = []

    def expect(what, got, want):
        if got != want:
            bad.append(f"{what}: got {got}, expected {want}")

    probe = ("noncomputable def sneakyBandProj (dim : Nat) (ws : List Nat) : Square dim :=\n"
             "  ws.zipIdx.foldl (fun P p => P * BaseUCom.proj p.1 dim true) 1\n")
    hit = TEXT_CONCEPTS[0]["def_re"].search(probe)
    expect("a new hand-rolled band projector", hit and hit.group(1), "sneakyBandProj")
    expect("a re-introduced |-> projector",
           bool(TEXT_CONCEPTS[1]["def_re"].search("noncomputable def myMinusProj (q dim : Nat) : Square dim :=\n")), True)
    expect("a band -> wires function",
           bool(TEXT_CONCEPTS[3]["def_re"].search("def myWires (o : Nat) : Band → List Nat := fun _ => []\n")), True)

    def triples(src, rel="FormalRV/X/Y.lean"):
        return sorted(s.split("::")[1] for s in triples_in(src, rel))

    expect("a named triple", triples("def MyTriple (P : Pred) (c : Circ) (Q : Pred) : Prop :=\n  ∀ x, P x → Q x\n"), ["MyTriple"])
    expect("a triple-shaped Prop",
           triples("def Keeps (C : BaseCom dim) : Prop :=\n  ∀ ρ, Good ρ → Good (c_eval C ρ)\n"), ["Keeps"])
    expect("an instance of the one triple",
           triples("def InvTriple (C : BaseCom dim) : Prop :=\n  Triple (fun ρ ↦ I ρ) C (fun ρ ↦ I ρ)\n"), [])
    expect("a triple of expressions", triples("abbrev litTriple (a : Nat) : List GExpr := [a, a, a]\n"), [])
    expect("a second `Triple` and its user",
           triples("def Triple (pre post : State → Prop) : Prop :=\n  ∀ s, pre s → post s\n"
                   "def LoopTriple (n : Nat) : Prop :=\n  Triple p p ∧ n = 0\n"), ["LoopTriple", "Triple"])

    def costs(src):
        return {ir: sorted(s.split("::")[1] for s in sites) for ir, sites in costs_in(src, "FormalRV/X/Y.lean").items()}

    expect("a second cost of Circ", costs("def Circ.myCost (c : Circ) : Option Cost := none\n"), {"Circ": ["Circ.myCost"]})
    expect("a count of Gate", costs("def countH : Gate → Nat\n  | _ => 0\n"), {"Gate": ["countH"]})
    expect("a cost predicate", costs("def costOK (c : Circ) : Prop := True\n"), {})
    expect("a transformation", costs("def depthReduce (c : Circ) : Circ := c\n"), {})
    expect("a cost that takes no IR", costs("def toffoliCount (n : Nat) : Nat := 4 * n\n"), {})

    expect("a Lean interpreter",
           sorted(evaluators_in("def run (P : SysParams) : List SysOp → State → Option State\n  | [], s => some s\n",
                                "FormalRV/X/Y.lean")), ["FormalRV.X.Y::run"])
    expect("a run of something else", sorted(evaluators_in("def run (n : Nat) : Nat := n\n", "FormalRV/X/Y.lean")), [])
    expect("a Lean admission verdict",
           sorted(evaluators_in("def admits (B : Board) (t : Trace) : Bool := true\n", "FormalRV/X/Y.lean")),
           ["FormalRV.X.Y::admits"])
    expect("a Python entry point", sorted(entry_points("def execute(source):\n    pass\n", "ftq_vm/x.py")), ["ftq_vm/x.py::execute"])
    expect("an OCaml entry point", sorted(entry_points("let rec interpret source =\n", "ftq_vm/x.ml")), ["ftq_vm/x.ml::interpret"])
    expect("a Python helper", sorted(entry_points("def parse_source(path):\n    pass\n", "ftq_vm/x.py")), [])

    import contextlib
    import io
    record = {EVALUATOR_OF_RECORD: "record: the OCaml VM"}
    with contextlib.redirect_stdout(io.StringIO()):
        roles = [evaluator_roles_ok(dict(record, **{"ftq_vm/x.py::execute": "oracle: tests only"}))[0],
                 evaluator_roles_ok(dict(record, **{"ftq_vm/x.py::execute": "a new VM"}))[0],
                 evaluator_roles_ok(dict(record, **{"ftq_vm/x.py::execute": ""}))[0],
                 evaluator_roles_ok(dict(record, **{"ftq_vm/x.py::execute": "record: another one"}))[0],
                 evaluator_roles_ok({"ftq_vm/x.py::execute": "oracle"})[0]]
        homes = [triple_home_ok({HOARE_HOME: "HOME"}),
                 triple_home_ok({HOARE_HOME: "HOME", "FormalRV.X::Triple": "HOME"}),
                 triple_home_ok({HOARE_HOME: "the triple"})]
    expect("evaluator roles (marked, unmarked, empty, second record, no record)", roles, [True, False, False, False, False])
    expect("the one triple home (one, two, none)", homes, [True, False, False])

    for b in bad:
        print(f"  selftest x: {b}")
    if not bad:
        print("  selftest ok: 21 samples, every detector fires on its copy and leaves its control alone")
    return 1 if bad else 0


def main() -> int:
    ratchet.utf8_stdout()
    if selftest() != 0:
        print("  RESULT: FAIL -- the gate's own checks are broken; its PASS would be meaningless")
        return 1
    show = "--list" in sys.argv

    baseline: dict[str, dict[str, str]] = {}
    for site, note in ratchet.read_baseline(BASELINE):
        key, _, role = note.partition(" ")
        baseline.setdefault(key, {})[site] = role.strip()

    costs = cost_sites()
    groups = [("consolidated concepts", [(c["key"], c["name"], text_sites(c), c["pinned_by"]) for c in TEXT_CONCEPTS]),
              ("Hoare triples", [("triple", "Hoare triple (a triple-like definition not defined from `Hoare.Triple`)",
                                  triple_sites(), [])]),
              ("cost functions per IR", [(f"cost:{ir}", f"cost of {ir}", costs[ir], []) for ir, _ in IRS]),
              ("listing evaluators", [("evaluator", "listing evaluator", evaluator_sites(), [])])]
    known = {key for _, concepts in groups for key, _, _, _ in concepts}
    orphans = sorted(set(baseline) - known)
    thms = all_theorem_names()

    print("=" * 78)
    print("  THE CONSOLIDATION GATE -- every definition site of a concept is in the baseline")
    print("=" * 78)
    all_ok = not orphans
    for key in orphans:
        print(f"FAIL baseline lines under the unknown concept `{key}` ({BASELINE})")
    for category, concepts in groups:
        ok, parts, total = True, [], 0
        for key, name, sites, pins in concepts:
            base = baseline.get(key, {})
            new, stale = ratchet.compare(sites, base)
            missing = [p for p in pins if p not in thms]
            homes = sum(1 for role in base.values() if role.startswith(HOME))
            print(f"\n  {name}: {len(sites)} site(s), {homes} home"
                  + (f"; pins live {len(pins) - len(missing)}/{len(pins)}" if pins else ""))
            if show:
                for site in sorted(sites):
                    print(f"      {site:78} {sites[site]}\n          {base.get(site, 'NEW')}")
            ok &= ratchet.report(name, new, stale, sites, BASELINE)
            if missing:
                print(f"FAIL [{name}] pin theorem(s) vanished from the tree: {', '.join(missing)}")
                ok = False
            total += len(base)
            if key == "triple":
                ok &= triple_home_ok(base)
                parts.append(f"{len(sites) - 1} not defined from `Hoare.Triple`, 1 home")
            elif key == "evaluator":
                roles_ok, counts = evaluator_roles_ok(base)
                ok &= roles_ok
                parts.append(", ".join(f"{role} {n}" for role, n in counts.items()))
            elif sites or base:
                parts.append(f"{key.split(':')[-1]} {len(sites)}")
        ratchet.summary(category, ok, f"{', '.join(parts)}; baseline {total} sites")
        all_ok &= ok

    print("\n" + "=" * 78)
    if not all_ok:
        print("  RESULT: FAIL -- a new copy, a stale baseline line, or a vanished pin")
        return 1
    print("  RESULT: PASS -- every site is in the baseline and every pin exists")
    return 0


if __name__ == "__main__":
    sys.exit(main())
