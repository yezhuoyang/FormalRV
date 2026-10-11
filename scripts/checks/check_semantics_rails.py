#!/usr/bin/env python3
"""ONE-SEMANTICS GUARD for the program IRs  (FormalRV/QParam/NORM.md).

WHY THIS EXISTS
---------------
`Circ` accumulated SIXTEEN semantic interpretations.  None of them arrived by a bad
decision: each was a locally reasonable shortcut by someone who needed a property the
existing path could not reach (`dSem` exists because `Circ.denote` erases `H`; `toEGate`
exists because `dSem` did not fit; ...).  Two of them are now PROVED to disagree
(`FormalRV/Audit/Gidney2025/Semantic/Composition/TwoSemanticsBridge.lean`, `dSem_denote_diverge_at_cif`).  The
consequence is that "the program is correct" became unfalsifiable: there is always some
rail on which it is.  ("Sixteen" is a family-level count; the declarations are listed in the
allowlist.)

The failure mode this script exists to stop is a SEVENTEENTH: a fresh agent, needing a
property the canonical path does not reach, quietly defining a new `Circ -> <something
quantum>` function.  `Circ.callsWellFormed` is advisory and was ignored precisely because
it is advisory, so this check FAILS the build (exit 1) rather than warning.

The same happened one layer down: the `.qppm` AST `QParamPPMAST` has several functions to
`BaseCom` (`groundDenote`, `ppmDenote`, `denote`, `denoteExact`, ...) and no theorem that
equates them.  So the detector is parametrised by the CARRIER type and runs once per entry of
`CARRIERS`, each with its own allowlist.

WHAT IT DETECTS
---------------
A declaration that TAKES A PROGRAM AS DATA and RETURNS A SEMANTIC OBJECT -- a state, a
matrix, a distribution, a probability, or a rival target IR (`BaseCom`, `BaseUCom`,
`Gate`, `EGate`, `Instr`, `PPMProg`, `QecProgS`, ...) -- and is not on the allowlist:

  A. `def` / `abbrev` / `instance` whose signature has a carrier-typed argument and a
     semantic result type.
  B. the same shape as a STRUCTURE FIELD (`run : Circ -> Matrix ...`), so a rail cannot be
     smuggled in as a record field.
  C. an untyped ALIAS of an allowlisted rail (`def mySem := Circ.denote`) -- a new NAME for
     an old rail is exactly the `dSem`-style private naming the norm forbids.  The alias is
     compared on the rail's QUALIFIED name (its namespace and its declared name): `X.lower`
     is an alias of the listed `FormalRV.QParamPPM.lower` only if `X` is a suffix of that
     namespace.  (Until 2026-10-10 the comparison was on the last name component, and 28
     `.qppm` -> `.qec` lowerings named `...lower` were reported as aliases of the listed one.)

WHAT IT DELIBERATELY DOES NOT DETECT  (tuned; see FormalRV/QParam/NORM.md "Calibration")
  * STATIC ANALYSES of the syntax: `cost?`, `wires`, `footprint`, `freeVars`, `hasCall`,
    `callsWellFormed`, `wireBound`, ... -- results are `Bool` / `Nat` / `List Nat` /
    `List String` / `Cost`, none of which is a semantic target.  (Cost functions have their
    own ratchet in `check_one_semantics.py`.)
  * TRANSFORMATIONS: `instantiate`, `expand`, `substE`, `reverse`, `pushEmbed`, ... --
    result type is the carrier itself.
  * SPECIFICATIONS: any `def ... : Prop`.
  * The QEC layer's UNRELATED `Circ` (`FormalRV/QEC/FrontendAlgebraic.lean:129`,
    `abbrev Circ := List Nat`, a circulant index list).  Killed by the import filter: a
    file is in scope only if it transitively imports the module that defines the carrier.
  * The `.qppm` -> `.qec` compiler (`QParamPPMAST -> Prog`): a pass chain, not a meaning.

USAGE
    python3 scripts/checks/check_semantics_rails.py          # exit 1 on any new rail
    python3 scripts/checks/check_semantics_rails.py --list   # dump every hit (allowlisted too)
Exit codes: 0 clean, 1 violation, 2 the script's own self-test failed.
"""
from __future__ import annotations

import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ratchet
from ratchet import ROOT

# Scanned tree.  `scripts/**/*.lean` are dump tools outside the library and are NOT scanned;
# they emit listings by design and are not part of any proof.
SCAN_DIR = "FormalRV"

# ── semantic targets ─────────────────────────────────────────────────────────────────
# Head symbol of the result type (after peeling `Option`/`List`/`Array` and arrows).
SEMANTIC_HEADS = {
    # quantum state / operator
    "Matrix", "Square", "DensityMat", "DensityMatrix", "Superoperator", "Unitary",
    "Complex", "Vector", "Ket", "State",
    # probability / distribution
    "RDist", "PMF", "Dist", "Distribution", "Prob", "Measure",
    # basis-state carriers (`PSt`: the `.qppm` value state)
    "St", "Store", "PSt",
    # rival TARGET IRs (a lowering is a semantics: it says what the program *is*)
    "BaseCom", "BaseUCom", "Com", "UCom", "Gate", "EGate", "UGate", "Instr",
    "PPMProg", "PPMSym", "PPMSymN", "Rot", "QecProgS", "LProg",
}
# Whole-result-segment patterns (these cannot be seen by peeling to a head symbol).
SEMANTIC_SEGMENT = [
    re.compile(r"\bNat\s*(?:→|->)\s*Bool\b"),        # bit-function state
    re.compile(r"\bFin\b[^→>]*(?:→|->)\s*Bool\b"),   # width-indexed bit-function state
    re.compile(r"\bList\s+Bool\b"),                  # measured register contents
    re.compile(r"(?<![A-Za-z])[ℝℂ](?![A-Za-z])"),    # amplitude / probability
]


class Carrier:
    """One program IR whose meanings are ratcheted."""

    def __init__(self, name, anchor, allowlist, budget, extra_heads, not_heads=()):
        self.name = name
        # The carrier as a TYPE (not the `Circ.foo` namespace prefix).
        self.type_re = re.compile(r"\b%s\b(?!\s*\.)" % re.escape(name))
        # The module that DEFINES the carrier.  A file is in scope only if it transitively
        # imports this (or is it).  If the anchor is ever wrong the checker silently scopes to
        # nothing, so its existence is asserted in `main`.
        self.anchor = anchor
        # A missing allowlist is a broken checker, not an empty one (`ratchet.read_baseline`).
        self.allowlist = allowlist
        # THE RATCHET.  The allowlist may only SHRINK.  Two independent teeth:
        #   (1) a stale entry (one that no longer names a detected rail) is a HARD FAILURE, so
        #       deleting a rail forces deleting its line;
        #   (2) the number of entries may not exceed this budget, which lives HERE and not in
        #       the allowlist -- so growing the allowlist takes a deliberate edit to two files,
        #       in a diff a reviewer can see.  RAISING IT IS A DESIGN DECISION, NOT A FIX.
        self.budget = budget
        self.heads = (SEMANTIC_HEADS | set(extra_heads)) - set(not_heads)


CARRIERS = [
    # `.prog`.  Budget history: 42 -> 39 on 2026-08-13 (`Circ.elab` and `Circ.toGate!` deleted).
    # 2026-10-10: 39 -> 47.  The list had 12 stale lines (rails deleted or moved without their
    # line): 27 lines were live.  The tree had 11 rule-A rails that were never listed, and with
    # `QParamPPMAST` and `PSt` added to the result heads the `.prog` -> `.qppm` lowerings are seen
    # too (9 more).  Those 20 are recorded as UNREVIEWED; every entry is a rail that exists today.
    Carrier("Circ", "FormalRV.QParam.GateLang", "FormalRV/QParam/SEMANTICS_ALLOWLIST.txt",
            budget=47, extra_heads={"QParamPPMAST"}),
    # `.qppm`.  First recorded 2026-10-10.  `Circ` is a head here: translating a `.qppm` program
    # back to a circuit says what it means.  `State` is not: under `FormalRV/Compile` it is the
    # name of compiler contexts, and a matrix-valued state is caught by its `ℂ` anyway.
    Carrier("QParamPPMAST", "FormalRV.QParamPPM.Ast", "FormalRV/QParamPPM/SEMANTICS_ALLOWLIST.txt",
            budget=30, extra_heads={"Circ"}, not_heads={"State"}),
]

FIELD = re.compile(r"^[ \t]+([a-zA-Z_][A-Za-z0-9_'!?]*)\s*:(?!=)\s*(.+)$", re.M)


def is_semantic(result: str, heads: set[str]) -> bool:
    """Is this result type a SEMANTIC target (state / matrix / distribution / target IR)?"""
    r = " ".join(result.split())
    if not r:
        return False
    if any(pat.search(r) for pat in SEMANTIC_SEGMENT):
        return True
    head = ratchet.peel(r, SEMANTIC_SEGMENT)
    return head is None or head in heads


# ── module graph ─────────────────────────────────────────────────────────────────────
IMPORT = re.compile(r"^import\s+([A-Za-z0-9_.]+)", re.M)


def importers_of(files: dict[str, str]) -> dict[str, set[str]]:
    """{module: the modules that import it}."""
    back: dict[str, set[str]] = {}
    for rel in files:
        mod = ratchet.module_of(rel)
        for imported in IMPORT.findall(ratchet.raw(rel)):
            back.setdefault(imported, set()).add(mod)
    return back


def in_scope_modules(back: dict[str, set[str]], anchor: str) -> set[str]:
    """Modules that transitively import the module defining the carrier."""
    scope, todo = {anchor}, [anchor]
    while todo:
        for mod in back.get(todo.pop(), ()):
            if mod not in scope:
                scope.add(mod)
                todo.append(mod)
    return scope


# ── detection ────────────────────────────────────────────────────────────────────────
class Hit:
    __slots__ = ("mod", "name", "result", "rel", "line", "rule", "ns")

    def __init__(self, mod, name, result, rel, line, rule, ns=""):
        self.mod, self.name, self.result = mod, name, result
        self.rel, self.line, self.rule, self.ns = rel, line, rule, ns

    @property
    def key(self) -> str:
        return f"{self.mod}::{self.name}"

    @property
    def qualified(self) -> str:
        return f"{self.ns}.{self.name}" if self.ns else self.name


def scan_text(body: str, mod: str, rel: str, carrier: Carrier) -> tuple[list[Hit], list[Hit]]:
    """(rule A and B hits, untyped definitions that begin with a name: the candidates of rule C)."""
    hits: list[Hit] = []
    untyped: list[Hit] = []
    ns_at = ratchet.namespace_at(body)
    for m in ratchet.DECL.finditer(body):
        name = m.group(2)
        rest = body[m.end(): m.end() + 6000]
        binders, ty, tail = ratchet.split_header(rest)
        line = ratchet.line_of(body, m.start())
        if ty.strip():
            segs = ratchet.split_arrows(ty)
            result = segs[-1]
            if ratchet.takes(carrier.type_re, binders, segs[:-1]) and is_semantic(result, carrier.heads):
                hits.append(Hit(mod, name, " ".join(result.split())[:70], rel, line, "A", ns_at(m.start())))
        else:
            b = tail.lstrip(": =").strip()
            first = re.match(r"[A-Za-z_][A-Za-z0-9_.'!?]*", b)
            if first:
                untyped.append(Hit(mod, name, first.group(0), rel, line, "C", ns_at(m.start())))
    # RULE B: the same shape smuggled in as a structure field.
    for m in FIELD.finditer(body):
        fname, fty = m.group(1), m.group(2)
        segs = ratchet.split_arrows(fty)
        if len(segs) < 2:
            continue
        if ratchet.takes(carrier.type_re, "", segs[:-1]) and is_semantic(segs[-1], carrier.heads):
            hits.append(Hit(mod, fname, " ".join(segs[-1].split())[:70], rel,
                            ratchet.line_of(body, m.start()), "B", ns_at(m.start())))
    return hits, untyped


def is_alias_of(candidate: Hit, rail: Hit) -> bool:
    """RULE C: does the untyped definition `candidate` begin with the QUALIFIED name of `rail`?

    `candidate.result` is the name its body begins with.  It names the rail if it is a dotted
    suffix of the rail's qualified name; a name without a dot does so only where it resolves
    without an `open`: inside the rail's namespace, or in the rail's own module."""
    target, full = candidate.result, rail.qualified
    if full == target:
        return True
    if not full.endswith("." + target):
        return False
    if "." in target:
        return True
    outer = full[: -len(target) - 1]
    return candidate.mod == rail.mod or candidate.ns == outer or candidate.ns.startswith(outer + ".")


def aliases(untyped: list[Hit], rails: list[Hit]) -> list[Hit]:
    by_last: dict[str, list[Hit]] = {}
    for rail in rails:
        by_last.setdefault(rail.name.split(".")[-1], []).append(rail)
    out = []
    for cand in untyped:
        for rail in by_last.get(cand.result.split(".")[-1], ()):
            if cand.key != rail.key and is_alias_of(cand, rail):
                out.append(Hit(cand.mod, cand.name, "alias of " + rail.qualified, cand.rel, cand.line, "C", cand.ns))
                break
    return out


# ── self-test: a PASS must mean teeth, not silence ───────────────────────────────────
SELFTEST_POS = [
    ("def Circ.newSem (env : VarEnv) : Circ → Matrix dim dim :=\n  fun _ => 0\n", "Circ.newSem"),
    ("def rogue (c : Circ) (env : VarEnv) : (Nat → Bool) → (Nat → Bool) :=\n  fun f => f\n", "rogue"),
    ("def lowerIt (aenv : ArrEnv) : Circ → Option (BaseCom d) :=\n  fun _ => none\n", "lowerIt"),
    ("def pSucc (p : Circ) : Option ℝ := none\n", "pSucc"),
    ("structure Sem where\n  run : Circ → VarEnv → PPMProg\n", "run"),
    ("def toAst (c : Circ) : Option QParamPPMAST := none\n", "toAst"),
]
SELFTEST_NEG = [
    "def Circ.cost? (env : VarEnv) (aenv : ArrEnv) (c : Circ) : Option Cost := c.costN? 0 env aenv\n",
    "def Circ.wires (env : VarEnv) (aenv : ArrEnv) : Circ → List Nat\n  | .skip => []\n",
    "def Circ.hasCall : Circ → Bool\n  | .skip => false\n",
    "def Circ.instantiate (genv : GadgetEnv) (aenv : ArrEnv) : Nat → VarEnv → Circ → Circ\n  | 0, _, c => c\n",
    "def Circ.substE (σ : List (String × GExpr)) : Circ → Circ\n  | .skip => .skip\n",
    "def Circ.freeVars (bound : List String) : Circ → List String\n  | .skip => []\n",
    "def Circ.reverse : Circ → Circ\n  | .skip => .skip\n",
    "def isGround (c : Circ) : Prop := c.hasCall = false\n",
    "def gateSafe (dim : Nat) (g : Gate) (h : Circ.toGate? c env aenv = some g) : Gate.WellTyped dim g := h\n",
    "def Circ.badCalls (genv : GadgetEnv) : Circ → List (String × Nat × Option Nat)\n  | .skip => []\n",
    "def Circ.wireBound (env : VarEnv) (aenv : ArrEnv) (c : Circ) : Nat := 0\n",
    "def Circ.pretty (c : Circ) : String := \"\"\n",
]
# Rule C on qualified names: (text of the aliasing file, its module, alias expected?).
SELFTEST_RAIL = ("namespace FormalRV.QParamPPM\ndef lower (c : Circ) : Option PPMProg := none\n"
                 "def Circ.denote (c : Circ) : (Nat → Bool) := fun _ => false\nend FormalRV.QParamPPM\n")
SELFTEST_ALIAS = [
    ("def mySem := Circ.denote\n", "Other.Mod", True),
    ("def mySem := FormalRV.QParamPPM.lower\n", "Other.Mod", True),
    ("def mySem := QParamPPM.lower x\n", "Other.Mod", True),
    ("namespace FormalRV.QParamPPM\ndef again := lower\nend FormalRV.QParamPPM\n", "Other.Mod", True),
    ("def lowering := RecursiveChoice.lower cfg\n", "Other.Mod", False),     # another namespace's `lower`
    ("open FormalRV.QParamPPM\ndef lowering := lower cfg\n", "Other.Mod", False),  # ambiguous by text: not claimed
    ("def n := 0\n", "Other.Mod", False),
]


def selftest() -> int:
    circ, bad = CARRIERS[0], []
    for src, want in SELFTEST_POS:
        got = {h.name for h in scan_text(src, "M", "m.lean", circ)[0]}
        if want not in got:
            bad.append(f"MISSED a rail it must catch: {want!r} in {src.splitlines()[0]!r}")
    for src in SELFTEST_NEG:
        got = [h.name for h in scan_text(src, "M", "m.lean", circ)[0]]
        if got:
            bad.append(f"FALSE POSITIVE {got} on {src.splitlines()[0]!r}")
    rails = scan_text(SELFTEST_RAIL, "Rail.Mod", "r.lean", circ)[0]
    if {r.qualified for r in rails} != {"FormalRV.QParamPPM.lower", "FormalRV.QParamPPM.Circ.denote"}:
        bad.append(f"qualified names of the sample rails are wrong: {sorted(r.qualified for r in rails)}")
    for src, mod, want in SELFTEST_ALIAS:
        got = bool(aliases(scan_text(src, mod, "a.lean", circ)[1], rails))
        if got != want:
            bad.append(f"rule C: expected alias={want}, got {got} on {src.strip().splitlines()[-1]!r}")
    if bad:
        print("check_semantics_rails SELF-TEST FAILED -- the detector is broken:")
        for b in bad:
            print("  ", b)
        return 2
    return 0


def check(carrier: Carrier, files: dict[str, str], back: dict[str, set[str]], show_all: bool) -> tuple[int, str]:
    """Run one carrier; (exit code, the text of its part of the summary line)."""
    if carrier.anchor.replace(".", "/") + ".lean" not in files:
        print(f"check_semantics_rails: the module that defines `{carrier.name}`, {carrier.anchor}, does not exist.")
        print("If it moved, update the anchor in CARRIERS; with a wrong anchor the check scopes to nothing.")
        return 1, f"{carrier.name} anchor missing"
    scope = in_scope_modules(back, carrier.anchor)
    allow = [site for site, _note in ratchet.read_baseline(carrier.allowlist)]

    hits: list[Hit] = []
    untyped: list[Hit] = []
    for rel in files:
        mod = ratchet.module_of(rel)
        if mod not in scope:
            continue
        found, cands = scan_text(ratchet.code(rel), mod, rel, carrier)
        hits.extend(found)
        untyped.extend(cands)
    # RULE C needs the allowlisted rails' namespaces, so it runs after rules A and B.
    hits.extend(aliases(untyped, [h for h in hits if h.key in set(allow)]))

    where = {h.key: f"{h.rel}:{h.line}  [rule {h.rule}] -> {h.result}" for h in hits}
    new, stale = ratchet.compare(where, allow)
    print(f"[one-semantics] `{carrier.name}`: {len(scope)} module(s) in its import closure; "
          f"{len(where)} semantic rail(s) detected, {len(allow)} allowlisted.")
    if show_all:
        for h in sorted(hits, key=lambda h: (h.key, h.line)):
            tag = "ALLOWED" if h.key in set(allow) else "NEW    "
            print(f"  [{tag}] ({h.rule}) {h.key}  ->  {h.result}   {h.rel}:{h.line}")

    rc = 0
    if new:
        print()
        print(f"ONE-SEMANTICS CHECK FAILED: {len(new)} NEW semantics for `{carrier.name}`.")
        print("A theorem about a program is stated about `Circ.toBaseCom (Circ.instantiate p)`")
        print("and proved from FormalRV/QParam/Elab.lean rules plus target facts.  See")
        print("FormalRV/QParam/NORM.md.  If the canonical path cannot express what you need,")
        print("EXTEND IT -- do not add a parallel rail.  That rule was violated sixteen times.")
    if not ratchet.report(f"semantics of {carrier.name}", new, stale, where, carrier.allowlist):
        rc = 1
    if len(allow) > carrier.budget:
        print()
        print(f"ALLOWLIST OVER BUDGET: {carrier.allowlist} has {len(allow)} entries > {carrier.budget}.")
        print("Raising the budget in CARRIERS (scripts/checks/check_semantics_rails.py) is a DESIGN")
        print("DECISION (a new rail), not a fix for a red build.")
        rc = 1
    return rc, f"{carrier.name} {len(where)} (allowlist {len(allow)}, budget {carrier.budget})"


def main(argv: list[str]) -> int:
    ratchet.utf8_stdout()
    if selftest():
        return 2
    files = ratchet.lean_files(SCAN_DIR)
    back = importers_of(files)
    rc, parts = 0, []
    for carrier in CARRIERS:
        code, part = check(carrier, files, back, "--list" in argv)
        rc = max(rc, code)
        parts.append(part)
    if rc == 0:
        print("one-semantics check OK (no new semantics of a program IR; no allowlist grew).")
    ratchet.summary("semantics per IR", rc == 0, "; ".join(parts))
    return rc


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
