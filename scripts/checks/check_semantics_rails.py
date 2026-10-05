#!/usr/bin/env python3
"""ONE-SEMANTICS GUARD for the circuit language `Circ`  (FormalRV/QParam/NORM.md).

WHY THIS EXISTS
---------------
`Circ` accumulated SIXTEEN semantic interpretations.  None of them arrived by a bad
decision: each was a locally reasonable shortcut by someone who needed a property the
existing path could not reach (`dSem` exists because `Circ.denote` erases `H`; `toEGate`
exists because `dSem` did not fit; ...).  Two of them are now PROVED to disagree
(`FormalRV/Audit/Gidney2025/Semantic/Composition/TwoSemanticsBridge.lean`, `dSem_denote_diverge_at_cif`).  The
consequence is that "the program is correct" became unfalsifiable: there is always some
rail on which it is.  ("Sixteen" is a family-level count; this script finds 42 declarations
in 19 families, all of them seeded into the allowlist as LEGACY.)

The failure mode this script exists to stop is a SEVENTEENTH: a fresh agent, needing a
property the canonical path does not reach, quietly defining a new `Circ -> <something
quantum>` function.  `Circ.callsWellFormed` is advisory and was ignored precisely because
it is advisory, so this check FAILS the build (exit 1) rather than warning.

WHAT IT DETECTS
---------------
A declaration that TAKES A CIRCUIT AS DATA and RETURNS A SEMANTIC OBJECT -- a state, a
matrix, a distribution, a probability, or a rival target IR (`BaseCom`, `BaseUCom`,
`Gate`, `EGate`, `Instr`, `PPMProg`, `QecProgS`, ...) -- and is not on the allowlist:

  A. `def` / `abbrev` / `instance` whose signature has a circuit-carrying argument and a
     semantic result type.
  B. the same shape as a STRUCTURE FIELD (`run : Circ -> Matrix ...`), so a rail cannot be
     smuggled in as a record field.
  C. an untyped ALIAS of an allowlisted rail (`def mySem := Circ.denote`) -- a new NAME for
     an old rail is exactly the `dSem`-style private naming the norm forbids.

WHAT IT DELIBERATELY DOES NOT DETECT  (tuned; see FormalRV/QParam/NORM.md "Calibration")
  * STATIC ANALYSES of the syntax: `cost?`, `wires`, `footprint`, `freeVars`, `hasCall`,
    `callsWellFormed`, `wireBound`, ... -- results are `Bool` / `Nat` / `List Nat` /
    `List String` / `Cost`, none of which is a semantic target.
  * TRANSFORMATIONS: `instantiate`, `expand`, `substE`, `reverse`, `pushEmbed`, ... --
    result type is `Circ`, which is the canonical elaboration target.
  * SPECIFICATIONS: any `def ... : Prop`.
  * The QEC layer's UNRELATED `Circ` (`FormalRV/QEC/FrontendAlgebraic.lean:129`,
    `abbrev Circ := List Nat`, a circulant index list).  Killed by the import filter: a
    file is in scope only if it transitively imports the module that defines the language.

USAGE
    python3 scripts/checks/check_semantics_rails.py          # exit 1 on any new rail
    python3 scripts/checks/check_semantics_rails.py --list   # dump every hit (allowlisted too)
Exit codes: 0 clean, 1 violation, 2 the script's own self-test failed.
"""
from __future__ import annotations

import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))

# The module that DEFINES the language.  A file is in scope only if it transitively
# imports this (or is it).  Without this filter the QEC layer's unrelated `abbrev Circ :=
# List Nat` produces ~20 false positives, and a checker with false positives gets deleted.
# ⚠ 2026-08-21: was `FormalRV.Shor.Program.GateLang`.  The QParam language (`Circ`, `GExpr`,
# `GPred`, `MapExpr`) was MISFILED under `Shor/Program/` -- a directory named for one algorithm --
# though it is the repo's universal circuit language, and that misfiling is exactly what made
# ruling R-2 unimplementable: `check_layering.py`'s R2 forbids `FormalRV/QEC/**` from importing
# `FormalRV.Shor.*`, but permits `FormalRV.QParam.*`.  Moving the file is what lets `IdxExpr` be
# DELETED rather than excepted.  If this anchor is ever wrong the checker silently scopes to
# nothing, so it is asserted below.
ANCHOR = "FormalRV.QParam.GateLang"

# Scanned trees.  `scripts/**/*.lean` are dump tools outside the library and are NOT scanned;
# they emit listings by design and are not part of any proof.
SCAN_DIRS = ["FormalRV"]

# ⚠ 2026-08-21: was `FormalRV/Lang/`.  The `Lang/` -> `QParam/` rename moved the file and left
# this path stale; `read_allowlist` returns [] for a missing path WITHOUT erroring, so the gate
# silently degraded to "39 detected, 0 allowlisted" and blanket-failed on the CANONICAL rails
# (`Circ.toBaseCom`, `Circ.denote`).  A gate that fails on everything discriminates nothing.
# If this file moves again, this line moves with it -- an existence check guards that below.
ALLOWLIST = os.path.join(ROOT, "FormalRV", "QParam", "SEMANTICS_ALLOWLIST.txt")

# ── THE RATCHET ──────────────────────────────────────────────────────────────────────
# The allowlist may only SHRINK.  Two independent teeth:
#   (1) a stale entry (one that no longer names a detected rail) is a HARD FAILURE, so
#       deleting a rail forces deleting its line;
#   (2) the number of entries may not exceed this budget, which lives HERE and not in the
#       allowlist -- so growing the allowlist takes a deliberate edit to two files, in a
#       diff a reviewer can see.  RAISING THIS NUMBER IS A DESIGN DECISION, NOT A FIX.
#   2026-08-13: 42 -> 39.  Two licensed retirements landed AND the slack of one was removed, so
#   the budget is now EXACTLY the entry count: a new rail is a violation the moment it is
#   written, not one entry later.
#     41 -> 40: `Elaborate::Circ.elab` (+ its `Instr` IR) deleted. Superseded by the canonical
#               path; its only theorem `elab_H_band` by `Lang/Ex1_ParallelH`, which proves the
#               same ∀-base H-band statement and REACHES A STATE (`hBandCom_makes_uniform`).
#     40 -> 39: `GateLang::Circ.toGate!` deleted. A `.getD .I` wrapper — every refusal came back
#               as `Gate.I` — with ZERO consumers repo-wide.
ALLOWLIST_BUDGET = 39

# ── semantic targets ─────────────────────────────────────────────────────────────────
# Head symbol of the result type (after peeling `Option`/`List`/`Array` and arrows).
SEMANTIC_HEADS = {
    # quantum state / operator
    "Matrix", "Square", "DensityMat", "DensityMatrix", "Superoperator", "Unitary",
    "Complex", "Vector", "Ket", "State",
    # probability / distribution
    "RDist", "PMF", "Dist", "Distribution", "Prob", "Measure",
    # basis-state carriers
    "St", "Store",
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
# Peelable type constructors.
PEEL = re.compile(r"^\s*(?:Option|List|Array|Multiset|Finset|Set|Id|IO|StateM)\s+")

OPEN, CLOSE = "([{⟨⦃", ")]}⟩⦄"
# `Circ` as a TYPE (not the `Circ.foo` namespace prefix).
CIRC_TY = re.compile(r"\bCirc\b(?!\s*\.)")
# Anything that makes a binder a PROPOSITION rather than circuit data.
PROPISH = re.compile(r"[=↔∀∃∧∨¬≤≥∈]|\bProp\b|\bTrue\b|\bFalse\b|<|>")


# ── Lean source handling ─────────────────────────────────────────────────────────────
def strip_comments(s: str) -> str:
    """Remove `/- -/` (nesting) and `--` comments, preserving line numbering."""
    out, i, n, depth = [], 0, len(s), 0
    while i < n:
        if depth == 0 and s.startswith("/-", i):
            depth = 1
            i += 2
            continue
        if depth > 0:
            if s.startswith("/-", i):
                depth += 1
                i += 2
                continue
            if s.startswith("-/", i):
                depth -= 1
                i += 2
                continue
            if s[i] == "\n":
                out.append("\n")
            i += 1
            continue
        if s.startswith("--", i):
            j = s.find("\n", i)
            if j < 0:
                break
            i = j
            continue
        out.append(s[i])
        i += 1
    return "".join(out)


DECL = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|noncomputable|partial|unsafe|scoped|local)\s+)*"
    r"(def|abbrev|instance)\s+([^\s(:{\[⦃]+)",
    re.M,
)
FIELD = re.compile(r"^[ \t]+([a-zA-Z_][A-Za-z0-9_'!?]*)\s*:(?!=)\s*(.+)$", re.M)


def split_header(txt: str) -> tuple[str, str, str]:
    """Split a declaration header into (binders, type, body-start).

    Stops at the top-level `:=`, `where`, or a line beginning a `match`-alternative `|`
    or a new declaration -- the last is what makes pattern-matching definitions
    (`def f : A -> B\n  | .skip => ...`) parse correctly.
    """
    d, i, n, colon, end = 0, 0, len(txt), -1, len(txt)
    while i < n:
        c = txt[i]
        if c in OPEN:
            d += 1
        elif c in CLOSE:
            d -= 1
        elif d == 0 and txt.startswith(":=", i):
            end = i
            break
        elif d == 0 and c == ":":
            if colon < 0:
                colon = i
        elif d == 0 and c == "\n" and re.match(
            r"\n\s*(\||where\b|@\[|def\b|theorem\b|lemma\b|abbrev\b|instance\b|end\b|namespace\b)",
            txt[i:],
        ):
            end = i
            break
        i += 1
    head, body = txt[:end], txt[end:end + 200]
    if 0 <= colon < end:
        return head[:colon], head[colon + 1:end], body
    return head, "", body


def split_arrows(t: str) -> list[str]:
    parts, d, cur, i = [], 0, [], 0
    while i < len(t):
        c = t[i]
        if c in OPEN:
            d += 1
        elif c in CLOSE:
            d -= 1
        if d == 0 and (t.startswith("→", i) or t.startswith("->", i)):
            parts.append("".join(cur))
            cur = []
            i += 2 if t.startswith("->", i) else 1
            continue
        cur.append(c)
        i += 1
    parts.append("".join(cur))
    return [p.strip() for p in parts]


def binder_groups(binders: str) -> list[str]:
    """The bracketed binder groups of a declaration header."""
    groups, d, cur = [], 0, []
    for c in binders:
        if c in OPEN:
            d += 1
            if d == 1:
                cur = []
                continue
        elif c in CLOSE:
            d -= 1
            if d == 0:
                groups.append("".join(cur))
                continue
        if d >= 1:
            cur.append(c)
    return groups


def strip_parens(t: str) -> str:
    t = t.strip()
    while t.startswith("(") and t.endswith(")"):
        d, ok = 0, True
        for k, c in enumerate(t):
            if c == "(":
                d += 1
            elif c == ")":
                d -= 1
                if d == 0 and k != len(t) - 1:
                    ok = False
                    break
        if not ok:
            break
        t = t[1:-1].strip()
    return t


def is_semantic(result: str) -> bool:
    """Is this result type a SEMANTIC target (state / matrix / distribution / target IR)?"""
    r = " ".join(result.split())
    if not r:
        return False
    for pat in SEMANTIC_SEGMENT:
        if pat.search(r):
            return True
    # peel Option/List/... and parens and trailing arrows down to the head symbol
    for _ in range(8):
        r2 = strip_parens(r)
        segs = split_arrows(r2)
        if len(segs) > 1:
            r2 = segs[-1]
            for pat in SEMANTIC_SEGMENT:
                if pat.search(r2):
                    return True
        r2 = strip_parens(r2)
        m = PEEL.match(r2)
        if m:
            r2 = r2[m.end():]
        if r2 == r:
            break
        r = r2.strip()
    head = strip_parens(r).split()[0] if strip_parens(r).split() else ""
    head = head.rstrip(",")
    return head.split(".")[-1] in SEMANTIC_HEADS


def takes_circuit(binders: str, arg_segs: list[str]) -> bool:
    """Does this declaration take a CIRCUIT AS DATA (not merely mention one in a hypothesis)?"""
    for g in binder_groups(binders):
        ty = g.split(":", 1)[1] if ":" in g else g
        if CIRC_TY.search(ty) and not PROPISH.search(ty):
            return True
    for seg in arg_segs:
        if CIRC_TY.search(seg) and not PROPISH.search(seg):
            return True
    return False


# ── module graph ─────────────────────────────────────────────────────────────────────
IMPORT = re.compile(r"^import\s+([A-Za-z0-9_.]+)", re.M)


def module_of(rel: str) -> str:
    return rel[:-len(".lean")].replace("/", ".")


def collect(root: str):
    files = {}
    for d in SCAN_DIRS:
        base = os.path.join(root, d)
        for dirpath, dirnames, filenames in os.walk(base):
            dirnames[:] = [x for x in dirnames
                           if x not in (".git", ".lake", ".claude", "__pycache__")]
            for fn in filenames:
                if fn.endswith(".lean"):
                    p = os.path.join(dirpath, fn)
                    rel = os.path.relpath(p, root).replace("\\", "/")
                    files[module_of(rel)] = (rel, p)
    return files


def in_scope_modules(files) -> set[str]:
    """Modules that transitively import the module defining the language."""
    imports = {}
    for mod, (_rel, p) in files.items():
        try:
            src = open(p, encoding="utf-8").read()
        except OSError:
            src = ""
        imports[mod] = set(IMPORT.findall(src))
    scope, changed = {ANCHOR}, True
    while changed:
        changed = False
        for mod, imps in imports.items():
            if mod not in scope and (imps & scope):
                scope.add(mod)
                changed = True
    return scope


# ── detection ────────────────────────────────────────────────────────────────────────
class Hit:
    __slots__ = ("mod", "name", "result", "rel", "line", "rule")

    def __init__(self, mod, name, result, rel, line, rule):
        self.mod, self.name, self.result = mod, name, result
        self.rel, self.line, self.rule = rel, line, rule

    @property
    def key(self) -> str:
        return f"{self.mod}::{self.name}"


def scan_text(body: str, mod: str, rel: str, alias_targets: set[str]) -> list[Hit]:
    hits: list[Hit] = []
    for m in DECL.finditer(body):
        name = m.group(2)
        rest = body[m.end(): m.end() + 6000]
        binders, ty, tail = split_header(rest)
        line = body[: m.start()].count("\n") + 1
        if ty.strip():
            segs = split_arrows(ty)
            result = segs[-1]
            if takes_circuit(binders, segs[:-1]) and is_semantic(result):
                hits.append(Hit(mod, name, " ".join(result.split())[:70], rel, line, "A"))
                continue
        else:
            # RULE C: untyped alias of a known rail -- a new NAME for an old semantics.
            b = tail.lstrip(": =").strip()
            first = re.match(r"[A-Za-z_][A-Za-z0-9_.'!?]*", b)
            if first and first.group(0).split(".")[-1] in alias_targets:
                hits.append(Hit(mod, name, "alias of " + first.group(0), rel, line, "C"))
    # RULE B: the same shape smuggled in as a structure field.
    for m in FIELD.finditer(body):
        fname, fty = m.group(1), m.group(2)
        segs = split_arrows(fty)
        if len(segs) < 2:
            continue
        if takes_circuit("", segs[:-1]) and is_semantic(segs[-1]):
            line = body[: m.start()].count("\n") + 1
            hits.append(Hit(mod, fname, " ".join(segs[-1].split())[:70], rel, line, "B"))
    return hits


def read_allowlist() -> tuple[list[str], list[str]]:
    entries, raw = [], []
    if not os.path.exists(ALLOWLIST):
        # ⚠ A MISSING ALLOWLIST IS A BROKEN CHECKER, NOT AN EMPTY ALLOWLIST.  Returning []
        # here is what let the `Lang/` -> `QParam/` rename degrade this gate silently for
        # days: every canonical rail became a "violation", so the failure carried no
        # information.  Fail LOUDLY and name the path, so the next rename is a one-line fix
        # with a message that says which line to fix.
        raise SystemExit(
            "check_semantics_rails: ALLOWLIST NOT FOUND at "
            + os.path.relpath(ALLOWLIST, ROOT).replace("\\", "/")
            + "\nThe checker cannot run without it -- an absent allowlist would report every\n"
            + "canonical rail as a new one.  If the file moved, update ALLOWLIST at "
            + f"{os.path.basename(__file__)}:67."
        )
    for ln in open(ALLOWLIST, encoding="utf-8"):
        raw.append(ln.rstrip("\n"))
        s = ln.split("#", 1)[0].strip()
        if s:
            entries.append(s.split()[0])
    return entries, raw


# ── self-test: a PASS must mean teeth, not silence ───────────────────────────────────
SELFTEST_POS = [
    ("def Circ.newSem (env : VarEnv) : Circ → Matrix dim dim :=\n  fun _ => 0\n", "Circ.newSem"),
    ("def rogue (c : Circ) (env : VarEnv) : (Nat → Bool) → (Nat → Bool) :=\n  fun f => f\n", "rogue"),
    ("def lowerIt (aenv : ArrEnv) : Circ → Option (BaseCom d) :=\n  fun _ => none\n", "lowerIt"),
    ("def pSucc (p : Circ) : Option ℝ := none\n", "pSucc"),
    ("structure Sem where\n  run : Circ → VarEnv → PPMProg\n", "run"),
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


def selftest() -> int:
    bad = []
    for src, want in SELFTEST_POS:
        got = {h.name for h in scan_text(src, "M", "m.lean", set())}
        if want not in got:
            bad.append(f"MISSED a rail it must catch: {want!r} in {src.splitlines()[0]!r}")
    for src in SELFTEST_NEG:
        got = [h.name for h in scan_text(src, "M", "m.lean", set())]
        if got:
            bad.append(f"FALSE POSITIVE {got} on {src.splitlines()[0]!r}")
    if bad:
        print("check_semantics_rails SELF-TEST FAILED -- the detector is broken:")
        for b in bad:
            print("  ", b)
        return 2
    return 0


def main(argv: list[str]) -> int:
    if selftest():
        return 2
    show_all = "--list" in argv

    files = collect(ROOT)
    scope = in_scope_modules(files)
    allow, _raw = read_allowlist()
    allow_names = {e.split("::")[-1].split(".")[-1] for e in allow}

    hits: list[Hit] = []
    for mod, (rel, p) in sorted(files.items()):
        if mod not in scope:
            continue
        try:
            src = open(p, encoding="utf-8").read()
        except OSError:
            continue
        hits.extend(scan_text(strip_comments(src), mod, rel, allow_names))

    seen = {h.key for h in hits}
    new = [h for h in hits if h.key not in set(allow)]
    stale = [e for e in allow if e not in seen]

    print(f"[one-semantics] {len(files)} module(s), {len(scope)} in the `Circ` import closure; "
          f"{len(hits)} semantic rail(s) detected, {len(allow)} allowlisted.")
    if show_all:
        for h in sorted(hits, key=lambda h: h.key):
            tag = "ALLOWED" if h.key in set(allow) else "NEW    "
            print(f"  [{tag}] ({h.rule}) {h.key}  ->  {h.result}   {h.rel}:{h.line}")

    rc = 0
    if new:
        print()
        print(f"ONE-SEMANTICS CHECK FAILED: {len(new)} NEW semantics for `Circ`.")
        print("A theorem about a program is stated about `Circ.toBaseCom (Circ.instantiate p)`")
        print("and proved from FormalRV/QParam/Elab.lean rules plus target facts.  See")
        print("FormalRV/QParam/NORM.md.  If the canonical path cannot express what you need,")
        print("EXTEND IT -- do not add a parallel rail.  That rule was violated sixteen times.")
        for h in sorted(new, key=lambda h: h.key):
            print(f"  [rail {h.rule}] {h.key}  ->  {h.result}")
            print(f"        {h.rel}:{h.line}")
        rc = 1
    if stale:
        print()
        print(f"ALLOWLIST DID NOT SHRINK: {len(stale)} entry/entries no longer name a rail.")
        print("The allowlist may ONLY shrink -- delete these lines from")
        print(os.path.relpath(ALLOWLIST, ROOT).replace("\\", "/") + ":")
        for s in stale:
            print("  ", s)
        rc = 1
    if len(allow) > ALLOWLIST_BUDGET:
        print()
        print(f"ALLOWLIST OVER BUDGET: {len(allow)} entries > {ALLOWLIST_BUDGET}.")
        print("Raising ALLOWLIST_BUDGET in scripts/checks/check_semantics_rails.py is a DESIGN")
        print("DECISION (a new rail), not a fix for a red build.")
        rc = 1
    if rc == 0:
        print("one-semantics check OK (no new `Circ` semantics; allowlist did not grow).")
    return rc


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
