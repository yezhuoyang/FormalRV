#!/usr/bin/env python3
"""check_closure.py — machine-check the CONTRACT-LAYER purity criteria.

The spec-driven refactor makes several claims of the form "module X's import
closure does not contain a module of kind K".  Those claims are the whole
content of the obligation/proof abstraction boundary, and until now every one
of them was prose in a docstring:

  * docs/history/refactoring/REFACTOR_PLAN_SPEC_DRIVEN.md B2.4 — "`Cost.lean` imports no semantic
    correctness module"; "`Functional.lean` imports no resource/system module".
  * FormalRV/Contract/README.md — "`Obligation.lean` and `Transfer.lean` import
    nothing from FormalRV"; "only Instances/ names an IR".

A prose claim about an import closure rots the first time someone adds an
import three modules away.  This script turns each into a checked rule with a
recorded baseline, so a regression is visible and a repair is measurable.

Rules are declared in POLICIES below as
    (module, forbidden-regex, expected-count)
`expected-count > 0` records a KNOWN, NOT-YET-MET criterion: the check fails if
the count gets WORSE, and tells you to tighten the baseline if it gets better.
That is deliberate — a criterion the repo does not meet should be visible and
monotone, not silently dropped.

Exit 0 = every rule at or better than its baseline.  Exit 1 = a regression.
"""

from __future__ import annotations

import re
import sys
import pathlib

REPO = pathlib.Path(__file__).resolve().parent.parent.parent
IMPORT_RE = re.compile(r"^import\s+(FormalRV[A-Za-z0-9_.]*)", re.M)

# (module, forbidden-pattern, baseline-count, note)
POLICIES: list[tuple[str, str, int, str]] = [
    # ── The obligation layer is pure: no FormalRV dependency at all. ──────────
    ("FormalRV.Contract.Obligation", r"^FormalRV\.", 0,
     "the obligation vocabulary must be meaningful before any circuit exists"),
    ("FormalRV.Contract.Transfer", r"^FormalRV\.(?!Contract\.Obligation$)", 0,
     "transfer lemmas may depend only on the obligations"),

    # ── The specification layer is pure: no FormalRV dependency at all. ──────
    ("FormalRV.Shor.Specification.Algorithm", r"^FormalRV\.", 0,
     "the specification must be meaningful before any implementation exists (R8)"),

    # ── The FROZEN vanilla program chain imports only itself and Core (R8). ──
    # True as of the 2026-07-25 vanilla-side adapter split; this rule stops it
    # from silently regressing the way the layer originally accumulated ~30
    # forbidden imports.
    ("FormalRV.Shor.Program.AuditManifest",
     r"^FormalRV\.(?!Shor\.Program\.|Core\.)", 0,
     "the frozen vanilla chain may import only itself and Core/*"),

    # ── Only the Instances layer may name an IR. ─────────────────────────────
    ("FormalRV.Contract.Obligation", r"Core\.Gate|Program\.GateLang", 0,
     "the obligations name no IR"),

    # ── B2.4: the cost path must not reach semantic correctness. ─────────────
    # BASELINE 5, NOT 0.  The five correctness modules are NOT dragged in by the
    # pilot's own Contracts.lean (closure 31, correctness 1) but by the GATE
    # DEFINITION module it certifies: CuccaroModularAddDefinitions already has
    # closure 114 with the same 5 correctness modules, before any contract file
    # is involved.  So B2.4's criterion cannot be met by restructuring the
    # pilot; it is blocked upstream by docs/maintenance/TECHNICAL_DEBT.md §D ("generic Gate
    # lemmas buried in specialized files").  Recorded, not hidden.
    ("FormalRV.Arithmetic.ControlledModAdd.Cuccaro.Cost", r"Correctness", 5,
     "B2.4 cost/correctness split — blocked upstream, see docs/maintenance/TECHNICAL_DEBT.md D"),

    # ── B2.4: the functional path must not reach resource/system. ────────────
    ("FormalRV.Arithmetic.ControlledModAdd.Cuccaro.Functional",
     r"^FormalRV\.(Resource|System)\.", 0,
     "correctness must not depend on resource counting"),

    # ── ★ HARD RULE: the Gidney-2025 FAITHFUL pipeline must never reach a
    # COHERENT oracle or a COHERENT QFT.  Resource counting for that paper rides
    # the MEASURED modexp + the SEMI-CLASSICAL RECYCLED IQFT, never a coherent
    # proxy.  This rule exists because the rule was broken: a pipeline built on
    # `ehPeriodFindingCircuitBR_eff` (coherent oracle + coherent `ehTwoRegIQFTmid`)
    # was written and had to be deleted.  A comment could not prevent that; a
    # closure check can.
    ("FormalRV.Audit.Gidney2025.Recovery.Gidney25FaithfulPipeline",
     r"EHEffOracleMarginalCongr|EHCoherentOracleResourceVector|CFS\.EHPeriodFinding$", 0,
     "the faithful pipeline must not reach a coherent oracle or coherent QFT"),

    # ── A resource consumer must not reach the Shor headline. ────────────────
    ("FormalRV.Contract.Instances.GateIR", r"^FormalRV\.(Shor|Audit)\.", 0,
     "the Gate instance is gadget-agnostic"),

    # ── The SYNTAX/SEMANTICS split of the Circ instance. ─────────────────────
    # `Instances/CircSyntax.lean` carries the layout / space / cost columns and
    # `Instances/CircIR.lean` the interpretations. The split exists so a layout
    # certificate can reach `confinedTo` without importing an `Interp`; if
    # CircSyntax ever reaches an instance module again the split is undone, and
    # every consumer silently inherits the semantics it was freed from.
    ("FormalRV.Contract.Instances.CircSyntax",
     r"^FormalRV\.Contract\.Instances\.(GateIR|CircIR)$", 0,
     "the SYNTAX tier of an IR reaches no Interp -- not even another IR's"),

    # The consumer side of the same split: the certificate that motivated it.
    ("FormalRV.Shor.ProgramAdapters.GE2021.Runway.Layout",
     r"^FormalRV\.Contract\.Instances\.CircIR$", 0,
     "a footprint claim imports the Circ SYNTAX and stops there"),

    # ── The SYNTAX columns, TRANSITIVELY. ────────────────────────────────────
    # scripts/checks/check_layering.py R10/R11 enforce the level order on DIRECT edges;
    # these two pin the closure claims that motivated the L2/L3 split, so the
    # split cannot be undone three modules away.
    #
    # Splitting `SeqOp` out of `Sequential` (so `Additive` is stated over the
    # constructor rather than over an interpretation) is what moved cost from L3
    # to L2.  The evidence that it worked is exactly this: a cost claim now needs
    # no obligation vocabulary at all.
    # NOTE, honestly: this closure is 408 modules.  Contract-free is not the same
    # as light -- the weight comes in through GE2021Paper (the program itself),
    # and is R8's problem, not this rule's.
    ("FormalRV.Shor.ProgramAdapters.GE2021.Runway.Cost", r"^FormalRV\.Contract\.", 0,
     "L2: a cost claim is a property of the emitted TERM -- no Interp, no obligations"),

    # The layout column of the QROM is the cleanest L2 witness in the repo: its
    # ENTIRE FormalRV closure is the proof gate.  If this ever exceeds 0, a
    # layout claim has started depending on mathematics it does not need.
    ("FormalRV.Shor.ProgramAdapters.GE2021.QROM.Layout",
     r"^FormalRV\.(?!Verifier\.ProofGate$)", 0,
     "L2: the layout column reaches ZERO FormalRV mathematics (gate only)"),
]

# ── Structural invariants: about a file's CONTENT, not its closure. ──────────
# Contract/README.md rule 1 states this one and tells the reader to `grep` for it
# by hand after editing.  A grep you have to remember to run is not an invariant,
# it is a hope; this makes it a build failure like everything else here.
# (file, forbidden line-regex, baseline count, note)
STRUCTURAL: list[tuple[str, str, int, str]] = [
    ("FormalRV/Contract/Obligation.lean", r"^theorem|^example|:= by", 0,
     "the obligation layer STATES obligations and proves nothing -- that is "
     "exactly what lets a module import the obligation it must discharge while "
     "PROVABLY importing no proof of it (Contract/README.md rule 1)"),
]


def build_import_graph() -> dict[str, set[str]]:
    src: dict[str, set[str]] = {}
    files = list(REPO.glob("FormalRV/**/*.lean"))
    root = REPO / "FormalRV.lean"
    if root.exists():
        files.append(root)
    for p in files:
        mod = ".".join(p.relative_to(REPO).with_suffix("").parts)
        text = p.read_text(encoding="utf-8", errors="replace")
        src[mod] = set(IMPORT_RE.findall(text))
    return src


def closure(src: dict[str, set[str]], m: str) -> set[str]:
    seen: set[str] = set()
    stack = [m]
    while stack:
        x = stack.pop()
        for i in src.get(x, ()):
            if i not in seen:
                seen.add(i)
                stack.append(i)
    return seen


def main() -> int:
    src = build_import_graph()
    failures: list[str] = []
    tightenable: list[str] = []

    for mod, pattern, baseline, note in POLICIES:
        if mod not in src:
            failures.append(f"{mod}: module not found (renamed or deleted?)")
            continue
        rx = re.compile(pattern)
        hits = sorted(x for x in closure(src, mod) if rx.search(x))
        n = len(hits)
        status = "ok " if n <= baseline else "FAIL"
        print(f"[{status}] {mod}")
        print(f"        forbidden /{pattern}/ : {n} (baseline {baseline}) -- {note}")
        for h in hits[:6]:
            print(f"          - {h}")
        if n > 6:
            print(f"          … and {n - 6} more")
        if n > baseline:
            failures.append(
                f"{mod}: {n} matches of /{pattern}/, baseline is {baseline}"
            )
        elif n < baseline:
            tightenable.append(f"{mod}: now {n} (baseline {baseline}) -- tighten it")

    for path, pattern, baseline, note in STRUCTURAL:
        p = REPO / path
        if not p.exists():
            failures.append(f"{path}: file not found (renamed or deleted?)")
            continue
        rx = re.compile(pattern, re.M)
        n = len(rx.findall(p.read_text(encoding="utf-8", errors="replace")))
        status = "ok " if n <= baseline else "FAIL"
        print(f"[{status}] {path}")
        print(f"        forbidden /{pattern}/ : {n} (baseline {baseline}) -- {note}")
        if n > baseline:
            failures.append(
                f"{path}: {n} line(s) matching /{pattern}/, baseline is {baseline}"
            )

    print()
    for t in tightenable:
        print(f"[tighten] {t}")
    if failures:
        print(f"\nclosure check FAILED ({len(failures)} regression(s)):")
        for f in failures:
            print(" ", f)
        return 1
    print("closure check OK (every rule at or better than its baseline)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
