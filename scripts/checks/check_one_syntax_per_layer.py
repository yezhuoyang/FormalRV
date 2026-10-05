#!/usr/bin/env python3
"""
ONE SYNTAX PER LAYER — a ratchet over the program IRs below the logical layer.

WHY THIS EXISTS
───────────────
`check_one_grammar.py` clause 3 scans **only** `FormalRV/QParamSpec/` for a second parser or
printer.  Nothing scans `FormalRV/{PPM,QEC,System,Descent}/`.  That is *how* the lower layers
accumulated rival program syntaxes unpoliced — measured 2026-08-21 and recorded in
`LAYER_SYNTAX_CENSUS.md`:

    PPM   8 rival program syntaxes   (the refactor plan's §5 Q3 says "four" — it under-counts)
    QEC   8
    System / Descent — see the baseline below

The owner's standing directive is *"make sure there is only one Syntax at each layer … never, ever
allow Duplication."*  A register decays; a ratchet does not.  So this file does not ask anyone to
clean up — it makes the NEXT one a build failure.

WHAT IT ENFORCES
────────────────
A declared BASELINE of program-IR declarations per layer.  Two teeth, deliberately mirroring
`check_semantics_rails.py`, whose ratchet is the model:

  (1) an UNDECLARED program IR is a hard failure — a new rival fails the moment it is written;
  (2) a declared entry that no longer exists is ALSO a failure, so deleting an IR forces deleting
      its line.  The baseline may therefore only SHRINK.

⚠ RAISING A BUDGET OR ADDING A BASELINE LINE IS A DESIGN DECISION, NOT A FIX.  Every addition
needs the argument written beside it, the way the census documents each existing one.

WHAT IT DOES **NOT** DO
───────────────────────
It does not judge which IR should survive — that needs consumer counts and proof-transfer
evidence (`EXPIRY_REGISTER.md`).  It only pins that the set does not GROW.

    python3 scripts/checks/check_one_syntax_per_layer.py            # the gate
    python3 scripts/checks/check_one_syntax_per_layer.py --list     # dump what is detected, by layer
"""
from __future__ import annotations

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent

# Layers below the logical one.  `Descent/` is the parametric-PPM home and is scanned with PPM.
LAYERS: dict[str, tuple[str, ...]] = {
    "PPM": ("FormalRV/PPM", "FormalRV/Descent"),
    "QEC": ("FormalRV/QEC",),
    "System": ("FormalRV/System",),
    "Codegen": ("FormalRV/Codegen",),
}

# A program IR is an `inductive`/`abbrev`/`structure` whose NAME looks like a program, a statement
# of one, or a parametric ("Sym") variant.  Deliberately name-based: a structural test would have to
# understand every constructor, and this check must stay cheap enough to run in CI on every commit.
#
# ⚠ Tuned against the real tree, not guessed.  A bare `Circ` substring was tried first and matched
# `CircuitFragmentKind` — a classification enum, not an IR.  A checker with false positives gets
# deleted (`check_semantics_rails.py:60` records exactly that lesson), so `Circ` is matched as an
# EXACT name only, which is what the QEC circulant abbreviation needs.  `Sym` is included because
# `PPMSym`/`PPMSymN` — the two rival parametric PPM IRs this gate most needs to see — contain
# neither `Prog` nor `Stmt`.
# ⚠ `Sym` must be a NAME COMPONENT, not a substring: a bare `Sym` alternative matched `SympGadget`
# (symplectic, unrelated).  `\w*Sym N?\b` admits `PPMSym`/`PPMSymN`/`RotSym` and rejects `Symp…`.
DECL_RE = re.compile(
    r"^\s*(?:inductive|abbrev|structure)\s+"
    r"(\w*(?:Prog|Program|Stmt|Instr)\w*|\w*Sym[N]?|Circ|GCirc)\b",
    re.M,
)

# ── THE BASELINE ────────────────────────────────────────────────────────────────────────
# Measured 2026-08-21 (`LAYER_SYNTAX_CENSUS.md`).  Each name is a program IR that EXISTS today.
# This is a debt register, not an endorsement: most of these are slated for expiry in
# `EXPIRY_REGISTER.md` §3.  Deleting one MUST delete its line here (tooth 2).
BASELINE: dict[str, set[str]] = {
    # ── PPM: 20.  The census counts EIGHT rival *program* IRs here; the rest are contract and
    # summary records that the name test also sees.  Both are debt, in different senses.
    "PPM": {
        "PPMStmt", "PPMProg",              # PPM/Syntax/Program.lean  -- the 95-user GROUND syntax
        "PPMSymN",                         # Descent/CoherentPPM.lean -- parametric; ⚠ ZERO users
        "PPMSym",                          # Descent/Parametric.lean  -- parametric; holds the
                                           #   ParametricSquare AND toPPMSym_elab_magicT, the anchor
                                           #   the whole refinement spine is built from.
                                           #   ⇒ EXPIRY_REGISTER.md §3 item 3: one of these two must
                                           #   go, decided by whether the PROOFS transfer.
        "PPMStmtN", "PPMProgN",            # Descent/PPMProgN.lean
        "RotNProg",                        # Descent/AngleDepth.lean
        "RotSym",                          # Descent/CoherentPPM.lean -- parametric rotation LEAF,
                                           #   not a program IR; listed because the `Sym` component
                                           #   test cannot distinguish it and silence would be worse.
        "LStmt", "LProg",                  # PPM/Syntax/Layered.lean  -- named a rival target IR by
                                           #   check_semantics_rails.py
        "PPMProgram", "PPMProgramRel",     # PPM/Compiler/CircuitFragmentClassifierAndCompiler.lean
        "StabProgram",                     # PPM/Compiler/StabProgram.lean
        "MagicPPMProgram", "MagicPPMProgramRel",   # PPM/Magic/CircuitToPPMToffoliMagic.lean
        "VerifiedArithmeticPPMProgramBlock", "PPMProgramToBackendLoweringObligation",
        "ICXPPMProgramSpecWitness", "PPMProgramResourceSummary",   # …/EnrichedPPMState….lean
        "CliffordTToPPMProgContract",      # PPM/Gadgets/QFT/AQFTCliffordTBoundary.lean
    },
    # ── QEC: 15.
    "QEC": {
        "QecStmtS", "QecProgS",            # Parametric/Syntax.lean   -- parametric, 21 users
        "QecStmt", "QecProg",              # Parametric/Lower.lean    -- ground, ONE user (Cnot.lean)
                                           #   ⇒ EXPIRE once QecStmtS gains measSel2/condFrameQ
        "QECStmt", "QECProg",                  # Kernel/Syntax.lean       -- 42 users, compileK's target.
                                           #   NOT a rival: QecProgS --compileK--> QECProg is a
                                           #   pipeline stage, not a duplication.
        "PhysStmtS", "PhysProgS",          # Parametric/PhysProg.lean -- 1 user
        "LSProg",                          # Parametric/Surgery.lean
        "BatchStmt", "BatchProg",          # Semantics/BatchCompile.lean -- 1 user
        "GCirc",                           # Semantics/GadgetCirc.lean   -- 1 user
        "EncStmt",                         # Semantics/ProgramSimulation.lean -- a Prop relation
        "Circ",                            # ⚠ FrontendAlgebraic.lean:129 `abbrev Circ := List Nat`
                                           #   a CIRCULANT ring element, NOT a circuit.  It shadows
                                           #   the QParam flagship type name inside QEC/ and forced
                                           #   the ANCHOR filter at check_semantics_rails.py:58-60
                                           #   ("~20 false positives").  Rename to `Circulant`,
                                           #   then delete this line.
        "VerifiedQECProgram",              # Gidney21/EndToEnd.lean
    },
    # ── System: 2.  ★ The healthiest layer in the tree: `SysProg` really is the one syntax.
    "System": {
        "SysProg",                         # System/SysProg.lean -- THE System program syntax
        "QECProgram",                      # Compile/QECScheduleToSystem.lean -- List QECEvent
    },
    "Codegen": set(),
}


def declarations() -> dict[str, dict[str, list[str]]]:
    """{layer: {name: [relative paths]}} for every program-IR declaration found."""
    out: dict[str, dict[str, list[str]]] = {}
    for layer, dirs in LAYERS.items():
        found: dict[str, list[str]] = {}
        for d in dirs:
            base = ROOT / d
            if not base.exists():
                continue
            for p in sorted(base.rglob("*.lean")):
                try:
                    text = p.read_text(encoding="utf-8")
                except OSError:
                    continue
                for name in DECL_RE.findall(text):
                    found.setdefault(name, []).append(
                        str(p.relative_to(ROOT)).replace("\\", "/"))
        out[layer] = found
    return out


# ── self-test: a PASS must mean teeth, not silence ──────────────────────────────────────
def self_test() -> None:
    """The detector must FIRE on a synthetic new IR and stay SILENT on a non-IR."""
    checks = [
        ("inductive MyRivalProg where\n  | nop\n", "MyRivalProg", True),
        ("abbrev OtherProg := List MyStmt\n", "OtherProg", True),
        ("structure FooStmt where\n  x : Nat\n", "FooStmt", True),
        ("def notADecl (p : SomeProg) : Nat := 0\n", "notADecl", False),
        ("inductive Colour where\n  | red\n", "Colour", False),
    ]
    bad = []
    for text, name, should_fire in checks:
        fired = name in DECL_RE.findall(text)
        if fired != should_fire:
            bad.append(f"{name}: expected fire={should_fire}, got {fired}")
    if bad:
        print("SELF-TEST FAILED — the detector does not discriminate:")
        for b in bad:
            print("   " + b)
        sys.exit(1)
    print(f"[self-test] detector fire-and-stay-silent: {len(checks)}/{len(checks)} OK")


def main() -> None:
    self_test()
    found = declarations()

    if "--list" in sys.argv:
        for layer in LAYERS:
            names = found[layer]
            print(f"\n{layer}: {len(names)} program-IR declaration(s)")
            for n in sorted(names):
                mark = " " if n in BASELINE[layer] else "NEW"
                print(f"  {mark:3} {n:38} {names[n][0]}")
        sys.exit(0)

    failed = False
    for layer in LAYERS:
        names = set(found[layer])
        base = BASELINE[layer]

        # TOOTH 1 — an undeclared program IR.
        for n in sorted(names - base):
            paths = ", ".join(found[layer][n][:2])
            print(f"FAIL [{layer}] UNDECLARED program IR `{n}`  ({paths})")
            print(f"     One syntax per layer.  If this genuinely must exist, add it to BASELINE")
            print(f"     with the argument -- that is a DESIGN DECISION, not a fix.")
            failed = True

        # TOOTH 2 — a baseline entry that no longer exists: the ratchet may only shrink.
        for n in sorted(base - names):
            print(f"FAIL [{layer}] STALE baseline entry `{n}` — it no longer exists.")
            print(f"     Good news: an IR was retired.  Delete its line from BASELINE so the")
            print(f"     ratchet tightens.  (scripts/checks/check_one_syntax_per_layer.py)")
            failed = True

    if failed:
        print("\nEXIT 1 — one-syntax-per-layer violated.")
        sys.exit(1)

    total = sum(len(BASELINE[l]) for l in LAYERS)
    per = "  ".join(f"{l}={len(BASELINE[l])}" for l in LAYERS)
    print(f"one-syntax-per-layer OK: {total} declared program IR(s) — {per}")
    print("(a debt register, not an endorsement: see EXPIRY_REGISTER.md §3 for the expiry plan)")
    sys.exit(0)


if __name__ == "__main__":
    main()
