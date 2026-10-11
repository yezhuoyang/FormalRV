#!/usr/bin/env python3
"""
ONE SYNTAX PER LAYER — a ratchet over the program IRs of every layer.

WHY THIS EXISTS
───────────────
`check_one_grammar.py` guards the readers and printers.  Nothing else looks at the TYPES a
program is read into, and that is how the layers accumulated rival program syntaxes unpoliced
(eight in `PPM`, eight in `QEC`, measured 2026-08-21).

The owner's standing directive is *"make sure there is only one Syntax at each layer … never, ever
allow Duplication."*  A register decays; a ratchet does not.  So this file does not ask anyone to
clean up — it makes the NEXT one a build failure.

WHAT IT ENFORCES
────────────────
A declared BASELINE of program-IR declarations, each a site `<module>::<name>` filed under the
layer whose folder holds it.  Two teeth, the ones of `check_semantics_rails.py`:

  (1) an UNDECLARED program IR is a hard failure — a new rival fails the moment it is written,
      and so does a second declaration of a listed name in another file;
  (2) a declared entry that no longer exists is ALSO a failure, so deleting an IR forces deleting
      its line.  The baseline may therefore only SHRINK.

Every Lean file under `FormalRV/` is scanned.  The four languages have their folders (`LAYERS`);
`FormalRV/Compile` holds the pass-internal IRs of the two compilers; a file anywhere else is in
the layer `elsewhere`, whose baseline is empty.  (Until 2026-10-10 only `PPM`, `Descent`, `QEC`,
`System` and `Codegen` were scanned, so the four current syntaxes — `Circ`, `QParamPPMAST`,
`QParamQEC.Syntax.Prog`, `SysProg` — were not all seen, and 21 of the 37 declared names no longer
existed.)

⚠ ADDING A BASELINE LINE IS A DESIGN DECISION, NOT A FIX.  Every addition needs its role written
beside it, the way each existing one has.

WHAT IT DOES **NOT** DO
───────────────────────
It does not judge which IR should survive.  One site per language is marked CANONICAL (the type
the OCaml AST maps to and the audits use); the role of every other line is a description, and three
of them are open questions for the owner (is `QECProg` a stage or a rival, does `PPMProg` stay as a
ground target, are pass-internal IRs allowed).  It only pins that the set does not GROW.

    python3 scripts/checks/check_one_syntax_per_layer.py            # the gate
    python3 scripts/checks/check_one_syntax_per_layer.py --list     # dump what is detected, by layer
"""
from __future__ import annotations

import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ratchet

# A file belongs to the first layer one of whose folders holds it; otherwise to `elsewhere`.
LAYERS: dict[str, tuple[str, ...]] = {
    ".prog": ("FormalRV/QParam/", "FormalRV/QParamSpec/", "FormalRV/Shor/"),
    ".qppm": ("FormalRV/QParamPPM/", "FormalRV/QParamSpecPPM/", "FormalRV/PPM/", "FormalRV/Descent/",
              "FormalRV/PauliRotation/"),
    ".qec": ("FormalRV/QParamQEC/", "FormalRV/QParamSpecQEC/", "FormalRV/QEC/"),
    ".sysprog": ("FormalRV/System/", "FormalRV/QParamSys/", "FormalRV/QParamSpecSys/"),
    "compiler": ("FormalRV/Compile/",),
    "elsewhere": (),
}
LANGUAGES = (".prog", ".qppm", ".qec", ".sysprog")

# A program IR is an `inductive`/`abbrev`/`structure` whose NAME looks like a program, a statement
# of one, an instruction, a syntax tree, or a parametric ("Sym") variant.  Deliberately name-based:
# a structural test would have to understand every constructor, and this check must stay cheap
# enough to run in CI on every commit.
#
# ⚠ Tuned against the real tree, not guessed.
#   * The word (`Prog`, `Program`, `Stmt`, `Instr`, `Instruction`, `AST`, `Ast`) must be a
#     camel-case COMPONENT: not followed by a lower-case letter.  A substring test matched
#     `Progress` (QParamSpecSys/CallExecution/CallLocalProgress.lean).
#   * The name starts with a capital: a type.  `abbrev djProg : Circ := …` is a program, not a syntax.
#   * `Circ`, `GCirc` and `Rot` are matched as EXACT names; a bare `Circ` substring matched
#     `CircuitFragmentKind`, a classification enum.
#   * `Sym` must end the name (`PPMSym`, `PPMSymN`, `RotSym`): a bare `Sym` matched `SympGadget`.
DECL_RE = re.compile(
    r"^[ \t]*" + ratchet.MODIFIERS + r"(?:inductive|abbrev|structure)\s+"
    r"((?:[A-Za-z_][\w']*\.)*"
    r"(?:(?=[A-Z])\w*?(?:Program|Prog|Stmt|Instruction|Instr|AST|Ast)(?![a-z])\w*|\w*Sym[N]?|Circ|GCirc|Rot))"
    r"(?![\w'.])",
    re.M,
)

CANONICAL = "CANONICAL"

# ── THE BASELINE ────────────────────────────────────────────────────────────────────────
# Each site is a program-IR declaration that EXISTS today (2026-10-10; user counts from the
# duplication inventory of that day).  This is a debt register, not an endorsement.  Deleting one
# MUST delete its line here (tooth 2).
BASELINE: dict[str, dict[str, str]] = {
    ".prog": {
        "FormalRV.QParam.GateLang::Circ": CANONICAL + ": the `.prog` syntax",
        "FormalRV.QParamSpec.Parser::ProgramDecl": "record of the reader (one `program` block); not a program syntax",
        "FormalRV.QParamSpec.Parser::ProgFile": "record of the reader (a whole `.prog` file); not a program syntax",
    },
    ".qppm": {
        "FormalRV.QParamPPM.Ast::QParamPPMAST": CANONICAL + ": the `.qppm` syntax",
        "FormalRV.QParamPPM.Ast::RotSym": "symbolic rotation leaf of `QParamPPMAST`; not a program syntax",
        "FormalRV.PPM.Syntax.Program::PPMStmt": "older ground PPM target (29 user files). OPEN: does it stay as a ground target?",
        "FormalRV.PPM.Syntax.Program::PPMProg": "older ground PPM target, `List PPMStmt`",
        "FormalRV.PauliRotation.Syntax::Rot": "rotation IR (41 user files)",
        "FormalRV.PauliRotation.Syntax::RotProg": "rotation IR, `List RotLayer`",
        "FormalRV.Descent.Parametric::PPMSym": "rival parametric PPM (1 user file); holds `toPPMSym_elab`",
        "FormalRV.Descent.AngleDepth::RotNProg": "rival rotation program (1 user file)",
        "FormalRV.PPM.Compiler.StabProgram::StabProgram": "rival (3 user files)",
    },
    ".qec": {
        "FormalRV.QParamQEC.Syntax::Stmt": CANONICAL + ": the `.qec` syntax (image of the OCaml `qec_ast.ml`)",
        "FormalRV.QParamQEC.Syntax::Prog": CANONICAL + ": the `.qec` syntax",
        "FormalRV.QEC.Kernel.Syntax::QECStmt": "kernel AST, the resource projection (43 user files). OPEN: stage or rival?",
        "FormalRV.QEC.Kernel.Syntax::QECProg": "kernel AST",
        "FormalRV.QEC.Parametric.Syntax::QecStmtS": "rival parametric AST (14 user files)",
        "FormalRV.QEC.Parametric.Syntax::QecProgS": "rival parametric AST",
        "FormalRV.QEC.Parametric.Lower::QecStmt": "rival ground AST (no user file names it; `lowerProg` has 8)",
        "FormalRV.QEC.Parametric.Lower::QecProg": "rival ground AST, `List QecStmt`",
        "FormalRV.QEC.Parametric.PhysProg::PhysStmtS": "rival (1 user file)",
        "FormalRV.QEC.Parametric.PhysProg::PhysProgS": "rival (1 user file)",
        "FormalRV.QEC.Parametric.Surgery::LSProg": "rival (4 user files)",
        # ⚠ `abbrev Circ := List Nat`: a CIRCULANT ring element, NOT a circuit.  It shadows the
        # QParam type name inside QEC/ and is why check_semantics_rails.py needs its import filter.
        # Rename to `Circulant`, then delete this line.
        "FormalRV.QEC.FrontendAlgebraic::Circ": "a circulant (`List Nat`), not a program",
    },
    ".sysprog": {
        "FormalRV.System.SysProg::SysProg": CANONICAL + ": the `.sysprog` syntax",
    },
    # Pass-internal IRs.  OPEN: are they allowed, with a line each?
    "compiler": {
        "FormalRV.Compile.Passes.Select::VProg": "pass-internal IR of the `.qppm` -> `.qec` chain",
        "FormalRV.Compile.Passes.Resolved::RProg": "pass-internal IR of the `.qppm` -> `.qec` chain",
        "FormalRV.Compile.SysPasses.Allocation::Prog": "pass-internal IR of the staged `.qec` -> `.sysprog` chain",
        "FormalRV.Compile.SysPasses.Keep::Prog": "pass-internal IR of the staged `.qec` -> `.sysprog` chain",
        "FormalRV.Compile.SysPasses.Spans::Prog": "pass-internal IR of the staged `.qec` -> `.sysprog` chain",
        "FormalRV.Compile.SysPasses.Syscall::Prog": "pass-internal IR of the staged `.qec` -> `.sysprog` chain",
        "FormalRV.Compile.System.Physical.SignedEncoderTableau::Instruction":
            "one encoder Clifford step (a record); not a program syntax",
    },
    "elsewhere": {},
}


def layer_of(rel: str) -> str:
    for layer, folders in LAYERS.items():
        if rel.startswith(folders):
            return layer
    return "elsewhere"


def declarations() -> dict[str, dict[str, str]]:
    """{layer: {site: path:line}} for every program-IR declaration found."""
    out: dict[str, dict[str, str]] = {layer: {} for layer in LAYERS}
    for rel in ratchet.lean_files():
        text = ratchet.code(rel)
        for m in DECL_RE.finditer(text):
            site = f"{ratchet.module_of(rel)}::{m.group(1)}"
            out[layer_of(rel)].setdefault(site, f"{rel}:{ratchet.line_of(text, m.start(1))}")
    return out


# ── self-test: a PASS must mean teeth, not silence ──────────────────────────────────────
def self_test() -> None:
    """The detector must FIRE on a synthetic new IR and stay SILENT on a non-IR."""
    checks = [
        ("inductive MyRivalProg where\n  | nop\n", "MyRivalProg", True),
        ("abbrev OtherProg := List MyStmt\n", "OtherProg", True),
        ("structure FooStmt where\n  x : Nat\n", "FooStmt", True),
        ("inductive Prog where\n  | nop\n", "Prog", True),
        ("private inductive SecondAST where\n  | leaf\n", "SecondAST", True),
        ("inductive PPMSym where\n  | leaf\n", "PPMSym", True),
        ("def notADecl (p : SomeProg) : Nat := 0\n", "notADecl", False),
        ("inductive Colour where\n  | red\n", "Colour", False),
        ("structure Progress where\n  n : Nat\n", "Progress", False),
        ("abbrev djProg : Circ := .skip\n", "djProg", False),
        ("inductive CircuitFragmentKind where\n  | a\n", "CircuitFragmentKind", False),
        ("structure SympGadget where\n  n : Nat\n", "SympGadget", False),
    ]
    bad = []
    for text, name, should_fire in checks:
        fired = name in DECL_RE.findall(text)
        if fired != should_fire:
            bad.append(f"{name}: expected fire={should_fire}, got {fired}")
    if layer_of("FormalRV/QParam/GateLang.lean") != ".prog" or layer_of("FormalRV/Audit/X.lean") != "elsewhere":
        bad.append("layer_of does not file a path under its layer")
    for language in LANGUAGES:
        if not any(role.startswith(CANONICAL) for role in BASELINE[language].values()):
            bad.append(f"{language}: no CANONICAL site in the baseline")
    if bad:
        print("SELF-TEST FAILED — the detector does not discriminate:")
        for b in bad:
            print("   " + b)
        sys.exit(1)
    print(f"[self-test] detector fire-and-stay-silent: {len(checks)}/{len(checks)} OK")


def main() -> None:
    ratchet.utf8_stdout()
    self_test()
    found = declarations()

    if "--list" in sys.argv:
        for layer in LAYERS:
            sites = found[layer]
            print(f"\n{layer}: {len(sites)} program-IR declaration(s)")
            for site in sorted(sites):
                mark = BASELINE[layer].get(site, "NEW")
                print(f"  {site:66} {sites[site]}\n      {mark}")
        sys.exit(0)

    ok = True
    for layer in LAYERS:
        new, stale = ratchet.compare(found[layer], BASELINE[layer])
        if new:
            print(f"One syntax per layer.  If a new IR genuinely must exist, add it to BASELINE[{layer!r}]")
            print("with its role -- that is a DESIGN DECISION, not a fix.")
        ok &= ratchet.report(f"program IR, layer {layer}", new, stale, found[layer],
                             "BASELINE in scripts/checks/check_one_syntax_per_layer.py")

    total = sum(len(BASELINE[layer]) for layer in LAYERS)
    per = ", ".join(f"{layer} {len(found[layer])}" for layer in LAYERS)
    canonical = sum(1 for layer in LAYERS for role in BASELINE[layer].values() if role.startswith(CANONICAL))
    if ok:
        print(f"one-syntax-per-layer OK: {total} declared program-IR site(s) — {per}")
        print("(a debt register, not an endorsement: one syntax per language is the target)")
    else:
        print("\nEXIT 1 — one-syntax-per-layer violated.")
    ratchet.summary("syntaxes per layer", ok, f"{per}; baseline {total} sites, {canonical} canonical")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
