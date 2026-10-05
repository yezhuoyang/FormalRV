# QParam: the `.prog` circuit language

QParam is the source language of the stack (`.prog`, then `.qppm`, `.qec`, `.sysprog`). It defines
`Circ`, the parametric circuit syntax with loops, calls, placements, control and measurement, together
with its expressions, elaboration (`instantiate`) and the extractor from `Circ` to `BaseUCom`.
Specifications of `.prog` gadgets and the `.prog` text reader live in `FormalRV/QParamSpec`, and the
compilation to `.qppm` lives in `FormalRV/Descent`.

All 15 modules are flat in this folder and all are in the default build (`FormalRV.lean` imports the
aggregator `FormalRV/QParam.lean`). For current counts and importers run
`python scripts/codemap/codemap.py area FormalRV/QParam`.

## Files

Language core:

- `GateLang.lean`: `Circ`, `GExpr`, `MapExpr`, `GPred`, environments, and `instantiate`
  (namespace `FormalRV.Shor.Program.GateLang`). This is the most imported file of the layer.
- `GateLangLemmas.lean`: small structural lemmas on gates (a zero shift is the identity).
- `Elab.lean`: the elaboration semantics, `Circ` to `Circ` (`elabAt`).
- `Unitary.lean`: the extractor `Circ -> Option BaseUCom` and `circUnitary?_sound`.
- `EmbedIsAMap.lean`: `Circ.embed o b` lowers as `Circ.place (MapExpr.shift o) b`.
- `ExprBounds.lean`: conservative bounds for natural-valued parameter expressions.
- `DepthOne.lean`: proofs that the exercise depth functions equal the canonical
  `Layering.circDepth?` (in `FormalRV/Shor/Program/Layering.lean`), and that `ExE`'s does not.

Worked exercises (`Ex*.lean`), each a gadget with its proofs on the canonical path:

- `Ex1_ParallelH`, `Ex1_HBandWires`: Hadamard layers and band wires.
- `ExA_Reversible`, `ExB_HPhase`, `ExE_Loops`, `ExG_NestedShape`, `ExH_QFT`: reversible gates,
  phase layers, loop elaboration, nested shapes, the inverse-QFT ladder.
- `ExJK_ModExp`: controlled modular multiplication and modular exponentiation.

`Ex1_ParallelH`, `ExE_Loops`, `Ex1_HBandWires`, `ExH_QFT` and `ExA_Reversible` hold general lemmas that
other layers import, so they are not leaf examples.

Related code outside this folder: `FormalRV/Shor/Program/{GateLangLower,CostSym,Layering}.lean`
(lowering, symbolic cost, layering of `Circ`).

## Entry points to reuse

- `GateLang.lean` for the syntax and `instantiate`; `Elab.lean` for `elabAt`.
- `Unitary.lean` (`circUnitary?_sound`) for the unitary of a reversible program.
- `Ex1_ParallelH` (`hLayer`) and `ExE_Loops` (`toBaseCom_unrollAsc`) for loop and layer facts.

## Where new code goes

- New language constructs and lemmas about them: `GateLang.lean`, `Elab.lean` or a new core file here.
  Do not add general lemmas to an `Ex*` file.
- New example programs and their proofs: `FormalRV/Examples`, not here.
- `.prog` parsing and program-stage reading: `FormalRV/QParamSpec/Parser.lean` and
  `FormalRV/QParamSpec/Core/ProgramSource.lean`.
- Before creating a file, run `python scripts/codemap/codemap.py where "<what you are writing>"`.

## Build state and legacy

- Every module here is in the default build.
- The exercises `Ex2_*`, `Ex3_*`, `Ex4_*`, `Ex5_*`, `ExC`, `ExD`, `ExF` and `ExI` do not build and are
  in `archive/broken_2026_10_03/QParam` (see `archive/README.md`).
- Several lemmas are restated in more than one exercise and in `FormalRV/QParamSpec/Basis`; the code map
  records these as merge candidates (`python scripts/codemap/codemap.py status FormalRV/QParam/ExE_Loops.lean`).

## Documents

- `CANONICAL.md`: the canonical proof path `Circ -> instantiate -> toBaseCom -> c_eval`.
- `NORM.md` and `SEMANTICS_ALLOWLIST.txt`: the one-semantics norm. `scripts/checks/check_semantics_rails.py`
  reads the allowlist by path, and it and the CI workflow cite `NORM.md` by path, so do not move them.
- `SPEC_NORM.md`, `SPECS.md`, `SPECS_SHOR.md`: the spec format and the exercise specs that Lean files
  cite by section.
- `PROOF_AUDIT.md`: a dated audit of this folder (2026-08-14); it names files that are not in this folder.
- Design: `docs/design/PROGRAM_STAGE_FOLDERS.md` (how `.prog` stages are stored and read),
  `docs/design/SYMBOLIC_ARITHMETIC_PLAN.md` (parameter-expression normal form, a plan),
  `docs/design/RECORD_PARITY_GUARD.md` (the record-parity `when` form),
  `docs/design/PROG_TO_QPPM_PASSES.md` (what consumes this language).
