# Handoff: prove the three papers' logical specifications

Current policy: 2026-09-19. This replaces the 2026-09-03 proof-use mandate.

Prove each authored logical specification in `GE2021.prog`, `Gidney2025.prog`
and `CainXu2026.prog` about its actual parsed gadget or program. Retain every
logical postcondition, outcome and admitted input case. Supply any additional
semantic correctness premises before claiming the result complete.

The user explicitly removed the requirement that every caller proof use every
callee's authored assertion. Existing proofs from lowered bodies and standard
Hoare composition are both accepted. Missing proof citations are not correctness
gaps. Do not reimplement a proved result merely to change its proof organization.
The citation and assumption-use checker implementations have been deleted.

Read [current status](CHAIN_STATUS_PAPERS.md) and the
[existing Hoare framework](../../../QParamSpec/Hoare/README.md) before editing proofs.
The [specification review](../../DesignReview_2026_09_04/StrictHoareClosureAudit_2026_09_18.md)
distinguishes recognized theorem conclusions from individually reviewed complete
specifications. A presence census is not a completeness certificate.

## Reuse the existing proofs and rules

GE2021 and CainXu2026 already have source-bound semantic theorems for their top-level
program specifications, including their outcomes. Gidney2025's final outcome proof
remains open. Review all other authored assertions at their complete source scope;
do not infer that an unreviewed assertion is unproved.

Useful existing composition examples remain available:

- `CainXu2026/Semantic/ChainPiece.lean`: one call using `CellStep.ofRow`.
- `CainXu2026/Semantic/ChainQcla.lean`: sequential calls and arithmetic joins.
- `CainXu2026/Semantic/ChainRunway.lean`: iteration over disjoint pieces.
- `Vanilla/ChainCAddModN.lean`: calls with a frame.
- `Vanilla/ChainModMulConst.lean`: `CellStep.range`.
- `Vanilla/ChainOutcomes.lean`: parsed outcome assertions.

These mathematical proofs are retained. Their direct semantic counterparts are
also valid reusable results when their statements meet the needed specification.

`QParamSpec/GateLocality.lean` contains the existing `CallFrame` locality and cell
rules. Reuse `gIn`, `WindowLocal.ofGIn`, `CellStep.ofRow`, `CellStep.ofFrame` and
`CellStep.ofFrameGate`; inspect their current types before adding infrastructure.
`CainXu2026/Semantic/QclaLocality.lean` gives paper-specific locality examples.
Search for existing lemmas by statement as well as name before creating another.

## Validation and shared workspace

Keep `#verify_clean` checks. Bind each asserted source specification and its
execution to the same parsed definitions and lowered command. Use Lean 4.29.1,
PowerShell with `login:false`, and `LEAN_NUM_THREADS=2`; run only one cache-mutating
build at a time. After a `.prog` edit, use `scripts/build/build_hoare.py` to refresh the
source readers; an ordinary incremental Lake build does not track that source read.
Freeze and rehash the aggregate import closure, run a fresh implementation census,
and update the current validation and design records before milestone claims.

Preserve the shared dirty tree. Do not reset, clean, stage, commit or delete unrelated
files. `.qppm` belongs to another agent. Do not run the retired readout repair script
or old migration pipelines without reviewing them against the current source state.

## Existing proof-debugging notes

- If `WindowLocal.comp` mis-unifies against an expected type, bind its result with
  `have hc := ...` before `exact hc`.
- `Gate.applyNat` requires the `FormalRV.BQAlgo` namespace.
- Reduce an empty `underBinders` case through a local definitionally equal statement
  before rewriting it.
- Variable products in shifted loop indices require existing ring lemmas such as
  `shift_index_up` and `shift_index_down`, rather than `omega` alone.
