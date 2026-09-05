# Cain–Xu semantic composition pass

Date: 2026-09-05. Scope: actual measurement suffix and source-stage composition, using
the existing language, `BaseCom`, density semantics, and quantum backbones.

## What is now proved

`QParamSpec/Hoare/ExpMeasure.lean` strengthens the existing measured cells from diagonal
basis inputs to arbitrary basis outer products `|f><g|`:

- `writeCell_pair_channel` computes the actual conditional record flip. Its coefficient
  is exactly `1` when the two source bits agree and `0` otherwise.
- `writeCell_pair_clean` converts the flip to a record assignment only when both record
  labels start at zero. `mzInto_pair_channel` additionally proves source reset for the
  existing two-write command used by Gidney.
- `emCell_pair` proves the actual Cain/GE measure, copy, and reset cell. The quantum copy
  target may be dirty; the classical record must be clear.
- `emLoop_pair` uses **canonical `Triple.range`** with the exact matrix after each trip
  as its invariant. The coefficient is `1` iff all measured source labels agree.
  Future record cleanliness and unchanged future source labels follow from the existing
  `emFold_off`; they are not new assumptions at every iteration.
- `emLoop_superposition` extends that equation by the existing linearity lemmas to a
  finite coherent family. The result retains all surviving cross terms. It does not
  replace a coherent state by a diagonal mixture.

The write-only readout backbone formerly embedded in GE's `Semantic/ReadoutOutcomes.lean`
was moved to `QParamSpec/Basis/Readout.lean`. The definitions `roAct`, `roFold`, `roChain`
and their existing basis proofs were moved, not replaced by another interpreter. GE
imports this shared owner; its qualified gates were migrated. The old local
`update_self` proof was discovered to duplicate `FormalRV.Framework.update_self` and
was removed outright.

`QParamSpec/Hoare/Readout.lean` reuses that backbone and `writeCell_pair_clean` to prove
`roLoop_pair` and `roLoop_superposition`. These use `Triple.range` and the existing
`roFold_slot_above` / `roFold_wire` invariants. The GE agent subsequently added the
shared universal `writeCell_frame` and `roLoop_frame` using the existing pair-support
adapter. Their source-wire read may overlap a framed cell; only a write to its record
wire can change that cell.

`Audit/CainXu2026/HoareProgram.lean` provides:

- Checked-source extraction of all eight statements, with exact program-shape and
  gadget-name pins. These pins reject the fallback if the source shape changes.
- An exact pin for the physical exponent-record base, `ctrlWire + 1 + offset`, and a
  source-syntax pin relating the final work records to the immediately preceding
  exponent records.
- `expMeasure_elab`, `expMeasure_lower`, `workReadout_lower`, and
  `measurementSuffix_lower`: actual parsed source statements, in one caller scalar
  environment and **one arbitrary array environment**, lower to the shared commands.
- `measurementSuffix_pair`: the two-stage command's full off-diagonal action. The
  second dephasing coefficient is evaluated on the actual output of `emFold`. Its
  future work-record initialization follows from explicit freshness and `emFold_off`.
- `measurementSuffix_parsed_cleanup`: a real universal contract for the actual two
  final source statements. Every matrix supported on a clean exponent-record band is
  sent to one supported on a zero exponent band; the work readout preserves that band.
  This consumes `emLoop_zero_source` and `roLoop_frame` via **`Triple.seq`**.
- `parsed_program_hoare`: all eight actual source lowerings and all eight intermediate
  contracts compose into a contract for the checked whole-program lowering. Every
  supplied contract is consumed on the same run. This is a composition interface,
  not a proof that the six prefix contracts have already been established.

The existing `emLower` and GE `ro_lower` interfaces gained optional trailing
`(venv : VarEnv := env) (aenv : ArrEnv := [])`. Existing callers remain valid. The
lowering environment may differ from the callee parameter environment because the
elaborated body is ground. The scalar body-expression hypotheses retain their old
`[]` spelling; those fixed expressions contain no array reads and are definitionally
equal at arbitrary `aenv`. **Actual source-call argument evaluation, elaboration, and
lowering all use the caller's arbitrary `aenv`**. No empty `T`/`Tbar` assumption is
introduced.

## Obsolete code removed

The former `cainxu2026_outcomes_via_chain` theorem in
`Audit/CainXu2026/Semantic/OutcomesChain.lean` had no external callers (whole-repository
Lean search). Its five `hrow_coset1/coset2/had/modExp/iqft` premises were unused. The
command whose outcomes it concluded was arbitrary; the relation to its assumed
measurement row was supplied wholesale as `hlinear`. Its nonnegativity premise was
also unnecessary: the existing command semantics preserves positivity of a prepared
input, now exposed by the root agent's shared `Hoare/Outcomes.lean`.

That wrapper, its large misleading chain description, and its own clean/dependency
commands were deleted. The parsed measurement decoder and event-width regression
controls remain. No arithmetic or analytic theorem was deleted. Removing the wrapper
does **not** mean its full end-to-end conclusion has now been proved.

## Concrete stale-binding defect caught

The first `expMeasure_record_rebased` check failed. A direct `#reduce` of the imported
`ProgramProof.cxProgC` showed the fifth measurement argument as
`(GExpr.var "dim").add offset`, although the current source declared
`program cainxu2026[q: ctrlWire + 1, ...]`.

This was a stale `ProgramProof.olean`, not a newly invented source interpretation.
The root refreshed and normally rebuilt the binding; the exact pin then passed.
Including `HoareProgram` in `Audit.Hoare` now brings that source binding into the
source-freshness build closure. This is direct evidence that an old compiled source
binding can survive a successful build of a different source-binding module.

## Remaining obligations, at the proper boundaries

1. The actual prefix consists of two coset preparations, the exponent Hadamard band,
   control initialization, modular exponentiation, and coherent IQFT. The required
   statement is its actual output state (including phases, scratch, and records),
   not an assumed outcome bound on an arbitrary whole-program command.
2. The suffix needs fresh exponent records. The source initially prepares zero wires,
   but that alone does not prove the six-stage prefix preserves every future record.
   Record ownership/freshness must be threaded through the actual prefix contracts.
   The standalone `cxExpMeasure` quantum assumes does not itself assert its classical
   record band's zero state; the new universal contract keeps this requirement explicit.
3. The suffix's scalar evaluation and geometric hypotheses must be discharged from an
   instantiated full source context and requires. The source-expression and record-base
   pins prevent replacing these with unrelated scalar contexts, but the large top-level
   requires decoder is not completed in this module.
4. The IQFT/frame contract only guarantees workspace preservation. The analytical
   Ekerå–Håstad mass bound requires a coherent prefix-state theorem plus a Fourier
   probability estimate. No such estimate has been smuggled into a new hypothesis called
   correctness, transport, or ideal execution.
5. Exact source-table phase cancellation is a modular-exponentiation subcomponent
   obligation. The root's measured-uncompute work supplies the physical record-aware
   cell formula; the concrete `T`/`Tbar` arithmetic relation remains separate.

Thus measurement linearity/dephasing is now mathematical content, and positivity is
derived by shared physical lemmas. The full factor-finding success probability remains
open at the actual prefix and analytic boundaries.

## Validation

All direct checks use `LEAN_NUM_THREADS=2`; the root owns all normal Lake exports and
integrated builds. No `.olean` files were written manually.

- Shared `ExpMeasure`: direct exit 0; all six public `#verify_clean` gates pass with only
  `propext`, `Quot.sound`, and `Classical.choice`, including after duplicate-proof cleanup.
- Extracted `Basis.Readout`: direct exit 0 before the removal of the redundant
  update-self proof; subsequent normal integration is responsible for that trivial deletion.
- Shared `Hoare.Readout`: pair/superposition direct exit 0; GE's added frame proofs
  also direct and normal export pass as reported by the owning agent/root.
- Both optional-`aenv` lowering generalizations: direct exit 0. GE's existing prepared,
  classical-register, outcome, and lowering gates all remain clean.
- Cain `HoareProgram`: final direct exit 0 with arbitrary `aenv`, universal cleanup,
  source record-pipeline pin, and all 12 clean gates. It is imported by `Audit.Hoare`
  for normal source-fresh integration. A final edit only wrapped long lines.
- The removed-wrapper module direct exit 0; every retained clean gate passes. Its
  historical control still prints a dependency census, which is not a correctness gate.

The temporary stale-binding diagnostic file was removed after the source refresh and
successful physical-record pin. The diagnosis and exact old expression are preserved above.

No sorries, new axioms, or `native_decide` were introduced.
