import FormalRV.Examples.Pauli.PPMSpecSat
import FormalRV.Examples.PauliSeq.PPMSpecSat
import FormalRV.Examples.PauliLoop.PPMSpecSat
import FormalRV.Examples.PauliCond.PPMSpecSat
import FormalRV.Examples.PauliCall.PPMSpecSat

/-!
# The five-rung Pauli ladder at the PPM layer

This module conjoins the five small Pauli exercises, each proved in its own folder: `Pauli` (`X(0)`, the leaf),
`PauliSeq` (`X(0); X(1)`, sequencing), `PauliLoop` (`for 0≤i<n: X(i)`, a parametric loop), `PauliCond` (a loop
with a compile-time conditional on the bits of `cst`) and `PauliCall` (`loadConst(n, cst)`, a gadget call
through `inlineCalls`). A Pauli compiles to an exact frame that consumes no resource state, so the ladder tests
parsing, compilation, lowering and transport without the rotation-gadget channel identities.
`small_ladder_is_proved` states that all five compiled `.qppm` artifacts satisfy their specs (`ppmSpecSat`) and
that all five preconditions are satisfiable, `specs_carry_no_resource` pins their spec blocks, and
`wrong_artifacts_are_refused` with `wrong_artifacts_are_real_and_different` shows the deliberately wrong
artifacts rejected.

## Scope

Rungs 3 to 5 are families, not circuits: `n` and `cst` are symbolic, the loop is an induction over
`List.range n`, and the theorem holds at every `n`. Because no rung uses a rotation gadget, the ladder
does not depend on `QuarterRotGeneral`. Each spec is the parse of the artifact read from disk
(`qppm_source_row_def`); the `.prog` side is proved, not assumed, by each rung's `Proof.lean` triple
(e.g. `pauli_correct`); and every `ppmSpecSat` is paired with a satisfiable-precondition witness.

The band bases `ab`, `mb`, `ma` are arbitrary `GExpr`s and the proofs are `rfl` in them: `wireOf`
routes a `.q` factor through `off` alone, so a frame-only program cannot depend on them.

This file holds only what spans all five rungs; each rung's bindings, columns, lowering,
`ppmSpecSat`, witness and artifact equation are in `Examples/<Rung>/PPMSpecSat.lean`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Examples.PauliLadder

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.Obligation
open FormalRV.QParamSpecPPM.DJTransport (compilePPM railNorm)
open FormalRV.Examples.PauliCall (callDefs)
open FormalRV.Examples.Pauli.PPMSpecSat
open FormalRV.Examples.PauliSeq.PPMSpecSat
open FormalRV.Examples.PauliLoop.PPMSpecSat
open FormalRV.Examples.PauliCond.PPMSpecSat
open FormalRV.Examples.PauliCall.PPMSpecSat

/-- And the column that does **not** transport, pinned so nobody quotes `specCostOK` over one of
these blocks: over an empty `resource` it is vacuously true. -/
theorem specs_carry_no_resource :
    pauliSpec.resource = [] ∧ seqSpec.resource = [] ∧ loopSpec.resource = []
  ∧ condSpec.resource = [] ∧ callSpec.resource = [] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## §10 The ladder, in one statement

Not a summary — a theorem.  A prose tally of what is proved can drift from what is proved; this
cannot, because it is checked. -/

/-- **All five small exercises satisfy their `.qppm` specs, and all five preconditions are
satisfiable.**  Each conjunct pairs the obligation with its anti-vacuity witness, because neither
half means anything alone. -/
theorem small_ladder_is_proved (de : DefEnv) (fuel : Nat) (aenv : ArrEnv) (ab mb ma : GExpr) :
    (ppmSpecSat pauliSpec de fuel [] 8 aenv ab mb ma pauliQppm.prog
       ∧ ppmSpecSat_nonvacuous pauliSpec de fuel)
  ∧ (ppmSpecSat seqSpec de fuel [] 8 aenv ab mb ma seqQppm.prog
       ∧ ppmSpecSat_nonvacuous seqSpec de fuel)
  ∧ (ppmSpecSat loopSpec de fuel [] 8 aenv ab mb ma loopQppm.prog
       ∧ ppmSpecSat_nonvacuous loopSpec de fuel)
  ∧ (ppmSpecSat condSpec de fuel [] 8 aenv ab mb ma condQppm.prog
       ∧ ppmSpecSat_nonvacuous condSpec de fuel)
  ∧ (ppmSpecSat callSpec callDefs fuel callQppm.gadgets 8 aenv ab mb ma callQppm.prog
       ∧ ppmSpecSat_nonvacuous callSpec callDefs fuel) :=
  ⟨⟨pauli_ppmSpecSat de fuel aenv ab mb ma, pauli_is_satisfiable de fuel⟩,
   ⟨seq_ppmSpecSat de fuel aenv ab mb ma, seq_is_satisfiable de fuel⟩,
   ⟨loop_ppmSpecSat de fuel aenv ab mb ma, loop_is_satisfiable de fuel⟩,
   ⟨cond_ppmSpecSat de fuel aenv ab mb ma, cond_is_satisfiable de fuel⟩,
   ⟨call_ppmSpecSat fuel aenv ab mb ma, call_is_satisfiable fuel⟩⟩

/-- **The five refutations.**  Each wrong artifact is rejected by the same equation that
accepts the right one. -/
theorem wrong_artifacts_are_refused :
    (compilePPM pauliProgC).map railNorm ≠ some badAxisQppm.prog
  ∧ (compilePPM pauliProgC).map railNorm ≠ some badWireQppm.prog
  ∧ (compilePPM loopProgC).map railNorm  ≠ some badBoundQppm.prog
  ∧ (compilePPM condProgC).map railNorm  ≠ some badPolQppm.prog
  ∧ (compilePPM callProgC).map railNorm  ≠ some badArgQppm.prog := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- **And the wrong artifacts are not wrong by being empty.**  A missing file reads as an empty
program, and an empty program would be refused too — so the refutations above would hold for a
boring reason.  Each has a real program body, and each differs from the file it corrupts. -/
theorem wrong_artifacts_are_real_and_different :
    badAxisQppm.prog ≠ pauliQppm.prog ∧ badWireQppm.prog ≠ pauliQppm.prog
  ∧ badAxisQppm.prog ≠ badWireQppm.prog
  ∧ badBoundQppm.prog ≠ loopQppm.prog ∧ badPolQppm.prog ≠ condQppm.prog
  ∧ badArgQppm.prog ≠ callQppm.prog := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩


end FormalRV.Examples.PauliLadder
