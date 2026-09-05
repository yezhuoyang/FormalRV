/-
  FormalRV.Examples.PauliLadder
  ─────────────────────────────
  **THE FIVE SMALL EXERCISES, PROVED AT THE PPM LAYER — IN ONE STATEMENT.**

  ★★★★★★ THIS WAS THE FIRST TIME ANY THEOREM IN THE TREE CONCLUDED `ppmSpecSat`.  The obligation
  had existed since `Obligation.lean` was written; `fc401acd`'s own verification line reads *"NO
  theorem anywhere concludes `ppmSpecSat`.  Only `ppmSpecSat_nonvacuous` witnesses remain."*  Five
  do now — one per rung, each proved in its own folder:

  | rung | program | the arm it forces |
  |---|---|---|
  | `90_Pauli`     | `X(0)`                            | the leaf |
  | `91_PauliSeq`  | `X(0); X(1)`                      | `seq` |
  | `92_PauliLoop` | `for 0≤i<n: X(i)`                 | `forRange` — the first PARAMETRIC rung |
  | `93_PauliCond` | `for 0≤i<n: if bit(cst,i): X(i)`  | `ite` |
  | `94_PauliCall` | `loadConst(n, cst)`               | `call`, through `inlineCalls` |

  ⚠⚠ RUNGS 3–5 ARE FAMILIES, NOT CIRCUITS.  `n` and `cst` are symbolic, so no finite computation
  discharges them; the loop is an induction over `List.range n` and the theorem holds at every `n`.

  ## ★★★ WHY THIS IS PROVABLE AT ALL, AND WHAT IT DOES **NOT** DEPEND ON

  Every unit in the corpus compiles to a MEASUREMENT gadget except these five: a PAULI compiles to
  a `frame`, which is exact, consumes no resource state, and needs no quarter-rotation channel
  identity.  So this lane tests the PATH — parse, compile, lower, transport, discharge — with the
  physics of magic-state injection deliberately absent.  ★ It is therefore INDEPENDENT of
  `QuarterRotGeneral`: if the rotation mathematics were withdrawn tomorrow these five would stand.

  ## ⚠ WHAT A READER SHOULD CHECK, AND WHERE

  1. **The obligation is the PARSE** — every `SpecBlock` is `qppm_spec_def`, read off disk.
  2. **The `.prog` side is PROVED, not assumed** — each rung cites its own `Proof.lean`'s
     `_correct`, which proves the source triple outright.
     ⚠⚠ THAT LANE WAS RED WHEN THIS ONE WAS STARTED.  `Assertion` had gained a third field
     (`creg`) and its fourteen positional `⟨…⟩` literals then had too few — the SAME defect its own
     header records for `err` in `1a71a7de`, recurred.  Three `_correct` theorems were `sorry` by
     cascade.  Repaired first; nothing here would have meant anything otherwise.
  3. **Non-vacuity** — every `ppmSpecSat` is paired with a satisfiable-precondition witness.

  ## ★ THE BAND BASES ARE UNIVERSALLY QUANTIFIED

  `ancBase`/`mBase`/`measAnc` appear as arbitrary `GExpr` in every rung and the proofs are `rfl` in
  them.  That is not generality for its own sake: `wireOf` routes a `.q` factor through `off`
  alone, so a frame-only program cannot depend on them, and quantifying says so rather than picking
  `0` and leaving the reader to wonder whether the choice mattered.

  ⚠ THIS FILE HOLDS ONLY WHAT SPANS ALL FIVE.  Each rung's bindings, columns, lowering,
  `ppmSpecSat`, witness and artifact equation are in `Examples/<Rung>/PPMSpecSat.lean`.
-/

import FormalRV.Examples.Pauli.PPMSpecSat
import FormalRV.Examples.PauliSeq.PPMSpecSat
import FormalRV.Examples.PauliLoop.PPMSpecSat
import FormalRV.Examples.PauliCond.PPMSpecSat
import FormalRV.Examples.PauliCall.PPMSpecSat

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

/-- ⚠ AND THE COLUMN THAT DOES **NOT** TRANSPORT, pinned so nobody quotes `specCostOK` over one of
these blocks: over an empty `resource` it is vacuously true. -/
theorem specs_carry_no_resource :
    pauliSpec.resource = [] ∧ seqSpec.resource = [] ∧ loopSpec.resource = []
  ∧ condSpec.resource = [] ∧ callSpec.resource = [] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## §10 ★★★ THE LADDER, IN ONE STATEMENT

⚠ NOT A SUMMARY — a THEOREM.  A prose tally of what is proved can drift from what is proved; this
cannot, because it is checked. -/

/-- ★★★★★★ **ALL FIVE SMALL EXERCISES SATISFY THEIR `.qppm` SPECS, AND ALL FIVE PRECONDITIONS ARE
SATISFIABLE.**  Each conjunct pairs the obligation with its anti-vacuity witness, because neither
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

/-- ⚠⚠⚠ **THE FIVE REFUTATIONS.**  Each wrong artifact is rejected by the SAME equation that
accepts the right one. -/
theorem wrong_artifacts_are_refused :
    (compilePPM pauliProgC).map railNorm ≠ some badAxisQppm.prog
  ∧ (compilePPM pauliProgC).map railNorm ≠ some badWireQppm.prog
  ∧ (compilePPM loopProgC).map railNorm  ≠ some badBoundQppm.prog
  ∧ (compilePPM condProgC).map railNorm  ≠ some badPolQppm.prog
  ∧ (compilePPM callProgC).map railNorm  ≠ some badArgQppm.prog := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- ⚠⚠ **AND THE WRONG ARTIFACTS ARE NOT WRONG BY BEING EMPTY.**  A missing file reads as an empty
program, and an empty program would be refused too — so the refutations above would hold for a
boring reason.  Each has a real program body, and each DIFFERS from the file it corrupts. -/
theorem wrong_artifacts_are_real_and_different :
    badAxisQppm.prog ≠ pauliQppm.prog ∧ badWireQppm.prog ≠ pauliQppm.prog
  ∧ badAxisQppm.prog ≠ badWireQppm.prog
  ∧ badBoundQppm.prog ≠ loopQppm.prog ∧ badPolQppm.prog ≠ condQppm.prog
  ∧ badArgQppm.prog ≠ callQppm.prog := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩


end FormalRV.Examples.PauliLadder
