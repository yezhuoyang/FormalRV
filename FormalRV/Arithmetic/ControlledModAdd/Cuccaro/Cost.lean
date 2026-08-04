/-
  FormalRV.Arithmetic.ControlledModAdd.Cuccaro.Cost
  ─────────────────────────────────────────────────
  CERTIFICATE 2 of 4 — the cost certificates for the SQIR/Cuccaro controlled
  modular adder.

  **The acceptance criterion this module exists to meet** (§B2.4): a cost
  theorem must not depend on a semantic-correctness theorem.  Concretely, this
  module's import closure does NOT contain

    * `Cuccaro.CuccaroSQIRDirtyFlag.CuccaroControlledModularAddCorrectness`
    * `Cuccaro.CuccaroSQIRDirtyFlag.CuccaroCleanModularAddCorrectness`
    * `Cuccaro.CuccaroSQIRDirtyFlag.CuccaroDirtyFlagStageCorrectness`
    * `ModularAdder.Cuccaro.Correctness`
    * `ControlledModAdd.Cuccaro.Functional` / `.Ancilla`

  — which is exactly what `FormalRV.Arithmetic.ModularAdder.Cuccaro.Resource`
  does contain today, because it projects `Gate.WellTyped` out of the
  correctness bundle.  See `Cuccaro/WellTyped.lean` for that extraction; note
  this module does not even need it: the T-count is pure syntactic counting and
  the qubit budget is a pure layout fact (`Contracts.QubitBound`), so neither
  touches `Gate.WellTyped` at all.

  Source theorem reused:
    * `FormalRV.BQAlgo.tcount_sqir_style_controlledModAddConst_gate`
      (`Cuccaro/CuccaroVariantsResource.lean:236`), surfaced as
      `tcount_cuccaro_style_controlledModAddConst_gate`
      (`ModularAdder/Cuccaro/TimeCount.lean`).
-/
import FormalRV.Arithmetic.ControlledModAdd.Cuccaro.Def
import FormalRV.Arithmetic.Cuccaro.CuccaroVariantsResource

namespace FormalRV.Arithmetic.ControlledModAdd.Cuccaro

open FormalRV.BQAlgo

/-- **CERTIFICATE — `ExactCost` under the T-count model.**  `56·bits` T gates
per controlled modular add (`0` in the dispatched `c = 0` identity case), for
every control index — the cost does not depend on where the caller put the
control wire. -/
theorem cuccaro_exactCost_tcount (s : Spec) :
    ExactCost tcountModel s cuccaroImpl (if s.addend = 0 then 0 else 56 * s.bits) := by
  intro controlIdx
  exact tcount_sqir_style_controlledModAddConst_gate s.bits 2 s.modulus s.addend
    controlIdx 1

/-- **CERTIFICATE — `CostBound` under the T-count model.**  The uniform bound
`56·bits`, valid in both dispatch branches. -/
theorem cuccaro_costBound_tcount (s : Spec) :
    CostBound tcountModel s cuccaroImpl (56 * s.bits) := by
  intro controlIdx
  rw [show tcountModel.eval (cuccaroImpl.gate s.bits s.modulus s.addend controlIdx)
        = (if s.addend = 0 then 0 else 56 * s.bits) from
      tcount_sqir_style_controlledModAddConst_gate s.bits 2 s.modulus s.addend
        controlIdx 1]
  split <;> omega

/-- **CERTIFICATE — `QubitBound`.**  The space profile: `3·bits + 11` wires.
A pure layout fact — no `Gate.WellTyped`, no semantics. -/
theorem cuccaro_qubitBound (s : Spec) :
    QubitBound s cuccaroImpl (3 * s.bits + 11) := by
  show sqir_modmult_rev_anc s.bits ≤ 3 * s.bits + 11
  unfold sqir_modmult_rev_anc
  omega

/-- The T-count is exactly `56·bits` whenever the constant is nonzero — the
form a resource estimate for the multiplier consumes (`bits` controlled blocks
forward + uncompute gives ModMult's proven `112·bits²`). -/
theorem cuccaro_exactCost_tcount_of_pos (s : Spec) (h : s.addend ≠ 0) :
    ExactCost tcountModel s cuccaroImpl (56 * s.bits) := by
  intro controlIdx
  have := cuccaro_exactCost_tcount s controlIdx
  rwa [if_neg h] at this

end FormalRV.Arithmetic.ControlledModAdd.Cuccaro
