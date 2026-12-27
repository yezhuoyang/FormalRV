import FormalRV.Compile.Injection.ExternalInjectionBranches
import FormalRV.QParamPPM.Quarter.GenericQuarterBranch
import FormalRV.QParamPPM.T.GenericTChannel
import FormalRV.QParamPPM.Quarter.GenericQuarterPhysical

/-!
# Quarter capsule execution with external records

This module follows the quarter capsule's actual measurement and correction order with external records: `run`
executes it and `branch` gives each outcome pair, with both outcomes and the negative sign retained before the
quantum algebra applies. `expansion` and `records` give the four branches and their record writes,
`positive_quantum`, `positive_channel` and `channel` give the quantum channel under the Pauli relations, and
`branch_sum` distributes a branch over a sum of inputs.
-/

namespace FormalRV.Compile.ExternalQuarterExecution

open FormalRV.QParamPPM FormalRV.PauliRotation Instrument ExternalInjectionBranches
open FormalRV.QParamSpecPPM.Junk

variable {d : Type*} [Fintype d] [DecidableEq d]

noncomputable def run (negative : Bool) (A B C : Density d) (first second : Slot)
    (state : State (Density d)) : Result (Density d) :=
  follow (sourceMeasurement (sourcePlan A) first.1 first.2 state) fun s ↦
    follow (sourceMeasurement (sourcePlan B) second.1 second.2 s) fun t ↦
      let u := guard second C (guard first C t)
      .ok [if negative then gate C u else u]

noncomputable def branch (negative : Bool) (A B C : Density d) (first second : Slot)
    (state : State (Density d)) (a b : Bool) : State (Density d) :=
  let s := measuredState state first.1 first.2 a (projHalf A a * state.quantum * projHalf A a)
  let t := measuredState s second.1 second.2 b (projHalf B b * s.quantum * projHalf B b)
  let u := if a then gate C t else t
  let v := if b then gate C u else u
  if negative then gate C v else v

theorem expansion (negative : Bool) (A B C : Density d) (first second : Slot)
    (different : first ≠ second) (state : State (Density d)) :
    run negative A B C first second state =
      .ok ([false, true].flatMap fun a ↦
        [false, true].map (branch negative A B C first second state a)) := by
  have hn : ¬ (first.1 = second.1 ∧ first.2 = second.2) :=
    fun h ↦ different (Prod.ext h.1 h.2)
  have hd : first.1 ≠ second.1 ∨ first.2 ≠ second.2 := not_and_or.mp hn
  cases negative <;>
    simp [run, branch, sourceMeasurement, sourcePlan, follow, collect,
      ExternalInjectionBranches.guard, gate,
      measuredState, State.write, hn, hd]

theorem records (negative : Bool) (A B C : Density d) (first second : Slot)
    (different : first ≠ second) (state : State (Density d)) (a b : Bool) :
    (branch negative A B C first second state a b).records =
      ((state.write first.1 first.2 a).write second.1 second.2 b).records ∧
    (branch negative A B C first second state a b).records first.1 first.2 = a ∧
    (branch negative A B C first second state a b).records second.1 second.2 = b := by
  cases negative <;> cases a <;> cases b <;>
    simp [branch, gate, measuredState, write_other _ first second _ different]
  all_goals rfl

theorem positive_quantum {width : Nat} (A B C : Density (Fin (2 ^ width)))
    (hA : A.conjTranspose = A)
    (hB : B.conjTranspose = B) (first second : Slot)
    (initial : CReg → Nat → Bool) (a b : Bool)
    (W ρ : Density (Fin (2 ^ width))) :
    (branch false A B C first second ⟨EncodingIsometry.encodeDensity W ρ, initial⟩ a b).quantum =
      conjBy (if b then C else 1) (conjBy (if a then C else 1)
        (conjBy (projHalf B b) (conjBy (projHalf A a) (conjBy W ρ)))) := by
  cases a <;> cases b <;>
    simp [branch, gate, measuredState, EncodingIsometry.encodeDensity,
      conjBy, FormalRV.PauliRotation.projHalf_hermitian A hA,
      FormalRV.PauliRotation.projHalf_hermitian B hB]

theorem positive_channel {width : Nat} (A B C W : Density (Fin (2 ^ width)))
    (hAh : A.conjTranspose = A) (hBh : B.conjTranspose = B)
    (hAA : A * A = 1) (hCC : C * C = 1)
    (hAB : A * B = -(B * A)) (hCA : C * A = A * C)
    (hY : B * W = Complex.I • (C * (A * W)))
    (first second : Slot) (initial : CReg → Nat → Bool) (a b : Bool)
    (ρ : Density (Fin (2 ^ width))) :
    (branch false A B C first second ⟨EncodingIsometry.encodeDensity W ρ, initial⟩ a b).quantum =
      (1 / 2 : ℂ) • conjBy (rotOf (Real.pi / 4) C)
        (conjBy (projHalf B b) (conjBy W ρ)) := by
  rw [positive_quantum A B C hAh hBh]
  simpa only [GenericQuarterChannel.chosen, GenericTChannel.projHalf_eq_halfProj] using!
    GenericQuarterChannel.quarter_branch_channel A B C W hAA hCC hAB hCA hY a b ρ

theorem channel {width : Nat} (negative : Bool) (A B C W : Density (Fin (2 ^ width)))
    (hAh : A.conjTranspose = A) (hBh : B.conjTranspose = B)
    (hAA : A * A = 1) (hCC : C * C = 1)
    (hAB : A * B = -(B * A)) (hCA : C * A = A * C)
    (hY : B * W = Complex.I • (C * (A * W)))
    (first second : Slot) (initial : CReg → Nat → Bool) (a b : Bool)
    (ρ : Density (Fin (2 ^ width))) :
    (branch negative A B C first second
      ⟨EncodingIsometry.encodeDensity W ρ, initial⟩ a b).quantum =
      (1 / 2 : ℂ) • conjBy (rotOf (if negative then -(Real.pi / 4) else Real.pi / 4) C)
        (conjBy (projHalf B b) (conjBy W ρ)) := by
  cases negative
  · exact positive_channel A B C W hAh hBh hAA hCC hAB hCA hY first second initial a b ρ
  · change conjBy C ((branch false A B C first second
      ⟨EncodingIsometry.encodeDensity W ρ, initial⟩ a b).quantum) = _
    rw [positive_channel A B C W hAh hBh hAA hCC hAB hCA hY first second initial a b ρ]
    have linear (τ : Density (Fin (2 ^ width))) :
        conjBy C ((1 / 2 : ℂ) • τ) = (1 / 2 : ℂ) • conjBy C τ := by
      simp only [conjBy, Matrix.mul_smul, Matrix.smul_mul]
    rw [linear, GenericQuarterChannel.frame_quarter_inverse C hCC]
    rfl

theorem branch_sum {ι : Type*} [Fintype ι] (negative : Bool) (A B C : Density d)
    (first second : Slot) (initial : CReg → Nat → Bool) (a b : Bool) (inputs : ι → Density d) :
    (branch negative A B C first second ⟨∑ i, inputs i, initial⟩ a b).quantum =
      ∑ i, (branch negative A B C first second ⟨inputs i, initial⟩ a b).quantum := by
  cases negative <;> cases a <;> cases b <;>
    simp only [branch, gate, measuredState, Bool.false_eq_true, ite_false, ite_true,
      Matrix.mul_sum, Matrix.sum_mul]

#verify_clean expansion
#verify_clean records
#verify_clean positive_quantum
#verify_clean positive_channel
#verify_clean channel
#verify_clean branch_sum

end FormalRV.Compile.ExternalQuarterExecution
