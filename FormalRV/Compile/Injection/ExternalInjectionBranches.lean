import FormalRV.Compile.Preparation.PreparationPositivity
import FormalRV.QParamPPM.T.TInjectionAlgebra

/-!
# External classical records of the two-measurement injection prefix

This module models the external classical records of the two-measurement injection prefix: `runPrefix` runs
the prefix on record slots (`Slot`) and `branch` gives each outcome pair. `prefix_expansion` and
`corrected_expansion` expand the prefix, without and with the guarded correction, into its four branches;
`write_other` and `branch_records` show that the first outcome survives the second write exactly when the
record slots differ. The quantum branches are the source instrument branches (`branch_quantum`,
`corrected_branch_quantum`); no quantum encoding of classical records is assumed.
-/

namespace FormalRV.Compile.ExternalInjectionBranches

open FormalRV.QParamPPM FormalRV.PauliRotation
open Instrument

abbrev Slot := CReg × Nat

variable {d : Type*} [Fintype d] [DecidableEq d]

noncomputable def gate (G : Density d) (s : State (Density d)) : State (Density d) :=
  { s with quantum := G * s.quantum * G.conjTranspose }

noncomputable def guard (slot : Slot) (G : Density d) (s : State (Density d)) :=
  if s.records slot.1 slot.2 then gate G s else s

noncomputable def runPrefix (A B C : Density d) (first second : Slot) (s : State (Density d)) :=
  follow (sourceMeasurement (sourcePlan A) first.1 first.2 s) fun a ↦
    follow (sourceMeasurement (sourcePlan B) second.1 second.2 a) fun b ↦
      .ok [guard second C b]

noncomputable def branch (A B C : Density d) (first second : Slot)
    (s : State (Density d)) (a b : Bool) : State (Density d) :=
  let firstState := measuredState s first.1 first.2 a (projHalf A a * s.quantum * projHalf A a)
  let secondState := measuredState firstState second.1 second.2 b
    (projHalf B b * firstState.quantum * projHalf B b)
  if b then gate C secondState else secondState

theorem prefix_expansion (A B C : Density d) (first second : Slot) (s : State (Density d)) :
    runPrefix A B C first second s =
      .ok ([false, true].flatMap fun a ↦ [false, true].map (branch A B C first second s a)) := by
  simp [runPrefix, sourceMeasurement, sourcePlan, follow, collect, branch, guard, measuredState,
    State.write]

theorem write_other (s : State α) (first second : Slot) (b : Bool) (h : first ≠ second) :
    (s.write second.1 second.2 b).records first.1 first.2 = s.records first.1 first.2 := by
  have different : ¬ (first.1 = second.1 ∧ first.2 = second.2) :=
    fun he ↦ h (Prod.ext he.1 he.2)
  simp [State.write, different]

theorem branch_records (A B C : Density d) (first second : Slot) (h : first ≠ second)
    (s : State (Density d)) (a b : Bool) :
    (branch A B C first second s a b).records first.1 first.2 = a ∧
      (branch A B C first second s a b).records second.1 second.2 = b := by
  cases b <;> simp [branch, gate, measuredState, write_other _ first second _ h]

theorem corrected_expansion (A B C U : Density d) (first second : Slot) (h : first ≠ second)
    (s : State (Density d)) :
    follow (runPrefix A B C first second s) (fun next ↦ .ok [guard first U next]) =
      .ok ([false, true].flatMap fun a ↦ [false, true].map fun b ↦
        if a then gate U (branch A B C first second s a b)
        else branch A B C first second s a b) := by
  rw [prefix_expansion]
  simp [follow, collect, guard, (branch_records A B C first second h s _ _).1]

theorem branch_quantum {n : Type*} [Fintype n]
    (A B C : Density d) (hA : A.conjTranspose = A) (hB : B.conjTranspose = B)
    (first second : Slot) (initial : CReg → Nat → Bool) (a b : Bool)
    (W : Matrix d n ℂ) (ρ : Matrix n n ℂ) :
    (branch A B C first second ⟨EncodingIsometry.encodeDensity W ρ, initial⟩ a b).quantum =
      EncodingIsometry.encodeDensity
        ((if b then C else 1) * (projHalf B b * (projHalf A a * W))) ρ := by
  cases b <;>
    simp [branch, gate, measuredState, EncodingIsometry.encodeDensity, Matrix.conjTranspose_mul,
      FormalRV.PauliRotation.projHalf_hermitian A hA,
      FormalRV.PauliRotation.projHalf_hermitian B hB, Matrix.mul_assoc]

theorem corrected_branch_quantum {n : Type*} [Fintype n]
    (A B C U : Density d) (hA : A.conjTranspose = A) (hB : B.conjTranspose = B)
    (first second : Slot) (h : first ≠ second) (initial : CReg → Nat → Bool) (a b : Bool)
    (W : Matrix d n ℂ) (ρ : Matrix n n ℂ) :
    (guard first U
      (branch A B C first second ⟨EncodingIsometry.encodeDensity W ρ, initial⟩ a b)).quantum =
      EncodingIsometry.encodeDensity ((if a then U else 1) *
        ((if b then C else 1) * (projHalf B b * (projHalf A a * W)))) ρ := by
  rw [guard, (branch_records A B C first second h _ a b).1]
  cases a <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, gate, Matrix.one_mul] <;>
    rw [branch_quantum A B C hA hB first second initial _ b W ρ] <;>
    simp [EncodingIsometry.encodeDensity, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem t_branch_quantum {D : Nat} {n : Type} [Fintype n]
    (A B C : Density (Fin D)) (W : Matrix (Fin D) n ℂ) (θ : ℝ)
    (hc : (Real.cos θ : ℂ) ≠ 0) (hs : (Real.sin θ : ℂ) ≠ 0)
    (hAh : A.conjTranspose = A) (hBh : B.conjTranspose = B)
    (hAA : A * A = 1) (hCC : C * C = 1)
    (hAB : A * B = -(B * A)) (hCA : C * A = A * C)
    (hT : B * W = ((Real.cos θ : ℂ) ^ 2 - (Real.sin θ : ℂ) ^ 2) • W +
      (2 * (Real.cos θ : ℂ) * (Real.sin θ : ℂ) * Complex.I) • (C * (A * W)))
    (first second : Slot) (h : first ≠ second) (initial : CReg → Nat → Bool) (a b : Bool)
    (ρ : Matrix n n ℂ) :
    (guard first (rotOf (2 * θ) C)
      (branch A B C first second ⟨EncodingIsometry.encodeDensity W ρ, initial⟩ a b)).quantum =
      (TInjectionAlgebra.branchAmplitude (Real.cos θ) (Real.sin θ) a b *
        star (TInjectionAlgebra.branchAmplitude (Real.cos θ) (Real.sin θ) a b)) •
      EncodingIsometry.encodeDensity (rotOf θ C * (projHalf B b * W)) ρ := by
  rw [corrected_branch_quantum A B C _ hAh hBh first second h initial a b W ρ,
    TInjectionAlgebra.corrected_branch_operator θ hc hs hAA hCC hAB hCA hT a b]
  simp [EncodingIsometry.encodeDensity, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]

theorem same_slot_loses_first (A B C : Density d) (slot : Slot) (s : State (Density d)) :
    (branch A B C slot slot s false true).records slot.1 slot.2 ≠ false := by
  simp [branch, gate, measuredState]

#verify_clean prefix_expansion
#verify_clean write_other
#verify_clean branch_records
#verify_clean corrected_expansion
#verify_clean branch_quantum
#verify_clean corrected_branch_quantum
#verify_clean t_branch_quantum
#verify_clean same_slot_loses_first

end FormalRV.Compile.ExternalInjectionBranches
