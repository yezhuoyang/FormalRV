import FormalRV.Compile.Code.ExactCodeEncoder

/-!
# Sparse computational-basis action of exact signed Paulis

A Pauli has one nonzero entry per column. This module computes that entry recursively: `single`, `action`
and `signed` give the destination and the full Gaussian phase for one site, a Pauli word and a signed
Pauli, with `single_entry`, `action_entry`, `signed_entry` and the injectivity of the destination map
(`signed_destination_injective`). This supports orbit checks without constructing or reducing dense physical
matrices.
-/

namespace FormalRV.Compile.ExactPauliAction

open FormalRV.Compile.ExactCodeEncoder
open FormalRV.Compile.SignedPauliMatrix
open FormalRV.Framework.PauliSem

local notation "GI" => GaussianInt

def flip (j : Fin 2) : Fin 2 := ⟨1 - j.val, by omega⟩

def single (p : FormalRV.BQCode.Pauli) (j : Fin 2) : Fin 2 × GI :=
  match p with
  | .I => (j, 1)
  | .X => (flip j, 1)
  | .Y => (flip j, if j = 0 then ⟨0, 1⟩ else -⟨0, 1⟩)
  | .Z => (j, if j = 0 then 1 else -1)

theorem single_entry (p : FormalRV.BQCode.Pauli) (i j : Fin 2) :
    exactPauli p i j = if i = (single p j).1 then (single p j).2 else 0 := by
  cases p <;> fin_cases i <;> fin_cases j <;> decide

theorem single_destination_injective (p : FormalRV.BQCode.Pauli) :
    Function.Injective (fun j ↦ (single p j).1) := by
  intro i j h
  cases p <;> fin_cases i <;> fin_cases j <;> simp_all [single, flip]

def action : (n : Nat) → (Nat → FormalRV.BQCode.Pauli) → Fin (2 ^ n) → Fin (2 ^ n) × GI
  | 0, _, j => (j, 1)
  | n + 1, f, j =>
      let split := finProdFinEquiv.symm j
      let high := action n (fun q ↦ f (q + 1)) split.1
      let low := single (f 0) split.2
      (finProdFinEquiv (high.1, low.1), high.2 * low.2)

set_option backward.isDefEq.respectTransparency false in
theorem action_entry (n : Nat) (f : Nat → FormalRV.BQCode.Pauli) (i j : Fin (2 ^ n)) :
    exactOps n f i j = if i = (action n f j).1 then (action n f j).2 else 0 := by
  induction n generalizing f with
  | zero => simp [exactOps, action, Matrix.one_apply]
  | succ n ih =>
      let high := action n (fun q ↦ f (q + 1)) (finProdFinEquiv.symm j).1
      let low := single (f 0) (finProdFinEquiv.symm j).2
      have heq : i = finProdFinEquiv (high.1, low.1) ↔
          (finProdFinEquiv.symm i).1 = high.1 ∧ (finProdFinEquiv.symm i).2 = low.1 := by
        constructor
        · intro h
          rw [h]
          simp
        · rintro ⟨ha, hb⟩
          apply finProdFinEquiv.symm.injective
          apply Prod.ext
          · simpa using! ha
          · simpa using! hb
      simp only [exactOps, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
        ih, single_entry]
      change (if (finProdFinEquiv.symm i).1 = high.1 then high.2 else 0) *
        (if (finProdFinEquiv.symm i).2 = low.1 then low.2 else 0) =
        if i = finProdFinEquiv (high.1, low.1) then high.2 * low.2 else 0
      simp only [heq]
      split <;> split <;> simp_all

theorem action_destination_injective (n : Nat) (f : Nat → FormalRV.BQCode.Pauli) :
    Function.Injective (fun j ↦ (action n f j).1) := by
  induction n generalizing f with
  | zero => exact fun _ _ h ↦ h
  | succ n ih =>
      intro i j h
      have hp := finProdFinEquiv.injective h
      apply finProdFinEquiv.symm.injective
      apply Prod.ext
      · have hh : (action n (fun q ↦ f (q + 1)) (finProdFinEquiv.symm i).1).1 =
            (action n (fun q ↦ f (q + 1)) (finProdFinEquiv.symm j).1).1 :=
          congrArg (fun pair : Fin (2 ^ n) × Fin 2 ↦ pair.1) hp
        exact ih (fun q ↦ f (q + 1)) hh
      · exact single_destination_injective (f 0)
          (congrArg (fun pair : Fin (2 ^ n) × Fin 2 ↦ pair.2) hp)

def signed (n : Nat) (p : PauliString) (j : Fin (2 ^ n)) : Fin (2 ^ n) × GI :=
  let r := action n (fun q ↦ pauliBQ (pauliAt p q)) j
  (r.1, exactPhase p.phase * r.2)

theorem signed_entry (n : Nat) (p : PauliString) (i j : Fin (2 ^ n)) :
    exactSigned n p i j = if i = (signed n p j).1 then (signed n p j).2 else 0 := by
  simp only [exactSigned, action_entry, signed]
  split <;> simp_all

theorem signed_destination_injective (n : Nat) (p : PauliString) :
    Function.Injective (fun j ↦ (signed n p j).1) :=
  action_destination_injective n _

#verify_clean single_entry
#verify_clean single_destination_injective
#verify_clean action_entry
#verify_clean action_destination_injective
#verify_clean signed_entry
#verify_clean signed_destination_injective

end FormalRV.Compile.ExactPauliAction
