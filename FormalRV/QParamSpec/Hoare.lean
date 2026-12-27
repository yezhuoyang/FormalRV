import FormalRV.Core.DensitySem

/-!
# Hoare rules for the existing density semantics

`Triple P C Q` quantifies over every matrix satisfying `P`. Preparation, normalization,
ancilla initialization, and record ownership are predicates supplied by the contract; none
is silently inserted by this judgment. `C` is the existing `BaseCom`, interpreted by `c_eval`.

This module contains semantic rules only. Parsed assertions and existing cell/mixture proofs
are adapters in separate modules. In particular, a prepared-input spec does not imply a
universal local contract without a proof of the additional input cases.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)

abbrev Predicate (dim : Nat) := DensityMat dim → Prop

/-- Every input satisfying `P` is sent to an output satisfying `Q`. -/
def Triple {dim : Nat} (P : Predicate dim) (C : BaseCom dim) (Q : Predicate dim) : Prop :=
  ∀ ρ, P ρ → Q (c_eval C ρ)

namespace Triple

variable {dim : Nat} {P P' Q Q' R : Predicate dim} {C C₁ C₂ D : BaseCom dim}

theorem skip (P : Predicate dim) : Triple P Com.cskip P := fun _ h ↦ h

theorem seq (h₁ : Triple P C₁ Q) (h₂ : Triple Q C₂ R) :
    Triple P (Com.useq C₁ C₂) R := fun ρ h ↦ h₂ _ (h₁ ρ h)

theorem conseq (hpre : ∀ ρ, P' ρ → P ρ) (hpost : ∀ ρ, Q ρ → Q' ρ)
    (h : Triple P C Q) : Triple P' C Q' := fun ρ hp ↦ hpost _ (h ρ (hpre ρ hp))

/-- Transport along equality of the existing semantics, without introducing an interpreter. -/
theorem of_eval_eq (heval : ∀ ρ, c_eval C ρ = c_eval D ρ) (h : Triple P D Q) :
    Triple P C Q := by
  intro ρ hp
  rw [heval]
  exact h ρ hp

/-- A state-action equation is a contract with an explicitly exact input predicate. -/
theorem exactState {ρ σ : DensityMat dim} (h : c_eval C ρ = σ) :
    Triple (fun τ ↦ τ = ρ) C (fun τ ↦ τ = σ) := by
  intro τ hτ
  subst τ
  exact h

/-- Carry a preserved predicate alongside a triple. Locality can establish `hframe`. -/
theorem frame (h : Triple P C Q) (hframe : Triple R C R) :
    Triple (fun ρ ↦ P ρ ∧ R ρ) C (fun ρ ↦ Q ρ ∧ R ρ) :=
  fun ρ hp ↦ ⟨h ρ hp.1, hframe ρ hp.2⟩

theorem existsPre {α : Sort*} {Ps : α → Predicate dim}
    (h : ∀ a, Triple (Ps a) C Q) : Triple (fun ρ ↦ ∃ a, Ps a ρ) C Q := by
  rintro ρ ⟨a, ha⟩
  exact h a ρ ha

theorem forallPost {α : Sort*} {Qs : α → Predicate dim}
    (h : ∀ a, Triple P C (Qs a)) : Triple P C (fun ρ ↦ ∀ a, Qs a ρ) :=
  fun ρ hp a ↦ h a ρ hp

/-- Bounded loop invariant. The step obligation is required only for iterations executed. -/
theorem range (cell : Nat → BaseCom dim) (I : Nat → Predicate dim) (n : Nat)
    (hstep : ∀ k, k < n → Triple (I k) (cell k) (I (k + 1))) :
    Triple (I 0)
      ((List.range n).foldl (fun acc k ↦ Com.useq acc (cell k)) Com.cskip) (I n) := by
  induction n with
  | zero => exact skip (I 0)
  | succ n ih =>
      rw [List.range_succ, List.foldl_append]
      exact seq (ih (fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk)))
        (hstep n (Nat.lt_succ_self n))

/-- A symbolic lower endpoint is kept in the invariant, not expanded into individual trips. -/
theorem forRange (cell : Nat → BaseCom dim) (I : Nat → Predicate dim) (lo n : Nat)
    (hstep : ∀ k, k < n → Triple (I (lo + k)) (cell (lo + k)) (I (lo + (k + 1)))) :
    Triple (I lo)
      ((List.range n).foldl (fun acc k ↦ Com.useq acc (cell (lo + k))) Com.cskip)
      (I (lo + n)) := by
  simpa only [Nat.add_zero] using! range (fun k ↦ cell (lo + k)) (fun k ↦ I (lo + k)) n hstep

end Triple

/-- A state invariant is part of both sides, so sequence cannot drop physical validity. -/
def InvariantTriple {dim : Nat} (valid P : Predicate dim) (C : BaseCom dim)
    (Q : Predicate dim) : Prop :=
  Triple (fun ρ ↦ valid ρ ∧ P ρ) C (fun ρ ↦ valid ρ ∧ Q ρ)

theorem InvariantTriple.seq {dim : Nat} {valid P Q R : Predicate dim}
    {C₁ C₂ : BaseCom dim} (h₁ : InvariantTriple valid P C₁ Q)
    (h₂ : InvariantTriple valid Q C₂ R) : InvariantTriple valid P (Com.useq C₁ C₂) R :=
  Triple.seq h₁ h₂

end FormalRV.QParamSpec.Hoare
