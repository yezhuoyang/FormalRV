import FormalRV.Core.DensitySem

/-!
# Hoare rules for the existing density semantics

`{{ P }} C {{ Q }}` (`Triple P C Q`) quantifies over every matrix satisfying `P`. Preparation,
normalization, ancilla initialization, and record ownership are predicates supplied by the contract;
none is silently inserted by this judgment. `C` is the existing `BaseCom`, interpreted by `c_eval`.

The notation follows *Software Foundations* and is scoped to this namespace:

* `{{ P }} C {{ Q }}` is `Triple P C Q`;
* `P ->> Q` is `Entails P Q`: every state satisfying `P` satisfies `Q`;
* `C₁ ;; C₂` is `Com.useq C₁ C₂`;
* `for k < n do C` runs `C` for `k = 0, …, n - 1` in turn.

This module contains semantic rules only. Parsed assertions and existing cell/mixture proofs
are adapters in separate modules. In particular, a prepared-input spec does not imply a
universal local contract without a proof of the additional input cases. Tactics for these rules and
decorated programs are in `FormalRV/QParamSpec/Hoare/Tactics.lean`.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)

abbrev Predicate (dim : Nat) := DensityMat dim → Prop

/-- Every input satisfying `P` is sent to an output satisfying `Q`. -/
def Triple {dim : Nat} (P : Predicate dim) (C : BaseCom dim) (Q : Predicate dim) : Prop :=
  ∀ ρ, P ρ → Q (c_eval C ρ)

/-- Every state satisfying `P` satisfies `Q`. -/
def Entails {dim : Nat} (P Q : Predicate dim) : Prop := ∀ ρ, P ρ → Q ρ

/-! ## Notation -/

@[inherit_doc] scoped infixr:26 " ->> " => Entails

/-- `C₁ ;; C₂` runs `C₁`, then `C₂`. -/
scoped infixl:65 " ;; " => Com.useq

/-- `for k < n do C` runs `C` for `k = 0, …, n - 1` in turn. -/
scoped syntax:lead (name := forLt) "for " ident " < " term:max " do " term : term

scoped macro_rules
  | `(for $k:ident < $n do $c) =>
      `(List.foldl (fun acc $k ↦ Com.useq acc $c) Com.cskip (List.range $n))

/-- Print the bounded loop as it is written. -/
@[scoped app_unexpander List.foldl]
def unexpandForLt : Lean.PrettyPrinter.Unexpander
  | `($_ $f $skip:ident $l) =>
      match f, l with
      | `(fun $acc:ident $k:ident ↦ $acc':ident ;; $c), `(List.range $n) =>
          if acc.getId == acc'.getId && skip.getId.getString! == "cskip" then
            `(for $k:ident < $n do $c)
          else throw ()
      | _, _ => throw ()
  | _ => throw ()

@[inherit_doc] scoped notation:25 "{" "{ " P " }" "} " C:max " {" "{ " Q " }" "}" => Triple P C Q

namespace Entails

variable {dim : Nat} {P Q R : Predicate dim}

theorem refl (P : Predicate dim) : P ->> P := fun _ h ↦ h

theorem trans (h₁ : P ->> Q) (h₂ : Q ->> R) : P ->> R := fun ρ h ↦ h₂ ρ (h₁ ρ h)

end Entails

/-! ## Rules -/

namespace Triple

variable {dim : Nat} {P P' Q Q' R : Predicate dim} {C C₁ C₂ D : BaseCom dim}

theorem skip (P : Predicate dim) : {{ P }} Com.cskip {{ P }} := fun _ h ↦ h

theorem seq (h₁ : {{ P }} C₁ {{ Q }}) (h₂ : {{ Q }} C₂ {{ R }}) :
    {{ P }} (C₁ ;; C₂) {{ R }} := fun ρ h ↦ h₂ _ (h₁ ρ h)

theorem conseq (hpre : P' ->> P) (hpost : Q ->> Q')
    (h : {{ P }} C {{ Q }}) : {{ P' }} C {{ Q' }} := fun ρ hp ↦ hpost _ (h ρ (hpre ρ hp))

/-- Transport along equality of the existing semantics, without introducing an interpreter. -/
theorem of_eval_eq (heval : ∀ ρ, c_eval C ρ = c_eval D ρ) (h : {{ P }} D {{ Q }}) :
    {{ P }} C {{ Q }} := by
  intro ρ hp
  rw [heval]
  exact h ρ hp

/-- A state-action equation is a contract with an explicitly exact input predicate. -/
theorem exactState {ρ σ : DensityMat dim} (h : c_eval C ρ = σ) :
    {{ fun τ ↦ τ = ρ }} C {{ fun τ ↦ τ = σ }} := by
  intro τ hτ
  subst τ
  exact h

/-- Carry a preserved predicate alongside a triple. Locality can establish `hframe`. -/
theorem frame (h : {{ P }} C {{ Q }}) (hframe : {{ R }} C {{ R }}) :
    {{ fun ρ ↦ P ρ ∧ R ρ }} C {{ fun ρ ↦ Q ρ ∧ R ρ }} :=
  fun ρ hp ↦ ⟨h ρ hp.1, hframe ρ hp.2⟩

theorem existsPre {α : Sort*} {Ps : α → Predicate dim}
    (h : ∀ a, {{ Ps a }} C {{ Q }}) : {{ fun ρ ↦ ∃ a, Ps a ρ }} C {{ Q }} := by
  rintro ρ ⟨a, ha⟩
  exact h a ρ ha

theorem forallPost {α : Sort*} {Qs : α → Predicate dim}
    (h : ∀ a, {{ P }} C {{ Qs a }}) : {{ P }} C {{ fun ρ ↦ ∀ a, Qs a ρ }} :=
  fun ρ hp a ↦ h a ρ hp

/-- Bounded loop invariant. The step obligation is required only for iterations executed. -/
theorem range (cell : Nat → BaseCom dim) (I : Nat → Predicate dim) (n : Nat)
    (hstep : ∀ k, k < n → {{ I k }} (cell k) {{ I (k + 1) }}) :
    {{ I 0 }} (for k < n do cell k) {{ I n }} := by
  induction n with
  | zero => exact skip (I 0)
  | succ n ih =>
      rw [List.range_succ, List.foldl_append]
      exact seq (ih (fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk)))
        (hstep n (Nat.lt_succ_self n))

/-- A symbolic lower endpoint is kept in the invariant, not expanded into individual trips. -/
theorem forRange (cell : Nat → BaseCom dim) (I : Nat → Predicate dim) (lo n : Nat)
    (hstep : ∀ k, k < n → {{ I (lo + k) }} (cell (lo + k)) {{ I (lo + (k + 1)) }}) :
    {{ I lo }} (for k < n do cell (lo + k)) {{ I (lo + n) }} := by
  simpa only [Nat.add_zero] using! range (fun k ↦ cell (lo + k)) (fun k ↦ I (lo + k)) n hstep

/-- The loop rule with entry and exit: the invariant holds on entry, every executed iteration keeps
it, and after `n` iterations it gives the postcondition. -/
theorem loop (cell : Nat → BaseCom dim) (I : Nat → Predicate dim) (n : Nat)
    (init : P ->> I 0) (step : ∀ k, k < n → {{ I k }} (cell k) {{ I (k + 1) }})
    (exit : I n ->> Q) : {{ P }} (for k < n do cell k) {{ Q }} :=
  conseq init exit (range cell I n step)

end Triple

/-- A state invariant is part of both sides, so sequence cannot drop physical validity. -/
def InvariantTriple {dim : Nat} (valid P : Predicate dim) (C : BaseCom dim)
    (Q : Predicate dim) : Prop :=
  {{ fun ρ ↦ valid ρ ∧ P ρ }} C {{ fun ρ ↦ valid ρ ∧ Q ρ }}

theorem InvariantTriple.seq {dim : Nat} {valid P Q R : Predicate dim}
    {C₁ C₂ : BaseCom dim} (h₁ : InvariantTriple valid P C₁ Q)
    (h₂ : InvariantTriple valid Q C₂ R) : InvariantTriple valid P (C₁ ;; C₂) R :=
  Triple.seq h₁ h₂

end FormalRV.QParamSpec.Hoare
