import FormalRV.QParamSpec.Hoare

/-!
# Approximate triples

`{{ P }} C {{ Q }} within[d] ε` says that from every state satisfying `P` the command `C` ends
within `ε`, in the distance `d`, of a state satisfying `Q`. It is not a second judgment: it is the
triple `{{ P }} C {{ Near d ε Q }}`, whose postcondition `Near d ε Q` holds of the states within `ε`
of `Q`, so every rule of `Triple` applies to it.

A distance is a `Closeness`: a relation "within `ε`" that is reflexive at `0`, grows with `ε` and
obeys the triangle inequality. The rules here are the ones that count the error:

* an exact triple holds within `0` (`Triple.exact_within`), and a larger budget is weaker
  (`Triple.within_mono`);
* a command that does not move states apart (`Contracts d C`) carries an input error to its output
  (`Triple.near_pre`), so a sequence adds the budgets of its parts (`Triple.seq_within`);
* a bounded loop whose every iteration is within `ε` is within `n * ε` (`Triple.range_within`).

The tactics `hoare_within_seq M, ε₁, ε₂` and `hoare_within_loop I, ε` apply the last two rules.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)

/-- A distance between states, given by its balls: `rel ε ρ σ` reads "`ρ` is within `ε` of `σ`". -/
structure Closeness (dim : Nat) where
  /-- `rel ε ρ σ`: the state `ρ` is within `ε` of the state `σ`. -/
  rel : ℝ → DensityMat dim → DensityMat dim → Prop
  /-- A state is within `0` of itself. -/
  refl : ∀ ρ, rel 0 ρ ρ
  /-- A larger budget relates more states. -/
  mono : ∀ {ε ε' : ℝ} {ρ σ : DensityMat dim}, ε ≤ ε' → rel ε ρ σ → rel ε' ρ σ
  /-- The triangle inequality. -/
  triangle : ∀ {ε₁ ε₂ : ℝ} {ρ σ τ : DensityMat dim}, rel ε₁ ρ σ → rel ε₂ σ τ → rel (ε₁ + ε₂) ρ τ

variable {dim : Nat}

/-- The states within `ε` of a state satisfying `Q`. -/
def Near (d : Closeness dim) (ε : ℝ) (Q : Predicate dim) : Predicate dim :=
  fun ρ ↦ ∃ σ, Q σ ∧ d.rel ε ρ σ

/-- `{{ P }} C {{ Q }} within[d] ε`: from every state satisfying `P`, the command `C` ends within
`ε`, in the distance `d`, of a state satisfying `Q`. It unfolds to `{{ P }} C {{ Near d ε Q }}`. -/
scoped syntax:25 (name := tripleWithin)
  "{" "{ " term " }" "} " hoareCom " {" "{ " term " }" "} " &"within" "[" term "] " term:max : term

scoped macro_rules
  | `({{ $P }} $c {{ $Q }} within[$d] $ε) => `(Triple $P com{ $c } (Near $d $ε $Q))

/-- Print a triple whose postcondition is a `Near` as it is written. -/
@[scoped app_unexpander Triple]
def unexpandTripleWithin : Lean.PrettyPrinter.Unexpander
  | `($_ $P $C $post) =>
      match post with
      | `($n:ident $d $ε $Q) =>
          if n.getId.getString! == "Near" then do
            `({{ $P }} $(← comOfPrinted C) {{ $Q }} within[$d] $ε)
          else throw ()
      | _ => throw ()
  | _ => throw ()

namespace Near

variable {d : Closeness dim} {ε ε' ε₁ ε₂ : ℝ} {Q Q' : Predicate dim}

/-- A state satisfying `Q` is within `0` of `Q`. -/
theorem exact (d : Closeness dim) (Q : Predicate dim) : Q ->> Near d 0 Q :=
  fun ρ h ↦ ⟨ρ, h, d.refl ρ⟩

/-- A larger budget holds of more states. -/
theorem mono (h : ε ≤ ε') : Near d ε Q ->> Near d ε' Q :=
  fun _ ⟨σ, hσ, hc⟩ ↦ ⟨σ, hσ, d.mono h hc⟩

/-- A weaker predicate holds of more states. -/
theorem entails (h : Q ->> Q') : Near d ε Q ->> Near d ε Q' :=
  fun _ ⟨σ, hσ, hc⟩ ↦ ⟨σ, h σ hσ, hc⟩

/-- Budgets add: a state within `ε₁` of one within `ε₂` of `Q` is within `ε₁ + ε₂` of `Q`. -/
theorem add : Near d ε₁ (Near d ε₂ Q) ->> Near d (ε₁ + ε₂) Q :=
  fun _ ⟨_, ⟨τ, hτ, h₂⟩, h₁⟩ ↦ ⟨τ, hτ, d.triangle h₁ h₂⟩

end Near

/-- The command `C` does not move two states apart in the distance `d`. -/
def Contracts (d : Closeness dim) (C : BaseCom dim) : Prop :=
  ∀ (ε : ℝ) (ρ σ : DensityMat dim), d.rel ε ρ σ → d.rel ε (c_eval C ρ) (c_eval C σ)

namespace Contracts

variable {d : Closeness dim} {C₁ C₂ : BaseCom dim}

/-- Doing nothing moves no states apart. -/
theorem skip (d : Closeness dim) : Contracts d (com{ skip } : BaseCom dim) := fun _ _ _ h ↦ h

/-- A sequence of two contracting commands contracts. -/
theorem seq (h₁ : Contracts d C₁) (h₂ : Contracts d C₂) : Contracts d com{ C₁ ;; C₂ } :=
  fun ε ρ σ h ↦ h₂ ε _ _ (h₁ ε ρ σ h)

/-- A bounded loop of contracting commands contracts. -/
theorem range (cell : Nat → BaseCom dim) (n : Nat) (h : ∀ k, k < n → Contracts d (cell k)) :
    Contracts d com{ for k < n do cell k end } := by
  induction n with
  | zero => exact skip d
  | succ n ih =>
      rw [List.range_succ, List.foldl_append]
      exact seq (ih fun k hk ↦ h k (Nat.lt_succ_of_lt hk)) (h n (Nat.lt_succ_self n))

end Contracts

namespace Triple

variable {d : Closeness dim} {ε ε' ε₁ ε₂ : ℝ} {P P' Q Q' R : Predicate dim}
  {C C₁ C₂ : BaseCom dim}

/-- An exact triple holds within `0`. -/
theorem exact_within (d : Closeness dim) (h : {{ P }} C {{ Q }}) : {{ P }} C {{ Q }} within[d] 0 :=
  conseq (Entails.refl _) (Near.exact d Q) h

/-- A triple within `ε` holds within every larger budget. -/
theorem within_mono (hε : ε ≤ ε') (h : {{ P }} C {{ Q }} within[d] ε) :
    {{ P }} C {{ Q }} within[d] ε' :=
  conseq (Entails.refl _) (Near.mono hε) h

/-- The rule of consequence for an approximate triple. -/
theorem within_conseq (hpre : P' ->> P) (hpost : Q ->> Q') (h : {{ P }} C {{ Q }} within[d] ε) :
    {{ P' }} C {{ Q' }} within[d] ε :=
  conseq hpre (Near.entails hpost) h

/-- A contracting command started within `ε₁` of its precondition ends within `ε₁ + ε₂` of its
postcondition. -/
theorem near_pre (hc : Contracts d C) (h : {{ Q }} C {{ R }} within[d] ε₂) :
    {{ Near d ε₁ Q }} C {{ R }} within[d] (ε₁ + ε₂) := by
  rintro ρ ⟨σ, hσ, hclose⟩
  obtain ⟨τ, hτ, h₂⟩ := h σ hσ
  exact ⟨τ, hτ, d.triangle (hc _ _ _ hclose) h₂⟩

/-- A sequence adds the budgets of its two commands. -/
theorem seq_within (h₁ : {{ P }} C₁ {{ Q }} within[d] ε₁) (hc : Contracts d C₂)
    (h₂ : {{ Q }} C₂ {{ R }} within[d] ε₂) : {{ P }} C₁ ;; C₂ {{ R }} within[d] (ε₁ + ε₂) :=
  seq h₁ (near_pre hc h₂)

/-- A bounded loop whose every iteration is within `ε` is within `n * ε`. -/
theorem range_within (cell : Nat → BaseCom dim) (I : Nat → Predicate dim) (n : Nat) (ε : ℝ)
    (hc : ∀ k, k < n → Contracts d (cell k))
    (hstep : ∀ k, k < n → {{ I k }} cell k {{ I (k + 1) }} within[d] ε) :
    {{ I 0 }} for k < n do cell k end {{ I n }} within[d] (n * ε) := by
  induction n with
  | zero =>
      have e : ((0 : ℕ) : ℝ) * ε = 0 := by simp
      rw [e]
      exact exact_within d (skip (I 0))
  | succ n ih =>
      have e : ((n + 1 : ℕ) : ℝ) * ε = n * ε + ε := by push_cast; ring
      rw [e, List.range_succ, List.foldl_append]
      exact seq_within (ih (fun k hk ↦ hc k (Nat.lt_succ_of_lt hk))
        (fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk))) (hc n (Nat.lt_succ_self n))
        (hstep n (Nat.lt_succ_self n))

end Triple

/-- `hoare_within_seq M, ε₁, ε₂` splits a sequence within `ε₁ + ε₂` at the assertion `M`: the first
command within `ε₁`, the second within `ε₂`. The goals are `first`, `contracts`, that the second
command moves no states apart, and `second`. -/
macro "hoare_within_seq " M:term ", " ε₁:term ", " ε₂:term : tactic =>
  `(tactic| refine Triple.seq_within (Q := $M) (ε₁ := $ε₁) (ε₂ := $ε₂) ?first ?contracts ?second)

/-- `hoare_within_loop I, ε` proves `{{ I 0 }} for k < n do C end {{ I n }} within[d] (n * ε)` from
the invariant `I`. The goals are `contracts`, that every iteration moves no states apart, and
`step`, that every iteration keeps the invariant within `ε`. -/
macro "hoare_within_loop " I:term ", " ε:term : tactic =>
  `(tactic| refine Triple.range_within _ $I _ $ε ?contracts ?step)

end FormalRV.QParamSpec.Hoare
