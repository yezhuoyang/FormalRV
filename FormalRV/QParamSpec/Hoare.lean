import FormalRV.Core.DensitySem

/-!
# Hoare rules for the existing density semantics

`{{ P }} C {{ Q }}` (`Triple P C Q`) quantifies over every matrix satisfying `P`. Preparation,
normalization, ancilla initialization, and record ownership are predicates supplied by the contract;
none is silently inserted by this judgment. `C` is the existing `BaseCom`, interpreted by `c_eval`.

The notation follows *Software Foundations* and is scoped to this namespace:

* `{{ P }} C {{ Q }}` is `Triple P C Q`;
* `P ->> Q` is `Entails P Q`: every state satisfying `P` satisfies `Q`.

A command is written in the notation of the section *Commands*, one form for each constructor of
`Com`:

* `skip` is `Com.cskip`;
* `C₁ ;; C₂` is `Com.useq C₁ C₂`;
* a gate such as `H q` is `Com.embedU (H q)`;
* `if measure q then C₁ else C₀ end` is `Com.meas q C₁ C₀`: it measures wire `q` and runs `C₁` on
  outcome 1, `C₀` on outcome 0;
* `for k < n do C end` runs `C` for `k = 0, …, n - 1` in turn.

A triple takes a command in this notation, and `com{ C }` is the command as a term. There is one
rule for each form: `Triple.skip`, `Triple.seq`, `Triple.gate`, `Triple.meas` and `Triple.range`.

This module contains semantic rules only. Parsed assertions and existing cell/mixture proofs
are adapters in separate modules. In particular, a prepared-input spec does not imply a
universal local contract without a proof of the additional input cases. Tactics for these rules and
decorated programs are in `FormalRV/QParamSpec/Hoare/Tactics.lean`.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Framework.BaseUCom (proj)
open Matrix

abbrev Predicate (dim : Nat) := DensityMat dim → Prop

/-- Every input satisfying `P` is sent to an output satisfying `Q`. -/
def Triple {dim : Nat} (P : Predicate dim) (C : BaseCom dim) (Q : Predicate dim) : Prop :=
  ∀ ρ, P ρ → Q (c_eval C ρ)

/-- Every state satisfying `P` satisfies `Q`. -/
def Entails {dim : Nat} (P Q : Predicate dim) : Prop := ∀ ρ, P ρ → Q ρ

@[inherit_doc] scoped infixr:26 " ->> " => Entails

/-! ## Commands -/

/-- A Lean term in the place of a command: an atom or an application. It ends before a `{`, so
that the postcondition of a triple can follow it; a term with a brace goes in parentheses. -/
def comTerm : Lean.Parser.Parser :=
  Lean.Parser.withForbidden "{" (Lean.Parser.termParser Lean.Parser.leadPrec)

/-- A command of the density semantics. -/
declare_syntax_cat hoareCom (behavior := both)

/-- `skip` does nothing. -/
scoped syntax (name := comSkip) "skip" : hoareCom

/-- `C₁ ;; C₂` runs `C₁`, then `C₂`. -/
scoped syntax:65 (name := comSeq) hoareCom:65 " ;; " hoareCom:66 : hoareCom

/-- `if measure q then C₁ else C₀ end` measures wire `q` and runs `C₁` on outcome 1, `C₀` on
outcome 0. -/
scoped syntax (name := comMeas)
  "if " &"measure " term:max " then " hoareCom " else " hoareCom " end" : hoareCom

/-- `for k < n do C end` runs `C` for `k = 0, …, n - 1` in turn. -/
scoped syntax (name := comFor) "for " ident " < " term:max " do " hoareCom " end" : hoareCom

/-- A command in parentheses. -/
scoped syntax (name := comParen) "(" hoareCom ")" : hoareCom

/-- A gate, which is embedded as a command, or a Lean term that denotes a command. -/
scoped syntax (name := comOfTerm) (priority := low) comTerm : hoareCom

/-- `com{ C }` is the command `C` as a term of type `BaseCom dim`. -/
scoped syntax:max (name := comQuot) "com{ " hoareCom " }" : term

scoped macro_rules
  | `(com{ skip }) => `(Com.cskip)
  | `(com{ $c₁ ;; $c₂ }) => `(Com.useq com{ $c₁ } com{ $c₂ })
  | `(com{ if measure $q then $c₁ else $c₀ end }) => `(Com.meas $q com{ $c₁ } com{ $c₀ })
  | `(com{ for $k:ident < $n do $c end }) =>
      `(List.foldl (fun acc $k ↦ Com.useq acc com{ $c }) Com.cskip (List.range $n))
  | `(com{ ($c) }) => `(com{ $c })

open Lean Elab Term Meta in
/-- A term in the place of a command is elaborated without an expected type: a unitary circuit is
embedded by `Com.embedU`, and any other term has to be a command. -/
scoped elab_rules : term <= expected
  | `(com{ $t:term }) => do
    let e ← elabTerm t none
    let type ← whnfR (← instantiateMVars (← inferType e))
    if type.isAppOf ``UCom then
      mkAppM ``Com.embedU #[e]
    else
      Term.ensureHasType (some expected) e

/-- `{{ P }} C {{ Q }}`: the command `C` sends every state satisfying `P` to a state satisfying
`Q`. -/
scoped syntax:25 (name := tripleNotation)
  "{" "{ " term " }" "} " hoareCom " {" "{ " term " }" "}" : term

scoped macro_rules
  | `({{ $P }} $c {{ $Q }}) => `(Triple $P com{ $c } $Q)

/-! ### Printing -/

open Lean PrettyPrinter Parenthesizer in
/-- Parentheses are put around a command where its precedence asks for them. -/
@[category_parenthesizer hoareCom]
def hoareCom.parenthesizer : CategoryParenthesizer | prec => do
  maybeParenthesize `hoareCom false (fun stx ↦ Unhygienic.run `(hoareCom| ($(⟨stx⟩)))) prec <|
    parenthesizeCategoryCore `hoareCom prec

/-- Whether a printed term shows a brace outside parentheses. -/
partial def showsBrace : Lean.Syntax → Bool
  | .atom _ "{" => true
  | .node _ kind args =>
      kind != ``Lean.Parser.Term.paren && kind != ``Lean.Parser.Term.tuple &&
        kind != ``Lean.Parser.Term.typeAscription && args.any showsBrace
  | _ => false

open Lean PrettyPrinter in
/-- The command that a printed term stands for: the body of `com{ C }`, or the term itself, in
parentheses when it shows a brace. -/
def comOfPrinted : Term → UnexpandM (TSyntax `hoareCom)
  | `(com{ $c }) => pure c
  | t => do
      if showsBrace t then
        let t ← `(($t))
        `(hoareCom| $t:term)
      else
        `(hoareCom| $t:term)

open Lean PrettyPrinter in
/-- Print `Com.cskip` as `skip`. -/
@[scoped app_unexpander Com.cskip]
def unexpandSkip : Unexpander
  | `($_) => `(com{ skip })

open Lean PrettyPrinter in
/-- Print `Com.embedU u` as the gate `u`. -/
@[scoped app_unexpander Com.embedU]
def unexpandEmbed : Unexpander
  | `($_ $u) => `(com{ $u:term })
  | _ => throw ()

open Lean PrettyPrinter in
/-- Print `Com.useq C₁ C₂` as `C₁ ;; C₂`. -/
@[scoped app_unexpander Com.useq]
def unexpandSeq : Unexpander
  | `($_ $c₁ $c₂) => do `(com{ $(← comOfPrinted c₁) ;; $(← comOfPrinted c₂) })
  | _ => throw ()

open Lean PrettyPrinter in
/-- Print `Com.meas q C₁ C₀` as `if measure q then C₁ else C₀ end`. -/
@[scoped app_unexpander Com.meas]
def unexpandMeas : Unexpander
  | `($_ $q $c₁ $c₀) => do
      `(com{ if measure $q then $(← comOfPrinted c₁) else $(← comOfPrinted c₀) end })
  | _ => throw ()

open Lean PrettyPrinter in
/-- Print the bounded loop as it is written. -/
@[scoped app_unexpander List.foldl]
def unexpandFor : Unexpander
  | `($_ $f $init $l) =>
      match f, init, l with
      | `(fun $acc:ident $k:ident ↦ com{ $acc':ident ;; $c }), `(com{ skip }), `(List.range $n) =>
          if acc.getId == acc'.getId then `(com{ for $k:ident < $n do $c end }) else throw ()
      | _, _, _ => throw ()
  | _ => throw ()

open Lean PrettyPrinter in
/-- Print a triple as it is written. -/
@[scoped app_unexpander Triple]
def unexpandTriple : Unexpander
  | `($_ $P $C $Q) => do `({{ $P }} $(← comOfPrinted C) {{ $Q }})
  | _ => throw ()

namespace Entails

variable {dim : Nat} {P Q R : Predicate dim}

theorem refl (P : Predicate dim) : P ->> P := fun _ h ↦ h

theorem trans (h₁ : P ->> Q) (h₂ : Q ->> R) : P ->> R := fun ρ h ↦ h₂ ρ (h₁ ρ h)

end Entails

/-! ## Rules -/

namespace Triple

variable {dim : Nat} {P P' P₀ P₁ Q Q' Q₀ Q₁ R : Predicate dim} {C C₀ C₁ C₂ D : BaseCom dim}

theorem skip (P : Predicate dim) : {{ P }} skip {{ P }} := fun _ h ↦ h

theorem seq (h₁ : {{ P }} C₁ {{ Q }}) (h₂ : {{ Q }} C₂ {{ R }}) :
    {{ P }} C₁ ;; C₂ {{ R }} := fun ρ h ↦ h₂ _ (h₁ ρ h)

/-- The gate rule, read backward as the assignment rule of Hoare logic: `Q` holds after the gate
when it holds, before it, of the state the gate produces. -/
theorem gate (u : BaseUCom dim) (Q : Predicate dim) :
    {{ fun ρ ↦ Q (uc_eval u * ρ * (uc_eval u)ᴴ) }} u {{ Q }} := fun _ h ↦ h

/-- The measurement rule. The branch of outcome 1 runs on the state projected on 1 and the branch
of outcome 0 on the state projected on 0, neither normalised; the postcondition is asked of the sum
of the two results. -/
theorem meas (q : Nat) (h₁ : {{ P₁ }} C₁ {{ Q₁ }}) (h₀ : {{ P₀ }} C₀ {{ Q₀ }})
    (hpre : ∀ ρ, P ρ → P₁ (proj q dim true * ρ * (proj q dim true)ᴴ) ∧
      P₀ (proj q dim false * ρ * (proj q dim false)ᴴ))
    (hpost : ∀ σ₁ σ₀, Q₁ σ₁ → Q₀ σ₀ → Q (σ₁ + σ₀)) :
    {{ P }} if measure q then C₁ else C₀ end {{ Q }} := fun ρ hp ↦
  hpost _ _ (h₁ _ (hpre ρ hp).1) (h₀ _ (hpre ρ hp).2)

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
    (hstep : ∀ k, k < n → {{ I k }} cell k {{ I (k + 1) }}) :
    {{ I 0 }} for k < n do cell k end {{ I n }} := by
  induction n with
  | zero => exact skip (I 0)
  | succ n ih =>
      rw [List.range_succ, List.foldl_append]
      exact seq (ih (fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk)))
        (hstep n (Nat.lt_succ_self n))

/-- A symbolic lower endpoint is kept in the invariant, not expanded into individual trips. -/
theorem forRange (cell : Nat → BaseCom dim) (I : Nat → Predicate dim) (lo n : Nat)
    (hstep : ∀ k, k < n → {{ I (lo + k) }} cell (lo + k) {{ I (lo + (k + 1)) }}) :
    {{ I lo }} for k < n do cell (lo + k) end {{ I (lo + n) }} := by
  simpa only [Nat.add_zero] using! range (fun k ↦ cell (lo + k)) (fun k ↦ I (lo + k)) n hstep

/-- The loop rule with entry and exit: the invariant holds on entry, every executed iteration keeps
it, and after `n` iterations it gives the postcondition. -/
theorem loop (cell : Nat → BaseCom dim) (I : Nat → Predicate dim) (n : Nat)
    (init : P ->> I 0) (step : ∀ k, k < n → {{ I k }} cell k {{ I (k + 1) }})
    (exit : I n ->> Q) : {{ P }} for k < n do cell k end {{ Q }} :=
  conseq init exit (range cell I n step)

end Triple

/-- A state invariant is part of both sides, so sequence cannot drop physical validity. -/
def InvariantTriple {dim : Nat} (valid P : Predicate dim) (C : BaseCom dim)
    (Q : Predicate dim) : Prop :=
  Triple (fun ρ ↦ valid ρ ∧ P ρ) C (fun ρ ↦ valid ρ ∧ Q ρ)

theorem InvariantTriple.seq {dim : Nat} {valid P Q R : Predicate dim}
    {C₁ C₂ : BaseCom dim} (h₁ : InvariantTriple valid P C₁ Q)
    (h₂ : InvariantTriple valid Q C₂ R) : InvariantTriple valid P com{ C₁ ;; C₂ } R :=
  Triple.seq h₁ h₂

end FormalRV.QParamSpec.Hoare
