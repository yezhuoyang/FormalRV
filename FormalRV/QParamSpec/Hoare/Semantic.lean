import FormalRV.QParamSpec.Hoare.Parsed
import FormalRV.QParamSpec.Hoare.Physical

/-!
# Parsed probability contracts on physical states

Positive absolute outcome bounds require normalized inputs. Support assertions alone also
hold on the zero matrix, so they cannot be the input domain of an absolute probability
contract. Both quantum and classical assertions below describe the current state, and
physical validity is preserved explicitly through the same run.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.ProgramAdapters.BaseComCPTP

/-- This adapter admits exact assertions only; the legacy interpreter ignores error fields. -/
def ExactAssertion (a : Option Assertion) : Prop :=
  ∃ assertion, a = some assertion ∧ assertion.err = none

/-- Quantum and classical parts of a parsed assertion, both evaluated on the current state. -/
noncomputable def StateAssertionHolds (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (a : Option Assertion) : Predicate dim := fun ρ ↦
  AssertionHolds de fuel c dim a ρ ∧
    match a with
    | some assertion => cregHolds de fuel c dim ρ assertion.creg
    | none => False

/-- Parsed state assertions and outcome bounds refer to one output state. -/
noncomputable def SemanticPost (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) : Predicate dim := fun ρ ↦
  StateAssertionHolds de fuel c dim b.ensures ρ ∧ specOutcomes b de fuel c dim ρ

/-- A parsed semantic contract, restricted to physical inputs and preserving their validity. -/
noncomputable def SemanticAt (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (C : BaseCom dim) : Prop :=
  ExactAssertion b.assumes ∧ ExactAssertion b.ensures ∧
    InvariantTriple ValidState (StateAssertionHolds de fuel c dim b.assumes) C
      (SemanticPost b de fuel c dim)

/-- Trace preservation supplies the invariant, positivity being preserved by every command; the
semantic proof still consumes a normalized input. -/
theorem semanticAt_of_trace {b : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx}
    {dim : Nat} {C : BaseCom dim} (htr : ∀ ρ, Matrix.trace (c_eval C ρ) = Matrix.trace ρ)
    (hpre : ExactAssertion b.assumes) (hpost : ExactAssertion b.ensures)
    (h : Triple (fun ρ ↦ ValidState ρ ∧ StateAssertionHolds de fuel c dim b.assumes ρ)
      C (SemanticPost b de fuel c dim)) : SemanticAt b de fuel c dim C :=
  ⟨hpre, hpost, fun ρ hp ↦
    ⟨⟨c_eval_psd_preserving C ρ hp.1.1, (htr ρ).trans hp.1.2⟩, h ρ hp⟩⟩

/-- Well-formedness supplies preservation; the semantic proof still consumes a normalized input. -/
theorem semanticAt_of_comOK {b : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx}
    {dim : Nat} {C : BaseCom dim} (hwell : ComOK C)
    (hpre : ExactAssertion b.assumes) (hpost : ExactAssertion b.ensures)
    (h : Triple (fun ρ ↦ ValidState ρ ∧ StateAssertionHolds de fuel c dim b.assumes ρ)
      C (SemanticPost b de fuel c dim)) : SemanticAt b de fuel c dim C :=
  semanticAt_of_trace (c_eval_trace_preserving hwell) hpre hpost h

/-- Projection retains physical and classical input conditions; it is not a universal BlockAt. -/
theorem SemanticAt.quantum {b : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx}
    {dim : Nat} {C : BaseCom dim} (h : SemanticAt b de fuel c dim C) :
    InvariantTriple ValidState (StateAssertionHolds de fuel c dim b.assumes) C
      (AssertionHolds de fuel c dim b.ensures) :=
  fun ρ hp ↦ ⟨(h.2.2 ρ hp).1, (h.2.2 ρ hp).2.1.1⟩

/-- Absolute outcome bounds retain the normalized input and output invariant. -/
theorem SemanticAt.outcomes {b : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx}
    {dim : Nat} {C : BaseCom dim} (h : SemanticAt b de fuel c dim C) :
    InvariantTriple ValidState (StateAssertionHolds de fuel c dim b.assumes) C
      (specOutcomes b de fuel c dim) :=
  fun ρ hp ↦ ⟨(h.2.2 ρ hp).1, (h.2.2 ρ hp).2.2⟩

end FormalRV.QParamSpec.Hoare
