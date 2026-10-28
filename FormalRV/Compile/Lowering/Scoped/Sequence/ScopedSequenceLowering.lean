import FormalRV.Compile.Lowering.Scoped.Leaf.ScopedLeafEmission

/-!
# Scoped local sequence walk

The scoped local sequence walk carries generated bindings and resource positions into each following leaf.
This module defines its `State`, `Output`, the derivation `Lowered` and the executable `lower`, with the
structural facts `Lowered.allocated`, `Lowered.ordered`, `Lowered.ports`, `Lowered.ledger` and
`Lowered.records`. Its receipt is built by the executable compiler, never supplied by a caller. The
surrounding retained loop and call rules remain separate dispatch obligations.
-/

namespace FormalRV.Compile.ScopedSequenceLowering

open FormalRV.QParamPPM FormalRV.QParamQEC.Syntax
open TranslationValidation (Environment)
open LocalLowering (Config)

structure State where
  bindings : ScopedAllocationContext.State := {}
  position : LocalLowering.State := {}

structure Output where
  after : State
  instructions : List Prog

def returned (depth : Nat) (leaf : ScopedLeafEmission.Result cfg bindings position source) :
    Output :=
  ⟨⟨leaf.bindings depth, leaf.after⟩, leaf.instructions⟩

inductive Lowered (cfg : Config) (depth : Nat) : State → QParamPPMAST → Output → Type where
  | nop (before) : Lowered cfg depth before .nop ⟨before, []⟩
  | leaf {before source}
      (result : ScopedLeafEmission.Result cfg before.bindings before.position source) :
      Lowered cfg depth before source (returned depth result)
  | seq {before first second left right}
      (a : Lowered cfg depth before first left)
      (b : Lowered cfg depth left.after second right) :
      Lowered cfg depth before (.app first second)
        ⟨right.after, left.instructions ++ right.instructions⟩

def lower (cfg : Config) (depth : Nat) (before : State) (source : QParamPPMAST) :
    Except Unit (Σ output : Output, Lowered cfg depth before source output) :=
  match source with
  | .nop => .ok ⟨_, .nop before⟩
  | .app first second => do
      let left ← lower cfg depth before first
      let right ← lower cfg depth left.1.after second
      return ⟨_, .seq left.2 right.2⟩
  | source => do
      let result ← ScopedLeafEmission.lower cfg before.bindings before.position source
      return ⟨_, .leaf result⟩

theorem Lowered.allocated (d : Lowered cfg depth before source output)
    (valid : ScopedAllocationContext.Allocated env above depth before.bindings) :
    ScopedAllocationContext.Allocated env above depth output.after.bindings := by
  induction d with
  | nop => exact valid
  | leaf result => exact result.allocated valid
  | seq a b ia ib => exact ib (ia valid)

theorem Lowered.ordered (d : Lowered cfg depth before source output) (env : Environment) :
    env.eval before.bindings.next ≤ env.eval output.after.bindings.next := by
  induction d with
  | nop => exact le_rfl
  | leaf result => exact result.ordered env
  | seq a b ia ib => exact ia.trans ib

theorem Lowered.ports (d : Lowered cfg depth before source output) :
    ∃ newer, output.after.bindings.ports = newer ++ before.bindings.ports := by
  induction d with
  | nop => exact ⟨[], rfl⟩
  | leaf result => exact ⟨_, rfl⟩
  | seq a b ia ib =>
      obtain ⟨left, leftShape⟩ := ia
      obtain ⟨right, rightShape⟩ := ib
      exact ⟨right ++ left, by simp only [rightShape, leftShape, List.append_assoc]⟩

theorem Lowered.ledger (d : Lowered cfg depth before source output) :
    ∃ newer, output.after.bindings.ledger = newer ++ before.bindings.ledger := by
  induction d with
  | nop => exact ⟨[], rfl⟩
  | leaf result => exact ⟨[_], rfl⟩
  | seq a b ia ib =>
      obtain ⟨left, leftShape⟩ := ia
      obtain ⟨right, rightShape⟩ := ib
      exact ⟨right ++ left, by simp only [rightShape, leftShape, List.append_assoc]⟩

theorem Lowered.records (d : Lowered cfg depth before source output) :
    ∃ newer, output.after.bindings.records = newer ++ before.bindings.records := by
  induction d with
  | nop => exact ⟨[], rfl⟩
  | leaf result => exact ⟨_, rfl⟩
  | seq a b ia ib =>
      obtain ⟨left, leftShape⟩ := ia
      obtain ⟨right, rightShape⟩ := ib
      exact ⟨right ++ left, by simp only [rightShape, leftShape, List.append_assoc]⟩

#verify_clean lower
#verify_clean Lowered.allocated
#verify_clean Lowered.ordered
#verify_clean Lowered.ports
#verify_clean Lowered.ledger
#verify_clean Lowered.records

end FormalRV.Compile.ScopedSequenceLowering
