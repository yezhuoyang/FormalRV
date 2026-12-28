import FormalRV.Compile.Execution.Parametric.ParametricExpansion

/-!
# Compositional decoding derivations for retained target syntax

This module defines compositional decoding receipts for the actual retained target syntax. Each
constructor of `Derivation` consumes a complete protocol or instruction (`Primitive`) and accounts
for its continuation, and `Derivation.expands` relates the derivation to the target expansion. Loop
children are quantified over trips; the syntax and call budgets do not count executed iterations.
-/

namespace FormalRV.Compile.TargetComposition

open FormalRV.QParamQEC.Syntax
open GuardedTargetExecution (Action)
open TranslationValidation (Protocol)

inductive Primitive : Stmt → Prop where
  | rotation (spec) : Primitive (.ppmRot spec)
  | frame (factors) : Primitive (.frame factors)
  | conditional (selectors factors) : Primitive (.condFrame selectors factors)

inductive Derivation (gadgets : List Gadget) : Nat → Nat → TargetExecution.Context →
    List Prog → Action → Type where
  | nil {budget fuel ctx} : Derivation gadgets (budget + 1) fuel ctx [] .skip
  | protocol {budget fuel ctx rest tail} (p : Protocol)
      (continuation : Derivation gadgets budget fuel ctx rest tail) :
      Derivation gadgets (budget + 1) fuel ctx (p.instructions ++ rest)
        (.seq (.atom (.measurement ctx.environment
          (ctx.frame.protocol ctx.logicalFamily p))) tail)
  | primitive {budget fuel ctx instruction rest head tail}
      (kind : Primitive instruction)
      (decoded : GuardedTargetExecution.atomic ctx [.stmt instruction] = .ok head)
      (continuation : Derivation gadgets budget fuel ctx rest tail) :
      Derivation gadgets (budget + 1) fuel ctx (.stmt instruction :: rest) (.seq head tail)
  | preparation {budget fuel ctx band delivery rest head tail}
      (decoded : GuardedTargetExecution.atomic ctx
        [.stmt (.alloc .logical band), .stmt delivery] = .ok head)
      (continuation : Derivation gadgets budget fuel ctx rest tail) :
      Derivation gadgets (budget + 1) fuel ctx
        (.stmt (.alloc .logical band) :: .stmt delivery :: rest) (.seq head tail)
  | guard {budget fuel ctx selectors body rest pairs tree tail}
      (selected : selectors.mapM ctx.selector = .ok pairs)
      (inside : Derivation gadgets budget fuel ctx body.spine tree)
      (continuation : Derivation gadgets budget fuel ctx rest tail) :
      Derivation gadgets (budget + 1) fuel ctx (.guard selectors body :: rest)
        (.seq (.guard pairs tree) tail)
  | range {budget fuel ctx name lo hi body rest tail} (trees : Nat → Action)
      (steps : ∀ i < ctx.environment.eval hi - ctx.environment.eval lo,
        Derivation gadgets budget fuel { ctx with environment := { ctx.environment with
          vars := (name, ctx.environment.eval lo + i) :: ctx.environment.vars } }
          body.spine (trees i))
      (continuation : Derivation gadgets budget fuel ctx rest tail) :
      Derivation gadgets (budget + 1) fuel ctx (.forRange name lo hi body :: rest)
        (.seq (GuardedTargetExecution.sequence
          ((List.range (ctx.environment.eval hi - ctx.environment.eval lo)).map trees)) tail)
  | call {budget fuel ctx name args rest inside gadget tree tail}
      (resolved : TargetExecution.called gadgets ctx name args = .ok (inside, gadget))
      (body : Derivation gadgets budget fuel inside gadget.gbody.spine tree)
      (continuation : Derivation gadgets budget (fuel + 1) ctx rest tail) :
      Derivation gadgets (budget + 1) (fuel + 1) ctx (.call name args :: rest) (.seq tree tail)

theorem Derivation.expands (d : Derivation gadgets budget fuel ctx program tree) :
    GuardedTargetExecution.expand gadgets budget fuel ctx program = .ok tree := by
  induction d with
  | nil => rfl
  | protocol p continuation ih =>
      have nonempty (rest : List Prog) : p.instructions ++ rest ≠ [] := by
        cases p; simp [Protocol.instructions]
      simp only [GuardedTargetExecution.expand]
      split
      · rename_i empty
        exact False.elim (nonempty _ empty)
      · simp only [TranslationValidation.readPrefix_instructions,
          GuardedTargetExecution.atomic_protocol, ih, Except.bind, Bind.bind,
          pure, Pure.pure, Except.pure]
  | primitive kind decoded continuation ih =>
      cases kind <;> simp [GuardedTargetExecution.expand, TranslationValidation.readPrefix,
        decoded, ih, Except.bind, Bind.bind, pure, Pure.pure, Except.pure]
  | preparation decoded continuation ih =>
      simp [GuardedTargetExecution.expand, TranslationValidation.readPrefix, decoded, ih,
        Except.bind, Bind.bind, pure, Pure.pure, Except.pure]
  | guard selected inside continuation ih₁ ih₂ =>
      simp [GuardedTargetExecution.expand, TranslationValidation.readPrefix, selected, ih₁, ih₂,
        Except.bind, Bind.bind, pure, Pure.pure, Except.pure]
  | range trees steps continuation ih₁ ih₂ =>
      have bodies := ParametricExpansion.mapM_success _ _ trees
        (fun i h ↦ ih₁ i (List.mem_range.mp h))
      simp only [GuardedTargetExecution.expand, TranslationValidation.readPrefix]
      rw [bodies]
      simp [ih₂, Except.bind, Bind.bind, pure, Pure.pure, Except.pure]
  | call resolved body continuation ih₁ ih₂ =>
      simp [GuardedTargetExecution.expand, TranslationValidation.readPrefix, resolved, ih₁, ih₂,
        Except.bind, Bind.bind, pure, Pure.pure, Except.pure]

#verify_clean Derivation.expands

end FormalRV.Compile.TargetComposition
