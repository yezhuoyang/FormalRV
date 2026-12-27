import FormalRV.Compile.Execution.Parametric.ParametricControlFlow

/-!
# Syntax-directed replay derivations for source programs

This module defines syntax-directed replay construction. The inductive `Derivation` has recursive
premises that describe source subprograms, not whole expanded replay plans, and `Derivation.plan` reads
the replay plan off a derivation. Calls use the actual lookup, argument and placement context (`calls`,
`expansion`). Loop premises quantify over arbitrary trips, so nesting does not require witness
enumeration.
-/

namespace FormalRV.Compile.SourceComposition

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (CodeBlock)
open FormalRV.Shor.Program.GateLang (GExpr MapExpr)
open GuardedPreparationCursor (Cursor)
open DynamicPreparationMatch (Matched spine reserve)

inductive Derivation (code : CodeBlock) (decls : List (String × String × Nat))
    (gadgets : PPMGadgetEnv) : Nat → Instrument.Context → QParamPPMAST →
      List Cursor → List GuardedTargetExecution.Action → List Cursor → Type where
  | nop {fuel ctx before} : Derivation code decls gadgets fuel ctx .nop before [] before
  | leaf {fuel ctx program before after target}
      (leaf : Instrument.IsLeaf program)
      (matched : List.Forall₂ (Matched code decls (.leaf ctx program) target) before after) :
      Derivation code decls gadgets fuel ctx program before [.atom target] after
  | conditionalFrame {fuel ctx site factors before after target}
      (matched : List.Forall₂
        (Matched code decls (.guard ctx site (.leaf ctx (.frameP factors))) target)
        before after) :
      Derivation code decls gadgets fuel ctx (.cond site (.frameP factors))
        before [.atom target] after
  | seq {fuel ctx first second before middle after left right}
      (a : Derivation code decls gadgets fuel ctx first before left middle)
      (b : Derivation code decls gadgets fuel ctx second middle right after) :
      Derivation code decls gadgets fuel ctx (.app first second) before (left ++ right) after
  | embed {fuel ctx off body before target after}
      (inside : Derivation code decls gadgets fuel (ctx.embedded off) body before target after) :
      Derivation code decls gadgets fuel ctx (.embed off body) before target after
  | iteTrue {fuel ctx pred first second before target after}
      (selected : pred.eval ctx.env ctx.aenv = true)
      (inside : Derivation code decls gadgets fuel ctx first before target after) :
      Derivation code decls gadgets fuel ctx (.ite pred first second) before target after
  | iteFalse {fuel ctx pred first second before target after}
      (selected : pred.eval ctx.env ctx.aenv = false)
      (inside : Derivation code decls gadgets fuel ctx second before target after) :
      Derivation code decls gadgets fuel ctx (.ite pred first second) before target after
  | range {fuel ctx name lo hi body} (cursors : Nat → List Cursor)
      (target : Nat → List GuardedTargetExecution.Action)
      (steps : ∀ i < ctx.index hi - ctx.index lo,
        Derivation code decls gadgets fuel
          { ctx with env := (name, ctx.index lo + i) :: ctx.env }
          body (cursors i) (target i) (cursors (i + 1))) :
      Derivation code decls gadgets fuel ctx (.forRange name lo hi body) (cursors 0)
        (((List.range (ctx.index hi - ctx.index lo)).map target).flatten)
        (cursors (ctx.index hi - ctx.index lo))
  | rangeH {fuel ctx name lo hi body before target after}
      (inside : Derivation code decls gadgets fuel ctx (.forRange name lo hi body)
        before target after) :
      Derivation code decls gadgets fuel ctx (.forRangeH name lo hi body) before target after
  | descending {fuel ctx name hi body} (cursors : Nat → List Cursor)
      (target : Nat → List GuardedTargetExecution.Action)
      (steps : ∀ i < ctx.index hi,
        Derivation code decls gadgets fuel
          { ctx with env := (name, ctx.index hi - 1 - i) :: ctx.env }
          body (cursors i) (target i) (cursors (i + 1))) :
      Derivation code decls gadgets fuel ctx (.forRangeDown name hi body) (cursors 0)
        (((List.range (ctx.index hi)).map target).flatten) (cursors (ctx.index hi))
  | call {fuel ctx name args placement gadget before target after}
      (resolved : gadgets.find? (fun g ↦ g.name == name) = some gadget)
      (arity : gadget.params.length = args.length)
      (inside : Derivation code decls gadgets fuel (ctx.called gadget args placement)
        gadget.body before target after) :
      Derivation code decls gadgets (fuel + 1) ctx (.call name args placement) before target after
  | guard {fuel ctx site body before taken target pair}
      (inside : Derivation code decls gadgets fuel ctx body before (spine target) taken)
      (selector : ∀ c ∈ before, c.records.lookup site.reg (ctx.index site.idx) = some pair) :
      Derivation code decls gadgets fuel ctx (.cond site body) before [.guard [pair] target]
        (taken ++ before.map (fun c ↦ reserve c (GuardedExecutionSimulation.reservations target)))

def calls (gadgets : PPMGadgetEnv) : Nat → SourceExecution.CallExpansion
  | 0 => fun _ name _ _ ↦ .error (.callFuel name)
  | fuel + 1 => fun ctx name args placement ↦
      match gadgets.find? (fun g ↦ g.name == name) with
      | none => .error (.missingGadget name)
      | some g => if g.params.length = args.length then
          SourceExecution.expand gadgets fuel (ctx.called g args placement) g.body
        else .error (.callArity name g.params.length args.length)

theorem expansion (gadgets : PPMGadgetEnv) (fuel ctx program) :
    SourceExecution.expand gadgets fuel ctx program =
      SourceExecution.expandBody (calls gadgets fuel) ctx program := by cases fuel <;> rfl

variable {code : CodeBlock}

noncomputable def Derivation.plan
    (d : Derivation code decls gadgets fuel ctx program before target after) :
    DynamicReplay.Plan code decls before (SourceExecution.expand gadgets fuel ctx program)
      target after := by
  induction d with
  | nop => rw [expansion]; exact .skip _
  | leaf leaf matched => rw [SourceExecution.expand_leaf _ _ _ _ leaf]; exact .leaf matched
  | conditionalFrame matched => rw [expansion]; exact .leaf matched
  | seq a b ha hb => rw [expansion] at *; exact .seq ha hb
  | embed inside ih => rw [expansion] at *; exact ih
  | iteTrue selected inside ih =>
      rw [expansion, SourceExecution.expandBody, selected, ite_eq_left rfl]
      simpa only [expansion] using! ih
  | iteFalse selected inside ih =>
      rw [expansion, SourceExecution.expandBody, selected, ite_eq_right Bool.false_ne_true]
      simpa only [expansion] using! ih
  | range cursors target steps ih =>
      rw [expansion]
      exact ParametricExpansion.source_range_plan _ _ _ _ _ _ _ _ cursors target
        (fun i h ↦ by simpa only [expansion] using! ih i h)
  | rangeH inside ih => simpa only [expansion, SourceExecution.expandBody] using! ih
  | descending cursors target steps ih =>
      rw [expansion]
      exact ParametricControlFlow.descending _ _ _ _ _ _ _ cursors target
        (fun i h ↦ by simpa only [expansion] using! ih i h)
  | call resolved arity inside ih =>
      rw [ParametricExpansion.source_call _ _ _ _ _ _ _ resolved arity]
      exact ih
  | guard inside selector ih =>
      rw [expansion]
      exact .guard (by simpa only [expansion] using! ih) selector

#verify_clean expansion
#verify_clean Derivation.plan

end FormalRV.Compile.SourceComposition
