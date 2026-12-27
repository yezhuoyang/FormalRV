import FormalRV.Compile.Lowering.RecordCompiler.Call.CallEntryState
import FormalRV.Compile.Lowering.Scoped.Loop.ScopedLoopEnvironment

/-!
# Decidable call-entry obligations from source syntax

This module extracts decidable call-entry obligations from source syntax: `Fresh` with `freshCheck` and
`freshCheck_correct`, and `admit`, which produces a `Result`. The check covers all gadget bodies, including
callees reached recursively, because checking only the immediate call is insufficient
(`Result.arguments_free`, `Result.call_free`, `Result.bodies_free`, `Result.base_free`, `Result.names`). The
argument compiler `arguments` carries its elementwise lowering proof with the generated target actuals
(`Arguments`).
-/

namespace FormalRV.Compile.CallEntryAdmission

open FormalRV.QParamPPM
open FormalRV.Shor.Program.GateLang (GExpr idxVar)
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open ValidationTraversal (hiddenScalarFormals)

def Fresh (gadgets : PPMGadgetEnv) (g : PPMGadget) (args : List GExpr) : Prop :=
  (∀ name ∈ hiddenScalarFormals, name ∉ g.params) ∧
  (∀ name ∈ hiddenScalarFormals, ∀ e ∈ args, name ∉ e.freeVars []) ∧
  (∀ name ∈ hiddenScalarFormals, ∀ callee ∈ gadgets, name ∉ callee.body.scalarNames)

instance (gadgets : PPMGadgetEnv) (g : PPMGadget) (args : List GExpr) :
    Decidable (Fresh gadgets g args) := by unfold Fresh; infer_instance

def freshCheck (gadgets : PPMGadgetEnv) (g : PPMGadget) (args : List GExpr) : Bool :=
  hiddenScalarFormals.all (fun name ↦ !g.params.contains name) &&
    hiddenScalarFormals.all (fun name ↦ args.all (fun e ↦ !(e.freeVars []).contains name)) &&
    hiddenScalarFormals.all (fun name ↦
      gadgets.all (fun callee ↦ !callee.body.scalarNames.contains name))

theorem freshCheck_correct (gadgets : PPMGadgetEnv) (g : PPMGadget) (args : List GExpr) :
    freshCheck gadgets g args = true ↔ Fresh gadgets g args := by
  simp [freshCheck, Fresh, List.all_eq_true, and_assoc]

structure Arguments (source : List GExpr) where
  target : List IdxExpr
  lowered : List.Forall₂ (fun s t ↦ SourceIndex.lower s = some t) source target

def arguments : (source : List GExpr) → Option (Arguments source)
  | [] => some ⟨[], .nil⟩
  | head :: tail => do
      match indexed : SourceIndex.lower head with
      | none => none
      | some index =>
          let rest ← arguments tail
          return ⟨index :: rest.target, .cons indexed rest.lowered⟩

structure Result (gadgets : PPMGadgetEnv) (name : String) (args : List GExpr) where
  gadget : PPMGadget
  found : gadgets.find? (fun g ↦ g.name == name) = some gadget
  arity : gadget.params.length = args.length
  fresh : Fresh gadgets gadget args
  actuals : Arguments args
  hygiene : gadget.params.all ScopedLoopEnvironment.namesFree = true

def admit (gadgets : PPMGadgetEnv) (name : String) (args : List GExpr) :
    Option (Result gadgets name args) := do
  match found : gadgets.find? (fun g ↦ g.name == name) with
  | none => none
  | some g =>
      if arity : g.params.length = args.length then
        if fresh : freshCheck gadgets g args = true then
          if hygiene : g.params.all ScopedLoopEnvironment.namesFree = true then
            let actuals ← arguments args
            return ⟨g, found, arity, (freshCheck_correct gadgets g args).mp fresh, actuals, hygiene⟩
          else none
        else none
      else none

theorem Result.arguments_free (r : Result gadgets name args) (env : Environment)
    (b : CallConvention.Bases) :
    ∀ row ∈ CallEntryContext.hidden env b, ∀ e ∈ args, row.1 ∉ e.freeVars [] := by
  intro row member
  exact r.fresh.2.1 row.1 (List.of_mem_zip member).1

theorem Result.call_free (r : Result gadgets name args) (env : Environment)
    (b : CallConvention.Bases) :
    ∀ row ∈ CallEntryContext.hidden env b,
      row.1 ∉ (QParamPPMAST.call name args (.gen (.var idxVar))).scalarNames := by
  intro row member
  simpa [QParamPPMAST.scalarNames, FormalRV.Shor.Program.GateLang.MapExpr.freeVars,
    FormalRV.Symbolic.NExpr.freeVars, idxVar] using! r.arguments_free env b row member

theorem Result.bodies_free (r : Result gadgets name args) (env : Environment)
    (b : CallConvention.Bases) :
    ∀ row ∈ CallEntryContext.hidden env b, ∀ g ∈ gadgets, row.1 ∉ g.body.scalarNames := by
  intro row member
  exact r.fresh.2.2 row.1 (List.of_mem_zip member).1

theorem Result.base_free (r : Result gadgets name args) : "rv_database" ∉ r.gadget.params :=
  r.fresh.1 _ (by simp [hiddenScalarFormals])

private theorem prepend_names (env : Environment)
    (rows : List (String × Nat)) (free : ∀ row ∈ rows,
      ScopedLoopEnvironment.namesFree row.1 = true) (names : ChoiceSpine.Fresh env) :
    ChoiceSpine.Fresh { env with vars := rows ++ env.vars } := by
  induction rows with
  | nil => exact names
  | cons row rest ih =>
      exact ScopedLoopEnvironment.names { env with vars := rest ++ env.vars } row.1 row.2
        (free row List.mem_cons_self)
        (ih (fun row member ↦ free row (List.mem_cons_of_mem _ member)))

theorem Result.names (r : Result gadgets name args) (env : Environment)
    (b : CallConvention.Bases) (names : ChoiceSpine.Fresh env) :
    ChoiceSpine.Fresh
      (CallConvention.environment env r.gadget.params r.actuals.target b) := by
  apply prepend_names env _ _ names
  intro row member
  rcases List.mem_append.mp member with member | member
  · exact List.all_eq_true.mp r.hygiene row.1 (List.of_mem_zip member).1
  · exact List.all_eq_true.mp
      (show hiddenScalarFormals.all ScopedLoopEnvironment.namesFree = true from rfl)
      row.1 (List.of_mem_zip member).1

#verify_clean freshCheck_correct
#verify_clean Result.names

#verify_clean arguments
#verify_clean admit
#verify_clean Result.arguments_free
#verify_clean Result.call_free
#verify_clean Result.bodies_free
#verify_clean Result.base_free

end FormalRV.Compile.CallEntryAdmission
