import FormalRV.Compile.Target.TargetCallFrame
import FormalRV.Compile.Lowering.Calls.LoopSourceContext

/-!
# Entry of the published QEC calling convention

This module defines exact entry of the published QEC calling convention: user actuals and all five base
actuals (`Bases`) are evaluated in the caller before the callee bindings are installed (`formals`, `actuals`,
`environment`, `enter`). Resource frames remain independent of those scalar bindings, and family arguments
remain identifiers. `resolved` describes the resolved callee entry, and `data_base` shows the callee's
`rv_database` is the caller's evaluated data base.
-/

namespace FormalRV.Compile.CallConvention

open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation ValidationTraversal
open TargetExecution (Context)

structure Bases where
  dataBase : IdxExpr
  physical : IdxExpr
  logical : IdxExpr
  syndrome : IdxExpr
  record : IdxExpr

def Bases.indices (b : Bases) : List IdxExpr :=
  [b.dataBase, b.physical, b.logical, b.syndrome, b.record]

def formals (params : List String) (code dataFamily logicalFamily : String)
    (dataWidth logicalWidth : IdxExpr) : List Formal :=
  params.map Formal.idx ++ hiddenScalarFormals.map Formal.idx ++
    [.fam code dataWidth dataFamily, .fam code logicalWidth logicalFamily]

def actuals (args : List IdxExpr) (b : Bases) (dataFamily logicalFamily : String) :
    List IdxExpr := args ++ b.indices ++ [.var dataFamily, .var logicalFamily]

def environment (env : Environment) (params : List String) (args : List IdxExpr) (b : Bases) :
    Environment :=
  { env with vars := params.zip (args.map env.eval) ++
    hiddenScalarFormals.zip (b.indices.map env.eval) ++ env.vars }

def enter (ctx : Context) (params : List String) (args : List IdxExpr) (b : Bases) : Context :=
  { ctx with
    environment := environment ctx.environment params args b
    frame := {
      physical := ctx.frame.physical + ctx.environment.eval b.physical
      logical := ctx.frame.logical + ctx.environment.eval b.logical
      syndrome := ctx.frame.syndrome + ctx.environment.eval b.syndrome
      record := ctx.frame.record + ctx.environment.eval b.record } }

private theorem scalarNames (params : List String) :
    params.mapM (fun name ↦ (pure name : Except String String)) = .ok params := by
  induction params with
  | nil => rfl
  | cons name rest ih =>
      simp only [List.mapM_cons, ih]
      rfl

theorem resolved (gadgets : List Gadget) (ctx : Context) (name : String) (g : Gadget)
    (params : List String) (args : List IdxExpr) (b : Bases) (code : String)
    (dataWidth logicalWidth : IdxExpr)
    (found : gadgets.find? (fun g ↦ g.gname == name) = some g)
    (shape : g.gformals = formals params code ctx.environment.dataFamily ctx.logicalFamily
      dataWidth logicalWidth) (arity : params.length = args.length) :
    TargetExecution.called gadgets ctx name
      (actuals args b ctx.environment.dataFamily ctx.logicalFamily) =
        .ok (enter ctx params args b, g) := by
  have dropped : (params.map Formal.idx).drop (params.length + 5) = [] :=
    List.drop_eq_nil_iff.mpr (by simp)
  simp [TargetExecution.called, found, shape, formals, actuals, Bases.indices,
    hiddenScalarFormals, ← arity, List.drop_append, dropped, Function.comp_def,
    environment, enter]
  rw [scalarNames]
  rfl

theorem data_base (env : Environment) (params : List String) (args : List IdxExpr)
    (b : Bases) (fresh : "rv_database" ∉ params) :
    (environment env params args b).eval (.var "rv_database") = env.eval b.dataBase := by
  have absent : (params.zip (args.map env.eval)).lookup "rv_database" = none := by
    apply List.lookup_eq_none_iff.mpr
    intro pair member
    have present := (List.of_mem_zip member).1
    simp only [bne_iff_ne]
    exact fun equal ↦ fresh (equal ▸ present)
  simp [environment, Environment.eval, nexpr_eval, List.lookup_append, absent,
    hiddenScalarFormals, Bases.indices, List.lookup]

#verify_clean data_base

#verify_clean resolved

end FormalRV.Compile.CallConvention
