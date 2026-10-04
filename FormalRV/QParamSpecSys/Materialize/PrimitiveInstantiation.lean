import FormalRV.QParamSpecSys.Materialize.MaterializeDeterminism

/-! Instantiate a saved primitive syntax tree at arbitrary closed caller bindings. This is a
source-expansion rule, not another interpreter: it uses Lifetimes.flatten and Materialize.Expands.
Calls, loops and guards do not pass this primitive-tree rule and require their own source rules. -/
namespace FormalRV.QParamSpecSys.PrimitiveInstantiation
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize
set_option autoImplicit false

theorem source {gadgets : List SysGadget} {globals locals : Bindings} {active : List String}
    {offset : Nat} {program : SysProg} {templates : List SysOp}
    (flat : Lifetimes.flatten program = some templates)
    (closed : templates.all (opClosed (locals ++ globals)) = true) :
    Expands gadgets globals locals active offset program
      (templates.map (instantiateOp (locals ++ globals) offset)) := by
  induction program generalizing templates with
  | skip =>
    cases Option.some.inj flat
    exact .skip
  | op op =>
    cases Option.some.inj flat
    exact .op (by simpa using closed)
  | seq left right ihLeft ihRight =>
    cases a : Lifetimes.flatten left with
    | none => simp [Lifetimes.flatten, a] at flat
    | some front =>
      cases b : Lifetimes.flatten right with
      | none => simp [Lifetimes.flatten, a, b] at flat
      | some rest =>
        simp only [Lifetimes.flatten, a, b, Option.bind_some, Option.pure_def] at flat
        cases Option.some.inj flat
        simp only [List.all_append, Bool.and_eq_true] at closed
        simpa only [List.map_append] using .seq (ihLeft a closed.1) (ihRight b closed.2)
  | forRange => simp [Lifetimes.flatten] at flat
  | call => simp [Lifetimes.flatten] at flat
  | guard => simp [Lifetimes.flatten] at flat

theorem exact {gadgets : List SysGadget} {globals locals : Bindings} {active : List String}
    {offset : Nat} {program : SysProg} {templates actual : List SysOp}
    (flat : Lifetimes.flatten program = some templates)
    (closed : templates.all (opClosed (locals ++ globals)) = true)
    (original : Expands gadgets globals locals active offset program actual) :
    actual = templates.map (instantiateOp (locals ++ globals) offset) :=
  original.unique (source (active := active) flat closed)

#verify_clean source
#verify_clean exact
end FormalRV.QParamSpecSys.PrimitiveInstantiation
