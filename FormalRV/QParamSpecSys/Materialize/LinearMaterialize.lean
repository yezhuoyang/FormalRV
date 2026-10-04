import FormalRV.QParamSpecSys.Materialize.Materialize

/-! A linear list builder for the existing finite materializer. The accumulator changes only
how lists are constructed: `materialize_eq` proves exact equality with the canonical result,
including failures, source order, fuel, scopes, calls and loops. This is for checking a saved
local implementation; caller proofs should continue to compose saved gadget contracts. -/
namespace FormalRV.QParamSpecSys.LinearMaterialize
open FormalRV.System.SysProg Materialize
set_option autoImplicit false

def collectTail {α : Type} (f : α → List SysOp → Option (List SysOp)) :
    List α → List SysOp → Option (List SysOp)
  | [], tail => some tail
  | i :: rest, tail => do f i (← collectTail f rest tail)

theorem collectTail_eq {α : Type} (f : α → List SysOp → Option (List SysOp))
    (g : α → Option (List SysOp))
    (same : ∀ i tail, f i tail = (g i).map (· ++ tail)) (indices : List α)
    (tail : List SysOp) :
    collectTail f indices tail = (Materialize.collect g indices).map (· ++ tail) := by
  induction indices with
  | nil => rfl
  | cons i rest ih =>
      simp only [collectTail, Materialize.collect, ih]
      cases head : g i <;> cases rest : Materialize.collect g rest <;>
        simp [head, same, List.append_assoc]

def expand (gadgets : List SysGadget) (globals : Bindings) : Nat → Bindings →
    List String → Nat → SysProg → List SysOp → Option (List SysOp)
  | 0, _, _, _, _, _ => none
  | fuel + 1, locals, active, offset, program, tail =>
      let bindings := locals ++ globals
      match program with
      | .skip => some tail
      | .op op =>
          if opClosed bindings op then some (instantiateOp bindings offset op :: tail) else none
      | .seq a b => do
          expand gadgets globals fuel locals active offset a
            (← expand gadgets globals fuel locals active offset b tail)
      | .guard _ _ => none
      | .forRange binder lo hi period body =>
          if exprClosed bindings lo && exprClosed bindings hi &&
              exprClosed bindings period.value then
            let first := lo.eval (envOf bindings)
            let count := hi.eval (envOf bindings) - first
            let step := Time.toNs (envOf bindings) period
            collectTail (fun j acc ↦ expand gadgets globals fuel ((binder, first + j) :: locals)
              active (offset + j * step) body acc) (List.range count) tail
          else none
      | .call name args startAt => do
          if active.contains name then none else do
            let gadget ← gadgets.find? (fun gadget ↦ gadget.name == name)
            if args.length == gadget.formals.length &&
                args.all (exprClosed bindings) && exprClosed bindings startAt.value then
              let values := args.map (FormalRV.QEC.Parametric.IdxExpr.eval (envOf bindings))
              expand gadgets globals fuel (gadget.formals.zip values) (name :: active)
                (offset + Time.toNs (envOf bindings) startAt) gadget.body tail
            else none

theorem expand_eq (gadgets : List SysGadget) (globals : Bindings) (fuel : Nat)
    (locals : Bindings) (active : List String) (offset : Nat) (program : SysProg)
    (tail : List SysOp) :
    expand gadgets globals fuel locals active offset program tail =
      (Materialize.expand gadgets globals fuel locals active offset program).map (· ++ tail) := by
  induction fuel generalizing locals active offset program tail with
  | zero => rfl
  | succ fuel ih =>
      cases program with
      | skip => rfl
      | op op => simp only [expand, Materialize.expand]; split <;> rfl
      | guard => rfl
      | seq a b =>
          simp only [expand, Materialize.expand, ih]
          cases left : Materialize.expand gadgets globals fuel locals active offset a <;>
            cases right : Materialize.expand gadgets globals fuel locals active offset b <;>
            simp [List.append_assoc]
      | forRange binder lo hi period body =>
          simp only [expand, Materialize.expand]
          split
          · apply collectTail_eq
            intro j acc
            exact ih _ _ _ _ _
          · rfl
      | call name args time =>
          simp only [expand, Materialize.expand]
          split
          · rfl
          · cases found : gadgets.find? (fun gadget ↦ gadget.name == name) with
            | none => rfl
            | some gadget =>
                simp only [Option.bind_eq_bind, Option.bind_some]
                split
                · exact ih _ _ _ _ _
                · rfl

def materialize (fuel : Nat) (globals : Bindings) (gadgets : List SysGadget)
    (program : SysProg) : Option (List SysOp) :=
  if declarationsOK globals gadgets then expand gadgets globals fuel [] [] 0 program [] else none

theorem materialize_eq (fuel : Nat) (globals : Bindings) (gadgets : List SysGadget)
    (program : SysProg) :
    materialize fuel globals gadgets program = Materialize.materialize fuel globals gadgets program := by
  simp only [materialize, Materialize.materialize]
  split
  · simpa using
      expand_eq gadgets globals fuel [] [] 0 program []
  · rfl

#verify_clean collectTail_eq
#verify_clean expand_eq
#verify_clean materialize_eq
end FormalRV.QParamSpecSys.LinearMaterialize
