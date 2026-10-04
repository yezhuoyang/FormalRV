import FormalRV.QParamSpecSys.Materialize.Materialize
import FormalRV.Verifier.ProofGate

/-! Recover exact local source expansions from a saved enclosing derivation, without invoking
the materializer again. These are inversion rules for the existing source relation. -/
namespace FormalRV.QParamSpecSys.MaterializeInversion
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize
set_option autoImplicit false

variable {gadgets : List SysGadget} {globals locals : Bindings} {active : List String}
  {offset : Nat} {ops : List SysOp}

theorem seq_parts {a b : SysProg}
    (source : Expands gadgets globals locals active offset (.seq a b) ops) :
    ∃ left right, ops = left ++ right ∧
      Expands gadgets globals locals active offset a left ∧
      Expands gadgets globals locals active offset b right := by
  cases source with
  | seq first second => exact ⟨_, _, rfl, first, second⟩

theorem op_exact {op : SysOp}
    (source : Expands gadgets globals locals active offset (.op op) ops) :
    ops = [instantiateOp (locals ++ globals) offset op] := by
  cases source
  rfl

theorem call_body {name : String} {args : List IdxExpr} {time : Time} {gadget : SysGadget}
    (source : Expands gadgets globals locals active offset (.call name args time) ops)
    (found : gadgets.find? (fun g ↦ g.name == name) = some gadget) :
    Expands gadgets globals
      (gadget.formals.zip (args.map (IdxExpr.eval (envOf (locals ++ globals)))))
      (name :: active) (offset + time.toNs (envOf (locals ++ globals))) gadget.body ops := by
  cases source with
  | call fresh actual closed body =>
      have same := Option.some.inj (actual.symm.trans found)
      cases same
      exact body

theorem call_before_op {name : String} {args : List IdxExpr} {time : Time}
    {gadget : SysGadget} {tail : SysOp} {front : List SysOp}
    (source : Expands gadgets globals locals active offset (.seq (.call name args time) (.op tail))
      (front ++ [instantiateOp (locals ++ globals) offset tail]))
    (found : gadgets.find? (fun g ↦ g.name == name) = some gadget) :
    Expands gadgets globals
      (gadget.formals.zip (args.map (IdxExpr.eval (envOf (locals ++ globals)))))
      (name :: active) (offset + time.toNs (envOf (locals ++ globals))) gadget.body front := by
  obtain ⟨left, right, partition, first, second⟩ := seq_parts source
  rw [op_exact second] at partition
  have equal : front = left := List.append_cancel_right partition
  rw [equal]
  exact call_body first found

#verify_clean seq_parts
#verify_clean op_exact
#verify_clean call_body
#verify_clean call_before_op
end FormalRV.QParamSpecSys.MaterializeInversion
