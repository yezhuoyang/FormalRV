import FormalRV.QParamSpecSys.Instrument.SystemInstrumentPaths
import FormalRV.QParamSpecSys.Materialize.OperationSubstitution

/-! A source trace has one canonical materialized operation list, even if independent local
proofs use different finite presentations of the same lexical environment. This connects
lifetime/protocol proofs to separately proved service contracts without a second execution. -/
namespace FormalRV.QParamSpecSys.SystemPathReification
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize SystemInstrumentPaths
open SystemInstrumentTrace
set_option autoImplicit false

theorem expression_same_environment {a b : Bindings} (same : envOf a = envOf b)
    (expr : IdxExpr) (left : exprClosed a expr = true) (right : exprClosed b expr = true) :
    substIdx (literalBindings a) expr = substIdx (literalBindings b) expr := by
  induction expr with
  | lit n => rfl
  | var name =>
      obtain ⟨first, foundA, valueA⟩ := bound_lookup left
      obtain ⟨second, foundB, valueB⟩ := bound_lookup right
      have equal : first.2 = second.2 := by rw [← valueA, ← valueB, same]
      simp [substIdx, literalBindings, List.find?_map, Function.comp_def, foundA, foundB, equal]
  | idx _ _ _ | tableMax _ _ _ => simp [exprClosed] at left
  | ifLt _ _ _ _ _ _ _ _ | recBand _ _ _ _ _ _ => simp [exprClosed] at left
  | add x y ix iy | sub x y ix iy | mul x y ix iy | pow x y ix iy
  | div x y ix iy | mod x y ix iy =>
      simp only [exprClosed, Bool.and_eq_true] at left right
      simp only [substIdx, ix left.1 right.1, iy left.2 right.2]

theorem instantiated_same_environment {a b : Bindings} (same : envOf a = envOf b)
    (offset : Nat) (op : SysOp) (left : opClosed a op = true) (right : opClosed b op = true) :
    instantiateOp a offset op = instantiateOp b offset op := by
  have equal := operation_congr (literalBindings a) (literalBindings b) op
    (fun expr member ↦ expression_same_environment same expr
      (List.all_eq_true.mp left expr member) (List.all_eq_true.mp right expr member))
  simp only [instantiateOp, equal, same]

theorem cons_inversion {event : Event} {events : List Event} {ops : List SysOp}
    (proof : Reifies (event :: events) ops) :
    ∃ bindings offset op rest, event = ⟨envOf bindings, offset, op⟩ ∧
      opClosed bindings op = true ∧ Reifies events rest ∧
      ops = instantiateOp bindings offset op :: rest := by
  cases proof with
  | cons closed rest => exact ⟨_, _, _, _, rfl, closed, rest, rfl⟩

/-- Separate state and service proofs cannot silently certify different materialized traces. -/
theorem unique {events : List Event} {left right : List SysOp}
    (first : Reifies events left) (second : Reifies events right) : left = right := by
  induction first generalizing right with
  | nil => cases second; rfl
  | @cons bindings offset op events ops closed rest ih =>
      obtain ⟨other, otherOffset, otherOp, otherOps, head, otherClosed, tail, rfl⟩ :=
        cons_inversion second
      obtain ⟨scope, rfl, rfl⟩ := Event.mk.inj head
      rw [instantiated_same_environment scope offset op closed otherClosed, ih tail]

#verify_clean expression_same_environment
#verify_clean site_congr
#verify_clean band_congr
#verify_clean operation_congr
#verify_clean instantiated_same_environment
#verify_clean cons_inversion
#verify_clean unique
end FormalRV.QParamSpecSys.SystemPathReification
