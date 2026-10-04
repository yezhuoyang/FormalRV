import FormalRV.QParamSpecSys.Normalization.NamedOperandTemplate
import FormalRV.QParamSpecSys.Certificate.TextResourceAudit

/-! Reuse timing of a fixed primitive block at arbitrary closed operand coordinates.
Only time and duration payloads are required to be static; operand addresses stay symbolic. -/
namespace FormalRV.QParamSpecSys.InstantiationTiming
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize
set_option autoImplicit false

def fixed (op : SysOp) := (op.startAt.value :: kindExprs op.kind).all (exprClosed [])

theorem finish (timing : SysParams) (env : String → Nat) (bindings : Bindings)
    (epoch : Nat) (op : SysOp) (checked : fixed op = true) :
    (instantiateOp bindings epoch op).startAt.toNs env +
        opHoldNsAt timing env (instantiateOp bindings epoch op).kind =
      epoch + (op.startAt.toNs env + opHoldNsAt timing env op.kind) := by
  have both : exprClosed [] op.startAt.value = true ∧
      (kindExprs op.kind).all (exprClosed []) = true := by
    simpa only [fixed, List.all_cons, Bool.and_eq_true] using checked
  have tag := NamedOperandTemplate.kind_fixed op both.2 (literalBindings bindings)
  have stamp : op.startAt.toNs (envOf bindings) = op.startAt.toNs env := by
    unfold Time.toNs
    rw [NamedOperandTemplate.static_eval both.1 (envOf bindings) env]
  change epoch + op.startAt.toNs (envOf bindings) +
    opHoldNsAt timing env (substOp (literalBindings bindings) op).kind = _
  rw [tag, stamp, Nat.add_assoc]

theorem completion (timing : SysParams) (env : String → Nat) (bindings : Bindings)
    (epoch bound : Nat) (templates : List SysOp)
    (checked : templates.all fixed = true)
    (saved : TextResourceAudit.completionNs timing env templates ≤ bound) :
    TextResourceAudit.completionNs timing env
      (templates.map (instantiateOp bindings epoch)) ≤ epoch+bound := by
  apply (TextResourceAudit.completion_le_iff _ _ _ _).mpr
  intro window member
  obtain ⟨moved, present, rfl⟩ := List.mem_map.mp member
  obtain ⟨op, inside, rfl⟩ := List.mem_map.mp present
  have localBound := (TextResourceAudit.completion_le_iff _ _ _ _).mp saved _
    (List.mem_map.mpr ⟨op, inside, rfl⟩)
  change (instantiateOp bindings epoch op).startAt.toNs env +
    opHoldNsAt timing env (instantiateOp bindings epoch op).kind ≤ _
  rw [finish timing env bindings epoch op (List.all_eq_true.mp checked op inside)]
  exact Nat.add_le_add_left localBound epoch

#verify_clean finish
#verify_clean completion
end FormalRV.QParamSpecSys.InstantiationTiming
