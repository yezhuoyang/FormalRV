import FormalRV.QParamSpecSys.Normalization.NamedOperandTemplate

/-! Boundary controls for named-base proof reuse. Relocation must preserve every field,
including workspace and consumption, while unsupported affine shapes fail the shape check. -/
namespace FormalRV.Examples.ScalableResourceBounds.NamedOperandControls
open FormalRV.System.SysProg FormalRV.QEC.Parametric FormalRV.QParamSpecSys Materialize
set_option autoImplicit false
set_option maxRecDepth 10000

def base : IdxExpr := .var "base"
def site : Site := ⟨.anc, .add base (.lit 7), some (.add base (.lit 9)), some 2⟩
def op : SysOp := {
  kind := .requestMagic 0, qubits := [site], startAt := ⟨.lit 3, .us⟩,
  work := [site], consumes := [site], reads := [⟨base, .add base (.lit 2), .syndrome⟩],
  writes := [⟨.add base (.lit 3), .add base (.lit 4), .c⟩] }

theorem all_operand_fields (seed delta epoch : Nat) (env : String → Nat) :
    OperandNormalization.operation env (instantiateOp [("base", seed + delta)] epoch op) =
      ClockTranslation.operation env epoch
        (RegisterOffset.operation env (fun _ ↦ delta) (fun _ ↦ delta)
          (instantiateOp [("base", seed)] 0 op)) :=
  NamedOperandTemplate.operation_normalized (fun _ ↦ "base") (fun _ ↦ "base")
    [("base", seed)] [("base", seed + delta)] env (fun _ ↦ delta) (fun _ ↦ delta)
    (by intro reg; rfl) (by intro reg; rfl) (by intro reg; rfl)
    (by intro reg; rfl) (by intro reg; rfl) (by intro reg; rfl)
    epoch op (by decide +kernel)

theorem unit_conversion (seed epoch : Nat) :
    (instantiateOp [("base", seed)] epoch op).startAt.toNs (fun _ ↦ 0) = epoch + 3000 := rfl

theorem closed_arithmetic_accepted : NamedOperandTemplate.address "base"
    (.add base (.mod (.div (.pow (.lit 3) (.lit 4)) (.lit 2)) (.lit 7))) = true := by rfl

theorem subtraction_rejected :
    NamedOperandTemplate.address "base" (.sub base (.lit 1)) = false := rfl

theorem subtraction_is_not_relocation :
    (.sub base (.lit 1) : IdxExpr).eval (fun (_ : String) ↦ 1) ≠
      (.sub base (.lit 1) : IdxExpr).eval (fun (_ : String) ↦ 0) + 1 := by decide +kernel

theorem workspace_checked : NamedOperandTemplate.operation (fun _ ↦ "base") (fun _ ↦ "base")
    {op with work := [⟨.anc, .var "missing", none, none⟩]} = false := rfl

theorem consumption_checked : NamedOperandTemplate.operation (fun _ ↦ "base") (fun _ ↦ "base")
    {op with consumes := [⟨.anc, .var "missing", none, none⟩]} = false := rfl

theorem record_endpoint_checked : NamedOperandTemplate.operation (fun _ ↦ "base") (fun _ ↦ "base")
    {op with reads := [⟨base, .var "missing", .syndrome⟩]} = false := rfl

theorem changing_payload_rejected : NamedOperandTemplate.operation (fun _ ↦ "base")
    (fun _ ↦ "base") {op with kind := .requestAncilla base} = false := rfl

theorem changing_time_rejected : NamedOperandTemplate.operation (fun _ ↦ "base") (fun _ ↦ "base")
    {op with startAt := ⟨base, .ns⟩} = false := rfl

#verify_clean all_operand_fields
#verify_clean unit_conversion
#verify_clean closed_arithmetic_accepted
#verify_clean subtraction_rejected
#verify_clean subtraction_is_not_relocation
#verify_clean workspace_checked
#verify_clean consumption_checked
#verify_clean record_endpoint_checked
#verify_clean changing_payload_rejected
#verify_clean changing_time_rejected
end FormalRV.Examples.ScalableResourceBounds.NamedOperandControls
