import FormalRV.QParamSpecSys.Normalization.OperandNormalization

/-! Algebraic source bridges for register relocation. These equations normalize
only operand expressions, never traces or resource executions. -/
namespace FormalRV.QParamSpecSys.RegisterOffsetEquations
open FormalRV.System.SysProg FormalRV.QEC.Parametric
set_option autoImplicit false

theorem compose (env : String → Nat) (qa qb : Reg → Nat) (ca cb : CReg → Nat) (op : SysOp) :
    RegisterOffset.operation env qb cb (RegisterOffset.operation env qa ca op) =
      RegisterOffset.operation env (fun reg ↦ qa reg + qb reg) (fun reg ↦ ca reg + cb reg) op := by
  have sites (value : Site) : RegisterOffset.site env qb (RegisterOffset.site env qa value) =
      RegisterOffset.site env (fun reg ↦ qa reg + qb reg) value := by
    cases endpoint : value.hi <;> simp [RegisterOffset.site, endpoint, nexpr_eval, Nat.add_assoc]
  have bands (value : RecordBand) : RegisterOffset.band env cb (RegisterOffset.band env ca value) =
      RegisterOffset.band env (fun reg ↦ ca reg + cb reg) value := by
    simp [RegisterOffset.band, nexpr_eval, Nat.add_assoc]
  simp only [RegisterOffset.operation, List.map_map, Function.comp_def, sites, bands]

theorem normalize (env : String → Nat) (quantum : Reg → Nat) (classical : CReg → Nat) (op : SysOp) :
    RegisterOffset.operation env quantum classical (OperandNormalization.operation env op) =
      RegisterOffset.operation env quantum classical op := by
  simpa only [Nat.zero_add] using compose env (fun _ ↦ 0) quantum (fun _ ↦ 0) classical op

theorem clock (env : String → Nat) (quantum : Reg → Nat) (classical : CReg → Nat)
    (epoch : Nat) (op : SysOp) :
    RegisterOffset.operation env quantum classical (ClockTranslation.operation env epoch op) =
      ClockTranslation.operation env epoch (RegisterOffset.operation env quantum classical op) := rfl

#verify_clean compose
#verify_clean normalize
#verify_clean clock
end FormalRV.QParamSpecSys.RegisterOffsetEquations
