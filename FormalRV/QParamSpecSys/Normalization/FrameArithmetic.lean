import FormalRV.QParamSpecSys.Normalization.PayloadNormalization

/-! Algebra for composing existing register and clock transports. These equalities let nested
caller frames reuse one local execution certificate without revisiting primitive instructions. -/
namespace FormalRV.QParamSpecSys.FrameArithmetic
open FormalRV.System.SysProg FormalRV.QEC.Parametric
set_option autoImplicit false

theorem site_add (env : String → Nat) (a b : Reg → Nat) (value : Site) :
    RegisterOffset.site env b (RegisterOffset.site env a value) =
      RegisterOffset.site env (fun reg ↦ a reg + b reg) value := by
  cases endpoint : value.hi <;>
    simp [RegisterOffset.site, endpoint, nexpr_eval, Nat.add_assoc]

theorem band_add (env : String → Nat) (a b : CReg → Nat) (value : RecordBand) :
    RegisterOffset.band env b (RegisterOffset.band env a value) =
      RegisterOffset.band env (fun reg ↦ a reg + b reg) value := by
  simp [RegisterOffset.band, nexpr_eval, Nat.add_assoc]

theorem register_add (env : String → Nat) (qa qb : Reg → Nat) (ca cb : CReg → Nat)
    (op : SysOp) :
    RegisterOffset.operation env qb cb (RegisterOffset.operation env qa ca op) =
      RegisterOffset.operation env (fun reg ↦ qa reg + qb reg)
        (fun reg ↦ ca reg + cb reg) op := by
  simp only [RegisterOffset.operation, List.map_map, Function.comp_def, site_add, band_add]

theorem register_clock (env : String → Nat) (q : Reg → Nat) (c : CReg → Nat)
    (epoch : Nat) (op : SysOp) :
    RegisterOffset.operation env q c (ClockTranslation.operation env epoch op) =
      ClockTranslation.operation env epoch (RegisterOffset.operation env q c op) := rfl

theorem clock_add (env : String → Nat) (a b : Nat) (op : SysOp) :
    ClockTranslation.operation env b (ClockTranslation.operation env a op) =
      ClockTranslation.operation env (a + b) op := by
  simp [ClockTranslation.operation, Time.toNs, nexpr_eval, Nat.add_assoc]

theorem payload_register (env : String → Nat) (q : Reg → Nat) (c : CReg → Nat)
    (op : SysOp) :
    PayloadNormalization.operation env (RegisterOffset.operation env q c op) =
      RegisterOffset.operation env q c (PayloadNormalization.operation env op) := rfl

theorem payload_clock (env : String → Nat) (epoch : Nat) (op : SysOp) :
    PayloadNormalization.operation env (ClockTranslation.operation env epoch op) =
      ClockTranslation.operation env epoch (PayloadNormalization.operation env op) := rfl

#verify_clean site_add
#verify_clean band_add
#verify_clean register_add
#verify_clean register_clock
#verify_clean clock_add
#verify_clean payload_register
#verify_clean payload_clock
end FormalRV.QParamSpecSys.FrameArithmetic
