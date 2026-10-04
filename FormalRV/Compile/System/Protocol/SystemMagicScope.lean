import FormalRV.Compile.System.Protocol.SystemPresence

/-! Local identity and clock transport for repeated factory requests. These facts do not
specify a factory's quantum output. Its implementation and source encoding remain separate
contracts; canonical resource admission checks every reserved service and lifetime. -/
namespace FormalRV.Compile.SystemMagicScope
open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QEC.Parametric
open SystemInstrument
set_option autoImplicit false

def stride (base : IdxExpr) (binder : String) (width : Nat) : IdxExpr :=
  .add base (.mul (.var binder) (.lit width))

theorem stride_eval (base : IdxExpr) (binder : String) (width : Nat)
    (fresh : IndexScope.absent binder base = true) (env : String → Nat) (i : Nat) :
    (stride base binder width).eval (SystemInstrument.bind env binder i) =
      base.eval env + i * width := by
  have unchanged := IndexScope.independent binder base fresh env [] i
  change base.eval (SystemInstrument.bind env binder i) = base.eval env at unchanged
  simp [stride, nexpr_eval, SystemInstrument.bind, unchanged]

theorem keys (base : IdxExpr) (binder : String) (width : Nat)
    (fresh : IndexScope.absent binder base = true) (env : String → Nat) (i : Nat) :
    siteKeysAt (SystemInstrument.bind env binder i) 1
      (SystemSites.encode .anc (stride base binder width) (.lit width)) =
      (List.range width).map (fun j ↦ (Reg.anc, base.eval env + i * width + j)) := by
  rw [SystemSites.encode_keys, stride_eval base binder width fresh]
  rfl

theorem separate_jobs (base width i j x y : Nat) (order : i < j)
    (hx : x < width) :
    base + i * width + x < base + j * width + y := by
  have step : (i + 1) * width ≤ j * width := Nat.mul_le_mul_right width order
  simp only [Nat.add_mul, Nat.one_mul] at step
  omega

theorem entry_clock (start : IdxExpr) (binder : String)
    (fresh : IndexScope.absent binder start = true) (env : String → Nat)
    (offset i latency : Nat) :
    offset + i * latency + start.eval (SystemInstrument.bind env binder i) =
      offset + i * latency + start.eval env := by
  have unchanged := IndexScope.independent binder start fresh env [] i
  change start.eval (SystemInstrument.bind env binder i) = start.eval env at unchanged
  rw [unchanged]

theorem service_windows (origin latency i j : Nat) (order : i < j) :
    origin + i * latency + latency ≤ origin + j * latency := by
  have step : (i + 1) * latency ≤ j * latency := Nat.mul_le_mul_right latency order
  simp only [Nat.add_mul, Nat.one_mul] at step
  omega

theorem captured_workspace :
    (stride (.var "rv_m") "rv_m" 2).eval
      (SystemInstrument.bind (fun _ ↦ 3) "rv_m" 0) = 0 := rfl

#verify_clean stride_eval
#verify_clean keys
#verify_clean separate_jobs
#verify_clean entry_clock
#verify_clean service_windows
#verify_clean captured_workspace
end FormalRV.Compile.SystemMagicScope
