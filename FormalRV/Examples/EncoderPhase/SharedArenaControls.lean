import FormalRV.Examples.EncoderPhase.SharedArena

/-! Nonvacuity and source-scope controls for the native agreement checker. These concern
quantum transport only; passing them does not admit guarded or repeated-record resource traces. -/
namespace FormalRV.Examples.EncoderPhase.SharedArenaControls

set_option autoImplicit false

open FormalRV.Compile FormalRV.System.SysProg FormalRV.QParamSpecSys
open SharedArena DeclaredOffset SystemNativeIdentity

def env0 : String → Nat := fun _ ↦ 0
def callLoop : SysProg := .forRange "i" (.lit 3) (.lit 5) ⟨.lit 100, .ns⟩
  (.call "g" [.var "i"] ⟨.lit 7, .ns⟩)
def knownCall (name : String) (args : List Nat) (start : Nat) : Bool :=
  decide (name = "g" ∧ ((args = [3] ∧ start = 27) ∨ (args = [4] ∧ start = 127)))

theorem exact_call_queries :
    SystemInstrumentAudit.check (fun _ _ _ ↦ false) knownCall env0 20 callLoop = true := by
  decide +kernel

theorem wrong_call_time_rejected :
    SystemInstrumentAudit.check (fun _ _ _ ↦ false) knownCall env0 21 callLoop = false := by
  decide +kernel

def rangeBody (lo hi : Nat) : SysProg :=
  .forRange "base" (.lit lo) (.lit hi) ⟨.lit 3300, .ns⟩ body

theorem local_range_checked :
    SystemNativeAgreement.check placement caller env0 0 (rangeBody 2 3) = true ∧
    SystemNativeAgreement.check placement caller env0 0 (rangeBody 1 3) = false ∧
    SystemNativeAgreement.check caller caller env0 0 (rangeBody 0 3) = true := by
  decide +kernel

theorem inner_binding_shadows_outer :
    SystemNativeAgreement.check placement caller env0 0
      (.forRange "base" (.lit 0) (.lit 2) ⟨.lit 3300, .ns⟩ (rangeBody 2 3)) = true := by
  decide +kernel

def unsupported : SysOp :=
  { (ops.get ⟨1, by decide +kernel⟩) with kind := .gate1q 3 }

/-- Agreement rejects unsupported leaves even when both readers fail in the same way. -/
theorem common_failure_rejected :
    read placement env0 unsupported = none ∧ read caller env0 unsupported = none ∧
    agrees placement caller env0 unsupported = false := by decide +kernel

theorem guard_does_not_hide_failed_body :
    SystemNativeAgreement.check placement caller env0 0
      (.guard [] (.op unsupported)) = false := by decide +kernel

theorem native_identities_distinguish :
    (Identity.cnot (2 : Fin 7) 3 ≠ .cnot 3 2) ∧
    (Identity.single (2 : Fin 7) .s ≠ .single 2 .sdg) ∧
    (Identity.measure (2 : Fin 7) .m 0 ≠ .measure 2 .m 1) ∧
    (Identity.prepare [(2 : Fin 7), 3] ≠ .retire [2, 3]) := by decide +kernel

#verify_clean exact_call_queries
#verify_clean wrong_call_time_rejected
#verify_clean local_range_checked
#verify_clean inner_binding_shadows_outer
#verify_clean common_failure_rejected
#verify_clean guard_does_not_hide_failed_body
#verify_clean native_identities_distinguish

end FormalRV.Examples.EncoderPhase.SharedArenaControls
