import FormalRV.Examples.EncoderPhase.NativeCaller
import FormalRV.Compile.System.Physical.SystemNativeAgreement

/-! The three-wire local gadget theorem is reused by a shared five-wire ancilla interpreter.
The caller retains the original program, parameters, times, records and machine certificate. -/
namespace FormalRV.Examples.EncoderPhase.SharedArena

set_option autoImplicit false

open Matrix FormalRV.Compile FormalRV.System.SysProg FormalRV.QParamSpecSys
open SystemPhysicalArena SystemInstrument SystemInstrumentQuantum DeclaredOffset

def callerArena : SystemEncoder.Block 3 := ⟨.anc, 0⟩
def caller := (certify space callerArena).get (by decide +kernel)
def body := (program.gadgets.get ⟨0, by decide +kernel⟩).body
def calleeEnv := Materialize.envOf [("base", 2)]

theorem body_agrees : SystemNativeAgreement.check placement caller calleeEnv 0 body = true := by
  decide +kernel

theorem dispatch_agrees :
    execute (SystemNativeInstrument.leaf placement) program.gadgets program.witness 1 env 0
      program.body =
    execute (SystemNativeInstrument.leaf caller) program.gadgets program.witness 1 env 0
      program.body := by
  change execute (SystemNativeInstrument.leaf placement) program.gadgets program.witness 0
      calleeEnv 0 body =
    execute (SystemNativeInstrument.leaf caller) program.gadgets program.witness 0 calleeEnv 0 body
  exact SystemNativeAgreement.execute_zero_eq placement caller _ _ _ _ _ body_agrees

theorem complete (state : DensityState (Fin (2 ^ space.width))) :
    execute (SystemNativeInstrument.leaf caller) program.gadgets program.witness 1 env 0
      program.body state = NativeCaller.output state ∧
    TextResourceAudit.ScheduledMatches certificate 5 3300 := by
  rw [← dispatch_agrees]
  exact NativeCaller.complete_with_resources state

def arenaAt (base : Fin 3) : SystemEncoder.Block 1 := ⟨.anc, base.val⟩
def placedAt (base : Fin 3) : Certificate space (arenaAt base) :=
  ⟨Or.inl rfl, by have h := base.isLt; change base.val + 3 ≤ 5; omega⟩

theorem three_scopes : ∀ base : Fin 3,
    SystemNativeAgreement.check (placedAt base) caller
      (Materialize.envOf [("base", base.val)]) 0 body = true := by
  decide +kernel

def wideSpace : Space := ⟨100003, 2⟩
def wideCallerArena : SystemEncoder.Block 100001 := ⟨.anc, 0⟩
def farArena : SystemEncoder.Block 1 := ⟨.anc, 100000⟩
def wideCaller := (certify wideSpace wideCallerArena).get (by decide +kernel)
def farPlacement := (certify wideSpace farArena).get (by decide +kernel)

/-- Agreement checks addresses and opcodes, without materializing either Hilbert space. -/
theorem large_scope : SystemNativeAgreement.check farPlacement wideCaller
    (Materialize.envOf [("base", 100000)]) 0 body = true := by decide +kernel

/-- Agreement cannot certify a local body whose actual operands escape the local arena. -/
theorem wrong_scope_rejected : SystemNativeAgreement.check placement caller
    (Materialize.envOf [("base", 1)]) 0 body = false := by decide +kernel

#verify_clean body_agrees
#verify_clean dispatch_agrees
#verify_clean complete
#verify_clean three_scopes
#verify_clean large_scope
#verify_clean wrong_scope_rejected

end FormalRV.Examples.EncoderPhase.SharedArena
