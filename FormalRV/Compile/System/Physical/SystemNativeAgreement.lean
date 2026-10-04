import FormalRV.Compile.System.Physical.SystemNativeIdentity
import FormalRV.QParamSpecSys.Instrument.SystemInstrumentAudit

/-! Checked local gadget bodies can run with a shared native arena. Nested calls use the same
opaque handler on both sides; their contracts remain the responsibility of their own proofs.
The source walk preserves loop environments, call actuals and guard-entry snapshot semantics. -/
namespace FormalRV.Compile.SystemNativeAgreement

set_option autoImplicit false

open Matrix FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QParamPPM.Instrument
open SystemPhysicalArena SystemInstrumentTransport SystemInstrument

theorem result_id {α : Type*} (result : Result α) : resultMap id result = result := by
  cases result with
  | error => rfl
  | ok states => change Except.ok (states.map id) = Except.ok states; rw [List.map_id]

theorem self_transport {α : Type*} (step : Step α) : Transports id step step := by
  intro state
  rw [result_id]
  rfl

variable {n m : Nat} {space : Space}
  {localArena : SystemEncoder.Block n} {callerArena : SystemEncoder.Block m}

def check (localProof : Certificate space localArena) (caller : Certificate space callerArena)
    (env : Environment) (offset : Nat) (program : SysProg) : Bool :=
  SystemInstrumentAudit.check (fun env _ op ↦ SystemNativeIdentity.agrees localProof caller env op)
    (fun _ _ _ ↦ true) env offset program

theorem run_eq (localProof : Certificate space localArena)
    (caller : Certificate space callerArena)
    (calls : Calls (Matrix (Fin (2 ^ space.width)) (Fin (2 ^ space.width)) ℂ))
    (env : Environment) (offset : Nat) (program : SysProg)
    (accepted : check localProof caller env offset program = true) :
    run (SystemNativeInstrument.leaf localProof) calls env offset program =
      run (SystemNativeInstrument.leaf caller) calls env offset program := by
  have transport := SystemInstrumentAudit.run_checked id
    (SystemNativeInstrument.leaf localProof) (SystemNativeInstrument.leaf caller) calls calls
    (fun env _ op ↦ SystemNativeIdentity.agrees localProof caller env op) (fun _ _ _ ↦ true)
    (fun env offset op valid ↦ by
      rw [SystemNativeIdentity.agrees_leaf localProof caller env offset op valid]
      exact self_transport _) (fun _ _ _ _ ↦ self_transport _) env offset program accepted
  funext state
  have h := transport state
  rw [result_id] at h
  exact h

/-- Depth-zero execution preserves the original call-fuel errors as well as successful leaves. -/
theorem execute_zero_eq (localProof : Certificate space localArena)
    (caller : Certificate space callerArena) (gadgets : List SysGadget)
    (globals : Materialize.Bindings) (env : Environment) (offset : Nat) (program : SysProg)
    (accepted : check localProof caller env offset program = true) :
    execute (SystemNativeInstrument.leaf localProof) gadgets globals 0 env offset program =
      execute (SystemNativeInstrument.leaf caller) gadgets globals 0 env offset program :=
  run_eq localProof caller _ env offset program accepted

#verify_clean result_id
#verify_clean self_transport
#verify_clean run_eq
#verify_clean execute_zero_eq

end FormalRV.Compile.SystemNativeAgreement
