import FormalRV.Compile.System.Physical.SystemFrameChart
import FormalRV.Compile.System.Physical.SystemFrameWidening

/-! Caller-width-independent checking for data-frame gadget charts. The checked arena supplies
the data bounds once; every frame then uses only its local reader. Widening correctness proves
agreement with the full native reader without evaluating any caller-width Pauli word. -/
namespace FormalRV.Compile.SystemFrameLocalChart

open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QParamPPM.Instrument
open SystemPhysicalArena SystemInstrument SystemInstrumentTransport SystemInstrumentSummary
open SystemFrameChart
set_option autoImplicit false

variable {n : Nat} {space : Space} {arena : SystemEncoder.Block n}

def check (_ : Certificate space arena) (env : Environment) (op : SysOp) : Bool :=
  if op.kind = .pauliFrameUpdate then
    arena.reg == .data && (SystemFrameExecution.read (n + 2) arena.base env op).isSome
  else true

/-- The executable check is definitionally independent of all caller namespace capacities. -/
theorem capacity_independent (c : Certificate space arena) (otherSpace : Space)
    (other : Certificate otherSpace arena) : check c = check other := rfl

theorem sound (c : Certificate space arena) (env : Environment) (op : SysOp)
    (accepted : check c env op = true) : SystemFrameChart.check c env op = true := by
  by_cases frame : op.kind = .pauliFrameUpdate
  · simp only [check, if_pos frame, Bool.and_eq_true, beq_iff_eq] at accepted
    have fits : arena.base + (n + 2) ≤ space.data := by
      simpa only [accepted.1, Space.capacity] using c.inside
    unfold SystemFrameChart.check
    rw [if_pos frame]
    cases parsed : SystemFrameExecution.read (n + 2) arena.base env op with
    | none => simp [parsed] at accepted
    | some word =>
      simp only [decide_eq_true_eq]
      have nativeRead := SystemFrameWidening.read space (n + 2) arena.base fits env op word parsed
      simpa only [Certificate.start, accepted.1, Space.offset] using nativeRead
  · simp only [SystemFrameChart.check, if_neg frame]

theorem audited (c : Certificate space arena) (onCall : String → List Nat → Nat → Bool)
    (env : Environment) (offset : Nat) (program : SysProg)
    (accepted : SystemInstrumentAudit.check (fun env _ op ↦ check c env op) onCall
      env offset program = true) :
    SystemInstrumentAudit.check (fun env _ op ↦ SystemFrameChart.check c env op) onCall
      env offset program = true :=
  SystemInstrumentAudit.check_imp _ _ onCall onCall (fun env _ op ↦ sound c env op)
    (fun _ _ _ proof ↦ proof) env offset program accepted

theorem execute_chart (c : Certificate space arena) (gadgets : List SysGadget)
    (globals : Materialize.Bindings) (fuel : Nat) (env : Environment) (offset : Nat)
    (program : SysProg) (onCall : String → List Nat → Nat → Bool)
    (calls : ∀ name args start, onCall name args start = true →
      Transports (SystemNativeInstrument.coordinates c)
        (SystemInstrumentConservation.dispatch (native c) gadgets globals fuel name args start)
        (SystemInstrumentConservation.dispatch (framed c) gadgets globals fuel name args start))
    (accepted : SystemInstrumentAudit.check (fun env _ op ↦ check c env op) onCall
      env offset program = true) :
    Transports (SystemNativeInstrument.coordinates c)
      (execute (native c) gadgets globals fuel env offset program)
      (execute (framed c) gadgets globals fuel env offset program) :=
  SystemFrameChart.execute_chart c gadgets globals fuel env offset program onCall calls
    (audited c onCall env offset program accepted)

theorem summary (c : Certificate space arena) (gadgets : List SysGadget)
    (globals : Materialize.Bindings) (fuel : Nat) (env : Environment) (offset : Nat)
    (program : SysProg) (onCall : String → List Nat → Nat → Bool)
    (calls : ∀ name args start, onCall name args start = true →
      Transports (SystemNativeInstrument.coordinates c)
        (SystemInstrumentConservation.dispatch (native c) gadgets globals fuel name args start)
        (SystemInstrumentConservation.dispatch (framed c) gadgets globals fuel name args start))
    (accepted : SystemInstrumentAudit.check (fun env _ op ↦ check c env op) onCall
      env offset program = true) (result : Summary (FramedDensity c))
    (proved : Realizes (execute (framed c) gadgets globals fuel env offset program) result) :
    Realizes (execute (native c) gadgets globals fuel env offset program)
      (SystemGadgetSummary.nativeOutput c result) :=
  SystemFrameChart.summary c gadgets globals fuel env offset program onCall calls
    (audited c onCall env offset program accepted) result proved

#verify_clean sound
#verify_clean capacity_independent
#verify_clean audited
#verify_clean execute_chart
#verify_clean summary

end FormalRV.Compile.SystemFrameLocalChart
