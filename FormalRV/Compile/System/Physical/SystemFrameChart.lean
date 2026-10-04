import FormalRV.Compile.System.Physical.WireObservationPauli
import FormalRV.Compile.System.Physical.SystemFrameNative
import FormalRV.Compile.System.Physical.SystemFrameSpectators
import FormalRV.Compile.System.Physical.SystemGadgetSummary
import FormalRV.QParamSpecSys.Instrument.SystemInstrumentAudit

/-! Checked local-to-native frame transport, composed with the existing physical backend.
The check compares parsed Pauli words at actual addresses, never quantum matrices. Scoped
caller proofs use the existing interpreter audit and opaque call contracts. Neither matching
errors nor ideal service identity establish successful execution or resource admission. -/
namespace FormalRV.Compile.SystemFrameChart

open Matrix FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QParamPPM.Instrument
open FormalRV.Framework.PauliSem SystemPhysicalArena SystemInstrument SystemInstrumentTransport
open SystemInstrumentSummary SignedPauliMatrix
open scoped Kronecker
set_option autoImplicit false

variable {n : Nat} {space : Space} {arena : SystemEncoder.Block n}

abbrev Hidden (c : Certificate space arena) :=
  Fin (2 ^ (space.width - c.start - (n + 2)) * 2 ^ c.start)

abbrev FramedDensity (c : Certificate space arena) :=
  SystemFrameSpectators.Density (S := Hidden c) (n + 2)

noncomputable def native (c : Certificate space arena) :=
  SystemFrameNative.leaf space (SystemNativeInstrument.leaf c)

noncomputable def framed (c : Certificate space arena) : Leaf (FramedDensity c) :=
  SystemFrameSpectators.leaf (n + 2) arena.base (SystemFramedInstrument.leaf arena)

def check (c : Certificate space arena) (env : Environment) (op : SysOp) : Bool :=
  if op.kind = .pauliFrameUpdate then
    match SystemFrameExecution.read (n + 2) arena.base env op with
    | none => false
    | some word => decide (SystemFrameNative.read space env op =
        some (AddressedPauliMatrix.ambient space.width (n + 2) (c.start + ·) word))
  else true

theorem step_chart (c : Certificate space arena) (env : Environment) (op : SysOp)
    (word : PauliString) :
    Transports (SystemNativeInstrument.coordinates c)
      (SystemFrameExecution.step space.width env op
        (AddressedPauliMatrix.ambient space.width (n + 2) (c.start + ·) word))
      (SystemFrameSpectators.step (S := Hidden c) (n + 2) env op word) := by
  intro state
  change resultMap (SystemNativeInstrument.coordinates c)
      (if selected env op.reads state.records then _ else _) =
    if selected env op.reads state.records then _ else _
  split
  · exact channel_map (SystemNativeInstrument.coordinates c)
      (fun ρ ↦ signedMatrix space.width
        (AddressedPauliMatrix.ambient space.width (n + 2) (c.start + ·) word) * ρ *
        (signedMatrix space.width
          (AddressedPauliMatrix.ambient space.width (n + 2) (c.start + ·) word))ᴴ)
      (fun ρ ↦ (1 ⊗ₖ signedMatrix (n + 2) word) * ρ * (1 ⊗ₖ signedMatrix (n + 2) word)ᴴ)
      (by intro ρ
          dsimp only [SystemNativeInstrument.coordinates]
          rw [SystemNativeChannels.conjugation, WireObservationPauli.contiguous]) state
  · exact SystemInstrumentTransport.pure _ state

theorem leaf_chart (c : Certificate space arena) (env : Environment) (offset : Nat)
    (op : SysOp) (accepted : check c env op = true) :
    Transports (SystemNativeInstrument.coordinates c)
      (native c env offset op) (framed c env offset op) := by
  unfold native framed SystemFrameNative.leaf SystemFrameSpectators.leaf
  by_cases frame : op.kind = .pauliFrameUpdate
  · simp only [if_pos frame]
    unfold check at accepted
    rw [if_pos frame] at accepted
    cases found : SystemFrameExecution.read (n + 2) arena.base env op with
    | none => simp [found] at accepted
    | some word =>
      simp only [found, decide_eq_true_eq] at accepted
      rw [accepted]
      exact step_chart c env op word
  · simp only [if_neg frame]
    exact SystemNativeInstrument.leaf_chart c env offset op

/-- Loops and guards reuse the scoped audit; a call is checked through its own contract. -/
theorem run_chart (c : Certificate space arena)
    (ca : Calls (AddressedPauliMatrix.Density space.width)) (cb : Calls (FramedDensity c))
    (onCall : String → List Nat → Nat → Bool)
    (calls : ∀ name args offset, onCall name args offset = true →
      Transports (SystemNativeInstrument.coordinates c) (ca name args offset) (cb name args offset))
    (env : Environment) (offset : Nat) (program : SysProg)
    (accepted : SystemInstrumentAudit.check (fun env _ op ↦ check c env op) onCall
      env offset program = true) :
    Transports (SystemNativeInstrument.coordinates c)
      (run (native c) ca env offset program) (run (framed c) cb env offset program) :=
  SystemInstrumentAudit.run_checked _ _ _ ca cb _ onCall (leaf_chart c) calls
    env offset program accepted

/-- Actual lexical dispatch is used on both sides; no successful callee result is invented. -/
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
      (execute (framed c) gadgets globals fuel env offset program) := by
  rw [SystemInstrumentConservation.execute_eq_run_dispatch,
    SystemInstrumentConservation.execute_eq_run_dispatch]
  exact run_chart c _ _ onCall calls env offset program accepted

/-- A local framed summary yields the full native result, including records and all branches. -/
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
      (SystemGadgetSummary.nativeOutput c result) := by
  intro state
  apply SystemNativeInstrument.result_injective c
  rw [execute_chart c gadgets globals fuel env offset program onCall calls accepted, proved]
  exact (SystemNativeInstrument.result_roundtrip c _).symm

#verify_clean step_chart
#verify_clean leaf_chart
#verify_clean run_chart
#verify_clean execute_chart
#verify_clean summary

end FormalRV.Compile.SystemFrameChart
