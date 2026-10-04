import FormalRV.Compile.System.Physical.SystemFrameLocality
import FormalRV.Compile.System.Physical.SystemNativeOrdering
import FormalRV.QParamSpecSys.Instrument.SystemGuardLocality

/-! Mixed conditional-frame/physical commutation. The actual selector's record footprint
must exclude the other instruction's writes. The existing guard framework retains every
outcome and the native physical laws supply quantum locality, including reset channels. -/
namespace FormalRV.Compile.SystemFramePairs

open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QParamPPM.Instrument
open FormalRV.Framework.PauliSem SignedPauliMatrix SystemNativeIdentity SystemNativePairs
open SystemInstrumentQuantum SystemInstrumentTransport SystemGuardLocality
set_option autoImplicit false

variable {width : Nat}

theorem records_preserved (keys : List Protocol.RecordKey) (action : Identity width)
    (outside : ∀ key ∈ records action, SystemNativeOrdering.recordOrigin key ∉ keys) :
    Preserves keys action.step := by
  cases action with
  | prepare | retire => exact channel_preserves keys _
  | single | cnot =>
    intro state outputs ran next member
    cases ran
    simp only [List.mem_singleton] at member
    subst next
    exact fun _ _ ↦ rfl
  | measure q reg index =>
    have absent := outside (reg, index) (by simp [records])
    cases reg with
    | c => exact measurement_preserves keys _ (.c, index) absent
    | m => exact measurement_preserves keys _ (.syndrome, index) absent
  | service =>
    intro state outputs ran next member
    cases ran
    simp only [List.mem_singleton] at member
    subst next
    exact fun _ _ ↦ rfl

/-- Original band grouping is retained; it is not replaced with one flattened parity. -/
theorem mixed (env : SystemInstrument.Environment) (op : SysOp) (word : PauliString)
    (action : Identity width) (valid : Valid action)
    (quantum : ∀ q ∈ wires action, pauliAt word q.val = .I)
    (classical : ∀ key ∈ records action,
      SystemNativeOrdering.recordOrigin key ∉ Protocol.recordKeys env op.reads) :
    SystemInstrumentOutcomes.Commutes (SystemFrameExecution.step width env op word) action.step :=
  SystemGuardCommutation.guard_left _ _ _
    (selector_stable env op.reads _ (records_preserved _ action classical))
    (SystemFrameLocality.physical word action valid quantum)

def check (env : SystemInstrument.Environment) (op : SysOp) (word : PauliString)
    (action : Identity width) : Bool :=
  decide (Valid action) &&
    (wires action).all (fun q ↦ decide (pauliAt word q.val = .I)) &&
    (records action).all (fun key ↦
      !(Protocol.recordKeys env op.reads).contains (SystemNativeOrdering.recordOrigin key))

theorem sound (env : SystemInstrument.Environment) (op : SysOp) (word : PauliString)
    (action : Identity width) (accepted : check env op word action = true) :
    SystemInstrumentOutcomes.Commutes
      (SystemFrameExecution.step width env op word) action.step := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at accepted
  apply mixed env op word action accepted.1.1
  · intro q member
    exact of_decide_eq_true (List.all_eq_true.mp accepted.1.2 q member)
  · intro key member present
    have excluded := List.all_eq_true.mp accepted.2 key member
    simp [present] at excluded

#verify_clean records_preserved
#verify_clean mixed
#verify_clean sound

end FormalRV.Compile.SystemFramePairs
