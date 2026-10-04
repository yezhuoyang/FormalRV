import FormalRV.Compile.System.Physical.SystemPhysicalInstrument
import FormalRV.QParamSpecSys.Instrument.SystemInstrumentSuccess

/-! The strict physical adapter succeeds when its actual operand/action reader accepts.
Unsupported instructions remain errors; this rule supplies no resource or fidelity assumptions. -/
namespace FormalRV.Compile.SystemPhysicalSuccess
open FormalRV.QParamSpecSys FormalRV.System.SysProg
open SystemInstrumentSequence SystemPhysicalInstrument
set_option autoImplicit false

theorem action_succeeds {n : Nat} (action : Action n) : Succeeds action.step := by
  intro state
  cases action <;> exact ⟨_, rfl⟩

theorem leaf_succeeds {n : Nat} (block : SystemEncoder.Block n) (env : String → Nat)
    (offset : Nat) (op : SysOp) (accepted : (read env block op).isSome = true) :
    Succeeds (leaf block env offset op) := by
  cases found : read env block op with
  | none => simp [found] at accepted
  | some action => simpa only [leaf, found] using action_succeeds action

#verify_clean action_succeeds
#verify_clean leaf_succeeds
end FormalRV.Compile.SystemPhysicalSuccess
