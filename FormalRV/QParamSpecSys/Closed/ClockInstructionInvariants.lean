import FormalRV.QParamSpecSys.Instrument.SystemPathClock
import FormalRV.QParamSpecSys.LowerBounds.ServiceWorkTransport

/-! Time translation does not change SSA identities or the domain of schedule-independent
instruction bounds. A chosen delay increases a concrete completion time, not a causal floor.
-/
namespace FormalRV.QParamSpecSys.ClockInstructionInvariants

open FormalRV.System.SysProg ProgramResourceBounds
set_option autoImplicit false

theorem ssa (env : String → Nat) (delta : Nat) (ops : List SysOp) :
    WholeTraceSSA.check env (ops.map (ClockTranslation.operation env delta)) =
      WholeTraceSSA.check env ops := by
  simp only [WholeTraceSSA.check, WholeTraceSSA.identities, WholeTraceSSA.allocations,
    ProtocolSSA.writes, List.flatMap_map, ClockTranslation.operation]
  rfl

theorem same_instructions (env : String → Nat) (delta : Nat) (original candidate : List SysOp) :
    SameInstructions (original.map (ClockTranslation.operation env delta)) candidate ↔
      SameInstructions original candidate := by
  simp only [SameInstructions, List.map_map, Function.comp_def, withoutStart,
    ClockTranslation.operation]
  rfl

#verify_clean ssa
#verify_clean same_instructions

end FormalRV.QParamSpecSys.ClockInstructionInvariants
