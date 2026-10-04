import FormalRV.QParamSpecSys.SourceAssembly.MixedPlanClock

/-! Source-linked clock transport for the canonical expansion relation. The proof
recurses over saved evidence, with a quantified loop rule; it does not materialize
a new trace. Even the zero shift is established without evaluating any program. -/
namespace FormalRV.QParamSpecSys.MaterializedClock
open FormalRV.System.SysProg Materialize
set_option autoImplicit false

theorem shift {gadgets : List SysGadget} {globals locals : Bindings} {active : List String}
    {offset : Nat} {program : SysProg} {ops : List SysOp}
    (saved : Expands gadgets globals locals active offset program ops) (delta : Nat) :
    Expands gadgets globals locals active (offset+delta) program
      (ops.map (ClockTranslation.operation (envOf globals) delta)) := by
  induction saved using Expands.rec
      (motive_2 := fun locals active offset binder first step body indices ops _ ↦
        Trips gadgets globals locals active (offset+delta) binder first step body indices
          (ops.map (ClockTranslation.operation (envOf globals) delta))) with
  | skip => exact .skip
  | op closed =>
    simpa only [List.map_cons, List.map_nil, MixedPlanClock.instantiate]
      using Expands.op (offset := _+delta) closed
  | seq _ _ first second => simpa only [List.map_append] using Expands.seq first second
  | loop closed _ trips => exact .loop closed trips
  | call fresh found closed _ child =>
    apply Expands.call fresh found closed
    simpa only [Nat.add_right_comm] using child
  | nil => exact .nil
  | cons _ _ head tail =>
    simp only [List.map_append]
    apply Trips.cons ?_ tail
    simpa only [Nat.add_right_comm] using head

theorem zero {gadgets : List SysGadget} {globals locals : Bindings} {active : List String}
    {offset : Nat} {program : SysProg} {ops : List SysOp}
    (saved : Expands gadgets globals locals active offset program ops) :
    ops.map (ClockTranslation.operation (envOf globals) 0) = ops :=
  (shift saved 0).unique saved

#verify_clean shift
#verify_clean zero
end FormalRV.QParamSpecSys.MaterializedClock
