import FormalRV.QParamSpecSys.SourceChecks.OwnershipLoopAssembly
import FormalRV.QParamSpecSys.SourceAssembly.SourceCompletionTransport

/-! Translate the existing whole-call ownership proof to a later epoch. Complete footprints,
half-open call windows and the ordering of zero-duration release events are retained. The
construction reuses source expansion and local safety proofs without interpreting callees.
-/
namespace FormalRV.QParamSpecSys.SourceOwnershipClock
open FormalRV.System.SysProg Materialize SourceOwnership
set_option autoImplicit false
set_option maxHeartbeats 2000000

def region (delta : Nat) (item : Region) : Region :=
  {item with start := item.start + delta, finish := item.finish + delta}

theorem interference (delta : Nat) (a b : Region) :
    interferes (region delta a) (region delta b) = interferes a b := by
  have overlap : (max (a.start + delta) (b.start + delta) <
      min (a.finish + delta) (b.finish + delta)) ↔
      max a.start b.start < min a.finish b.finish := by omega
  simp only [interferes, region, Nat.add_lt_add_iff_right, Nat.add_le_add_iff_right,
    overlap]

theorem compatible_clock (delta : Nat) (a b : Region) :
    compatible (region delta a) (region delta b) = compatible a b := by
  unfold compatible
  rw [interference]
  rfl

theorem safe (delta : Nat) {items : List Region} (saved : Safe items) :
    Safe (items.map (region delta)) := by
  apply List.pairwise_map.mpr
  exact saved.imp (fun {a b} accepted ↦ by simpa only [compatible_clock] using accepted)

theorem bounds (delta : Nat) {items : List Region} {lower upper : Nat}
    (saved : OwnershipIntervals.Bounds items lower upper) :
    OwnershipIntervals.Bounds (items.map (region delta)) (lower + delta) (upper + delta) := by
  intro item member
  obtain ⟨old, inside, rfl⟩ := List.mem_map.mp member
  obtain ⟨low, valid, high⟩ := saved old inside
  exact ⟨Nat.add_le_add_right low _, Nat.add_le_add_right valid _, Nat.add_le_add_right high _⟩

theorem expanded {gadgets : List SysGadget} {globals locals : Bindings}
    {active : List String} {offset : Nat} {program : SysProg} {ops : List SysOp}
    (saved : Expands gadgets globals locals active offset program ops) (delta : Nat) :
    Expands gadgets globals locals active (offset + delta) program
      (ops.map (ClockTranslation.operation (envOf globals) delta)) := by
  induction saved using Expands.rec
      (motive_2 := fun locals active offset binder first step body indices ops _ ↦
        Trips gadgets globals locals active (offset + delta) binder first step body indices
          (ops.map (ClockTranslation.operation (envOf globals) delta))) with
  | skip => exact .skip
  | op closed =>
      simpa only [List.map_cons, List.map_nil, MixedPlanClock.instantiate] using
        Expands.op (offset := _ + delta) closed
  | seq _ _ first second => simpa only [List.map_append] using Expands.seq first second
  | loop closed _ trips => exact .loop closed trips
  | call fresh found closed _ child =>
      apply Expands.call fresh found closed
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using child
  | nil => exact .nil
  | cons _ _ first second =>
      simp only [List.map_append]
      apply Trips.cons ?_ second
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using first

theorem touched (env : String → Nat) (delta : Nat) (op : SysOp) :
    LifetimeFrame.touched env (ClockTranslation.operation env delta op) =
      LifetimeFrame.touched env op := rfl

theorem primitive_clock (timing : SysParams) (globals locals : Bindings)
    (offset delta : Nat) (op : SysOp) :
    primitive timing globals locals (offset + delta) op =
      region delta (primitive timing globals locals offset op) := by
  unfold primitive
  rw [← MixedPlanClock.instantiate (envOf globals), SourceCompletionTransport.op_end]
  rfl

theorem call_clock (globals locals : Bindings) (offset delta : Nat) (time : Time)
    (gadget : SysGadget) (args : List FormalRV.QEC.Parametric.IdxExpr) (ops : List SysOp) :
    callRegion globals locals (offset + delta) time gadget args
        (ops.map (ClockTranslation.operation (envOf globals) delta)) =
      region delta (callRegion globals locals offset time gadget args ops) := by
  simp only [callRegion, SourceCompletionTransport.start_time, region, List.flatMap_map,
    Function.comp_def, touched, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem exposes {timing : SysParams} {gadgets : List SysGadget} {globals locals : Bindings}
    {active : List String} {offset : Nat} {program : SysProg} {items : List Region}
    (saved : Exposes timing gadgets globals locals active offset program items) (delta : Nat) :
    Exposes timing gadgets globals locals active (offset + delta) program
      (items.map (region delta)) := by
  induction saved with
  | skip => exact .skip
  | op => simpa only [List.map_cons, List.map_nil, ← primitive_clock] using
      Exposes.op (offset := _ + delta)
  | seq _ _ first second => simpa only [List.map_append] using Exposes.seq first second
  | @loop locals active offset binder lo hi period body blocks indices trips ih =>
      let moved := blocks.map (fun pair ↦ (pair.1, pair.2.map (region delta)))
      have equal : moved.flatMap Prod.snd = (blocks.flatMap Prod.snd).map (region delta) := by
        simp only [moved, List.flatMap_map, List.map_flatMap]
      rw [← equal]
      apply Exposes.loop
      · simpa only [moved, List.map_map, Function.comp_def] using indices
      · intro pair member
        obtain ⟨old, inside, rfl⟩ := List.mem_map.mp member
        simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih old inside
  | call found expansion body safeBody ih =>
      simp only [List.map_cons, List.map_nil, ← call_clock]
      apply Exposes.call found (expanded expansion delta) ?_ (safe delta safeBody)
      simpa only [SourceCompletionTransport.start_time] using ih

def block {timing : SysParams} {gadgets : List SysGadget} {globals locals : Bindings}
    {active : List String} {offset : Nat} {program : SysProg}
    (saved : Block timing gadgets globals locals active offset program) (delta : Nat) :
    Block timing gadgets globals locals active (offset + delta) program :=
  ⟨saved.regions.map (region delta), exposes saved.source delta, safe delta saved.safe⟩

#verify_clean interference
#verify_clean compatible_clock
#verify_clean safe
#verify_clean bounds
#verify_clean expanded
#verify_clean touched
#verify_clean primitive_clock
#verify_clean call_clock
#verify_clean exposes
#verify_clean block

end FormalRV.QParamSpecSys.SourceOwnershipClock
