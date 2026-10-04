import FormalRV.Compile.System.Physical.SystemMixedIdentity

/-! Named-resource order plus one strict footprint audit per source occurrence proves
chronological quantum correctness for mixed physical and conditional-frame instructions.
The scheduler need not enumerate inverted quantum pairs or evaluate quantum matrices. -/
namespace FormalRV.Compile.SystemMixedOrdering

open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QParamPPM.Instrument
open SystemPhysicalArena SystemInstrument SystemInstrumentOutcomes SystemMixedIdentity
set_option autoImplicit false

def tied (space : Space) (env : Environment) (op : SysOp) (action : Action space.width) : Bool :=
  decide (Valid action) &&
    (wires action).all (fun q ↦ (ScheduledResources.quantumKeys env op).contains (space.key q)) &&
    (records env action).all (fun key ↦ (ScheduledResources.recordKeys env op).contains key)

theorem pair_checked {space : Space} {env : Environment} {a b : SysOp}
    {left right : Action space.width} (hl : tied space env a left = true)
    (hr : tied space env b right = true)
    (quantum : List.Disjoint (ScheduledResources.quantumKeys env a)
      (ScheduledResources.quantumKeys env b))
    (classical : List.Disjoint (ScheduledResources.recordKeys env a)
      (ScheduledResources.recordKeys env b)) : Commutes (step env left) (step env right) := by
  simp only [tied, Bool.and_eq_true, decide_eq_true_eq] at hl hr
  apply commutes env left right hl.1.1 hr.1.1
  · intro q first second
    exact quantum (List.contains_iff_mem.mp (List.all_eq_true.mp hl.1.2 q first))
      (List.contains_iff_mem.mp (List.all_eq_true.mp hr.1.2 q second))
  · intro key first second
    exact classical (List.contains_iff_mem.mp (List.all_eq_true.mp hl.2 key first))
      (List.contains_iff_mem.mp (List.all_eq_true.mp hr.2 key second))

def audit {n : Nat} {space : Space} {arena : SystemEncoder.Block n}
    (c : Certificate space arena) (env : Environment) (raw : List SysOp) : Bool :=
  raw.all (fun op ↦ (read c env op).any (tied space env op))

/-- Successful strict reads and named order yield the complete chronological outcome bag.
Resource admission, decoded readiness and opaque gadget ownership remain separate checks. -/
theorem scheduled {n : Nat} {space : Space} {arena : SystemEncoder.Block n}
    (c : Certificate space arena) {env : Environment} {raw : List SysOp}
    (schedule : IndexedSchedule.Witness env raw)
    (named : ScheduledResources.preservesNamedOrder env raw schedule = true)
    (accepted : audit c env raw = true)
    (calls : Calls (AddressedPauliMatrix.Density space.width)) (offset : Nat)
    (state : State (AddressedPauliMatrix.Density space.width)) :
    unordered (run (SystemFrameNative.leaf space (SystemNativeInstrument.leaf c)) calls env offset
      (Materialize.asProgram (IndexedSchedule.select raw schedule.order)) state) =
    unordered (run (SystemFrameNative.leaf space (SystemNativeInstrument.leaf c)) calls env offset
      (Materialize.asProgram raw) state) := by
  have each : ∀ i : Fin raw.length, ∃ action,
      read c env (raw.get i) = some action ∧ tied space env (raw.get i) action = true := by
    intro i
    simpa only [Option.any_eq_true] using List.all_eq_true.mp accepted _ (List.get_mem _ i)
  choose actions reads footprints using each
  apply SystemInstrumentScheduled.scheduled _ _ _ schedule
  · intro i
    rw [leaf_read, reads i]
    exact succeeds env _
  · intro i j before reversed
    rw [leaf_read, leaf_read, reads i, reads j]
    obtain ⟨quantum, classical⟩ :=
      ScheduleIndependence.inverted_disjoint schedule named i j before reversed
    exact pair_checked (footprints i) (footprints j) quantum classical

#verify_clean pair_checked
#verify_clean scheduled

end FormalRV.Compile.SystemMixedOrdering
