import FormalRV.Compile.System.Physical.SystemNativePairs
import FormalRV.QParamSpecSys.Certificate.ScheduleIndependence

/-! Automatic quantum ordering from strict native reads and actual named source streams.
The additional audit checks each occurrence's address and record footprint once. There is no
enumerated table of inverted quantum pairs and no quantum matrix evaluation by the checker. -/
namespace FormalRV.Compile.SystemNativeOrdering

set_option autoImplicit false

open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QParamPPM.Instrument
open SystemPhysicalArena SystemNativeIdentity SystemNativePairs SystemInstrumentQuantum
open SystemInstrumentOutcomes

def recordOrigin (key : FormalRV.QParamPPM.CReg × Nat) : Protocol.RecordKey :=
  (match key.1 with | .c => .c | .m => .syndrome, key.2)

def tied (space : Space) (env : String → Nat) (op : SysOp) (action : Identity space.width) : Bool :=
  decide (Valid action) &&
    (wires action).all (fun q ↦ (ScheduledResources.quantumKeys env op).contains (space.key q)) &&
    (records action).all (fun key ↦
      (ScheduledResources.recordKeys env op).contains (recordOrigin key))

theorem pair_checked {space : Space} {env : String → Nat} {a b : SysOp}
    {left right : Identity space.width} (hl : tied space env a left = true)
    (hr : tied space env b right = true)
    (quantum : List.Disjoint (ScheduledResources.quantumKeys env a)
      (ScheduledResources.quantumKeys env b))
    (record : List.Disjoint (ScheduledResources.recordKeys env a)
      (ScheduledResources.recordKeys env b)) : check left right = true := by
  simp only [tied, Bool.and_eq_true, decide_eq_true_eq] at hl hr
  obtain ⟨⟨vl, ql⟩, rl⟩ := hl
  obtain ⟨⟨vr, qr⟩, rr⟩ := hr
  simp only [check, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨vl, vr⟩, ?_⟩, ?_⟩
  · apply List.all_eq_true.mpr
    intro q hq
    have absent : q ∉ wires right := fun hp ↦ quantum
      (List.contains_iff_mem.mp (List.all_eq_true.mp ql q hq))
      (List.contains_iff_mem.mp (List.all_eq_true.mp qr q hp))
    simpa [List.contains_iff_mem] using absent
  · apply List.all_eq_true.mpr
    intro key hk
    have absent : key ∉ records right := fun hj ↦ record
      (List.contains_iff_mem.mp (List.all_eq_true.mp rl key hk))
      (List.contains_iff_mem.mp (List.all_eq_true.mp rr key hj))
    simpa [List.contains_iff_mem] using absent

def audit {n : Nat} {space : Space} {arena : SystemEncoder.Block n}
    (c : Certificate space arena) (env : String → Nat) (raw : List SysOp) : Bool :=
  raw.all (fun op ↦ (SystemNativeIdentity.read c env op).any (tied space env op))

theorem scheduled {n : Nat} {space : Space} {arena : SystemEncoder.Block n}
    (c : Certificate space arena) {env : String → Nat} {raw : List SysOp}
    (schedule : IndexedSchedule.Witness env raw)
    (named : ScheduledResources.preservesNamedOrder env raw schedule = true)
    (accepted : audit c env raw = true)
    (calls : SystemInstrument.Calls (Matrix (Fin (2 ^ space.width)) (Fin (2 ^ space.width)) ℂ))
    (offset : Nat) (state : DensityState (Fin (2 ^ space.width))) :
    unordered (SystemInstrument.run (SystemNativeInstrument.leaf c) calls env offset
      (Materialize.asProgram (IndexedSchedule.select raw schedule.order)) state) =
    unordered (SystemInstrument.run (SystemNativeInstrument.leaf c) calls env offset
      (Materialize.asProgram raw) state) := by
  have each : ∀ i : Fin raw.length, ∃ action,
      SystemNativeIdentity.read c env (raw.get i) = some action ∧
        tied space env (raw.get i) action = true := by
    intro i
    simpa only [Option.any_eq_true] using
      List.all_eq_true.mp accepted _ (List.get_mem _ i)
  choose actions reads footprints using each
  apply SystemNativeCommutation.scheduled c calls offset schedule actions reads
  intro i j before reversed
  obtain ⟨hq, hr⟩ := ScheduleIndependence.inverted_disjoint schedule named i j before reversed
  exact sound _ _ (pair_checked (footprints i) (footprints j) hq hr)

#verify_clean pair_checked
#verify_clean scheduled

end FormalRV.Compile.SystemNativeOrdering
