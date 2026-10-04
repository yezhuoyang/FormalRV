import FormalRV.QParamSpecSys.Certificate.ScheduledResources

/-!
An inversion of two original operation IDs in a named-order-preserving schedule can only
cross disjoint actual quantum and read/write record footprints. IDs remain distinct even when
their operation values are equal. The footprint definitions are those already used by the
resource wrapper: allocation, workspace, use, routing and release keys, and both record reads
and writes. In particular, two readers of one syndrome remain in the same record stream.

This is a footprint theorem, not a quantum commutation or resource-transition theorem.
Disjoint explicit keys need not make inherited route capabilities independent; the existing
global Protocol recheck remains necessary.
-/

namespace FormalRV.QParamSpecSys.ScheduleIndependence

open FormalRV.System.SysProg
open IndexedSchedule ScheduledResources

variable {env : String → Nat} {raw : List SysOp}

private theorem stream_pairwise (w : Witness env raw) (keep : Fin raw.length → Bool)
    (preserved : RespectsStream w keep) :
    w.order.Pairwise (fun i j ↦ keep i = true → keep j = true → i.val < j.val) := by
  have mapped : ((List.finRange raw.length).map Fin.val).Pairwise (· < ·) := by
    rw [List.map_coe_finRange_eq_range]
    exact List.pairwise_lt_range
  have original := List.pairwise_map.mp mapped
  have filtered : (w.order.filter keep).Pairwise (fun i j ↦ i.val < j.val) := by
    change (projectIds keep w.order).Pairwise _
    rw [preserved]
    exact original.filter keep
  exact List.pairwise_filter.mp filtered

/-- A retained stream cannot reverse the original IDs when their scheduled positions increase. -/
theorem stream_original_lt (w : Witness env raw) (keep : Fin raw.length → Bool)
    (preserved : RespectsStream w keep) (i j : Fin raw.length)
    (hi : keep i = true) (hj : keep j = true)
    (scheduled : (w.position i).val < (w.position j).val) : i.val < j.val := by
  have pair := List.pairwise_iff_getElem.mp (stream_pairwise w keep preserved)
    (w.position i).val (w.position j).val (w.position i).isLt (w.position j).isLt scheduled
  change keep (w.order.get (w.position i)) = true →
    keep (w.order.get (w.position j)) = true →
    (w.order.get (w.position i)).val < (w.order.get (w.position j)).val at pair
  simp only [w.get_position] at pair
  exact pair hi hj

/-- Exact filtered ID equality preserves the strict relative order of every retained pair. -/
theorem stream_position_lt_iff (w : Witness env raw) (keep : Fin raw.length → Bool)
    (preserved : RespectsStream w keep) (i j : Fin raw.length)
    (hi : keep i = true) (hj : keep j = true) :
    (w.position i).val < (w.position j).val ↔ i.val < j.val := by
  constructor
  · exact stream_original_lt w keep preserved i j hi hj
  · intro original
    rcases lt_trichotomy (w.position i).val (w.position j).val with before | same | after
    · exact before
    · have samePosition : w.position i = w.position j := Fin.ext same
      have sameID : i = j := (w.get_position i).symm.trans
        ((congrArg w.order.get samePosition).trans (w.get_position j))
      have sameValue := congrArg Fin.val sameID
      omega
    · have reversed := stream_original_lt w keep preserved j i hj hi after
      omega

/-- Sharing any actual quantum key requires the original pair order to survive. -/
theorem shared_quantum_order (w : Witness env raw)
    (accepted : preservesNamedOrder env raw w = true) (i j : Fin raw.length)
    (key : Lifetimes.Key) (hi : key ∈ quantumKeys env (raw.get i))
    (hj : key ∈ quantumKeys env (raw.get j)) :
    (w.position i).val < (w.position j).val ↔ i.val < j.val := by
  have member : key ∈ raw.flatMap (quantumKeys env) :=
    List.mem_flatMap.mpr ⟨raw.get i, List.get_mem _ _, hi⟩
  apply stream_position_lt_iff w (quantumStream env raw key) (quantum_order accepted key member)
  · simpa only [quantumStream, List.contains_iff_mem] using hi
  · simpa only [quantumStream, List.contains_iff_mem] using hj

/-- Reads and writes both retain relative order, including decoder/consumer read-read pairs. -/
theorem shared_record_order (w : Witness env raw)
    (accepted : preservesNamedOrder env raw w = true) (i j : Fin raw.length)
    (key : Protocol.RecordKey) (hi : key ∈ recordKeys env (raw.get i))
    (hj : key ∈ recordKeys env (raw.get j)) :
    (w.position i).val < (w.position j).val ↔ i.val < j.val := by
  have member : key ∈ raw.flatMap (recordKeys env) :=
    List.mem_flatMap.mpr ⟨raw.get i, List.get_mem _ _, hi⟩
  apply stream_position_lt_iff w (recordStream env raw key) (record_order accepted key member)
  · simpa only [recordStream, List.contains_iff_mem] using hi
  · simpa only [recordStream, List.contains_iff_mem] using hj

theorem inverted_quantum_disjoint (w : Witness env raw)
    (accepted : preservesNamedOrder env raw w = true) (i j : Fin raw.length)
    (original : i.val < j.val) (reversed : (w.position j).val < (w.position i).val) :
    List.Disjoint (quantumKeys env (raw.get i)) (quantumKeys env (raw.get j)) := by
  apply List.disjoint_left.mpr
  intro key hi hj
  have preserved := (shared_quantum_order w accepted i j key hi hj).mpr original
  omega

theorem inverted_records_disjoint (w : Witness env raw)
    (accepted : preservesNamedOrder env raw w = true) (i j : Fin raw.length)
    (original : i.val < j.val) (reversed : (w.position j).val < (w.position i).val) :
    List.Disjoint (recordKeys env (raw.get i)) (recordKeys env (raw.get j)) := by
  apply List.disjoint_left.mpr
  intro key hi hj
  have preserved := (shared_record_order w accepted i j key hi hj).mpr original
  omega

/-- Every inversion crosses disjoint existing footprints; no alternative footprint is supplied. -/
theorem inverted_disjoint (w : Witness env raw)
    (accepted : preservesNamedOrder env raw w = true) (i j : Fin raw.length)
    (original : i.val < j.val) (reversed : (w.position j).val < (w.position i).val) :
    List.Disjoint (quantumKeys env (raw.get i)) (quantumKeys env (raw.get j)) ∧
      List.Disjoint (recordKeys env (raw.get i)) (recordKeys env (raw.get j)) :=
  ⟨inverted_quantum_disjoint w accepted i j original reversed,
    inverted_records_disjoint w accepted i j original reversed⟩

#verify_clean stream_original_lt
#verify_clean stream_position_lt_iff
#verify_clean shared_quantum_order
#verify_clean shared_record_order
#verify_clean inverted_quantum_disjoint
#verify_clean inverted_records_disjoint
#verify_clean inverted_disjoint

end FormalRV.QParamSpecSys.ScheduleIndependence
