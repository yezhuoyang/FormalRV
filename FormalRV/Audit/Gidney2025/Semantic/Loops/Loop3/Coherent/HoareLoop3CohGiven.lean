import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Coherent.HoareLoop3CohTripLoop
import FormalRV.QParamSpec.Hoare.Record.RecordOrderSelection

/-!
# Given band of the coherent gLoop3 row against the stage order

This module relates the coherent `gLoop3` row's `given` band to the stage order. The given band lists record
`t` at `l3RecPos(t)`: all saved slots first, then every trip's readout records. The trips write them
interleaved (trip `u`'s slots, then its readout records). Both lists are the same records without repetition,
and stage record `s` is given record `gidx s`. `givenW` and `stagePos` define the two wire lists, and
`givenW_nodup`, `stageW_perm` and `reorder_bit` relate them.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025.HoareLoop3Coherent

open scoped BigOperators
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail

/-- Given record `t`'s wire. -/
def recPosV (v : String → Nat) (t : Nat) : Nat :=
  HoareUnloop3Coherent.recPosN (v "w3") (v "W3a") (v "W3b") (v "ell") (v "recBase") (v "cb") t

/-- The number of records the trips write. -/
def nRec (v : String → Nat) : Nat := (v "W3a" - 2) * tripLen v

/-- The given band's wires. -/
def givenW (v : String → Nat) : List Nat := (List.range (nRec v)).map (recPosV v)

/-- Stage record `s`'s wire. -/
def stagePos (v : String → Nat) (s : Nat) : Nat :=
  if s % tripLen v < v "W3b" then HoareLoop3Layout.slot v (s / tripLen v + 2) (s % tripLen v)
  else HoareLoop3RoundCalls.recordBase v (s / tripLen v + 2) + (s % tripLen v - v "W3b")

/-- Stage record `s`'s index in the given band. -/
def gidx (v : String → Nat) (s : Nat) : Nat :=
  if s % tripLen v < v "W3b" then s / tripLen v * v "W3b" + s % tripLen v
  else savedN v + s / tripLen v * (v "ell" + 1) + (s % tripLen v - v "W3b")

theorem nRec_eq (v : String → Nat) : nRec v = savedN v + (v "W3a" - 2) * (v "ell" + 1) := by
  unfold nRec tripLen savedN; ring

/-! ### The stage list as a map -/

theorem stagePos_at (v : String → Nat) (n r : Nat) (hr : r < tripLen v) :
    stagePos v (n * tripLen v + r) =
      if r < v "W3b" then HoareLoop3Layout.slot v (n + 2) r
      else HoareLoop3RoundCalls.recordBase v (n + 2) + (r - v "W3b") := by
  have hT : 0 < tripLen v := by unfold tripLen; omega
  unfold stagePos
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr,
    Nat.add_mul_div_right _ _ hT, Nat.div_eq_of_lt hr, Nat.zero_add]

theorem gidx_at (v : String → Nat) (n r : Nat) (hr : r < tripLen v) :
    gidx v (n * tripLen v + r) =
      if r < v "W3b" then n * v "W3b" + r else savedN v + n * (v "ell" + 1) + (r - v "W3b") := by
  have hT : 0 < tripLen v := by unfold tripLen; omega
  unfold gidx
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr,
    Nat.add_mul_div_right _ _ hT, Nat.div_eq_of_lt hr, Nat.zero_add]

theorem tripsW_eq_map (v : String → Nat) (n : Nat) :
    tripsW v n = (List.range (n * tripLen v)).map (stagePos v) := by
  induction n with
  | zero => simp [tripsW]
  | succ n ih =>
    rw [tripsW, ih, show (n + 1) * tripLen v = n * tripLen v + tripLen v by ring,
      List.range_add, List.map_append, List.map_map]
    congr 1
    rw [show List.range (tripLen v) = List.range (v "W3b" + (v "ell" + 1)) from rfl,
      List.range_add, List.map_append, List.map_map]
    congr 1
    · unfold slotsW
      apply List.map_congr_left
      intro r hr
      have hr' := List.mem_range.mp hr
      simp only [Function.comp_apply]
      rw [stagePos_at v n r (by unfold tripLen; omega), ite_eq_left hr']
    · unfold mxW strideWires
      apply List.map_congr_left
      intro b hb
      have hb' := List.mem_range.mp hb
      simp only [Function.comp_apply]
      rw [stagePos_at v n (v "W3b" + b) (by unfold tripLen; omega), ite_eq_right (by omega)]
      omega

#verify_clean nRec_eq
#verify_clean stagePos_at
#verify_clean gidx_at
#verify_clean tripsW_eq_map

/-! ### Given positions -/

section given
variable (v : String → Nat) (h : HoareLoop3Layout.Layout v)
include h

theorem recPos_slot (t : Nat) (ht : t < savedN v) : recPosV v t = v "recBase" + t := by
  unfold recPosV HoareUnloop3Coherent.recPosN
  unfold savedN at ht
  rw [ite_eq_left ht]

theorem recPos_mx (n b : Nat) (hn : n < v "W3a" - 2) (hb : b < v "ell" + 1) :
    recPosV v (savedN v + n * (v "ell" + 1) + b) =
      HoareLoop3RoundCalls.recordBase v (n + 2) + b := by
  have hpw := Nat.lt_two_pow_self (n := 2 * v "w3")
  unfold recPosV HoareUnloop3Coherent.recPosN
  rw [ite_eq_right (by unfold savedN; omega)]
  have e1 : savedN v + n * (v "ell" + 1) + b - (v "W3a" - 2) * v "W3b" =
      b + n * (v "ell" + 1) := by unfold savedN; omega
  rw [e1, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb, Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  unfold HoareLoop3RoundCalls.recordBase HoareLoop3Layout.stepBase HoareLoop3Layout.firstSize
    HoareLoop3Layout.roundSize HoareLoop3Layout.stepSize HoareLoop3State.recordCount
  rw [show n + 2 - 2 = n by omega]
  omega

theorem gidx_lt (s : Nat) (hs : s < nRec v) : gidx v s < nRec v := by
  have hT : 0 < tripLen v := by unfold tripLen; omega
  have hu : s / tripLen v < v "W3a" - 2 := by
    rw [Nat.div_lt_iff_lt_mul hT]; unfold nRec at hs; exact hs
  have hr : s % tripLen v < tripLen v := Nat.mod_lt _ hT
  rw [← Nat.div_add_mod s (tripLen v), Nat.mul_comm, gidx_at v _ _ hr, nRec_eq]
  generalize s / tripLen v = u at *
  generalize s % tripLen v = r at *
  have hm := Nat.mul_le_mul_right (v "W3b") (show u + 1 ≤ v "W3a" - 2 by omega)
  have hm2 := Nat.mul_le_mul_right (v "ell" + 1) (show u + 1 ≤ v "W3a" - 2 by omega)
  rw [Nat.add_mul, Nat.one_mul] at hm hm2
  have hTe : tripLen v = v "W3b" + (v "ell" + 1) := rfl
  split_ifs with h1
  · unfold savedN; omega
  · omega

theorem stage_eq (s : Nat) (hs : s < nRec v) : stagePos v s = recPosV v (gidx v s) := by
  have hT : 0 < tripLen v := by unfold tripLen; omega
  have hu : s / tripLen v < v "W3a" - 2 := by
    rw [Nat.div_lt_iff_lt_mul hT]; unfold nRec at hs; exact hs
  have hr : s % tripLen v < tripLen v := Nat.mod_lt _ hT
  rw [← Nat.div_add_mod s (tripLen v), Nat.mul_comm, gidx_at v _ _ hr, stagePos_at v _ _ hr]
  generalize s / tripLen v = u at *
  generalize s % tripLen v = r at *
  have hTe : tripLen v = v "W3b" + (v "ell" + 1) := rfl
  split_ifs with h1
  · have hm := Nat.mul_le_mul_right (v "W3b") (show u + 1 ≤ v "W3a" - 2 by omega)
    rw [Nat.add_mul, Nat.one_mul] at hm
    rw [recPos_slot v h _ (by unfold savedN; omega)]
    unfold HoareLoop3Layout.slot
    rw [show u + 2 - 2 = u by omega]
    omega
  · rw [recPos_mx v h _ _ hu (by omega)]

theorem split_mx (t : Nat) (ht1 : savedN v ≤ t) (ht2 : t < nRec v) :
    ∃ n b, n < v "W3a" - 2 ∧ b < v "ell" + 1 ∧ t = savedN v + n * (v "ell" + 1) + b := by
  rw [nRec_eq] at ht2
  refine ⟨(t - savedN v) / (v "ell" + 1), (t - savedN v) % (v "ell" + 1), ?_,
    Nat.mod_lt _ (by omega), ?_⟩
  · rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
  · have := Nat.div_add_mod (t - savedN v) (v "ell" + 1)
    generalize (t - savedN v) / (v "ell" + 1) = q at this ⊢
    generalize (t - savedN v) % (v "ell" + 1) = r at this ⊢
    rw [Nat.mul_comm] at this
    omega

/-- Every given wire is a record the trips write, below `dim`, in the record regions. -/
theorem recPos_region (t : Nat) (ht : t < nRec v) :
    (t < savedN v ∧ recPosV v t = v "recBase" + t) ∨
      (savedN v ≤ t ∧ recPosV v t < HoareLoop3Layout.localEnd v) := by
  by_cases h1 : t < savedN v
  · exact Or.inl ⟨h1, recPos_slot v h t h1⟩
  · right
    obtain ⟨n, b, hn, hb, rfl⟩ := split_mx v h t (by omega) ht
    refine ⟨by omega, ?_⟩
    rw [recPos_mx v h _ _ hn hb]
    have hrg := HoareLoop3RoundCalls.record_geometry v h (n + 2) (by omega) (by omega)
    omega

theorem recPos_inj (t1 t2 : Nat) (h1 : t1 < nRec v) (h2 : t2 < nRec v)
    (he : recPosV v t1 = recPosV v t2) : t1 = t2 := by
  have hs := h.local_before_persistent
  rcases recPos_region v h t1 h1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;>
    rcases recPos_region v h t2 h2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
  · omega
  · omega
  · omega
  · obtain ⟨n1, c1, hn1, hc1, rfl⟩ := split_mx v h t1 a1 h1
    obtain ⟨n2, c2, hn2, hc2, rfl⟩ := split_mx v h t2 a2 h2
    rw [recPos_mx v h _ _ hn1 hc1, recPos_mx v h _ _ hn2 hc2] at he
    unfold HoareLoop3RoundCalls.recordBase HoareLoop3Layout.stepBase at he
    rw [show n1 + 2 - 2 = n1 by omega, show n2 + 2 - 2 = n2 by omega] at he
    have hR : v "ell" + 1 ≤ HoareLoop3Layout.roundSize v := by
      unfold HoareLoop3Layout.roundSize; omega
    have hq : n1 = n2 := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have := Nat.mul_le_mul_right (HoareLoop3Layout.roundSize v) (show n1 + 1 ≤ n2 by omega)
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
      · have := Nat.mul_le_mul_right (HoareLoop3Layout.roundSize v) (show n2 + 1 ≤ n1 by omega)
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
    subst hq
    omega

theorem gidx_inj (s1 s2 : Nat) (h1 : s1 < nRec v) (h2 : s2 < nRec v)
    (he : gidx v s1 = gidx v s2) : s1 = s2 := by
  have hT : 0 < tripLen v := by unfold tripLen; omega
  have hr1 : s1 % tripLen v < tripLen v := Nat.mod_lt _ hT
  have hr2 : s2 % tripLen v < tripLen v := Nat.mod_lt _ hT
  have hu1 : s1 / tripLen v < v "W3a" - 2 := by
    rw [Nat.div_lt_iff_lt_mul hT]; unfold nRec at h1; exact h1
  have hu2 : s2 / tripLen v < v "W3a" - 2 := by
    rw [Nat.div_lt_iff_lt_mul hT]; unfold nRec at h2; exact h2
  rw [← Nat.div_add_mod s1 (tripLen v), ← Nat.div_add_mod s2 (tripLen v), Nat.mul_comm,
    Nat.mul_comm (tripLen v), gidx_at v _ _ hr1, gidx_at v _ _ hr2] at he
  rw [← Nat.div_add_mod s1 (tripLen v), ← Nat.div_add_mod s2 (tripLen v)]
  set a1 := s1 / tripLen v
  set a2 := s2 / tripLen v
  set b1 := s1 % tripLen v
  set b2 := s2 % tripLen v
  unfold tripLen at hr1 hr2
  have key (x y m : Nat) (hm : 0 < m) (bx by' : Nat) (hbx : bx < m) (hby : by' < m)
      (hxy : x * m + bx = y * m + by') : x = y ∧ bx = by' := by
    have hx : (bx + x * m) / m = x := by
      rw [Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hbx, Nat.zero_add]
    have hy : (by' + y * m) / m = y := by
      rw [Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hby, Nat.zero_add]
    have : x = y := by rw [← hx, ← hy, Nat.add_comm bx, Nat.add_comm by', hxy]
    subst this
    exact ⟨rfl, by omega⟩
  have hsv : savedN v = (v "W3a" - 2) * v "W3b" := rfl
  have hm1 := Nat.mul_le_mul_right (v "W3b") (show a1 + 1 ≤ v "W3a" - 2 by omega)
  have hm2 := Nat.mul_le_mul_right (v "W3b") (show a2 + 1 ≤ v "W3a" - 2 by omega)
  rw [Nat.add_mul, Nat.one_mul] at hm1 hm2
  split_ifs at he with c1 c2 c2
  · obtain ⟨e1, e2⟩ := key a1 a2 (v "W3b") (by omega) b1 b2 c1 c2 he
    rw [e1, e2]
  · omega
  · omega
  · obtain ⟨e1, e2⟩ := key a1 a2 (v "ell" + 1) (by omega) (b1 - v "W3b") (b2 - v "W3b")
      (by omega) (by omega) (by omega)
    rw [e1]; congr 1; omega

end given

#verify_clean recPos_slot
#verify_clean recPos_mx
#verify_clean gidx_lt
#verify_clean stage_eq
#verify_clean split_mx
#verify_clean recPos_region
#verify_clean recPos_inj
#verify_clean gidx_inj

/-! ### The two record lists -/

section lists
variable (v : String → Nat) (h : HoareLoop3Layout.Layout v)
include h

theorem givenW_nodup : (givenW v).Nodup :=
  List.Nodup.map_on (fun x hx y hy he ↦ recPos_inj v h x y (List.mem_range.mp hx)
    (List.mem_range.mp hy) he) List.nodup_range

theorem stageW_nodup : (tripsW v (v "W3a" - 2)).Nodup := by
  rw [tripsW_eq_map]
  apply List.Nodup.map_on _ List.nodup_range
  intro x hx y hy he
  have hx' : x < nRec v := List.mem_range.mp hx
  have hy' : y < nRec v := List.mem_range.mp hy
  rw [stage_eq v h x hx', stage_eq v h y hy'] at he
  exact gidx_inj v h x y hx' hy'
    (recPos_inj v h _ _ (gidx_lt v h x hx') (gidx_lt v h y hy') he)

theorem stageW_length : (tripsW v (v "W3a" - 2)).length = nRec v := by
  rw [tripsW_eq_map]; simp [nRec]

theorem stageW_get (s : Nat) (hs : s < (tripsW v (v "W3a" - 2)).length) :
    (tripsW v (v "W3a" - 2))[s] = stagePos v s := by
  simp only [tripsW_eq_map, List.getElem_map, List.getElem_range]

theorem stageW_perm : (tripsW v (v "W3a" - 2)).Perm (givenW v) := by
  apply List.Subperm.perm_of_length_le
  · apply List.subperm_of_subset (stageW_nodup v h)
    intro q hq
    rw [tripsW_eq_map] at hq
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hq
    have hs' : s < nRec v := List.mem_range.mp hs
    rw [stage_eq v h s hs']
    exact List.mem_map.mpr ⟨gidx v s, List.mem_range.mpr (gidx_lt v h s hs'), rfl⟩
  · rw [stageW_length v h]; simp [givenW]

theorem givenW_idxOf (s : Nat) (hs : s < nRec v) :
    (givenW v).idxOf (stagePos v s) = gidx v s := by
  have hg := gidx_lt v h s hs
  have hl : gidx v s < (givenW v).length := by simpa [givenW] using! hg
  have he : (givenW v)[gidx v s] = stagePos v s := by
    simp only [givenW, List.getElem_map, List.getElem_range]
    exact (stage_eq v h s hs).symm
  rw [← he]
  exact (givenW_nodup v h).idxOf_getElem _ hl

/-- The stage-order key of a given reading holds the given bit of each record. -/
theorem reorder_bit (rec s : Nat) (hs : s < nRec v) :
    (RecordOrderSelection.reorderReading (tripsW v (v "W3a" - 2)) (givenW v) rec).testBit s =
      rec.testBit (gidx v s) := by
  have hl : s < (tripsW v (v "W3a" - 2)).length := by rw [stageW_length v h]; exact hs
  have hm : ((tripsW v (v "W3a" - 2))[s], s) ∈ (tripsW v (v "W3a" - 2)).zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hl)
  rw [RecordOrderSelection.reorderReading_bit _ _ rec _ hm]
  simp only
  rw [stageW_get v h s hl, givenW_idxOf v h s hs]

end lists

#verify_clean givenW_nodup
#verify_clean stageW_nodup
#verify_clean stageW_length
#verify_clean stageW_get
#verify_clean stageW_perm
#verify_clean givenW_idxOf
#verify_clean reorder_bit

end FormalRV.Audit.Gidney2025.HoareLoop3Coherent
