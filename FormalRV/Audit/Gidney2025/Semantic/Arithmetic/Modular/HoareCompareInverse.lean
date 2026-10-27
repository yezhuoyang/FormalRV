import FormalRV.Audit.Gidney2025.Semantic.Cleanup.HoareForwardSource
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.PhaseProducts.HoarePPReleaseCoh
import FormalRV.Shor.GidneyInPlace.Gate.Def.GateReversible
import FormalRV.Shor.ProgramAdapters.Semantics.Gate.CircGateBridge

/-!
# Coherent measured inversion of the comparator's forward carry cells

This module proves the coherent measured inversion of the comparator's forward carry cells, reusing the
channel semantics and the AND-release rule of the shared proof interfaces. It places the forward gates at a
caller's offset (`propAt`, `forwardAt`), defines the corrected source loop's cells (`compareCell`,
`cellTail`, `cellForward`) and proves that one measured inverse restores both coherent labels, leaving a
fair independent record (`cell_inverse_pair`). Over the forward prefixes (`forwardPrefix`, `releasePrefix`)
it proves `prefix_inverse_pair` and `forward_inverse_pair`: the complete measured inverse restores the data
at every admitted width.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

namespace FormalRV.Audit.Gidney2025.HoareCompareSweep

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Arithmetic
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter FormalRV.QParamSpec.Hoare
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.Shor.GidneyInPlace.GateReversible
open HoareForwardSource
open PPRelease (lamCZ)
open FormalRV.Examples.Lookup.SegCohGeneric FormalRV.QParamSpec.Basis
open FormalRV.Examples.Lookup.ListDriver FormalRV.QParamSpec.Basis
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupFoldAlgebra

/-- The maintained forward gates at a caller's quantum offset. -/
def propAt (off m : Nat) : Gate := ascGate (fun k ↦ gateShift off (propCellGate k)) m

def forwardAt (off j : Nat) : Gate :=
  .seq (propAt off (j + 1)) (gateShift off (lastGate (j + 1)))

theorem propAt_eq (off m : Nat) : propAt off m = gateShift off (propGate m) := by
  induction m with
  | zero => rfl
  | succ m ih => change Gate.seq (propAt off m) _ = Gate.seq _ _; rw [ih]; rfl

theorem forwardAt_eq (off j : Nat) : forwardAt off j = gateShift off (forwardGate j) := by
  rw [forwardAt, propAt_eq]
  rfl

theorem propAt_zero (m : Nat) : propAt 0 m = propGate m := by
  rw [propAt_eq, gateShift_zero]

theorem forwardAt_zero (j : Nat) : forwardAt 0 j = forwardGate j := by
  rw [forwardAt_eq, gateShift_zero]

theorem propAt_geometry (dim off m : Nat) (hd : off + 3 * m + 2 ≤ dim) :
    Gate.WellTyped dim (propAt off m) ∧
      gIn (fun q ↦ q < off + 3 * m + 2) (propAt off m) := by
  constructor
  · apply ascGate_wellTyped _ (by omega)
    intro k hk
    cases k <;> simp [propCellGate, firstGate, interiorGate, gateShift, Gate.WellTyped] <;> omega
  · apply gIn_ascGate
    intro k hk
    cases k <;> simp [propCellGate, firstGate, interiorGate, gateShift, gIn] <;> omega

theorem forwardAt_geometry (dim off j : Nat) (hd : off + 3 * (j + 2) ≤ dim) :
    Gate.WellTyped dim (forwardAt off j) ∧
      gIn (fun q ↦ q < off + 3 * (j + 2)) (forwardAt off j) := by
  have hp := propAt_geometry dim off (j + 1) (by omega)
  constructor
  · exact ⟨hp.1, by simp [lastGate, gateShift, Gate.WellTyped]; omega⟩
  · exact ⟨gIn_mono (fun q hq ↦ by omega) _ hp.2,
      by simp [lastGate, gateShift, gIn]; omega⟩

/-- The corrected source loop uses the maintained ordinary AND release. -/
noncomputable def compareCell (dim off n cb k : Nat) : BaseCom dim :=
  let i := n - 1 - k
  .useq
    (if k = 0 then .cskip else
      .useq (.embedU (BaseUCom.CNOT (off + (3 * i + 2)) (off + (3 * (n - k) + 1))))
        (.embedU (BaseUCom.CNOT (off + (3 * i + 2)) (off + (3 * (n - k))))))
    (.useq (if i = 0 then .cskip else
      .embedU (BaseUCom.CNOT (off + (3 * (n - 2 - k) + 2)) (off + (3 * i + 2))))
      (PPRelease.relCell dim (off + (3 * i)) (off + (3 * i + 1)) (off + (3 * i + 2)) (cb + k)
        (-(Real.pi / (2 : ℝ) ^ (0 : Nat)))))

/-- The CX gates following this cell's AND computation, in their forward order. -/
def cellTail (off n k : Nat) : Gate :=
  let i := n - 1 - k
  .seq (if i = 0 then .I else .CX (off + (3 * (i - 1) + 2)) (off + (3 * i + 2)))
    (if k = 0 then .I else
      .seq (.CX (off + (3 * i + 2)) (off + (3 * (i + 1))))
        (.CX (off + (3 * i + 2)) (off + (3 * (i + 1) + 1))))

/-- Select the existing final or propagation cell; there is no second forward circuit. -/
def cellForward (off n k : Nat) : Gate :=
  if k = 0 then gateShift off (lastGate (n - 1 - k)) else
    gateShift off (propCellGate (n - 1 - k))

theorem cell_tail_geometry (dim off n k : Nat) (hn : 2 ≤ n) (hk : k < n)
    (hd : off + (3 * n + 3) ≤ dim) :
    Gate.WellTyped dim (cellTail off n k) ∧
      Gate.WellTyped dim (Gate.reverse (cellTail off n k)) := by
  simp only [cellTail]
  split_ifs <;> simp [Gate.reverse, Gate.WellTyped] <;> omega

theorem cell_forward_action (off n k : Nat) (hn : 2 ≤ n) (hk : k < n)
    (f : Nat → Bool) :
    Gate.applyNat (cellForward off n k) f = Gate.applyNat (cellTail off n k)
      (Gate.applyNat (.CCX (off + (3 * (n - 1 - k))) (off + (3 * (n - 1 - k) + 1))
        (off + (3 * (n - 1 - k) + 2))) f) := by
  by_cases hk0 : k = 0
  · subst k
    simp [cellForward, cellTail, lastGate, gateShift, Gate.applyNat, show n - 1 ≠ 0 by omega]
  · cases hi : n - 1 - k with
    | zero =>
      simp [cellForward, cellTail, hk0, hi, propCellGate, firstGate, gateShift, Gate.applyNat]
    | succ i =>
      simp [cellForward, cellTail, hk0, hi, propCellGate, interiorGate, gateShift, Gate.applyNat]

theorem cell_eval (dim off n cb k : Nat) (hk : k < n) (ρ : DensityMat dim) :
    c_eval (compareCell dim off n cb k) ρ =
      c_eval (PPRelease.relCell dim (off + (3 * (n - 1 - k))) (off + (3 * (n - 1 - k) + 1))
        (off + (3 * (n - 1 - k) + 2)) (cb + k) lamCZ)
        (c_eval (gateCom dim (Gate.reverse (cellTail off n k))) ρ) := by
  have hnext : n - k = n - 1 - k + 1 := by omega
  have hprev : n - 2 - k = n - 1 - k - 1 := by omega
  simp only [compareCell, cellTail, hnext, hprev, pow_zero, div_one]
  split_ifs <;> simp [Gate.reverse, gateCom, c_eval, lamCZ]

/-- One measured inverse restores both coherent labels, leaving a fair independent record. -/
theorem cell_inverse_pair (dim off n cb k : Nat) (hn : 2 ≤ n) (hk : k < n)
    (hcb : off + (3 * n + 3) ≤ cb) (hd : cb + n ≤ dim)
    (f g : Nat → Bool)
    (hfq : f (off + (3 * (n - 1 - k) + 2)) = false)
    (hgq : g (off + (3 * (n - 1 - k) + 2)) = false)
    (hfr : f (cb + k) = false) (hgr : g (cb + k) = false) :
    c_eval (compareCell dim off n cb k)
      (outerOf dim (Gate.applyNat (cellForward off n k) f)
        (Gate.applyNat (cellForward off n k) g)) =
      (1 / 2 : ℂ) • outerOf dim (update f (cb + k) false) (update g (cb + k) false) +
        (1 / 2 : ℂ) • outerOf dim (update f (cb + k) true) (update g (cb + k) true) := by
  have ht := cell_tail_geometry dim off n k hn hk (by omega)
  rw [cell_eval dim off n cb k hk, cell_forward_action off n k hn hk,
    cell_forward_action off n k hn hk, gateCom_pair dim _ ht.2, one_smul,
    applyNat_reverse_cancel _ dim ht.1, applyNat_reverse_cancel _ dim ht.1]
  let a := off + (3 * (n - 1 - k))
  let b := off + (3 * (n - 1 - k) + 1)
  let q := off + (3 * (n - 1 - k) + 2)
  let r := cb + k
  have ha : a < dim := by dsimp [a]; omega
  have hb : b < dim := by dsimp [b, a]; omega
  have hq : q < dim := by dsimp [q, a]; omega
  have hr : r < dim := by dsimp [r]; omega
  have hab : a ≠ b := by dsimp [b]; omega
  have haq : a ≠ q := by dsimp [q]; omega
  have hbq : b ≠ q := by dsimp [b, q]; omega
  have har : a ≠ r := by dsimp [r, a]; omega
  have hbr : b ≠ r := by dsimp [r, b, a]; omega
  have hqr : q ≠ r := by dsimp [r, q, a]; omega
  have clear (u : Nat → Bool) (hu : u q = false) :
      update (Gate.applyNat (.CCX a b q) u) q false = u := by
    simp only [Gate.applyNat, update_idem]
    simpa only [hu] using FormalRV.Examples.MeasAdder.Spec.update_self u q
  have carry (u : Nat → Bool) (hu : u q = false) :
      Gate.applyNat (.CCX a b q) u q =
        (Gate.applyNat (.CCX a b q) u a && Gate.applyNat (.CCX a b q) u b) := by
    simp only [Gate.applyNat, update_eq, update_neq _ _ _ _ haq,
      update_neq _ _ _ _ hbq, hu, Bool.false_xor]
  rw [FormalRV.Audit.GidneyEkera2021.HoarePPReleaseCoh.release_cell_pair
    dim a b q r ha hb hq hr hab haq hbq har hbr hqr _ _
    (by simpa only [Gate.applyNat, update_neq _ _ _ _ (Ne.symm hqr)] using hfr)
    (by simpa only [Gate.applyNat, update_neq _ _ _ _ (Ne.symm hqr)] using hgr)
    (carry f hfq) (carry g hgq), clear f hfq, clear g hgq]

/-- The first m cells of the existing forward computation, including its special last cell. -/
def forwardPrefix (off n m : Nat) : Gate :=
  if m < n then propAt off m else forwardAt off (n - 2)

noncomputable def releasePrefix (dim off n cb m : Nat) : BaseCom dim :=
  blockProd (fun i ↦ compareCell dim off n cb (n - 1 - i)) (List.range m).reverse

def releaseRecords (n cb m : Nat) : List Nat :=
  (List.range m).reverse.map (fun i ↦ cb + (n - 1 - i))

theorem reflected_range (n : Nat) :
    (List.range n).reverse.map (fun i ↦ n - 1 - i) = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map, List.getElem_reverse, List.length_range, List.getElem_range]
    simp only [List.length_map, List.length_reverse, List.length_range] at hi
    omega

/-- Reindex the descending invariant to the source's ascending release counter. -/
theorem release_as_source_loop (dim off n cb : Nat) :
    releasePrefix dim off n cb n = blockProd (compareCell dim off n cb) (List.range n) := by
  rw [releasePrefix, ← blockProd_map, reflected_range]

theorem records_as_source_band (n cb : Nat) :
    releaseRecords n cb n = (List.range n).map (fun k ↦ cb + k) := by
  calc
    _ = ((List.range n).reverse.map (fun i ↦ n - 1 - i)).map (fun k ↦ cb + k) := by
      simp [releaseRecords, List.map_map]
    _ = _ := congrArg (List.map (fun k ↦ cb + k)) (reflected_range n)

theorem prop_frame (off m : Nat) (f : Nat → Bool) (q : Nat) (hq : off + (3 * m + 2) ≤ q) :
    Gate.applyNat (propAt off m) f q = f q :=
  (WindowLocal.ofGIn _ _ (propAt_geometry (off + (3 * m + 2)) off m (by omega)).2).2 f q (by omega)

theorem prop_update (off m : Nat) (f : Nat → Bool) (r : Nat) (v : Bool)
    (hr : off + (3 * m + 2) ≤ r) :
    Gate.applyNat (propAt off m) (update f r v) = update (Gate.applyNat (propAt off m) f) r v := by
  have hloc := WindowLocal.ofGIn _ _ (propAt_geometry (off + (3 * m + 2)) off m (by omega)).2
  funext q
  by_cases hqr : q = r
  · subst q
    rw [prop_frame off m _ r hr, update_eq, update_eq]
  · rw [update_neq _ _ _ _ hqr]
    by_cases hq : q < off + (3 * m + 2)
    · apply hloc.1 _ _ (fun w hw ↦ update_neq _ _ _ _ (by omega)) q hq
    · rw [prop_frame off m _ q (by omega), prop_frame off m f q (by omega)]
      exact update_neq _ _ _ _ hqr

theorem forward_prefix_succ (off n m : Nat) (hn : 2 ≤ n) (hm : m < n)
    (f : Nat → Bool) :
    Gate.applyNat (forwardPrefix off n (m + 1)) f =
      Gate.applyNat (cellForward off n (n - 1 - m)) (Gate.applyNat (propAt off m) f) := by
  have hi : n - 1 - (n - 1 - m) = m := by omega
  by_cases hlast : m + 1 = n
  · have hj : n - 2 + 1 = m := by omega
    simp [forwardPrefix, hlast, cellForward, forwardAt, hj,
      show n - 1 = m by omega]
  · have hk : n - 1 - m ≠ 0 := by omega
    simp only [forwardPrefix, if_pos (show m + 1 < n by omega), cellForward,
      if_neg hk, hi, propAt, applyNat_ascGate_succ]

/-- At every descending step the data is exactly the remaining forward prefix.
Released record wires form the existing independent mixture, including off-diagonal data pairs. -/
theorem prefix_inverse_pair (dim off n cb m : Nat) (hn : 2 ≤ n) (hm : m ≤ n)
    (hcb : off + (3 * n + 3) ≤ cb) (hd : cb + n ≤ dim)
    (f g : Nat → Bool)
    (hfq : ∀ i < m, f (off + (3 * i + 2)) = false)
    (hgq : ∀ i < m, g (off + (3 * i + 2)) = false)
    (hfr : ∀ i < m, f (cb + (n - 1 - i)) = false)
    (hgr : ∀ i < m, g (cb + (n - 1 - i)) = false) :
    c_eval (releasePrefix dim off n cb m)
      (outerOf dim (Gate.applyNat (forwardPrefix off n m) f)
        (Gate.applyNat (forwardPrefix off n m) g)) =
      (1 / 2 : ℂ) ^ m • mix dim (releaseRecords n cb m) (outerOf dim f g) := by
  induction m generalizing f g with
  | zero =>
      simp [releasePrefix, forwardPrefix, propAt, ascGate,
        blockProd, releaseRecords, mix_nil, show 0 < n by omega]
  | succ m ih =>
      have hmn : m < n := by omega
      have hk : n - 1 - m < n := by omega
      have hi : n - 1 - (n - 1 - m) = m := by omega
      let r := cb + (n - 1 - m)
      have hr : r < dim := by dsimp [r]; omega
      have hpr : off + (3 * m + 2) ≤ r := by dsimp [r]; omega
      have hpf : Gate.applyNat (propAt off m) f (off + (3 * m + 2)) = false := by
        rw [prop_frame off m f _ (by omega)]; exact hfq m (by omega)
      have hpg : Gate.applyNat (propAt off m) g (off + (3 * m + 2)) = false := by
        rw [prop_frame off m g _ (by omega)]; exact hgq m (by omega)
      have hrf : f r = false := hfr m (by omega)
      have hrg : g r = false := hgr m (by omega)
      have hcell := cell_inverse_pair dim off n cb (n - 1 - m) hn hk hcb hd
        (Gate.applyNat (propAt off m) f) (Gate.applyNat (propAt off m) g)
        (by simpa only [hi] using hpf) (by simpa only [hi] using hpg)
        (by rw [prop_frame off m f _ hpr]; exact hrf)
        (by rw [prop_frame off m g _ hpr]; exact hrg)
      have ih' (v : Bool) :
          c_eval (releasePrefix dim off n cb m)
            (outerOf dim (update (Gate.applyNat (propAt off m) f) r v)
              (update (Gate.applyNat (propAt off m) g) r v)) =
            (1 / 2 : ℂ) ^ m • mix dim (releaseRecords n cb m)
              (outerOf dim (update f r v) (update g r v)) := by
        rw [← prop_update off m f r v hpr, ← prop_update off m g r v hpr]
        have hprefix : forwardPrefix off n m = propAt off m := if_pos hmn
        rw [← hprefix]
        apply ih (by omega)
        · intro i hi
          rw [update_neq _ _ _ _ (by dsimp [r]; omega)]
          exact hfq i (by omega)
        · intro i hi
          rw [update_neq _ _ _ _ (by dsimp [r]; omega)]
          exact hgq i (by omega)
        · intro i hi
          rw [update_neq _ _ _ _ (by dsimp [r]; omega)]
          exact hfr i (by omega)
        · intro i hi
          rw [update_neq _ _ _ _ (by dsimp [r]; omega)]
          exact hgr i (by omega)
      have hreverse : (List.range (m + 1)).reverse = m :: (List.range m).reverse := by
        simp [List.range_succ, List.reverse_append]
      rw [releasePrefix, hreverse, at_state (blockProd_cons _ _ _)]
      change c_eval (releasePrefix dim off n cb m)
        (c_eval (compareCell dim off n cb (n - 1 - m))
          (outerOf dim (Gate.applyNat (forwardPrefix off n (m + 1)) f)
            (Gate.applyNat (forwardPrefix off n (m + 1)) g))) = _
      rw [forward_prefix_succ off n m hn hmn, forward_prefix_succ off n m hn hmn,
        hcell, c_eval_add, c_eval_smul, c_eval_smul, ih' false, ih' true]
      have hf0 : update f r false = f := by
        simpa only [hrf] using FormalRV.Examples.MeasAdder.Spec.update_self f r
      have hg0 : update g r false = g := by
        simpa only [hrg] using FormalRV.Examples.MeasAdder.Spec.update_self g r
      have hx : outerOf dim (update f r true) (update g r true) =
          xConj dim r (outerOf dim f g) := by
        rw [xConj_outerOf dim r hr, hrf, hrg, Bool.not_false]
      rw [hf0, hg0, hx, mix_xConj]
      simp only [releaseRecords, hreverse, List.map_cons, mix_cons, pow_succ]
      simp only [smul_smul, ← smul_add, mul_comm]
      rfl

/-- The complete measured inverse restores the data at every admitted width. -/
theorem forward_inverse_pair (dim off n cb : Nat) (hn : 2 ≤ n)
    (hcb : off + (3 * n + 3) ≤ cb) (hd : cb + n ≤ dim)
    (f g : Nat → Bool)
    (hfq : ∀ i < n, f (off + (3 * i + 2)) = false)
    (hgq : ∀ i < n, g (off + (3 * i + 2)) = false)
    (hfr : ∀ k < n, f (cb + k) = false) (hgr : ∀ k < n, g (cb + k) = false) :
    c_eval (releasePrefix dim off n cb n)
      (outerOf dim (Gate.applyNat (forwardAt off (n - 2)) f)
        (Gate.applyNat (forwardAt off (n - 2)) g)) =
      (1 / 2 : ℂ) ^ n • mix dim (releaseRecords n cb n) (outerOf dim f g) := by
  simpa only [forwardPrefix, lt_self_iff_false, if_false] using
    prefix_inverse_pair dim off n cb n hn le_rfl hcb hd f g hfq hgq
      (fun i hi ↦ hfr _ (by omega)) (fun i hi ↦ hgr _ (by omega))


end FormalRV.Audit.Gidney2025.HoareCompareSweep
