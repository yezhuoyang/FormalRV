import FormalRV.QParamSpecPPM.ScopedPackets.ScopedRunPositions
import FormalRV.QParamSpecPPM.PrimitiveRuns.PrimitiveItemsCertificate

/-!
# Compact run resource contracts from interval bounds

This module proves that a compact run's complete finite resource contract follows from four scalar
interval bounds, collected in `Layout` with the starts `ancStart` and `recordStart`. Ancillas occupy one
interval, records a later interval, and the shared measurement workspace follows both. `of_intervals`
derives local readiness and clean-resource separation from the actual item positions, including
zero-cost frames.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ScopedRunIntervals

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.PrimitiveRunAllocation (Item)
open FormalRV.QParamSpecPPM.ScopedRunAllocation (items preparationCount)
open FormalRV.QParamSpecPPM.RegionComposition (pool mem_pool)

def ancStart (cfg : Placement) (env : VarEnv) (ae : ArrEnv) (base : GExpr) : Nat :=
  cfg.ancBase.eval env ae + base.eval env ae

def recordStart (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv) : Nat :=
  cfg.mBase.eval env ae + st.base.eval env ae

structure Layout (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim D : Nat) (base : GExpr) (rs : List RotSym) : Prop where
  ready : PrimitiveItemsCertificate.Ready cfg env ae dim (items cfg base st rs) (List.range D)
  clean : ∀ i ∈ items cfg base st rs,
    ∀ w ∈ PrimitiveRotation.clean cfg i.before env ae i.rotation,
      w ∈ pool (cfg.measAnc.eval env ae) (recordStart cfg st env ae)
        (recordStart cfg st env ae + 3 * preparationCount rs)
  touched : ∀ i ∈ items cfg base st rs,
    ∀ w ∈ PrimitiveRotation.touched cfg i.before env ae i.site i.rotation,
      D ≤ w ∧ w < recordStart cfg st env ae + 3 * preparationCount rs

/-- The start addresses may themselves be arbitrary parameter expressions.
Only closed primitive-depth admission and data-axis validity accompany the scalar
region bounds; no per-item freshness or allocation condition is a premise. -/
theorem of_intervals (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim D : Nat) (base : GExpr) (rs : List RotSym)
    (hp : ∀ r ∈ rs, closedE r.exp = true ∧ PrimitiveRotation.depth r ≤ 3)
    (hd : ∀ r ∈ rs, PrimitiveRotation.DataValid cfg env ae D r)
    (hda : D ≤ ancStart cfg env ae base)
    (har : ancStart cfg env ae base + preparationCount rs ≤ recordStart cfg st env ae)
    (hrm : recordStart cfg st env ae + 3 * preparationCount rs ≤ cfg.measAnc.eval env ae)
    (hm : cfg.measAnc.eval env ae < dim) : Layout cfg st env ae dim D base rs := by
  have hDdim : D ≤ dim := by omega
  have hrot : ∀ i ∈ items cfg base st rs, i.rotation ∈ rs := by
    intro i hi
    rw [← ScopedRunAllocation.rotations_items cfg base st rs]
    exact List.mem_map.mpr ⟨i, hi, rfl⟩
  have hb := ScopedRunPositions.bounds cfg env ae base st rs
  change ∀ i ∈ items cfg base st rs,
    ancStart cfg env ae base ≤ PrimitiveRotation.ancilla cfg env ae i.site 0 ∧
      PrimitiveRotation.ancilla cfg env ae i.site 0 + PrimitiveInterval.preps i.rotation ≤
        ancStart cfg env ae base + preparationCount rs ∧
      recordStart cfg st env ae ≤ PrimitiveRotation.slot cfg i.before env ae 0 ∧
      PrimitiveRotation.slot cfg i.before env ae 0 + PrimitiveInterval.records i.rotation ≤
        recordStart cfg st env ae + 3 * preparationCount rs at hb
  have hdata : ∀ i ∈ items cfg base st rs,
      ∀ w ∈ PrimitiveRotation.dataWires cfg env ae i.rotation, w < D := by
    intro i hi w hw
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hw
    exact (hd i.rotation (hrot i hi)).bounded f hf
  have hclean : ∀ i ∈ items cfg base st rs,
      ∀ w ∈ PrimitiveRotation.clean cfg i.before env ae i.rotation,
        w = cfg.measAnc.eval env ae ∨ recordStart cfg st env ae ≤ w ∧
          w < recordStart cfg st env ae + 3 * preparationCount rs := by
    intro i hi w hw
    have := PrimitiveInterval.clean_bounds cfg i.before env ae i.rotation w hw
    have := hb i hi
    omega
  have htouched : ∀ i ∈ items cfg base st rs,
      ∀ w ∈ PrimitiveRotation.touched cfg i.before env ae i.site i.rotation,
        D ≤ w ∧ w < recordStart cfg st env ae + 3 * preparationCount rs := by
    intro i hi w hw
    have := PrimitiveInterval.touched_bounds cfg i.before env ae i.site i.rotation w hw
    have := hb i hi
    omega
  refine ⟨?_, ?_, htouched⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi; exact hp i.rotation (hrot i hi)
    · intro i hi
      have hv := hd i.rotation (hrot i hi)
      exact ⟨hv.quantum, hv.distinct, fun f hf ↦ lt_of_lt_of_le (hv.bounded f hf) hDdim⟩
    · intro i hi w hw
      exact List.mem_range.mpr (hdata i hi w hw)
    · intro i hi
      have hbi := hb i hi
      exact PrimitiveInterval.ready cfg i.before env ae dim D i.site i.rotation
        (hp i.rotation (hrot i hi)).2 (hdata i hi) (by omega) (by omega) (by omega) hm
    · intro i hi w hw hdw
      have := (htouched i hi w hw).1
      have := List.mem_range.mp hdw
      omega
    · intro i hi w hw hdw
      have := hclean i hi w hw
      have := List.mem_range.mp hdw
      omega
    · intro i hi w hw
      have := hclean i hi w hw
      omega
    · apply List.Pairwise.imp_of_mem ?_ (ScopedRunPositions.record_order cfg env ae base st rs)
      intro a b ha hbi hab w hw htw
      have := PrimitiveInterval.clean_bounds cfg b.before env ae b.rotation w hw
      have := PrimitiveInterval.touched_bounds cfg a.before env ae a.site a.rotation w htw
      have := hb a ha
      have := hb b hbi
      omega
  · intro i hi w hw
    exact (mem_pool _ _ _ _).mpr (hclean i hi w hw)

#verify_clean of_intervals

end FormalRV.QParamSpecPPM.ScopedRunIntervals
