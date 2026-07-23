/-
  FormalRV.Shor.Resource.PhysBaseComResourceVector — the Shor-layer reduction of the
  CONSOLIDATED resource VECTOR (`FormalRV.Resource.comRVec`), TIED TO THE MEASURED-QPE
  CIRCUIT SHAPE.  The `RVec`-valued analogue of `PhysBaseComTCount` (Nat→RVec).
  ════════════════════════════════════════════════════════════════════════════════════

  WHAT THIS ADDS.  `FormalRV.Resource.BaseComResourceVector` supplies the SHARED
  multi-metric resource vector `comRVec : BaseCom dim → RVec` (leaf `uRVec`, `AddCommMonoid`
  fold).  This file is the SHOR-LAYER instantiation that reduces that ONE vector on the NAMED
  measured-QPE circuit skeleton
      `MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m anc stageAt`
  to `uRVec (npar_H m) + (∑_{j<m} per-stage vector) + uRVec (QFTinv m)`, and proves the `+m`
  wire relabel `shiftCom` preserves EVERY time field (enlarging only the width).  It mirrors
  `PhysBaseComTCount.lean` field-for-field, swapping the leaf `tGateCount → uRVec` and the fold
  `comTGateCount → comRVec`, and REUSING the shared `RVec` `AddCommMonoid` for the ladder sum.

  THE HONEST VECTOR DECOMPOSITION (all terms RETAINED).
    `comRVec (measuredQPE_var_lsb_from_stageAt m anc stageAt)`
      = `uRVec (npar_H m)` + `(∑_{j<m} comRVec (stageAt j))` + `uRVec (QFTinv m)`.
    The measured-QPE skeleton is `embedU (npar_H m) ; controlledPowersMeasAt … ; embedU (QFTinv m)`.
    Unlike the literal-T Nat count, NO wrapper term is simplified away: `uRVec (npar_H m)` (the
    Clifford Hadamard prefix — `m` H, 0 T) and `uRVec (QFTinv m)` (the inverse-QFT layer — its
    closed `.oneQ`/`.cnot`, carrying genuine `Rz(±π/4)` in `.oneQ`) are both kept verbatim.

  HONEST SOUNDNESS BOUNDARY.
  (a) `shiftCom` PRESERVES EVERY TIME FIELD, ENLARGES ONLY THE WIDTH.  `shiftCom m` relabels
      wire indices (`app1 u q → app1 u (m+q)`, `meas q → meas (m+q)`, …), an embedding onto the
      high `dim` wires that is the IDENTITY on the new `m` wires — no gate is added.  So every
      TIME field (`t/h/x/cnot/oneQ/gates/meas`) is INVARIANT; the only change is the ambient
      register WIDTH, which grows `dim → m + dim` (the vector honestly records the wider register
      the embedded circuit now lives on).  This is a COMPILE-TIME WIRE RELABEL, NOT a physical
      SWAP network (which WOULD carry a nonzero gate cost); no routing/relabel-as-SWAP cost is
      claimed.  We therefore state `comRVec (shiftCom m C) = { comRVec C with ambientWidth := m + dim }`.
  (b) `comRVec_meas = sum of BOTH branches` IS A STATIC PROGRAM-SIZE COUNT.  A measurement node's
      two continuation branches are BOTH counted (`BaseComResourceVector.comRVec_meas`) plus one
      `.meas`.  This is the static resource size of the PROGRAM TEXT; the WORST-CASE "which branch
      executes" is the DISTINCT metric `comRVecComponentwiseUpper` (componentwise `max`), NOT claimed equal.
  (c) PREP = EXACTLY ONE X.  `shorInitPrep m n anc = BaseUCom.X (m+n−1)`, so its vector is
      `{ x := 1, oneQ := 1, gates := 1, t := 0, cnot := 0, … }` — one X, one gate, zero T, zero
      CNOT — matching the paper's "initialization to a basis state is free / Clifford" convention.

  GENERIC / PAPER-AGNOSTIC.  Nothing here mentions a concrete paper stage; a paper-audit file
  instantiates `stageAt` at its concrete measured stage.

  No `sorry`, no `native_decide`, no axioms beyond the prelude (enforced by `#verify_clean` —
  axioms ⊆ {propext, Classical.choice, Quot.sound}).
-/
import FormalRV.Resource.BaseComResourceVector
import FormalRV.QFT.IQFTResourceVector
import FormalRV.Shor.ShiftBaseCom
import FormalRV.Shor.MeasuredQPECircuit
import FormalRV.Shor.Resource.ShorInitPrepTCount
import FormalRV.Shor.Resource.PhysBaseComTCount
import FormalRV.Shor.QFTinvWellTyped
import FormalRV.Verifier

namespace FormalRV.Shor.Resource

open FormalRV.Framework
open FormalRV.Framework.BaseUCom
open FormalRV.BQAlgo
open FormalRV.Resource

/-! ## §1. Per-field shift-invariance of the leaf counters.

    `shiftUCom m` relabels wire indices but preserves the constructor structure AND the gate `u`
    at each node exactly.  Every leaf counter (`hCountU`, `xCountU`, `cnotCountU`, `oneQCountU`,
    `gateCountU`) depends ONLY on `u`/shape, not the wire, so each is invariant.  (`tGateCount`
    invariance is the shared `PhysBaseComTCount.tGateCount_shiftUCom`.) -/

theorem hCountU_shiftUCom (m : Nat) {dim : Nat} (u : BaseUCom dim) :
    hCountU (ShiftBaseCom.shiftUCom m u) = hCountU u := by
  induction u with
  | seq a b iha ihb =>
      show hCountU (UCom.seq (ShiftBaseCom.shiftUCom m a) (ShiftBaseCom.shiftUCom m b))
             = hCountU (UCom.seq a b)
      show hCountU (ShiftBaseCom.shiftUCom m a) + hCountU (ShiftBaseCom.shiftUCom m b)
             = hCountU a + hCountU b
      rw [iha, ihb]
  | app1 u q => rfl
  | app2 u a b => rfl
  | app3 u a b c => rfl

theorem xCountU_shiftUCom (m : Nat) {dim : Nat} (u : BaseUCom dim) :
    xCountU (ShiftBaseCom.shiftUCom m u) = xCountU u := by
  induction u with
  | seq a b iha ihb =>
      show xCountU (UCom.seq (ShiftBaseCom.shiftUCom m a) (ShiftBaseCom.shiftUCom m b))
             = xCountU (UCom.seq a b)
      show xCountU (ShiftBaseCom.shiftUCom m a) + xCountU (ShiftBaseCom.shiftUCom m b)
             = xCountU a + xCountU b
      rw [iha, ihb]
  | app1 u q => rfl
  | app2 u a b => rfl
  | app3 u a b c => rfl

theorem cnotCountU_shiftUCom (m : Nat) {dim : Nat} (u : BaseUCom dim) :
    cnotCountU (ShiftBaseCom.shiftUCom m u) = cnotCountU u := by
  induction u with
  | seq a b iha ihb =>
      show cnotCountU (UCom.seq (ShiftBaseCom.shiftUCom m a) (ShiftBaseCom.shiftUCom m b))
             = cnotCountU (UCom.seq a b)
      show cnotCountU (ShiftBaseCom.shiftUCom m a) + cnotCountU (ShiftBaseCom.shiftUCom m b)
             = cnotCountU a + cnotCountU b
      rw [iha, ihb]
  | app1 u q => rfl
  | app2 u a b => rfl
  | app3 u a b c => rfl

theorem oneQCountU_shiftUCom (m : Nat) {dim : Nat} (u : BaseUCom dim) :
    oneQCountU (ShiftBaseCom.shiftUCom m u) = oneQCountU u := by
  induction u with
  | seq a b iha ihb =>
      show oneQCountU (UCom.seq (ShiftBaseCom.shiftUCom m a) (ShiftBaseCom.shiftUCom m b))
             = oneQCountU (UCom.seq a b)
      show oneQCountU (ShiftBaseCom.shiftUCom m a) + oneQCountU (ShiftBaseCom.shiftUCom m b)
             = oneQCountU a + oneQCountU b
      rw [iha, ihb]
  | app1 u q => rfl
  | app2 u a b => rfl
  | app3 u a b c => rfl

theorem gateCountU_shiftUCom (m : Nat) {dim : Nat} (u : BaseUCom dim) :
    gateCountU (ShiftBaseCom.shiftUCom m u) = gateCountU u := by
  induction u with
  | seq a b iha ihb =>
      show gateCountU (UCom.seq (ShiftBaseCom.shiftUCom m a) (ShiftBaseCom.shiftUCom m b))
             = gateCountU (UCom.seq a b)
      show gateCountU (ShiftBaseCom.shiftUCom m a) + gateCountU (ShiftBaseCom.shiftUCom m b)
             = gateCountU a + gateCountU b
      rw [iha, ihb]
  | app1 u q => rfl
  | app2 u a b => rfl
  | app3 u a b c => rfl

theorem sCountU_shiftUCom (m : Nat) {dim : Nat} (u : BaseUCom dim) :
    sCountU (ShiftBaseCom.shiftUCom m u) = sCountU u := by
  induction u with
  | seq a b iha ihb =>
      show sCountU (UCom.seq (ShiftBaseCom.shiftUCom m a) (ShiftBaseCom.shiftUCom m b))
             = sCountU (UCom.seq a b)
      show sCountU (ShiftBaseCom.shiftUCom m a) + sCountU (ShiftBaseCom.shiftUCom m b)
             = sCountU a + sCountU b
      rw [iha, ihb]
  | app1 u q => rfl
  | app2 u a b => rfl
  | app3 u a b c => rfl

theorem idCountU_shiftUCom (m : Nat) {dim : Nat} (u : BaseUCom dim) :
    idCountU (ShiftBaseCom.shiftUCom m u) = idCountU u := by
  induction u with
  | seq a b iha ihb =>
      show idCountU (UCom.seq (ShiftBaseCom.shiftUCom m a) (ShiftBaseCom.shiftUCom m b))
             = idCountU (UCom.seq a b)
      show idCountU (ShiftBaseCom.shiftUCom m a) + idCountU (ShiftBaseCom.shiftUCom m b)
             = idCountU a + idCountU b
      rw [iha, ihb]
  | app1 u q => rfl
  | app2 u a b => rfl
  | app3 u a b c => rfl

/-! ## §2. Shift-invariance of the leaf VECTOR `uRVec` (time fields; width enlarged). -/

/-- **★ Shift-invariance of the leaf vector `uRVec`.**  The `+m` wire relabel `shiftUCom` leaves
    EVERY time field of `uRVec` unchanged and only enlarges the recorded width `dim → m + dim`
    (the wider ambient register the embedded circuit now lives on).  Stated honestly as
    `uRVec (shiftUCom m u) = { uRVec u with ambientWidth := m + dim }` — NOT a bare `= uRVec u`,
    since the width genuinely grows. -/
theorem uRVec_shiftUCom (m : Nat) {dim : Nat} (u : BaseUCom dim) :
    uRVec (ShiftBaseCom.shiftUCom m u) = { uRVec u with ambientWidth := m + dim } := by
  unfold uRVec
  rw [RVec.ext_iff']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact FormalRV.Shor.Resource.tGateCount_shiftUCom m u
  · exact sCountU_shiftUCom m u
  · exact hCountU_shiftUCom m u
  · exact xCountU_shiftUCom m u
  · exact idCountU_shiftUCom m u
  · exact cnotCountU_shiftUCom m u
  · exact oneQCountU_shiftUCom m u
  · exact gateCountU_shiftUCom m u
  · rfl
  · rfl

/-! ## §3. Shift-invariance of the `BaseCom` resource VECTOR fold `comRVec`. -/

/-- **★ Shift-invariance of the `BaseCom` resource vector.**  The `+m` wire shift `shiftCom`
    preserves EVERY time field of `comRVec` and enlarges only the width `dim → m + dim`:
    `comRVec (shiftCom m C) = { comRVec C with ambientWidth := m + dim }`.  This is the honest
    charge-invariant wire relabel — a COMPILE-TIME RELABEL, NOT a physical SWAP network, so no
    gate is added and every time field is charged identically; only the ambient register width
    (which the wider `m + dim`-wire embedding really occupies) changes. -/
theorem comRVec_shiftCom (m : Nat) {dim : Nat} (C : BaseCom dim) :
    comRVec (ShiftBaseCom.shiftCom m C) = { comRVec C with ambientWidth := m + dim } := by
  induction C with
  | cskip =>
      show comRVec (Com.cskip : BaseCom (m + dim)) = _
      rw [comRVec_cskip, comRVec_cskip]
  | embedU u =>
      show comRVec (Com.embedU (ShiftBaseCom.shiftUCom m u)) = _
      rw [comRVec_embedU, comRVec_embedU, uRVec_shiftUCom]
  | useq a b iha ihb =>
      show comRVec (Com.useq (ShiftBaseCom.shiftCom m a) (ShiftBaseCom.shiftCom m b)) = _
      rw [comRVec_useq, comRVec_useq, iha, ihb]
      rw [RVec.ext_iff']
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
      simp only [RVec.add_ambientWidth]
      exact Nat.max_self (m + dim)
  | meas q a b iha ihb =>
      show comRVec (Com.meas (m + q) (ShiftBaseCom.shiftCom m a) (ShiftBaseCom.shiftCom m b)) = _
      rw [comRVec_meas, comRVec_meas, iha, ihb]
      rw [RVec.ext_iff']
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
      rfl

/-! ## §3½. The structural width fact.

    `comRVec` records the AMBIENT register width at every join: for ANY `BaseCom dim` the vector's
    width is exactly `dim` (cskip pins `dim`; a leaf `uRVec u` has width `dim`; `useq` takes
    `Nat.max` of two `dim`s; `meas` pins `dim`).  This is what makes the ladder-sum's width behave
    (the `Nat.max`-fold of widths all equal `m+anc` collapses). -/

/-- **The `comRVec` ambient width is always the ambient dimension.** -/
theorem comRVec_width {dim : Nat} (C : BaseCom dim) : (comRVec C).ambientWidth = dim := by
  induction C with
  | cskip => rfl
  | embedU u => rfl
  | useq a b iha ihb =>
      rw [comRVec_useq, RVec.add_ambientWidth]
      simp only [iha, ihb, Nat.max_self]
  | meas q a b iha ihb => rfl

/-! ## §4. The controlled-power measured ladder folds to a per-stage VECTOR sum.

    Mirrors `PhysBaseComTCount.comTGateCount_controlledPowersMeasAt`, over the shared `RVec`
    `AddCommMonoid` (`List.sum`/`Finset.sum` on `RVec`).

    ⚠ HONEST WIDTH NOTE.  The `foldl` seed `cskip` injects the ambient width `m+anc`.  For the EMPTY
    ladder (`m = 0`) the `Finset.sum` over the empty range is the `RVec` `0` (width `0`), so the bare
    sum would drop the seed's width.  We therefore state the reduction with the width PINNED to the
    ambient `m+anc` — the honest recorded register width — which is exact for every `m` (and equals
    the bare sum on ALL TIME fields). -/

/-- Fold law with an explicit accumulator seed: `comRVec` of a left-fold of `useq` is
    `comRVec acc` plus the `RVec`-`List.sum` of the per-item vectors. -/
theorem comRVec_foldl_useq_acc {dim : Nat} (stageAt : Nat → BaseCom dim)
    (L : List Nat) (acc : BaseCom dim) :
    comRVec (L.foldl (fun c j => Com.useq c (stageAt j)) acc)
      = comRVec acc + (L.map (fun j => comRVec (stageAt j))).sum := by
  induction L generalizing acc with
  | nil =>
      rw [List.foldl_nil, List.map_nil, List.sum_nil, add_zero]
  | cons x xs ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih, comRVec_useq]
      abel

/-- `List.range`-map-`RVec`-sum equals `Finset.range` `RVec`-sum. -/
theorem sum_map_range_eq_finset_sum_rvec (m : Nat) (f : Nat → RVec) :
    ((List.range m).map (fun j => f j)).sum = ∑ j ∈ Finset.range m, f j := by
  induction m with
  | zero => simp
  | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
      simp

/-- The width of the per-stage vector sum is `≤ m + anc`: each summand `comRVec (stageAt j)` has
    width exactly `m + anc` (`comRVec_width`), and `Finset.sum` folds widths by `Nat.max`; the empty
    sum has width `0`.  Either way `≤ m + anc`. -/
theorem sum_stages_width_le (m anc : Nat) (stageAt : Nat → BaseCom (m + anc)) :
    (∑ j ∈ Finset.range m, comRVec (stageAt j)).ambientWidth ≤ m + anc := by
  refine Finset.sum_induction _ (fun v : RVec => v.ambientWidth ≤ m + anc) ?_ (by simp) ?_
  · intro v w hv hw; rw [RVec.add_ambientWidth]; exact Nat.max_le.mpr ⟨hv, hw⟩
  · intro j _; rw [comRVec_width]

/-- **The controlled-power measured ladder folds to the per-stage resource-vector sum**
    (width pinned to the ambient `m + anc`).  Mirrors
    `PhysBaseComTCount.comTGateCount_controlledPowersMeasAt`, over `RVec`'s `AddCommMonoid`.  Every
    TIME field is the per-stage sum; the width is the honest ambient `m + anc`. -/
theorem comRVec_controlledPowersMeasAt (m anc : Nat) (stageAt : Nat → BaseCom (m + anc)) :
    comRVec (MeasuredQPECircuit.controlledPowersMeasAt m anc stageAt)
      = { (∑ j ∈ Finset.range m, comRVec (stageAt j)) with ambientWidth := m + anc } := by
  unfold MeasuredQPECircuit.controlledPowersMeasAt
  rw [comRVec_foldl_useq_acc, comRVec_cskip, sum_map_range_eq_finset_sum_rvec]
  -- seed `{0 with ambientWidth := m+anc}` + S : every TIME field is `0 + S`; width is `max (m+anc) S.ambientWidth`.
  set S := ∑ j ∈ Finset.range m, comRVec (stageAt j) with hS
  have hSw : S.ambientWidth ≤ m + anc := hS ▸ sum_stages_width_le m anc stageAt
  rw [RVec.ext_iff']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [RVec.add_t, RVec.add_s, RVec.add_h, RVec.add_x, RVec.add_idc, RVec.add_cnot,
      RVec.add_oneQ, RVec.add_gates, RVec.add_meas, RVec.add_ambientWidth, RVec.zero_t,
      RVec.zero_s, RVec.zero_h, RVec.zero_x, RVec.zero_idc, RVec.zero_cnot, RVec.zero_oneQ,
      RVec.zero_gates, RVec.zero_meas, Nat.zero_add]
  -- Only the width field remains: seed width `m+anc`, `S.ambientWidth ≤ m+anc`, so `max = m+anc`.
  exact Nat.max_eq_left hSw

/-! ## §5. THE MEASURED-QPE TOP-LEVEL RESOURCE-VECTOR REDUCTION. -/

/-- **★ HONEST full VECTOR decomposition of the named measured-QPE circuit.**  Unfolds
    `measuredQPE_var_lsb_from_stageAt = useq (embedU npar_H) (useq controlledPowers (embedU QFTinv))`
    and folds the ladder.  ALL terms RETAINED: `uRVec (npar_H m)` (Clifford prefix — `m` H, 0 T),
    the per-stage vector sum, and `uRVec (QFTinv m)` (inverse-QFT — closed `.oneQ`/`.cnot`). -/
theorem comRVec_measuredQPE_from_stageAt (m anc : Nat)
    (stageAt : Nat → BaseCom (m + anc)) :
    comRVec (MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m anc stageAt)
      = uRVec (BaseUCom.npar_H m : BaseUCom (m + anc))
        + (∑ j ∈ Finset.range m, comRVec (stageAt j))
        + uRVec (BaseUCom.QFTinv m : BaseUCom (m + anc)) := by
  unfold MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt
  rw [comRVec_useq, comRVec_useq, comRVec_embedU, comRVec_embedU,
      comRVec_controlledPowersMeasAt, ← add_assoc]
  -- LHS carries the width-pinned ladder sum `{∑ with width := m+anc}`; RHS the bare `∑`.  Both are
  -- sandwiched between the two width-`(m+anc)` wrapper vectors (`uRVec (npar_H m)` and
  -- `uRVec (QFTinv m)`, both width `m+anc`), so every field — incl. width via `Nat.max` — matches.
  rw [RVec.ext_iff']
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  -- width field: both sides are `max (max (m+anc) X) (m+anc)` with the outer `m+anc` dominating
  -- (the wrapper widths `uRVec (npar_H m)`/`uRVec (QFTinv m)` are both `m+anc`, definitionally).
  have hSw : (∑ j ∈ Finset.range m, comRVec (stageAt j)).ambientWidth ≤ m + anc :=
    sum_stages_width_le m anc stageAt
  have hnpar : (uRVec (BaseUCom.npar_H m : BaseUCom (m + anc))).ambientWidth = m + anc := rfl
  have hqft : (uRVec (BaseUCom.QFTinv m : BaseUCom (m + anc))).ambientWidth = m + anc := rfl
  simp only [RVec.add_ambientWidth, hnpar, hqft, Nat.max_self, Nat.max_eq_left hSw]

/-! ## §6. The prepended prep stage — one X, zero T, zero CNOT. -/

/-- **★ The prep circuit's EXACT resource vector.**  `shorInitPrep m n anc = BaseUCom.X (m+n−1)`
    is literally one Pauli-X: `1` X, `1` one-qubit gate, `1` total gate, `0` T, `0` CNOT, `0`
    Hadamard.  (Reviewer point 6: prep is charged and found Clifford / T-free.) -/
theorem uRVec_shorInitPrep (m n anc : Nat) :
    uRVec (shorInitPrep m n anc)
      = { t := 0, s := 0, h := 0, x := 1, idc := 0, cnot := 0, oneQ := 1, gates := 1,
          meas := 0, ambientWidth := m + (n + anc) } := by
  show uRVec (BaseUCom.X (m + n - 1) : BaseUCom (m + (n + anc))) = _
  unfold uRVec
  rw [RVec.ext_iff']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show tGateCount (BaseUCom.X (m + n - 1) : BaseUCom (m + (n + anc))) = 0
    simp only [BaseUCom.X, tGateCount, U_X_ne_U_T, U_X_ne_U_TDAG, or_self, if_false]
  · exact sCountU_X (dim := m + (n + anc)) (m + n - 1)
  · exact hCountU_X (dim := m + (n + anc)) (m + n - 1)
  · exact xCountU_X (dim := m + (n + anc)) (m + n - 1)
  · exact idCountU_X (dim := m + (n + anc)) (m + n - 1)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

/-- **★ Prepending the prep circuit adds its (one-X) vector to the total.**  The composite
    `prep ;; C` has vector `uRVec (shorInitPrep …) + comRVec C` — the honest additive charge of
    the prep stage on top of the circuit `C`. -/
theorem comRVec_prepended (m n anc : Nat) (C : BaseCom (m + (n + anc))) :
    comRVec (Com.useq (Com.embedU (shorInitPrep m n anc)) C)
      = uRVec (shorInitPrep m n anc) + comRVec C := by
  rw [comRVec_useq, comRVec_embedU]

/-! ## §6½. FRAMEWORK `BaseComWellTyped` REDUCTION of the measured-QPE skeleton.

    The support-width / compiled-semantics capstones (`PhysResourceVectorHeadline.lean`) carry the
    whole-circuit hypothesis `BaseComWellTyped PREPARED` as an opaque assumption.  This section
    DISCHARGES the FRAMEWORK part of that obligation — the H-prefix, the QFTinv suffix, and the
    structural `useq`/`meas` fold — reducing it to the PER-STAGE level
    `∀ j < m, BaseComWellTyped (stageAt j)`, exactly paralleling the per-stage resource sum
    `comRVec_measuredQPE_from_stageAt`.  Only the per-stage `BaseComWellTyped (stageAt j)` remains
    open — the SAME bottleneck as the per-stage resource count (the physical measured gadget stack
    has no precedent `BaseCom` well-typedness proof), a documented 2–5 day continuation. -/

/-- **Fold-with-accumulator law for `BaseComWellTyped`.**  A left-fold of `Com.useq c (stageAt j)`
    over a list `L`, seeded at a well-typed accumulator, is well-typed as soon as every listed stage
    is well-typed.  Mirrors `comRVec_foldl_useq_acc`'s induction: each `useq` step is well-typed iff
    BOTH the running accumulator and the appended stage are (the `BaseComWellTyped` `useq` conjunct). -/
theorem baseComWellTyped_foldl_useq_acc {dim : Nat} (stageAt : Nat → BaseCom dim)
    (L : List Nat) (acc : BaseCom dim) (hacc : BaseComWellTyped acc)
    (hstages : ∀ j ∈ L, BaseComWellTyped (stageAt j)) :
    BaseComWellTyped (L.foldl (fun c j => Com.useq c (stageAt j)) acc) := by
  induction L generalizing acc with
  | nil => simpa using hacc
  | cons x xs ih =>
      rw [List.foldl_cons]
      refine ih (Com.useq acc (stageAt x)) ?_ ?_
      · exact ⟨hacc, hstages x (by simp)⟩
      · exact fun j hj => hstages j (List.mem_cons.mpr (Or.inr hj))

/-- **★ (Deliverable 3) The controlled-power measured ladder is well-typed from the per-stage
    hypothesis.**  `controlledPowersMeasAt m anc stageAt` is the `Com.useq` left-fold over
    `List.range m` seeded at `Com.cskip`; the seed is `BaseComWellTyped` (`True`) and every listed
    stage `j < m` is well-typed by hypothesis, so the whole ladder is well-typed
    (`baseComWellTyped_foldl_useq_acc`).  This is the fold-level analogue of
    `comRVec_controlledPowersMeasAt`. -/
theorem baseComWellTyped_controlledPowersMeasAt {m anc : Nat}
    (stageAt : Nat → BaseCom (m + anc))
    (h : ∀ j ∈ Finset.range m, BaseComWellTyped (stageAt j)) :
    BaseComWellTyped (MeasuredQPECircuit.controlledPowersMeasAt m anc stageAt) := by
  unfold MeasuredQPECircuit.controlledPowersMeasAt
  refine baseComWellTyped_foldl_useq_acc stageAt (List.range m) Com.cskip trivial ?_
  intro j hj
  exact h j (Finset.mem_range.mpr ((List.mem_range).mp hj))

/-- **★ (Deliverable 4) The measured-QPE skeleton is well-typed from the per-stage hypothesis.**
    `measuredQPE_var_lsb_from_stageAt = embedU (npar_H m) ; controlledPowersMeasAt … ; embedU
    (QFTinv m)`.  The H-prefix is well-typed (`npar_H_well_typed`, `m ≤ m+anc`, `0 < m+anc`), the
    ladder by Deliverable 3, and the inverse-QFT suffix by the `dim`-polymorphic
    `QFTinvWellTyped.QFTinv_well_typed` (`m ≤ m+anc`, `0 < m+anc`).  This DISCHARGES the framework
    well-typedness of the whole named object, leaving ONLY the per-stage
    `BaseComWellTyped (stageAt j)`. -/
theorem baseComWellTyped_measuredQPE {m anc : Nat} (stageAt : Nat → BaseCom (m + anc))
    (hd : 0 < m + anc)
    (hstages : ∀ j ∈ Finset.range m, BaseComWellTyped (stageAt j)) :
    BaseComWellTyped (MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m anc stageAt) := by
  unfold MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt
  refine ⟨?_, ?_, ?_⟩
  · -- H-prefix `embedU (npar_H m)`
    exact npar_H_well_typed m (Nat.le_add_right m anc) hd
  · -- the controlled-power measured ladder
    exact baseComWellTyped_controlledPowersMeasAt stageAt hstages
  · -- the inverse-QFT suffix `embedU (QFTinv m)`
    exact FormalRV.Shor.QFTinvWellTyped.QFTinv_well_typed m (Nat.le_add_right m anc) hd

/-! ## §7. Verifier gate — the honest headline reduction lemmas are axiom-clean. -/

#verify_clean FormalRV.Shor.Resource.uRVec_shiftUCom
#verify_clean FormalRV.Shor.Resource.comRVec_shiftCom
#verify_clean FormalRV.Shor.Resource.comRVec_controlledPowersMeasAt
#verify_clean FormalRV.Shor.Resource.comRVec_measuredQPE_from_stageAt
#verify_clean FormalRV.Shor.Resource.comRVec_prepended
#verify_clean FormalRV.Shor.Resource.uRVec_shorInitPrep
-- ✅ FRAMEWORK BaseComWellTyped REDUCTION (Deliverables 3+4): the controlled-power ladder and the
--    whole measured-QPE skeleton are well-typed from ONLY the per-stage `BaseComWellTyped (stageAt j)`
--    (framework H-prefix / QFTinv-suffix / useq-meas fold DISCHARGED):
#verify_clean FormalRV.Shor.Resource.baseComWellTyped_controlledPowersMeasAt
#verify_clean FormalRV.Shor.Resource.baseComWellTyped_measuredQPE

end FormalRV.Shor.Resource
