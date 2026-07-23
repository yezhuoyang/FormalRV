/-
  FormalRV.Audit.GidneyEkera2021.EHGrayBennettValueWeld — pipeline weld sub-part (b):
  the Bennett reversible twin oracle = the FAITHFUL oracle on workspace-clean states.
  ════════════════════════════════════════════════════════════════════════════════════════════

  The measured Gray-Bennett oracle's density channel (L7,
  `ehTwoBaseWindowedInPlaceReducedFoldAtMul_GrayBennett_channel`) equals its reversible twin
  `ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev`'s unitary conjugation.  To transport the
  PROVEN from-|0…0⟩ EH success (which rides the faithful / Gray oracle) onto that twin, we need the
  twin to compute the SAME function as the faithful oracle on the encoded states the pipeline feeds it.

  This file is the VALUE fold: exactly the `_Gray_eq` chain (EHGrayOracle.lean), one-for-one, with the
  Gray read `grayLookupReadAt` replaced by the Bennett reversible read `babbushReadInPlaceRev` and the
  read-swap atom `grayLookupReadAt_eq_lookupReadAt_on_clean` replaced by
  `EHBennettOracleWeld.babbushReadInPlaceRev_eq_lookupReadAt_on_clean` (8a).  Each layer reuses the
  FAITHFUL-side workspace-preservation lemmas (`expWindowStepOfAtMul_preserves_workspace`, …) already
  proven in EHGrayOracle.lean.

  Deliverable: `ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev_eq_faithful` — on any workspace-clean
  input the twin oracle and the faithful oracle have identical `Gate.applyNat`.

  No `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Audit.GidneyEkera2021.Oracle.GrayBennett.EHGrayBennettOracleChannel
import FormalRV.Audit.GidneyEkera2021.Oracle.OracleWeld.EHBennettOracleWeld
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHGrayBennettValueWeld

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.MeasuredBabbushLookupAddShared
open FormalRV.Shor.MeasuredBabbushReadChannel
open FormalRV.Audit.GidneyEkera2021.EHGrayBennettOracleChannel
open FormalRV.Audit.GidneyEkera2021.EHBennettOracleWeld (babbushReadInPlaceRev_eq_lookupReadAt_on_clean)
open FormalRV.Audit.GidneyEkera2021.EHGrayOracle
  (WorkspaceClean expWindowStepOfAtMul_preserves_workspace expWindowPassOfAtMul_preserves_workspace
   ehWindowInPlaceReducedAtMul_preserves_workspace expMulInputAccOfVMul_workspaceClean
   ehTwoBaseWindowedInPlaceReducedFoldAtMul_wellTyped)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulWidths mulNumWin expTableModNMul)
open FormalRV.Audit.GidneyEkera2021.EHMulInPlace (expTableInvModNMul ehWindowInPlaceReducedAtMul)
open FormalRV.Audit.GidneyEkera2021.EHMulFootprint (expWindowStepOfAtMul expMulInputAccOfVMul)
open FormalRV.Audit.GidneyEkera2021.EHMulPass (expWindowPassOfAtMul ehWindowPassReducedAtMul)
open FormalRV.Audit.GidneyEkera2021.EHMulFoldTwoBase
  (ehWindowInPlaceReducedFoldAtMul ehTwoBaseWindowedInPlaceReducedFoldAtMul foldIdealStateAtMul)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset
  (expTopIdxVMul cosetBandStateTwoExpSuperRAtMul cosetBandStateTwoAtMul)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW concatWidths mixedScheduleV mixedInvScheduleV)

noncomputable section

/-! ## §0. The base rung — the Bennett reversible lookup-add = the faithful lookup-add on clean. -/

/-- **★ BASE RUNG (b) ★.**  On a clean encoded state the Bennett reversible lookup-add
    `babbushLookupAddBennettRev` (STEP 6/7.5) computes EXACTLY the same table lookup-add as the faithful
    `lookupAddAtOf cuccaroAdder`.  Mirrors `lookupAddAtOf_Gray_eq_on_clean` (EHGrayOracle.lean), read-swap
    via `babbushReadInPlaceRev_eq_lookupReadAt_on_clean` (8a): read 1 agrees, the Cuccaro adder frames the
    ctrl/address/AND-ladder (all `≤ 2w < q_start`), read 2 agrees on the still-clean post-add state. -/
theorem babbushLookupAddBennettRev_eq_lookupAddAtOf_on_clean
    (w : Nat) (T : Nat → Nat) (bits q_start : Nat) (g : Nat → Bool) (v : Nat)
    (hw : 0 < w) (hv : v < 2 ^ w)
    (hctrl : g ulookup_ctrl_idx = true)
    (haddr : ∀ i, i < w → g (ulookup_address_idx i) = v.testBit i)
    (hand : ∀ i, i < w → g (ulookup_and_idx i) = false)
    (hqlo : 2 * w < q_start)
    (hpos_high : ∀ j, j < bits → 2 * w < addendIdx q_start j)
    (hpos_inj : ∀ j k, j < bits → k < bits → addendIdx q_start j = addendIdx q_start k → j = k) :
    Gate.applyNat (babbushLookupAddBennettRev w bits q_start T) g
      = Gate.applyNat (lookupAddAtOf cuccaroAdder w bits T bits q_start) g := by
  -- both lookup-adds unfolded to the explicit `read ; cuccaro ; read` form (defeq: `cuccaroAdder.circuit`
  -- = `cuccaro_n_bit_adder_full`, `cuccaroAdder.addendIdx` = `addendIdx`)
  have hbaf : babbushLookupAddBennettRev w bits q_start T
      = Gate.seq (Gate.seq (babbushReadInPlaceRev w (addendIdx q_start) bits T)
          (cuccaro_n_bit_adder_full bits q_start)) (babbushReadInPlaceRev w (addendIdx q_start) bits T) := rfl
  have hlaf : lookupAddAtOf cuccaroAdder w bits T bits q_start
      = Gate.seq (Gate.seq (lookupReadAt w (addendIdx q_start) bits T)
          (cuccaro_n_bit_adder_full bits q_start)) (lookupReadAt w (addendIdx q_start) bits T) := rfl
  -- read 1 agrees on the clean input g
  have hread1 : Gate.applyNat (babbushReadInPlaceRev w (addendIdx q_start) bits T) g
              = Gate.applyNat (lookupReadAt w (addendIdx q_start) bits T) g :=
    babbushReadInPlaceRev_eq_lookupReadAt_on_clean w bits T (addendIdx q_start) g v
      hw hv hctrl haddr hand hpos_high hpos_inj
  -- the state after (read 1 ; adder) is clean at ctrl/address/ladder (both frames fix wires ≤ 2w < q_start)
  set g4 := Gate.applyNat (cuccaro_n_bit_adder_full bits q_start)
              (Gate.applyNat (lookupReadAt w (addendIdx q_start) bits T) g) with hg4
  have hframe : ∀ p, p ≤ 2 * w → g4 p = g p := by
    intro p hp
    rw [hg4, cuccaro_n_bit_adder_full_frame_below bits q_start _ p (by omega),
        lookupReadAt_frame w bits T (addendIdx q_start) g hpos_high p
          (fun j hj => by have := hpos_high j hj; omega)]
  have hg4_ctrl : g4 ulookup_ctrl_idx = true := by
    rw [hframe ulookup_ctrl_idx (by unfold ulookup_ctrl_idx; omega)]; exact hctrl
  have hg4_addr : ∀ i, i < w → g4 (ulookup_address_idx i) = v.testBit i := by
    intro i hi
    rw [hframe (ulookup_address_idx i) (by unfold ulookup_address_idx; omega)]; exact haddr i hi
  have hg4_and : ∀ i, i < w → g4 (ulookup_and_idx i) = false := by
    intro i hi
    rw [hframe (ulookup_and_idx i) (by unfold ulookup_and_idx; omega)]; exact hand i hi
  -- read 2 agrees on the clean g4
  have hread2 : Gate.applyNat (babbushReadInPlaceRev w (addendIdx q_start) bits T) g4
              = Gate.applyNat (lookupReadAt w (addendIdx q_start) bits T) g4 :=
    babbushReadInPlaceRev_eq_lookupReadAt_on_clean w bits T (addendIdx q_start) g4 v
      hw hv hg4_ctrl hg4_addr hg4_and hpos_high hpos_inj
  rw [hbaf, hlaf]
  simp only [Gate.applyNat_seq]
  rw [hread1]
  exact hread2

/-! ## §1. The step level — the twin step = the faithful step on workspace-clean. -/

/-- The twin step reduced to the read-clean hypotheses (mirror `expWindowStepOfAtMul_Gray_eq_of_readclean`):
    the two copies are identical, so the difference is only the middle lookup-add, closed by the base rung. -/
theorem stepBennettRev_eq_of_readclean
    (wEmax wMmax wk wMj : Nat) (T : Nat → Nat) (bits q_start yBase eBase eOff jOff : Nat)
    (f : Nat → Bool) (v : Nat)
    (hw : 0 < wEmax + wMmax) (hv : v < 2 ^ (wEmax + wMmax))
    (hqlo : 2 * (wEmax + wMmax) < q_start)
    (hpos_high : ∀ j, j < bits → 2 * (wEmax + wMmax) < addendIdx q_start j)
    (hpos_inj : ∀ j k, j < bits → k < bits → addendIdx q_start j = addendIdx q_start k → j = k)
    (hctrl : Gate.applyNat (copyWindowAt wk (eBase + eOff) 0 wMj)
        (Gate.applyNat (copyWindowAt wMj (yBase + jOff) 0 0) f) ulookup_ctrl_idx = true)
    (haddr : ∀ i, i < wEmax + wMmax →
      Gate.applyNat (copyWindowAt wk (eBase + eOff) 0 wMj)
        (Gate.applyNat (copyWindowAt wMj (yBase + jOff) 0 0) f) (ulookup_address_idx i) = v.testBit i)
    (hand : ∀ i, i < wEmax + wMmax →
      Gate.applyNat (copyWindowAt wk (eBase + eOff) 0 wMj)
        (Gate.applyNat (copyWindowAt wMj (yBase + jOff) 0 0) f) (ulookup_and_idx i) = false) :
    Gate.applyNat (stepBennettRev wEmax wMmax wk wMj bits q_start yBase eBase eOff jOff T) f
      = Gate.applyNat (expWindowStepOfAtMul cuccaroAdder wEmax wMmax wk wMj T bits q_start yBase eBase eOff jOff) f := by
  simp only [stepBennettRev, expWindowStepOfAtMul, Gate.applyNat_seq]
  rw [babbushLookupAddBennettRev_eq_lookupAddAtOf_on_clean (wEmax + wMmax) T bits q_start _ v
        hw hv hctrl haddr hand hqlo hpos_high hpos_inj]

/-- **★ (b) step equality on a workspace-clean input** (mirror `expWindowStepOfAtMul_Gray_eq`): discharge
    the read-clean hypotheses from the two copies' frame action + `funbool_to_nat`. -/
theorem stepBennettRev_eq_expWindowStepOfAtMul
    (wEmax wMmax wk wMj : Nat) (T : Nat → Nat) (bits q_start yBase eBase eOff jOff : Nat) (f : Nat → Bool)
    (hwEM : 0 < wEmax + wMmax) (hqlo : 2 * (wEmax + wMmax) < q_start)
    (hpos_high : ∀ l, l < bits → 2 * (wEmax + wMmax) < addendIdx q_start l)
    (hpos_inj : ∀ l m, l < bits → m < bits → addendIdx q_start l = addendIdx q_start m → l = m)
    (hwc : WorkspaceClean wEmax wMmax f) :
    Gate.applyNat (stepBennettRev wEmax wMmax wk wMj bits q_start yBase eBase eOff jOff T) f
      = Gate.applyNat (expWindowStepOfAtMul cuccaroAdder wEmax wMmax wk wMj T bits q_start yBase eBase eOff jOff) f := by
  have hctrl : Gate.applyNat (copyWindowAt wk (eBase + eOff) 0 wMj)
      (Gate.applyNat (copyWindowAt wMj (yBase + jOff) 0 0) f) ulookup_ctrl_idx = true := by
    rw [copyWindowAt_frame wk (eBase + eOff) 0 wMj _ ulookup_ctrl_idx
          (fun i _ => by unfold ulookup_ctrl_idx ulookup_address_idx; omega),
        copyWindowAt_frame wMj (yBase + jOff) 0 0 f ulookup_ctrl_idx
          (fun i _ => by unfold ulookup_ctrl_idx ulookup_address_idx; omega)]
    exact hwc.1
  have hand : ∀ i, i < wEmax + wMmax → Gate.applyNat (copyWindowAt wk (eBase + eOff) 0 wMj)
      (Gate.applyNat (copyWindowAt wMj (yBase + jOff) 0 0) f) (ulookup_and_idx i) = false := by
    intro i hi
    rw [copyWindowAt_frame wk (eBase + eOff) 0 wMj _ (ulookup_and_idx i)
          (fun i' _ => by unfold ulookup_and_idx ulookup_address_idx; omega),
        copyWindowAt_frame wMj (yBase + jOff) 0 0 f (ulookup_and_idx i)
          (fun i' _ => by unfold ulookup_and_idx ulookup_address_idx; omega)]
    exact hwc.2 i hi
  refine stepBennettRev_eq_of_readclean wEmax wMmax wk wMj T bits q_start yBase eBase eOff jOff f
    (funbool_to_nat (wEmax + wMmax) (fun k => Gate.applyNat (copyWindowAt wk (eBase + eOff) 0 wMj)
      (Gate.applyNat (copyWindowAt wMj (yBase + jOff) 0 0) f) (ulookup_address_idx (wEmax + wMmax - 1 - k))))
    hwEM (funbool_to_nat_lt _ _) hqlo hpos_high hpos_inj hctrl (fun i hi => ?_) hand
  rw [funbool_to_nat_testBit (wEmax + wMmax) _ i hi]
  congr 2
  omega

/-! ## §2. The pass level — fold of steps. -/

/-- The pass `foldl`, by induction on the window count: on a workspace-clean input the twin and faithful
    passes agree AND the faithful pass preserves workspace-clean.  Mirror `expWindowPassOfAtMul_Gray_eq_aux`. -/
theorem passBennettRev_eq_expWindowPassOfAtMul_aux
    (wEmax wMmax wk bits : Nat) (Tfam : Nat → Nat → Nat) (q_start yBase eBase eOff : Nat)
    (hwEM : 0 < wEmax + wMmax) (hqlo : 2 * (wEmax + wMmax) < q_start)
    (hph : ∀ j, j < bits → 2 * (wEmax + wMmax) < addendIdx q_start j)
    (hpos_inj : ∀ l m, l < bits → m < bits → addendIdx q_start l = addendIdx q_start m → l = m) :
    ∀ (n : Nat) (f : Nat → Bool), WorkspaceClean wEmax wMmax f →
      Gate.applyNat (passBennettRev wEmax wMmax wk bits q_start yBase eBase eOff n Tfam) f
          = Gate.applyNat (expWindowPassOfAtMul cuccaroAdder wEmax wMmax wk bits Tfam q_start yBase eBase eOff n) f
        ∧ WorkspaceClean wEmax wMmax
            (Gate.applyNat (expWindowPassOfAtMul cuccaroAdder wEmax wMmax wk bits Tfam q_start yBase eBase eOff n) f) := by
  intro n
  induction n with
  | zero => intro f hwc; exact ⟨rfl, hwc⟩
  | succ n ih =>
    intro f hwc
    obtain ⟨heq, hpres⟩ := ih f hwc
    simp only [passBennettRev, expWindowPassOfAtMul, List.range_succ, List.foldl_append,
      List.foldl_cons, List.foldl_nil, Gate.applyNat_seq] at heq hpres ⊢
    refine ⟨?_, ?_⟩
    · rw [heq, stepBennettRev_eq_expWindowStepOfAtMul wEmax wMmax wk ((mulWidths bits wMmax) n) (Tfam n)
        bits q_start yBase eBase eOff (prefixW (mulWidths bits wMmax) n) _ hwEM hqlo hph hpos_inj hpres]
    · exact expWindowStepOfAtMul_preserves_workspace cuccaroAdder wEmax wMmax wk ((mulWidths bits wMmax) n)
        (Tfam n) bits q_start yBase eBase eOff (prefixW (mulWidths bits wMmax) n) hqlo hph _ hpres

/-- **★ (b) pass equality** on a workspace-clean input. -/
theorem passBennettRev_eq_expWindowPassOfAtMul
    (wEmax wMmax wk bits : Nat) (Tfam : Nat → Nat → Nat) (q_start yBase eBase eOff numWin : Nat) (f : Nat → Bool)
    (hwEM : 0 < wEmax + wMmax) (hqlo : 2 * (wEmax + wMmax) < q_start)
    (hph : ∀ j, j < bits → 2 * (wEmax + wMmax) < addendIdx q_start j)
    (hpos_inj : ∀ l m, l < bits → m < bits → addendIdx q_start l = addendIdx q_start m → l = m)
    (hwc : WorkspaceClean wEmax wMmax f) :
    Gate.applyNat (passBennettRev wEmax wMmax wk bits q_start yBase eBase eOff numWin Tfam) f
      = Gate.applyNat (expWindowPassOfAtMul cuccaroAdder wEmax wMmax wk bits Tfam q_start yBase eBase eOff numWin) f :=
  (passBennettRev_eq_expWindowPassOfAtMul_aux wEmax wMmax wk bits Tfam q_start yBase eBase eOff
    hwEM hqlo hph hpos_inj numWin f hwc).1

/-! ## §3. The in-place window level — fwd pass ; accYSwap ; inv pass. -/

/-- **★ (b) in-place window equality** on a workspace-clean input (mirror `ehWindowInPlaceReducedAtMul_Gray_eq`).
    Both use `accYSwap` (identical) in the middle; the two passes are closed by the pass equality, and the
    accYSwap preserves workspace-clean for the inverse pass. -/
theorem ehWindowInPlaceReducedAtMul_BennettRev_eq_faithful
    (wEmax wMmax bits g_k g_kinv N : Nat) (w : Nat → Nat) (k : Nat)
    (hwEM : 0 < wEmax + wMmax) (f : Nat → Bool) (hwc : WorkspaceClean wEmax wMmax f) :
    Gate.applyNat (ehWindowInPlaceReducedAtMul_BennettRev wEmax wMmax bits g_k g_kinv N w k) f
      = Gate.applyNat (ehWindowInPlaceReducedAtMul wEmax wMmax bits g_k g_kinv N w k) f := by
  have hqlo : 2 * (wEmax + wMmax) < 1 + 2 * (wEmax + wMmax) := by omega
  have hph : ∀ j, j < bits → 2 * (wEmax + wMmax) < addendIdx (1 + 2 * (wEmax + wMmax)) j := by
    intro j _; unfold addendIdx; omega
  have hpj : ∀ l m, l < bits → m < bits →
      addendIdx (1 + 2 * (wEmax + wMmax)) l = addendIdx (1 + 2 * (wEmax + wMmax)) m → l = m := by
    intro l m _ _ h; unfold addendIdx at h; omega
  have hpres1 := expWindowPassOfAtMul_preserves_workspace cuccaroAdder wEmax wMmax (w k) bits
    (fun j => expTableModNMul g_k N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) (w k))
    (1 + 2 * (wEmax + wMmax)) (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
    (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) (mulNumWin bits wMmax) f
    hwEM hqlo hph hpj hwc
  have hpres2 := accYSwap_preserves_workspace wEmax wMmax bits _ hpres1
  simp only [ehWindowInPlaceReducedAtMul_BennettRev, ehWindowInPlaceReducedAtMul,
    ehWindowPassReducedAtMul, Gate.applyNat_seq]
  rw [passBennettRev_eq_expWindowPassOfAtMul wEmax wMmax (w k) bits
        (fun j => expTableModNMul g_k N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) (w k))
        (1 + 2 * (wEmax + wMmax)) (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
        (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) (mulNumWin bits wMmax) f
        hwEM hqlo hph hpj hwc,
      passBennettRev_eq_expWindowPassOfAtMul wEmax wMmax (w k) bits
        (fun j => expTableInvModNMul g_kinv N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) (w k))
        (1 + 2 * (wEmax + wMmax)) (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
        (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) (mulNumWin bits wMmax) _
        hwEM hqlo hph hpj hpres2]

/-! ## §4. The rung-fold level and the two-base wrapper. -/

/-- The rung-fold `foldl`, by induction on the rung count: twin and faithful folds agree AND the faithful
    fold preserves workspace-clean.  Mirror `ehWindowInPlaceReducedFoldAtMul_Gray_eq_aux`. -/
theorem foldInPlaceBennettRev_eq_ehWindowInPlaceReducedFoldAtMul_aux
    (wEmax wMmax bits N : Nat) (w gSchedule ginvSchedule : ℕ → ℕ) (hwEM : 0 < wEmax + wMmax) :
    ∀ (t : Nat) (f : Nat → Bool), WorkspaceClean wEmax wMmax f →
      Gate.applyNat (foldInPlaceBennettRev wEmax wMmax bits N t w gSchedule ginvSchedule) f
          = Gate.applyNat (ehWindowInPlaceReducedFoldAtMul wEmax wMmax bits N t w gSchedule ginvSchedule) f
        ∧ WorkspaceClean wEmax wMmax
            (Gate.applyNat (ehWindowInPlaceReducedFoldAtMul wEmax wMmax bits N t w gSchedule ginvSchedule) f) := by
  intro t
  induction t with
  | zero => intro f hwc; exact ⟨rfl, hwc⟩
  | succ t ih =>
    intro f hwc
    obtain ⟨heq, hpres⟩ := ih f hwc
    simp only [foldInPlaceBennettRev, ehWindowInPlaceReducedFoldAtMul, List.range_succ,
      List.foldl_append, List.foldl_cons, List.foldl_nil, Gate.applyNat_seq] at heq hpres ⊢
    refine ⟨?_, ?_⟩
    · rw [heq, ehWindowInPlaceReducedAtMul_BennettRev_eq_faithful wEmax wMmax bits (gSchedule t)
          (ginvSchedule t) N w t hwEM _ hpres]
    · exact ehWindowInPlaceReducedAtMul_preserves_workspace wEmax wMmax bits (gSchedule t)
        (ginvSchedule t) N w t hwEM _ hpres

/-- **★★★ (b) TWO-BASE ORACLE equality**: on any workspace-clean input the Bennett reversible twin oracle
    and the faithful oracle have identical `Gate.applyNat` — so the proven from-|0…0⟩ EH success on the
    faithful oracle transfers to the twin. -/
theorem ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev_eq_faithful
    (wEmax wMmax bits N : Nat) (wY wX : ℕ → ℕ) (nX nY g ginv y_inv y_inv_inv : Nat) (f : Nat → Bool)
    (hwEM : 0 < wEmax + wMmax) (hwc : WorkspaceClean wEmax wMmax f) :
    Gate.applyNat
        (ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv) f
      = Gate.applyNat
        (ehTwoBaseWindowedInPlaceReducedFoldAtMul wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv) f := by
  simp only [ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev, ehTwoBaseWindowedInPlaceReducedFoldAtMul]
  exact (foldInPlaceBennettRev_eq_ehWindowInPlaceReducedFoldAtMul_aux wEmax wMmax bits N (concatWidths wY wX nY)
    (mixedScheduleV g y_inv (concatWidths wY wX nY) nY)
    (mixedInvScheduleV ginv y_inv_inv (concatWidths wY wX nY) nY) hwEM (nY + nX) f hwc).1

/-! ## §5. (b)-final — the twin oracle acts identically to the faithful oracle on the ideal state. -/

/-- The Bennett reversible twin two-base oracle is well-typed (direct instantiation of the twin fold
    well-typedness at `t = nY + nX`, `w = concatWidths`, mixed schedules). -/
theorem ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev_wellTyped
    (wEmax wMmax bits N : Nat) (wY wX : ℕ → ℕ) (nX nY g ginv y_inv y_inv_inv Le dim : Nat)
    (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits) (hwMmaxPos : 0 < wMmax)
    (hwk : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax)
    (hkfit : ∀ k, k < nY + nX → prefixW (concatWidths wY wX nY) k + concatWidths wY wX nY k ≤ Le)
    (hdim : expTopIdxVMul wEmax wMmax bits Le ≤ dim) :
    Gate.WellTyped dim
      (ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv) := by
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  unfold ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev
  exact foldInPlaceBennettRev_wellTyped dim wEmax wMmax bits Le N (concatWidths wY wX nY)
    (mixedScheduleV g y_inv (concatWidths wY wX nY) nY)
    (mixedInvScheduleV ginv y_inv_inv (concatWidths wY wX nY) nY) (nY + nX)
    hwEM hb1 hwMmaxPos (by unfold expTopIdxVMul at hdim; rw [hspan]; omega) hwk hkfit

/-- **★★★ (b)-final — the Bennett twin oracle acts IDENTICALLY to the faithful oracle on the ideal state.**
    The full `foldIdealStateAtMul` support decomposes into `f_to_vec` of `expMulInputAccOfVMul` basis states,
    EVERY one workspace-clean (`expMulInputAccOfVMul_workspaceClean`); on each, the
    `uc_eval_toUCom_acts_on_basis` bridge (both oracles well-typed) turns the matrix action into `applyNat`,
    and the two-base value equality (`..._BennettRev_eq_faithful`) equates them; linearity lifts to the whole
    state.  Mirrors `ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray_acts_eq_on_foldIdealState`. -/
theorem ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev_acts_eq_on_foldIdealState
    (wEmax wMmax bits N Le cm : Nat) (wY wX : ℕ → ℕ) (nX nY g ginv y_inv y_inv_inv : Nat)
    (w gSchedule : ℕ → ℕ) (c : ℕ → ℂ) (t : Nat)
    (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits) (hwMmaxPos : 0 < wMmax)
    (hwk : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax)
    (hkfit : ∀ k, k < nY + nX → prefixW (concatWidths wY wX nY) k + concatWidths wY wX nY k ≤ Le) :
    uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits Le)
        (ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv))
      * foldIdealStateAtMul wEmax wMmax bits Le N cm w gSchedule c t
    = uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits Le)
        (ehTwoBaseWindowedInPlaceReducedFoldAtMul wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv))
      * foldIdealStateAtMul wEmax wMmax bits Le N cm w gSchedule c t := by
  have hwtB := ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev_wellTyped wEmax wMmax bits N wY wX nX nY
    g ginv y_inv y_inv_inv Le (expTopIdxVMul wEmax wMmax bits Le) hwEM hb1 hwMmaxPos hwk hkfit (le_refl _)
  have hwtF := ehTwoBaseWindowedInPlaceReducedFoldAtMul_wellTyped wEmax wMmax bits N wY wX nX nY
    g ginv y_inv y_inv_inv Le (expTopIdxVMul wEmax wMmax bits Le) hwEM hb1 hwMmaxPos hwk hkfit (le_refl _)
  have key : ∀ (va vy ee : Nat),
      uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits Le)
          (ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv))
        * f_to_vec (expTopIdxVMul wEmax wMmax bits Le)
            (expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le va vy ee)
      = uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits Le)
          (ehTwoBaseWindowedInPlaceReducedFoldAtMul wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv))
        * f_to_vec (expTopIdxVMul wEmax wMmax bits Le)
            (expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le va vy ee) := by
    intro va vy ee
    rw [uc_eval_toUCom_acts_on_basis _ _ hwtB, uc_eval_toUCom_acts_on_basis _ _ hwtF,
      ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev_eq_faithful wEmax wMmax bits N wY wX nX nY
        g ginv y_inv y_inv_inv _ hwEM (expMulInputAccOfVMul_workspaceClean wEmax wMmax bits Le va vy ee)]
  unfold foldIdealStateAtMul cosetBandStateTwoExpSuperRAtMul cosetBandStateTwoAtMul
  simp only [Matrix.mul_sum, Matrix.mul_smul, key]

end

/-! ## §6. Kernel-cleanliness gates. -/

#verify_clean babbushLookupAddBennettRev_eq_lookupAddAtOf_on_clean
#verify_clean stepBennettRev_eq_of_readclean
#verify_clean stepBennettRev_eq_expWindowStepOfAtMul
#verify_clean passBennettRev_eq_expWindowPassOfAtMul_aux
#verify_clean passBennettRev_eq_expWindowPassOfAtMul
#verify_clean ehWindowInPlaceReducedAtMul_BennettRev_eq_faithful
#verify_clean foldInPlaceBennettRev_eq_ehWindowInPlaceReducedFoldAtMul_aux
#verify_clean ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev_eq_faithful
#verify_clean ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev_wellTyped
#verify_clean ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev_acts_eq_on_foldIdealState

end FormalRV.Audit.GidneyEkera2021.EHGrayBennettValueWeld
