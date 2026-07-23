import FormalRV.Arithmetic.UnaryLookup.UnaryLookupGrayCode
import FormalRV.Audit.GidneyEkera2021.Modexp.MulFold.EHMulFoldTwoBase
import FormalRV.Audit.GidneyEkera2021.Oracle.Babbush.EHOracleTCount
import FormalRV.Arithmetic.BitReverseVal
import FormalRV.Verifier.ProofGate

/-!
# EH oracle on the Gray-code optimized QROM read — Round 1: the value-bridge

RESOURCE-FIDELITY build (semantic correctness is already done on the faithful oracle; it does NOT move here).
The optimized primitive `grayLookupReadAt` already exists (`UnaryLookupGrayCode.lean`), position-compatible
with the faithful `lookupReadAt`, at `2·(2^w − 1)` Toffolis instead of `2·w·2^w`, with correctness contracts
`grayLookupReadAt_selects_word` / `_frame` that are shape-identical to the faithful read's.

This file's Round-1 deliverable is the **value-bridge**: on the CLEAN inputs the fold feeds each read (ctrl
set, address = `v < 2^w`, AND-ladder clean, word positions above `2w`), the Gray read and the faithful read
have the SAME `Gate.applyNat` action at every wire — a direct corollary of the two shape-identical
`_selects_word` (same RHS on word targets) + `_frame` (same RHS off targets) pairs.  It is the load-bearing
step: it lets a fresh Gray oracle gate carry the faithful oracle's correctness by VALUE, not by re-derivation.

⚠️ HONESTY: (1) the Gray read costs `2·(2^w − 1)` Toffolis — this is the asymptotic collapse `w·2^w → 2^w−1`,
but at 2× GE2021's measurement-optimized constant `2^w` (main.tex:594,712), which uses exit-uncompute by
measurement — OUT of pure-`Gate` scope.  We do NOT claim the paper's `2^w`.  (2) The end-to-end success
capstone still rides the FAITHFUL oracle; building a `…_Gray` stack does not re-point it.
-/

namespace FormalRV.Audit.GidneyEkera2021.EHGrayOracle

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.WindowedCircuit
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulWidths mulNumWin expTableModNMul prefixW_mulWidths)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW concatWidths mixedScheduleV mixedInvScheduleV
  widthsOf_pos_le prefixW_succ prefixW_mono prefixW_concat_high)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt (cFlatV)
open FormalRV.Shor.Approx (pmDist)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset (expTopIdxVMul cosetBandStateTwoExpSuperRAtMul
  cosetBandStateTwoAtMul)
open FormalRV.BQAlgo.WindowedModNShor (wellTyped_foldl_seq_range accYSwap_cuccaro_wellTyped)
open FormalRV.Audit.GidneyEkera2021.EHMulInPlace (expTableInvModNMul ehWindowInPlaceReducedAtMul)
open FormalRV.Audit.GidneyEkera2021.EHMulFootprint (expWindowStepOfAtMul expMulInputAccOfVMul
  expMulInputOfVMul_ctrl expMulInputOfVMul_low)
open FormalRV.Audit.GidneyEkera2021.EHMulPass (expWindowPassOfAtMul ehWindowPassReducedAtMul)
open FormalRV.Audit.GidneyEkera2021.EHMulFoldTwoBase
  (ehWindowInPlaceReducedFoldAtMul ehTwoBaseWindowedInPlaceReducedFoldAtMul
   foldIdealStateAtMul ehWindowInPlaceReducedFoldAtMul_wellTyped
   twoBaseFoldIdealTargetStateAtMul ehTwoBaseWindowedInPlaceReducedFoldAtMul_pmDist_le)
open FormalRV.Audit.GidneyEkera2021.EHOracleTCount (tcount_copyWindowAt)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (numWindows widthsOf)

/-- **★ (R1) VALUE-BRIDGE.**  On any input `f` that is CLEAN for the read (ctrl set, address register holding
    `v < 2^w`, AND-ladder clean) with word positions above `2w`, the Gray-code read and the faithful read
    agree at EVERY wire `p`: on word targets `pos j` both XOR in `(T v).testBit j`, off targets both are the
    identity.  A corollary of the two shape-identical `_selects_word` + `_frame` pairs — the read swap is a
    value swap. -/
theorem grayLookupReadAt_eq_lookupReadAt_on_clean
    (w W : Nat) (T : Nat → Nat) (pos : Nat → Nat) (f : Nat → Bool) (v : Nat)
    (hw : 0 < w) (hv : v < 2 ^ w)
    (hctrl : f ulookup_ctrl_idx = true)
    (haddr : ∀ i, i < w → f (ulookup_address_idx i) = v.testBit i)
    (hand : ∀ i, i < w → f (ulookup_and_idx i) = false)
    (hpos_high : ∀ j, j < W → 2 * w < pos j)
    (hpos_inj : ∀ j k, j < W → k < W → pos j = pos k → j = k)
    (p : Nat) :
    Gate.applyNat (grayLookupReadAt w pos W T) f p
      = Gate.applyNat (lookupReadAt w pos W T) f p := by
  by_cases hp : ∃ j, j < W ∧ p = pos j
  · obtain ⟨j, hj, rfl⟩ := hp
    rw [grayLookupReadAt_selects_word w W T pos f v hw hv hctrl haddr hand hpos_high hpos_inj j hj,
        lookupReadAt_selects_word w W T pos f v hw hv hctrl haddr hand hpos_high hpos_inj j hj]
  · have hp' : ∀ j, j < W → p ≠ pos j := fun j hj hpj => hp ⟨j, hj, hpj⟩
    rw [grayLookupReadAt_frame w W T pos f hpos_high p hp',
        lookupReadAt_frame w W T pos f hpos_high p hp']

#verify_clean FormalRV.Audit.GidneyEkera2021.EHGrayOracle.grayLookupReadAt_eq_lookupReadAt_on_clean

/-! ## (a) The `_Gray` def stack — genuinely NEW syntactic circuit objects.

Each `_Gray` def is the faithful def VERBATIM with `grayLookupReadAt` swapped for `lookupReadAt` at the single
base site (`lookupAddAtOf_Gray`); every layer above just calls the `_Gray` version.  These are fresh `Gate`
terms (NOT `abbrev`/aliases of the faithful terms).  The read swap is `2·(2^w − 1)` Toffolis/read instead of
`2·w·2^w` (babbush2018 Gray-code optimization — NOT GE2021's `2^w` measurement-uncompute figure). -/

/-- Base: lookup-add with the Gray read on both the read and the un-read (Bennett). -/
def lookupAddAtOf_Gray (A : Adder) (w W : Nat) (T : Nat → Nat) (bits q_start : Nat) : Gate :=
  Gate.seq (Gate.seq (grayLookupReadAt w (A.addendIdx q_start) W T)
                     (A.circuit bits q_start))
           (grayLookupReadAt w (A.addendIdx q_start) W T)

/-- Window step with the Gray lookup-add. -/
def expWindowStepOfAtMul_Gray (A : Adder) (wEmax wMmax wk wMj : Nat) (T : Nat → Nat)
    (bits q_start yBase eBase eOff jOff : Nat) : Gate :=
  Gate.seq (Gate.seq (Gate.seq (Gate.seq
    (copyWindowAt wMj (yBase + jOff) 0 0)
    (copyWindowAt wk (eBase + eOff) 0 wMj))
    (lookupAddAtOf_Gray A (wEmax + wMmax) bits T bits q_start))
    (copyWindowAt wk (eBase + eOff) 0 wMj))
    (copyWindowAt wMj (yBase + jOff) 0 0)

/-- Window pass (fold of Gray window steps). -/
noncomputable def expWindowPassOfAtMul_Gray (A : Adder) (wEmax wMmax wk bits : Nat)
    (Tfam : Nat → Nat → Nat) (q_start yBase eBase eOff numWin : Nat) : Gate :=
  (List.range numWin).foldl
    (fun G j => Gate.seq G
      (expWindowStepOfAtMul_Gray A wEmax wMmax wk ((mulWidths bits wMmax) j) (Tfam j) bits
        q_start yBase eBase eOff (prefixW (mulWidths bits wMmax) j))) Gate.I

/-- Forward reduced pass (Gray pass at the `expTableModNMul` table). -/
noncomputable def ehWindowPassReducedAtMul_Gray (A : Adder) (wEmax wMmax wk g_k N bits eOff : Nat) : Gate :=
  expWindowPassOfAtMul_Gray A wEmax wMmax wk bits
    (fun j => expTableModNMul g_k N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) wk)
    (1 + 2 * (wEmax + wMmax))
    (1 + 2 * (wEmax + wMmax) + A.span bits)
    (1 + 2 * (wEmax + wMmax) + A.span bits + bits) eOff (mulNumWin bits wMmax)

/-- In-place reduced window (forward Gray pass ; acc/y swap ; inverse Gray pass). -/
noncomputable def ehWindowInPlaceReducedAtMul_Gray (wEmax wMmax bits g_k g_kinv N : Nat)
    (w : Nat → Nat) (k : Nat) : Gate :=
  Gate.seq
    (Gate.seq
      (ehWindowPassReducedAtMul_Gray cuccaroAdder wEmax wMmax (w k) g_k N bits (prefixW w k))
      (accYSwap cuccaroAdder (wEmax + wMmax) bits))
    (expWindowPassOfAtMul_Gray cuccaroAdder wEmax wMmax (w k) bits
      (fun j => expTableInvModNMul g_kinv N ((mulWidths bits wMmax) j)
        (prefixW (mulWidths bits wMmax) j) (w k)) (1 + 2 * (wEmax + wMmax))
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) (mulNumWin bits wMmax))

/-- Multiplicative fold of Gray in-place windows. -/
noncomputable def ehWindowInPlaceReducedFoldAtMul_Gray (wEmax wMmax bits N t : Nat)
    (w gSchedule ginvSchedule : ℕ → ℕ) : Gate :=
  (List.range t).foldl
    (fun G k => Gate.seq G
      (ehWindowInPlaceReducedAtMul_Gray wEmax wMmax bits (gSchedule k) (ginvSchedule k) N w k))
    Gate.I

/-- **★ (a) The Gray-code two-base EH oracle** — the faithful `ehTwoBaseWindowedInPlaceReducedFoldAtMul`
    with the Gray read throughout.  A genuinely new `Gate` term. -/
noncomputable def ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray (wEmax wMmax bits N : Nat) (wY wX : ℕ → ℕ)
    (nX nY g ginv y_inv y_inv_inv : Nat) : Gate :=
  ehWindowInPlaceReducedFoldAtMul_Gray wEmax wMmax bits N (nY + nX)
    (concatWidths wY wX nY)
    (mixedScheduleV g y_inv (concatWidths wY wX nY) nY)
    (mixedInvScheduleV ginv y_inv_inv (concatWidths wY wX nY) nY)

/-! ## (b) base rung — the value-bridge lifted to the lookup-add gate.

The load-bearing first lift: on any input clean for the read, the Gray lookup-add and the faithful lookup-add
have identical `Gate.applyNat`.  Proof = value-bridge on read 1; then the read's `_frame` and the adder's
`frame` field both preserve the ctrl/address/AND-ladder wires (all `≤ 2w < q_start`, hence below the adder
block), so read 2 also sees a clean state and the value-bridge fires again.  This is the rung the whole
`_Gray` correctness transfer is threaded from; it is a genuine per-read state-equality (NOT `rfl`: the two
gates are syntactically distinct). -/
theorem lookupAddAtOf_Gray_eq_on_clean (A : Adder) (w W : Nat) (T : Nat → Nat) (bits q_start : Nat)
    (g : Nat → Bool) (v : Nat)
    (hw : 0 < w) (hv : v < 2 ^ w)
    (hctrl : g ulookup_ctrl_idx = true)
    (haddr : ∀ i, i < w → g (ulookup_address_idx i) = v.testBit i)
    (hand : ∀ i, i < w → g (ulookup_and_idx i) = false)
    (hqlo : 2 * w < q_start)
    (hpos_high : ∀ j, j < W → 2 * w < A.addendIdx q_start j)
    (hpos_inj : ∀ j k, j < W → k < W → A.addendIdx q_start j = A.addendIdx q_start k → j = k) :
    Gate.applyNat (lookupAddAtOf_Gray A w W T bits q_start) g
      = Gate.applyNat (lookupAddAtOf A w W T bits q_start) g := by
  -- read 1 agrees on the clean input g
  have hread1 : Gate.applyNat (grayLookupReadAt w (A.addendIdx q_start) W T) g
              = Gate.applyNat (lookupReadAt w (A.addendIdx q_start) W T) g :=
    funext (grayLookupReadAt_eq_lookupReadAt_on_clean w W T (A.addendIdx q_start) g v
      hw hv hctrl haddr hand hpos_high hpos_inj)
  -- the state after (read 1 ; adder) is clean at ctrl/address/ladder (both frames fix wires ≤ 2w < q_start)
  set g4 := Gate.applyNat (A.circuit bits q_start)
              (Gate.applyNat (lookupReadAt w (A.addendIdx q_start) W T) g) with hg4
  have hframe : ∀ p, p ≤ 2 * w → g4 p = g p := by
    intro p hp
    rw [hg4, A.frame bits q_start _ p (by intro hin; unfold inBlock at hin; omega),
        lookupReadAt_frame w W T (A.addendIdx q_start) g hpos_high p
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
  have hread2 : Gate.applyNat (grayLookupReadAt w (A.addendIdx q_start) W T) g4
              = Gate.applyNat (lookupReadAt w (A.addendIdx q_start) W T) g4 :=
    funext (grayLookupReadAt_eq_lookupReadAt_on_clean w W T (A.addendIdx q_start) g4 v
      hw hv hg4_ctrl hg4_addr hg4_and hpos_high hpos_inj)
  rw [lookupAddAtOf_Gray, lookupAddAtOf]
  simp only [Gate.applyNat_seq]
  rw [hread1]
  exact hread2

#verify_clean FormalRV.Audit.GidneyEkera2021.EHGrayOracle.lookupAddAtOf_Gray_eq_on_clean

/-! ## (b) level 1 — the step-level lift (base rung applied at the lookup site).

`expWindowStepOfAtMul = copyMul ; copyExp ; lookupAddAtOf ; copyExp ; copyMul`.  The two copy gates are
identical between the Gray and faithful steps, so the only difference is the `lookupAddAtOf` in the middle;
given the post-copy state `g2` is read-clean (which the copies establish — see level-1b note below, reusing
the exposed `expWindowStepOfAtMul_postcopy_decode`), the base rung `lookupAddAtOf_Gray_eq_on_clean` closes the
gap.  A genuine `applyNat` equality (NOT `rfl` — the two step gates are syntactically distinct). -/
theorem expWindowStepOfAtMul_Gray_eq_of_readclean (A : Adder) (wEmax wMmax wk wMj : Nat) (T : Nat → Nat)
    (bits q_start yBase eBase eOff jOff : Nat) (f : Nat → Bool) (v : Nat)
    (hw : 0 < wEmax + wMmax) (hv : v < 2 ^ (wEmax + wMmax))
    (hqlo : 2 * (wEmax + wMmax) < q_start)
    (hpos_high : ∀ j, j < bits → 2 * (wEmax + wMmax) < A.addendIdx q_start j)
    (hpos_inj : ∀ j k, j < bits → k < bits →
      A.addendIdx q_start j = A.addendIdx q_start k → j = k)
    (hctrl : Gate.applyNat (copyWindowAt wk (eBase + eOff) 0 wMj)
        (Gate.applyNat (copyWindowAt wMj (yBase + jOff) 0 0) f) ulookup_ctrl_idx = true)
    (haddr : ∀ i, i < wEmax + wMmax →
      Gate.applyNat (copyWindowAt wk (eBase + eOff) 0 wMj)
        (Gate.applyNat (copyWindowAt wMj (yBase + jOff) 0 0) f) (ulookup_address_idx i) = v.testBit i)
    (hand : ∀ i, i < wEmax + wMmax →
      Gate.applyNat (copyWindowAt wk (eBase + eOff) 0 wMj)
        (Gate.applyNat (copyWindowAt wMj (yBase + jOff) 0 0) f) (ulookup_and_idx i) = false) :
    Gate.applyNat (expWindowStepOfAtMul_Gray A wEmax wMmax wk wMj T bits q_start yBase eBase eOff jOff) f
      = Gate.applyNat (expWindowStepOfAtMul A wEmax wMmax wk wMj T bits q_start yBase eBase eOff jOff) f := by
  simp only [expWindowStepOfAtMul_Gray, expWindowStepOfAtMul, Gate.applyNat_seq]
  rw [lookupAddAtOf_Gray_eq_on_clean A (wEmax + wMmax) bits T bits q_start _ v
        hw hv hctrl haddr hand hqlo hpos_high hpos_inj]

#verify_clean FormalRV.Audit.GidneyEkera2021.EHGrayOracle.expWindowStepOfAtMul_Gray_eq_of_readclean

/-! ## (b) level 2 — the pass-level workspace-frame invariant.

**Workspace-clean** is the MINIMAL read-cleanliness invariant the fold threads: `ctrl` set and the AND-ladder
clean over the read width `wEmax+wMmax`.  NOTHING about the address bits.  Justification of minimality: the
value-bridge fires for WHATEVER value the address holds — both the Gray and faithful reads see the SAME address
and act identically, and the address value `v` is reconstructed from the bits via `funbool_to_nat` (so
`v < 2^(wEmax+wMmax)` and `haddr` hold unconditionally).  So address-cleanliness is UNNECESSARY (a stronger
predicate would risk a vacuous/over-constrained fold); dropping `ctrl` or the ladder-clean would break the
value-bridge's `_selects_word`/AND-cascade, so it is not weaker either.  Satisfiable: the coset-band basis
states are workspace-clean.  Preserved: the copies write only address wires (odd), the reads `_frame` the
ladder, the adder is disjoint (`< q_start`), so `ctrl`/ladder are frame-preserved (level-2b below). -/
def WorkspaceClean (wEmax wMmax : Nat) (f : Nat → Bool) : Prop :=
  f ulookup_ctrl_idx = true ∧ ∀ i, i < wEmax + wMmax → f (ulookup_and_idx i) = false

/-- **★ (1b) Unconditional step equality on a workspace-clean input.**  Discharges the level-1 read-clean
    hypotheses purely from the two copies' frame action + `funbool_to_nat` (NO `postcopy_decode`, NO `y/e`
    encoding, NO address-cleanliness needed — the address value is whatever the copies left). -/
theorem expWindowStepOfAtMul_Gray_eq (A : Adder) (wEmax wMmax wk wMj : Nat) (T : Nat → Nat)
    (bits q_start yBase eBase eOff jOff : Nat) (f : Nat → Bool)
    (hwEM : 0 < wEmax + wMmax) (hqlo : 2 * (wEmax + wMmax) < q_start)
    (hpos_high : ∀ l, l < bits → 2 * (wEmax + wMmax) < A.addendIdx q_start l)
    (hpos_inj : ∀ l m, l < bits → m < bits →
      A.addendIdx q_start l = A.addendIdx q_start m → l = m)
    (hwc : WorkspaceClean wEmax wMmax f) :
    Gate.applyNat (expWindowStepOfAtMul_Gray A wEmax wMmax wk wMj T bits q_start yBase eBase eOff jOff) f
      = Gate.applyNat (expWindowStepOfAtMul A wEmax wMmax wk wMj T bits q_start yBase eBase eOff jOff) f := by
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
  refine expWindowStepOfAtMul_Gray_eq_of_readclean A wEmax wMmax wk wMj T bits q_start yBase eBase eOff jOff f
    (funbool_to_nat (wEmax + wMmax) (fun k => Gate.applyNat (copyWindowAt wk (eBase + eOff) 0 wMj)
      (Gate.applyNat (copyWindowAt wMj (yBase + jOff) 0 0) f) (ulookup_address_idx (wEmax + wMmax - 1 - k))))
    hwEM (funbool_to_nat_lt _ _) hqlo hpos_high hpos_inj hctrl (fun i hi => ?_) hand
  rw [funbool_to_nat_testBit (wEmax + wMmax) _ i hi]
  congr 2
  omega

#verify_clean FormalRV.Audit.GidneyEkera2021.EHGrayOracle.expWindowStepOfAtMul_Gray_eq

/-- The lookup-add frames every wire below the adder block that isn't a word target (`p < q_start`,
    `p ≠ addendIdx`): read `_frame` on both Bennett reads, `Adder.frame` on the adder in between. -/
theorem lookupAddAtOf_frames_low (A : Adder) (w W : Nat) (T : Nat → Nat) (bits q_start : Nat) (g : Nat → Bool)
    (p : Nat) (hplt : p < q_start)
    (hph : ∀ j, j < W → 2 * w < A.addendIdx q_start j)
    (hpne : ∀ j, j < W → p ≠ A.addendIdx q_start j) :
    Gate.applyNat (lookupAddAtOf A w W T bits q_start) g p = g p := by
  simp only [lookupAddAtOf, Gate.applyNat_seq]
  rw [lookupReadAt_frame w W T (A.addendIdx q_start) _ hph p hpne,
      A.frame bits q_start _ p (by intro hin; unfold inBlock at hin; omega),
      lookupReadAt_frame w W T (A.addendIdx q_start) g hph p hpne]

/-- **★ (2b) The step preserves workspace-clean.**  `ctrl` (0) and the AND-ladder (even, `≤ 2w`) are neither
    address wires (odd, written by the copies) nor word targets (`> 2w`) nor in the adder block (`≥ q_start`),
    so every sub-gate frames them. -/
theorem expWindowStepOfAtMul_preserves_workspace (A : Adder) (wEmax wMmax wk wMj : Nat) (T : Nat → Nat)
    (bits q_start yBase eBase eOff jOff : Nat)
    (hqlo : 2 * (wEmax + wMmax) < q_start)
    (hph : ∀ j, j < bits → 2 * (wEmax + wMmax) < A.addendIdx q_start j)
    (f : Nat → Bool) (hwc : WorkspaceClean wEmax wMmax f) :
    WorkspaceClean wEmax wMmax
      (Gate.applyNat (expWindowStepOfAtMul A wEmax wMmax wk wMj T bits q_start yBase eBase eOff jOff) f) := by
  refine ⟨?_, fun i hi => ?_⟩
  · simp only [expWindowStepOfAtMul, Gate.applyNat_seq]
    rw [copyWindowAt_frame wMj (yBase + jOff) 0 0 _ ulookup_ctrl_idx
          (fun i' _ => by unfold ulookup_ctrl_idx ulookup_address_idx; omega),
        copyWindowAt_frame wk (eBase + eOff) 0 wMj _ ulookup_ctrl_idx
          (fun i' _ => by unfold ulookup_ctrl_idx ulookup_address_idx; omega),
        lookupAddAtOf_frames_low A (wEmax + wMmax) bits T bits q_start _ ulookup_ctrl_idx
          (by unfold ulookup_ctrl_idx; omega) hph
          (fun l hl => by have := hph l hl; unfold ulookup_ctrl_idx; omega),
        copyWindowAt_frame wk (eBase + eOff) 0 wMj _ ulookup_ctrl_idx
          (fun i' _ => by unfold ulookup_ctrl_idx ulookup_address_idx; omega),
        copyWindowAt_frame wMj (yBase + jOff) 0 0 f ulookup_ctrl_idx
          (fun i' _ => by unfold ulookup_ctrl_idx ulookup_address_idx; omega)]
    exact hwc.1
  · simp only [expWindowStepOfAtMul, Gate.applyNat_seq]
    rw [copyWindowAt_frame wMj (yBase + jOff) 0 0 _ (ulookup_and_idx i)
          (fun i' _ => by unfold ulookup_and_idx ulookup_address_idx; omega),
        copyWindowAt_frame wk (eBase + eOff) 0 wMj _ (ulookup_and_idx i)
          (fun i' _ => by unfold ulookup_and_idx ulookup_address_idx; omega),
        lookupAddAtOf_frames_low A (wEmax + wMmax) bits T bits q_start _ (ulookup_and_idx i)
          (by unfold ulookup_and_idx; omega) hph
          (fun l hl => by have := hph l hl; unfold ulookup_and_idx; omega),
        copyWindowAt_frame wk (eBase + eOff) 0 wMj _ (ulookup_and_idx i)
          (fun i' _ => by unfold ulookup_and_idx ulookup_address_idx; omega),
        copyWindowAt_frame wMj (yBase + jOff) 0 0 f (ulookup_and_idx i)
          (fun i' _ => by unfold ulookup_and_idx ulookup_address_idx; omega)]
    exact hwc.2 i hi

#verify_clean FormalRV.Audit.GidneyEkera2021.EHGrayOracle.expWindowStepOfAtMul_preserves_workspace

/-- The pass `foldl`, by induction on the window count: on a workspace-clean input the Gray and faithful
    passes agree AND the pass preserves workspace-clean.  Base (`n=0`): both `Gate.I`; step: `ih` gives the
    prefix equality + a workspace-clean intermediate state, on which the step equality (1b) fires and the
    step preserves workspace-clean (2b). -/
theorem expWindowPassOfAtMul_Gray_eq_aux (A : Adder) (wEmax wMmax wk bits : Nat) (Tfam : Nat → Nat → Nat)
    (q_start yBase eBase eOff : Nat)
    (hwEM : 0 < wEmax + wMmax) (hqlo : 2 * (wEmax + wMmax) < q_start)
    (hph : ∀ j, j < bits → 2 * (wEmax + wMmax) < A.addendIdx q_start j)
    (hpos_inj : ∀ l m, l < bits → m < bits →
      A.addendIdx q_start l = A.addendIdx q_start m → l = m) :
    ∀ (n : Nat) (f : Nat → Bool), WorkspaceClean wEmax wMmax f →
      Gate.applyNat (expWindowPassOfAtMul_Gray A wEmax wMmax wk bits Tfam q_start yBase eBase eOff n) f
          = Gate.applyNat (expWindowPassOfAtMul A wEmax wMmax wk bits Tfam q_start yBase eBase eOff n) f
        ∧ WorkspaceClean wEmax wMmax
            (Gate.applyNat (expWindowPassOfAtMul A wEmax wMmax wk bits Tfam q_start yBase eBase eOff n) f) := by
  intro n
  induction n with
  | zero => intro f hwc; exact ⟨rfl, hwc⟩
  | succ n ih =>
    intro f hwc
    obtain ⟨heq, hpres⟩ := ih f hwc
    simp only [expWindowPassOfAtMul_Gray, expWindowPassOfAtMul, List.range_succ, List.foldl_append,
      List.foldl_cons, List.foldl_nil, Gate.applyNat_seq] at heq hpres ⊢
    refine ⟨?_, ?_⟩
    · rw [heq, expWindowStepOfAtMul_Gray_eq A wEmax wMmax wk ((mulWidths bits wMmax) n) (Tfam n) bits
        q_start yBase eBase eOff (prefixW (mulWidths bits wMmax) n) _ hwEM hqlo hph hpos_inj hpres]
    · exact expWindowStepOfAtMul_preserves_workspace A wEmax wMmax wk ((mulWidths bits wMmax) n) (Tfam n) bits
        q_start yBase eBase eOff (prefixW (mulWidths bits wMmax) n) hqlo hph _ hpres

/-- **★ (b) level 2 — the PASS `applyNat` equality** on a workspace-clean input. -/
theorem expWindowPassOfAtMul_Gray_eq (A : Adder) (wEmax wMmax wk bits : Nat) (Tfam : Nat → Nat → Nat)
    (q_start yBase eBase eOff numWin : Nat) (f : Nat → Bool)
    (hwEM : 0 < wEmax + wMmax) (hqlo : 2 * (wEmax + wMmax) < q_start)
    (hph : ∀ j, j < bits → 2 * (wEmax + wMmax) < A.addendIdx q_start j)
    (hpos_inj : ∀ l m, l < bits → m < bits →
      A.addendIdx q_start l = A.addendIdx q_start m → l = m)
    (hwc : WorkspaceClean wEmax wMmax f) :
    Gate.applyNat (expWindowPassOfAtMul_Gray A wEmax wMmax wk bits Tfam q_start yBase eBase eOff numWin) f
      = Gate.applyNat (expWindowPassOfAtMul A wEmax wMmax wk bits Tfam q_start yBase eBase eOff numWin) f :=
  (expWindowPassOfAtMul_Gray_eq_aux A wEmax wMmax wk bits Tfam q_start yBase eBase eOff
    hwEM hqlo hph hpos_inj numWin f hwc).1

/-- **★ (b) level 2 — the PASS preserves workspace-clean.** -/
theorem expWindowPassOfAtMul_preserves_workspace (A : Adder) (wEmax wMmax wk bits : Nat)
    (Tfam : Nat → Nat → Nat) (q_start yBase eBase eOff numWin : Nat) (f : Nat → Bool)
    (hwEM : 0 < wEmax + wMmax) (hqlo : 2 * (wEmax + wMmax) < q_start)
    (hph : ∀ j, j < bits → 2 * (wEmax + wMmax) < A.addendIdx q_start j)
    (hpos_inj : ∀ l m, l < bits → m < bits →
      A.addendIdx q_start l = A.addendIdx q_start m → l = m)
    (hwc : WorkspaceClean wEmax wMmax f) :
    WorkspaceClean wEmax wMmax
      (Gate.applyNat (expWindowPassOfAtMul A wEmax wMmax wk bits Tfam q_start yBase eBase eOff numWin) f) :=
  (expWindowPassOfAtMul_Gray_eq_aux A wEmax wMmax wk bits Tfam q_start yBase eBase eOff
    hwEM hqlo hph hpos_inj numWin f hwc).2

#verify_clean FormalRV.Audit.GidneyEkera2021.EHGrayOracle.expWindowPassOfAtMul_Gray_eq
#verify_clean FormalRV.Audit.GidneyEkera2021.EHGrayOracle.expWindowPassOfAtMul_preserves_workspace

/-! ## (b) level 3 — the in-place window (fwd pass ; accYSwap ; inv pass). -/

/-- `accYSwap` preserves workspace-clean: it swaps the accumulator/y registers (both `≥ 1+2w`), framing
    `ctrl` (0) and the ladder (`≤ 2w`) — the 3rd conjunct of `accYSwap_apply`. -/
theorem accYSwap_preserves_workspace (wEmax wMmax bits : Nat) (f : Nat → Bool)
    (hwc : WorkspaceClean wEmax wMmax f) :
    WorkspaceClean wEmax wMmax (Gate.applyNat (accYSwap cuccaroAdder (wEmax + wMmax) bits) f) := by
  obtain ⟨_, _, hfr⟩ := accYSwap_apply cuccaroAdder (wEmax + wMmax) bits f
    (fun i j _ _ h => cuccaroAdder_augendIdx_inj (1 + 2 * (wEmax + wMmax)) i j h)
  refine ⟨?_, fun i hi => ?_⟩
  · rw [hfr ulookup_ctrl_idx (fun i' _ =>
      ⟨by show ulookup_ctrl_idx ≠ cuccaroAdder.augendIdx (1 + 2 * (wEmax + wMmax)) i';
          rw [show cuccaroAdder.augendIdx (1 + 2 * (wEmax + wMmax)) i' = 1 + 2 * (wEmax + wMmax) + 2 * i' + 1 from rfl];
          unfold ulookup_ctrl_idx; omega,
       by unfold ulookup_ctrl_idx; omega⟩)]
    exact hwc.1
  · rw [hfr (ulookup_and_idx i) (fun i' _ =>
      ⟨by show ulookup_and_idx i ≠ cuccaroAdder.augendIdx (1 + 2 * (wEmax + wMmax)) i';
          rw [show cuccaroAdder.augendIdx (1 + 2 * (wEmax + wMmax)) i' = 1 + 2 * (wEmax + wMmax) + 2 * i' + 1 from rfl];
          unfold ulookup_and_idx; omega,
       by unfold ulookup_and_idx; omega⟩)]
    exact hwc.2 i hi

/-- **★ (b) level 3 — in-place window `applyNat` equality** on a workspace-clean input.  The two passes are
    `expWindowPassOfAtMul_Gray` (level 2), the `accYSwap` in the middle is the same gate and preserves
    workspace-clean, so the equality threads through. -/
theorem ehWindowInPlaceReducedAtMul_Gray_eq (wEmax wMmax bits g_k g_kinv N : Nat) (w : Nat → Nat) (k : Nat)
    (hwEM : 0 < wEmax + wMmax) (f : Nat → Bool) (hwc : WorkspaceClean wEmax wMmax f) :
    Gate.applyNat (ehWindowInPlaceReducedAtMul_Gray wEmax wMmax bits g_k g_kinv N w k) f
      = Gate.applyNat (ehWindowInPlaceReducedAtMul wEmax wMmax bits g_k g_kinv N w k) f := by
  have hqlo : 2 * (wEmax + wMmax) < 1 + 2 * (wEmax + wMmax) := by omega
  have hph : ∀ j, j < bits →
      2 * (wEmax + wMmax) < cuccaroAdder.addendIdx (1 + 2 * (wEmax + wMmax)) j := by
    intro j _
    rw [show cuccaroAdder.addendIdx (1 + 2 * (wEmax + wMmax)) j = 1 + 2 * (wEmax + wMmax) + 2 * j + 2 from rfl]
    omega
  have hpj : ∀ l m, l < bits → m < bits →
      cuccaroAdder.addendIdx (1 + 2 * (wEmax + wMmax)) l
        = cuccaroAdder.addendIdx (1 + 2 * (wEmax + wMmax)) m → l = m :=
    fun l m _ _ h => cuccaroAdder.addendIdx_inj _ l m h
  have hpres1 := expWindowPassOfAtMul_preserves_workspace cuccaroAdder wEmax wMmax (w k) bits
    (fun j => expTableModNMul g_k N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) (w k))
    (1 + 2 * (wEmax + wMmax)) (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
    (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) (mulNumWin bits wMmax) f
    hwEM hqlo hph hpj hwc
  have hpres2 := accYSwap_preserves_workspace wEmax wMmax bits _ hpres1
  simp only [ehWindowInPlaceReducedAtMul_Gray, ehWindowInPlaceReducedAtMul,
    ehWindowPassReducedAtMul_Gray, ehWindowPassReducedAtMul, Gate.applyNat_seq]
  rw [expWindowPassOfAtMul_Gray_eq cuccaroAdder wEmax wMmax (w k) bits
        (fun j => expTableModNMul g_k N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) (w k))
        (1 + 2 * (wEmax + wMmax)) (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
        (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) (mulNumWin bits wMmax) f
        hwEM hqlo hph hpj hwc,
      expWindowPassOfAtMul_Gray_eq cuccaroAdder wEmax wMmax (w k) bits
        (fun j => expTableInvModNMul g_kinv N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) (w k))
        (1 + 2 * (wEmax + wMmax)) (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
        (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) (mulNumWin bits wMmax) _
        hwEM hqlo hph hpj hpres2]

/-- **★ (b) level 3 — the in-place window preserves workspace-clean.** -/
theorem ehWindowInPlaceReducedAtMul_preserves_workspace (wEmax wMmax bits g_k g_kinv N : Nat)
    (w : Nat → Nat) (k : Nat) (hwEM : 0 < wEmax + wMmax) (f : Nat → Bool)
    (hwc : WorkspaceClean wEmax wMmax f) :
    WorkspaceClean wEmax wMmax
      (Gate.applyNat (ehWindowInPlaceReducedAtMul wEmax wMmax bits g_k g_kinv N w k) f) := by
  have hqlo : 2 * (wEmax + wMmax) < 1 + 2 * (wEmax + wMmax) := by omega
  have hph : ∀ j, j < bits →
      2 * (wEmax + wMmax) < cuccaroAdder.addendIdx (1 + 2 * (wEmax + wMmax)) j := by
    intro j _
    rw [show cuccaroAdder.addendIdx (1 + 2 * (wEmax + wMmax)) j = 1 + 2 * (wEmax + wMmax) + 2 * j + 2 from rfl]
    omega
  have hpj : ∀ l m, l < bits → m < bits →
      cuccaroAdder.addendIdx (1 + 2 * (wEmax + wMmax)) l
        = cuccaroAdder.addendIdx (1 + 2 * (wEmax + wMmax)) m → l = m :=
    fun l m _ _ h => cuccaroAdder.addendIdx_inj _ l m h
  simp only [ehWindowInPlaceReducedAtMul, ehWindowPassReducedAtMul, Gate.applyNat_seq]
  exact expWindowPassOfAtMul_preserves_workspace cuccaroAdder wEmax wMmax (w k) bits _
    (1 + 2 * (wEmax + wMmax)) (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
    (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) (mulNumWin bits wMmax) _
    hwEM hqlo hph hpj
    (accYSwap_preserves_workspace wEmax wMmax bits _
      (expWindowPassOfAtMul_preserves_workspace cuccaroAdder wEmax wMmax (w k) bits _
        (1 + 2 * (wEmax + wMmax)) (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
        (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) (mulNumWin bits wMmax) f
        hwEM hqlo hph hpj hwc))

#verify_clean FormalRV.Audit.GidneyEkera2021.EHGrayOracle.ehWindowInPlaceReducedAtMul_Gray_eq
#verify_clean FormalRV.Audit.GidneyEkera2021.EHGrayOracle.ehWindowInPlaceReducedAtMul_preserves_workspace

/-! ## (b) level 4 — the outer fold over windows `k` → the fold-level `applyNat` equality.

A second `foldl` induction, identical shape to level 2: base `t=0` both `Gate.I`; succ threads `ih` +
level-3 in-place-window equality + level-3 preservation. -/
theorem ehWindowInPlaceReducedFoldAtMul_Gray_eq_aux (wEmax wMmax bits N : Nat)
    (w gSchedule ginvSchedule : ℕ → ℕ) (hwEM : 0 < wEmax + wMmax) :
    ∀ (t : Nat) (f : Nat → Bool), WorkspaceClean wEmax wMmax f →
      Gate.applyNat (ehWindowInPlaceReducedFoldAtMul_Gray wEmax wMmax bits N t w gSchedule ginvSchedule) f
          = Gate.applyNat (ehWindowInPlaceReducedFoldAtMul wEmax wMmax bits N t w gSchedule ginvSchedule) f
        ∧ WorkspaceClean wEmax wMmax
            (Gate.applyNat (ehWindowInPlaceReducedFoldAtMul wEmax wMmax bits N t w gSchedule ginvSchedule) f) := by
  intro t
  induction t with
  | zero => intro f hwc; exact ⟨rfl, hwc⟩
  | succ t ih =>
    intro f hwc
    obtain ⟨heq, hpres⟩ := ih f hwc
    simp only [ehWindowInPlaceReducedFoldAtMul_Gray, ehWindowInPlaceReducedFoldAtMul, List.range_succ,
      List.foldl_append, List.foldl_cons, List.foldl_nil, Gate.applyNat_seq] at heq hpres ⊢
    refine ⟨?_, ?_⟩
    · rw [heq, ehWindowInPlaceReducedAtMul_Gray_eq wEmax wMmax bits (gSchedule t) (ginvSchedule t) N w t
          hwEM _ hpres]
    · exact ehWindowInPlaceReducedAtMul_preserves_workspace wEmax wMmax bits (gSchedule t) (ginvSchedule t)
        N w t hwEM _ hpres

/-- **★★★ (b) level 4 — the TWO-BASE FOLD `applyNat` equality**: the Gray oracle and the faithful oracle act
    identically on any workspace-clean input.  This is the fold-level equality; combined with Level-5's basis
    bridge (`uc_eval_toUCom_acts_on_basis` + the proven `grayLookupReadAt_wellTyped`) it will give (b)-final. -/
theorem ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray_eq (wEmax wMmax bits N : Nat) (wY wX : ℕ → ℕ)
    (nX nY g ginv y_inv y_inv_inv : Nat) (f : Nat → Bool) (hwEM : 0 < wEmax + wMmax)
    (hwc : WorkspaceClean wEmax wMmax f) :
    Gate.applyNat
        (ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv) f
      = Gate.applyNat
        (ehTwoBaseWindowedInPlaceReducedFoldAtMul wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv) f := by
  simp only [ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray, ehTwoBaseWindowedInPlaceReducedFoldAtMul]
  exact (ehWindowInPlaceReducedFoldAtMul_Gray_eq_aux wEmax wMmax bits N (concatWidths wY wX nY)
    (mixedScheduleV g y_inv (concatWidths wY wX nY) nY)
    (mixedInvScheduleV ginv y_inv_inv (concatWidths wY wX nY) nY) hwEM (nY + nX) f hwc).1

#verify_clean FormalRV.Audit.GidneyEkera2021.EHGrayOracle.ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray_eq

/-! ## Level 5a — well-typedness of the Gray oracle (needed for the `uc_eval_toUCom_acts_on_basis` bridge).

Mirrors the faithful well-typedness chain, swapping the leaf `lookupReadAt_wellTyped` → `grayLookupReadAt_wellTyped`
(same wire budget, `2·w < pos j` discharged from `addendIdx (1+2w) j = 1+2w+2j+2`); the fold levels reuse the
generic `wellTyped_foldl_seq_range`. -/

theorem lookupAddAtOf_Gray_cuccaro_wellTyped (w bits : Nat) (T : Nat → Nat) (q_start dim : Nat)
    (hw : 0 < w) (hq : 2 * w ≤ q_start) (hdim : q_start + (2 * bits + 1) ≤ dim) :
    Gate.WellTyped dim (lookupAddAtOf_Gray cuccaroAdder w bits T bits q_start) := by
  have hread : Gate.WellTyped dim (grayLookupReadAt w (cuccaroAdder.addendIdx q_start) bits T) := by
    refine grayLookupReadAt_wellTyped w bits (cuccaroAdder.addendIdx q_start) T dim hw (by omega)
      (fun jj _ => ⟨?_, ?_⟩)
    · rw [show cuccaroAdder.addendIdx q_start jj = q_start + 2 * jj + 2 from rfl]; omega
    · rw [show cuccaroAdder.addendIdx q_start jj = q_start + 2 * jj + 2 from rfl]; omega
  have hadd : Gate.WellTyped dim (cuccaroAdder.circuit bits q_start) :=
    Gate.wellTyped_le (cuccaroAdder.wellTyped bits q_start)
      (by rw [show cuccaroAdder.span bits = 2 * bits + 1 from rfl]; omega)
  exact ⟨⟨hread, hadd⟩, hread⟩

theorem expWindowStepOfAtMul_Gray_wellTyped (A : Adder) (wEmax wMmax wk wMj : Nat) (T : Nat → Nat)
    (bits q_start yBase eBase eOff jOff dim : Nat) (h0 : 0 < dim)
    (hMulSrc : ∀ i, i < wMj → (yBase + jOff) + 0 * wMj + i < dim)
    (hMulAddr : ∀ i, i < wMj → 1 + 2 * (0 + i) < yBase + jOff)
    (hExpSrc : ∀ i, i < wk → (eBase + eOff) + 0 * wk + i < dim)
    (hExpAddr : ∀ i, i < wk → 1 + 2 * (wMj + i) < eBase + eOff)
    (hLa : Gate.WellTyped dim (lookupAddAtOf_Gray A (wEmax + wMmax) bits T bits q_start)) :
    Gate.WellTyped dim
      (expWindowStepOfAtMul_Gray A wEmax wMmax wk wMj T bits q_start yBase eBase eOff jOff) := by
  have hMul := copyWindowAt_wellTyped wMj (yBase + jOff) 0 0 dim h0 hMulSrc hMulAddr
  have hExp := copyWindowAt_wellTyped wk (eBase + eOff) 0 wMj dim h0 hExpSrc hExpAddr
  exact ⟨⟨⟨⟨hMul, hExp⟩, hLa⟩, hExp⟩, hMul⟩

/-- Per-step Gray well-typedness with the cuccaro layout discharged (mirrors
    `expWindowStepOfAtMul_cuccaro_wellTyped`, leaf `lookupAddAtOf_Gray_cuccaro_wellTyped`). -/
theorem expWindowStepOfAtMul_Gray_cuccaro_wellTyped (wEmax wMmax bits Le : Nat) (w : Nat → Nat)
    (T : Nat → Nat) (k j dim : Nat) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits) (hwk : w k ≤ wEmax)
    (hkfit : prefixW w k + w k ≤ Le) (hwMmax : 0 < wMmax) (hj : j < mulNumWin bits wMmax)
    (hdim : 1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits + Le ≤ dim) :
    Gate.WellTyped dim (expWindowStepOfAtMul_Gray cuccaroAdder wEmax wMmax (w k)
      ((mulWidths bits wMmax) j) T bits
      (1 + 2 * (wEmax + wMmax))
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k)
      (prefixW (mulWidths bits wMmax) j)) := by
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  have hwj : 0 < (mulWidths bits wMmax) j ∧ (mulWidths bits wMmax) j ≤ wMmax :=
    widthsOf_pos_le bits wMmax hwMmax j hj
  have hpref : prefixW (mulWidths bits wMmax) j + (mulWidths bits wMmax) j ≤ bits := by
    rw [← prefixW_succ]
    calc prefixW (mulWidths bits wMmax) (j + 1)
          ≤ prefixW (mulWidths bits wMmax) (mulNumWin bits wMmax) := prefixW_mono _ hj
      _ = bits := prefixW_mulWidths bits wMmax hwMmax
  refine expWindowStepOfAtMul_Gray_wellTyped cuccaroAdder wEmax wMmax (w k) ((mulWidths bits wMmax) j) T
    bits (1 + 2 * (wEmax + wMmax))
    (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
    (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k)
    (prefixW (mulWidths bits wMmax) j) dim (by omega)
    (fun i hi => by omega) (fun i hi => by omega)
    (fun i hi => by omega) (fun i hi => by omega) ?_
  exact lookupAddAtOf_Gray_cuccaro_wellTyped (wEmax + wMmax) bits T (1 + 2 * (wEmax + wMmax)) dim
    hwEM (by omega) (by omega)

/-- **★ The Gray in-place window is well-typed** (forward Gray pass ; accYSwap ; inverse Gray pass).
    Mirrors `ehWindowInPlaceReducedAtMul_wellTyped`; passes inlined via `wellTyped_foldl_seq_range`. -/
theorem ehWindowInPlaceReducedAtMul_Gray_wellTyped (wEmax wMmax bits g_k g_kinv N Le dim : Nat)
    (w : Nat → Nat) (k : Nat) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits) (hwk : w k ≤ wEmax)
    (hkfit : prefixW w k + w k ≤ Le) (hwMmax : 0 < wMmax)
    (hdim : 1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits + Le ≤ dim) :
    Gate.WellTyped dim (ehWindowInPlaceReducedAtMul_Gray wEmax wMmax bits g_k g_kinv N w k) := by
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold ehWindowPassReducedAtMul_Gray expWindowPassOfAtMul_Gray
    exact wellTyped_foldl_seq_range _ (mulNumWin bits wMmax) dim (by omega)
      (fun j hj => expWindowStepOfAtMul_Gray_cuccaro_wellTyped wEmax wMmax bits Le w
        (expTableModNMul g_k N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) (w k))
        k j dim hwEM hb1 hwk hkfit hwMmax hj hdim)
  · exact accYSwap_cuccaro_wellTyped (wEmax + wMmax) bits dim (by omega)
  · unfold expWindowPassOfAtMul_Gray
    exact wellTyped_foldl_seq_range _ (mulNumWin bits wMmax) dim (by omega)
      (fun j hj => expWindowStepOfAtMul_Gray_cuccaro_wellTyped wEmax wMmax bits Le w
        (fun addr => expTableInvModNMul g_kinv N ((mulWidths bits wMmax) j)
          (prefixW (mulWidths bits wMmax) j) (w k) addr) k j dim hwEM hb1 hwk hkfit hwMmax hj hdim)

/-- **★ The Gray in-place fold is well-typed** (per-window `ehWindowInPlaceReducedAtMul_Gray_wellTyped`
    via `wellTyped_foldl_seq_range`).  Mirrors `ehWindowInPlaceReducedFoldAtMul_wellTyped`. -/
theorem ehWindowInPlaceReducedFoldAtMul_Gray_wellTyped (wEmax wMmax bits N Le t dim : Nat)
    (w gSchedule ginvSchedule : ℕ → ℕ) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits)
    (hwMmaxPos : 0 < wMmax)
    (hwk : ∀ k, k < t → w k ≤ wEmax) (hkfit : ∀ k, k < t → prefixW w k + w k ≤ Le)
    (hdim : expTopIdxVMul wEmax wMmax bits Le ≤ dim) :
    Gate.WellTyped dim
      (ehWindowInPlaceReducedFoldAtMul_Gray wEmax wMmax bits N t w gSchedule ginvSchedule) := by
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  unfold ehWindowInPlaceReducedFoldAtMul_Gray
  exact wellTyped_foldl_seq_range _ t dim
    (by unfold expTopIdxVMul at hdim; omega)
    (fun k hk => ehWindowInPlaceReducedAtMul_Gray_wellTyped wEmax wMmax bits (gSchedule k) (ginvSchedule k)
      N Le dim w k hwEM hb1 (hwk k hk) (hkfit k hk) hwMmaxPos
      (by unfold expTopIdxVMul at hdim; rw [hspan]; omega))

/-- **★★ The Gray-code two-base EH oracle is WELL-TYPED** — direct instantiation of the fold
    well-typedness at `t = nY + nX`, `w = concatWidths wY wX nY`, and the mixed schedules.  This is the
    leaf the `uc_eval_toUCom_acts_on_basis` state bridge needs on the `_Gray` oracle. -/
theorem ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray_wellTyped (wEmax wMmax bits N : Nat)
    (wY wX : ℕ → ℕ) (nX nY g ginv y_inv y_inv_inv Le dim : Nat)
    (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits) (hwMmaxPos : 0 < wMmax)
    (hwk : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax)
    (hkfit : ∀ k, k < nY + nX → prefixW (concatWidths wY wX nY) k + concatWidths wY wX nY k ≤ Le)
    (hdim : expTopIdxVMul wEmax wMmax bits Le ≤ dim) :
    Gate.WellTyped dim
      (ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv) := by
  unfold ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray
  exact ehWindowInPlaceReducedFoldAtMul_Gray_wellTyped wEmax wMmax bits N Le (nY + nX) dim
    (concatWidths wY wX nY) (mixedScheduleV g y_inv (concatWidths wY wX nY) nY)
    (mixedInvScheduleV ginv y_inv_inv (concatWidths wY wX nY) nY)
    hwEM hb1 hwMmaxPos hwk hkfit hdim

#verify_clean FormalRV.Audit.GidneyEkera2021.EHGrayOracle.lookupAddAtOf_Gray_cuccaro_wellTyped
#verify_clean FormalRV.Audit.GidneyEkera2021.EHGrayOracle.expWindowStepOfAtMul_Gray_wellTyped
#verify_clean FormalRV.Audit.GidneyEkera2021.EHGrayOracle.expWindowStepOfAtMul_Gray_cuccaro_wellTyped
#verify_clean FormalRV.Audit.GidneyEkera2021.EHGrayOracle.ehWindowInPlaceReducedAtMul_Gray_wellTyped
#verify_clean FormalRV.Audit.GidneyEkera2021.EHGrayOracle.ehWindowInPlaceReducedFoldAtMul_Gray_wellTyped
/-- **★ Full-support `WorkspaceClean` on the ideal-state basis states.**  Every basis state in the
    `foldIdealStateAtMul` decomposition is `expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le va vy e`, and
    each is workspace-clean: the ctrl bit is set and the AND-ladder is clean, REGARDLESS of `va/vy/e` (the
    accumulator write lands on the odd augend positions `1+2(wEmax+wMmax)+2k+1`, disjoint from the ctrl `0` and
    the even AND-ladder `ulookup_and_idx i = 2i+2 ≤ 2(wEmax+wMmax)`). -/
theorem expMulInputAccOfVMul_workspaceClean (wEmax wMmax bits Le acc₀ y e : Nat) :
    WorkspaceClean wEmax wMmax (expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le acc₀ y e) := by
  have haug : ∀ k, cuccaroAdder.augendIdx (1 + 2 * (wEmax + wMmax)) k
      = 1 + 2 * (wEmax + wMmax) + 2 * k + 1 := fun _ => rfl
  refine ⟨?_, fun i hi => ?_⟩
  · unfold expMulInputAccOfVMul
    rw [writeReg_frame _ _ _ _ _ (fun k _ => by rw [haug k]; unfold ulookup_ctrl_idx; omega)]
    exact expMulInputOfVMul_ctrl cuccaroAdder wEmax wMmax bits Le y e
  · unfold expMulInputAccOfVMul
    rw [writeReg_frame _ _ _ _ _ (fun k _ => by rw [haug k]; unfold ulookup_and_idx; omega)]
    refine expMulInputOfVMul_low cuccaroAdder wEmax wMmax bits Le y e (ulookup_and_idx i) ?_ ?_
    · unfold ulookup_and_idx ulookup_ctrl_idx; omega
    · unfold ulookup_and_idx
      rw [show cuccaroAdder.span bits = 2 * bits + 1 from rfl]; omega

/-- The faithful two-base oracle is well-typed (same instantiation, needed to name both sides of the state
    bridge in `(b)-final`). -/
theorem ehTwoBaseWindowedInPlaceReducedFoldAtMul_wellTyped (wEmax wMmax bits N : Nat)
    (wY wX : ℕ → ℕ) (nX nY g ginv y_inv y_inv_inv Le dim : Nat)
    (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits) (hwMmaxPos : 0 < wMmax)
    (hwk : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax)
    (hkfit : ∀ k, k < nY + nX → prefixW (concatWidths wY wX nY) k + concatWidths wY wX nY k ≤ Le)
    (hdim : expTopIdxVMul wEmax wMmax bits Le ≤ dim) :
    Gate.WellTyped dim
      (ehTwoBaseWindowedInPlaceReducedFoldAtMul wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv) := by
  unfold ehTwoBaseWindowedInPlaceReducedFoldAtMul
  exact ehWindowInPlaceReducedFoldAtMul_wellTyped wEmax wMmax bits N Le (nY + nX) dim
    (concatWidths wY wX nY) (mixedScheduleV g y_inv (concatWidths wY wX nY) nY)
    (mixedInvScheduleV ginv y_inv_inv (concatWidths wY wX nY) nY)
    hwEM hb1 hwMmaxPos hwk hkfit hdim

/-- **★★★ (b)-final — the Gray oracle acts IDENTICALLY to the faithful oracle on the ideal state.**  The full
    ideal-state support is covered: `foldIdealStateAtMul` decomposes (via `cosetBandStateTwoExpSuperRAtMul` →
    `cosetBandStateTwoAtMul`) into a linear combination of `f_to_vec` of `expMulInputAccOfVMul` basis states,
    EVERY one workspace-clean (`expMulInputAccOfVMul_workspaceClean`).  On each, the `uc_eval_toUCom_acts_on_basis`
    bridge (both oracles well-typed) turns the matrix action into `applyNat`, and the level-4 fold equality
    (`ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray_eq`) equates the two `applyNat`s.  Linearity (`Matrix.mul_sum`,
    `Matrix.mul_smul`) lifts per-basis-state agreement to the whole state — NO subset shortcut. -/
theorem ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray_acts_eq_on_foldIdealState
    (wEmax wMmax bits N Le cm : Nat) (wY wX : ℕ → ℕ) (nX nY g ginv y_inv y_inv_inv : Nat)
    (w gSchedule : ℕ → ℕ) (c : ℕ → ℂ) (t : Nat)
    (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits) (hwMmaxPos : 0 < wMmax)
    (hwk : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax)
    (hkfit : ∀ k, k < nY + nX → prefixW (concatWidths wY wX nY) k + concatWidths wY wX nY k ≤ Le) :
    uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits Le)
        (ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv))
      * foldIdealStateAtMul wEmax wMmax bits Le N cm w gSchedule c t
    = uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits Le)
        (ehTwoBaseWindowedInPlaceReducedFoldAtMul wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv))
      * foldIdealStateAtMul wEmax wMmax bits Le N cm w gSchedule c t := by
  have hwtG := ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray_wellTyped wEmax wMmax bits N wY wX nX nY
    g ginv y_inv y_inv_inv Le (expTopIdxVMul wEmax wMmax bits Le) hwEM hb1 hwMmaxPos hwk hkfit (le_refl _)
  have hwtF := ehTwoBaseWindowedInPlaceReducedFoldAtMul_wellTyped wEmax wMmax bits N wY wX nX nY
    g ginv y_inv y_inv_inv Le (expTopIdxVMul wEmax wMmax bits Le) hwEM hb1 hwMmaxPos hwk hkfit (le_refl _)
  have key : ∀ (va vy ee : Nat),
      uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits Le)
          (ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv))
        * f_to_vec (expTopIdxVMul wEmax wMmax bits Le)
            (expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le va vy ee)
      = uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits Le)
          (ehTwoBaseWindowedInPlaceReducedFoldAtMul wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv))
        * f_to_vec (expTopIdxVMul wEmax wMmax bits Le)
            (expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le va vy ee) := by
    intro va vy ee
    rw [uc_eval_toUCom_acts_on_basis _ _ hwtG, uc_eval_toUCom_acts_on_basis _ _ hwtF,
      ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray_eq wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv
        _ hwEM (expMulInputAccOfVMul_workspaceClean wEmax wMmax bits Le va vy ee)]
  unfold foldIdealStateAtMul cosetBandStateTwoExpSuperRAtMul cosetBandStateTwoAtMul
  simp only [Matrix.mul_sum, Matrix.mul_smul, key]

#verify_clean FormalRV.Audit.GidneyEkera2021.EHGrayOracle.ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray_wellTyped
#verify_clean FormalRV.Audit.GidneyEkera2021.EHGrayOracle.expMulInputAccOfVMul_workspaceClean
#verify_clean FormalRV.Audit.GidneyEkera2021.EHGrayOracle.ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray_acts_eq_on_foldIdealState

/-! ## (c) The pmDist deviation bound on the `_Gray` oracle — SAME numeric bound as the faithful headline.

The faithful `ehTwoBaseWindowedInPlaceReducedFoldAtMul_pmDist_le` [EHMulFoldTwoBase:296] verbatim, with the
Gray gate substituted.  Proof: rewrite the LHS state action via (b)-final
(`ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray_acts_eq_on_foldIdealState`) at the canonical schedule, then
`exact` the faithful headline.  Genuinely routes through (b)-final — NOT a faithful statement renamed. -/
theorem ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray_pmDist_le (wEmax wMmax bits N : Nat) (wY wX : ℕ → ℕ)
    (nX nY g ginv y_inv y_inv_inv cm : Nat) (c : ℕ → ℕ → ℂ)
    (hwMmax : 0 < wMmax) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits)
    (hN : 0 < N) (hnw : 0 < mulNumWin bits wMmax) (hN1 : 1 < N) (hnX : 0 < nX)
    (hgg : g * ginv % N = 1) (hyi : y_inv * y_inv_inv % N = 1)
    (hwC : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax)
    (hbudget : N + (2 ^ cm - 1) * N + mulNumWin bits wMmax * N ≤ 2 ^ bits)
    (hle : prefixW wY nY + prefixW wX nX
      ≤ expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX)) :
    pmDist
        (uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
            (ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv))
          * foldIdealStateAtMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX) N cm
              (concatWidths wY wX nY) (mixedScheduleV g y_inv (concatWidths wY wX nY) nY) (cFlatV wY nY c) 0)
        (twoBaseFoldIdealTargetStateAtMul wEmax wMmax bits wY wX nX nY N cm g y_inv c)
      ≤ (↑(nY + nX)) * Real.sqrt (4 * ((∑ x ∈ Finset.range (2 ^ prefixW wX nX),
            ∑ y ∈ Finset.range (2 ^ prefixW wY nY), Complex.normSq (c x y))
              * (2 * (mulNumWin bits wMmax : ℝ) / 2 ^ cm))) := by
  have hkfit : ∀ k, k < nY + nX →
      prefixW (concatWidths wY wX nY) k + concatWidths wY wX nY k ≤ prefixW wY nY + prefixW wX nX := by
    intro k hk
    rw [← prefixW_succ (concatWidths wY wX nY) k]
    calc prefixW (concatWidths wY wX nY) (k + 1)
        ≤ prefixW (concatWidths wY wX nY) (nY + nX) := prefixW_mono (concatWidths wY wX nY) (by omega)
      _ = prefixW wY nY + prefixW wX nX := prefixW_concat_high wY wX nY nX
  rw [ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray_acts_eq_on_foldIdealState wEmax wMmax bits N
      (prefixW wY nY + prefixW wX nX) cm wY wX nX nY g ginv y_inv y_inv_inv
      (concatWidths wY wX nY) (mixedScheduleV g y_inv (concatWidths wY wX nY) nY) (cFlatV wY nY c) 0
      hwEM hb1 hwMmax hwC hkfit]
  exact ehTwoBaseWindowedInPlaceReducedFoldAtMul_pmDist_le wEmax wMmax bits N wY wX nX nY g ginv y_inv
    y_inv_inv cm c hwMmax hwEM hb1 hN hnw hN1 hnX hgg hyi hwC hbudget hle

#verify_clean FormalRV.Audit.GidneyEkera2021.EHGrayOracle.ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray_pmDist_le

/-! ## (d) SAME-OBJECT T / Toffoli count on the `_Gray` oracle via the shared `tcount` / `toffoliCount` API.

Mirror of the faithful `EHOracleTCount` chain, swapping the leaf read count `tcount_lookupReadAt` (= `14·w·2^w`)
for `tcount_grayLookupReadAt` (= `14·(2^w − 1)`, i.e. `2·(2^w − 1)` Toffolis per read — the babbush2018
Gray-code figure, NOT GE2021's measurement-optimized `2^w`).  No private counter; only `Gate.tcount` /
`toffoliCount` and the existing leaf lemmas.  Per-step: the four `copyWindowAt` and the acc↔y swap are
Toffoli-free, so a mul-window costs `2·tcount(grayLookupReadAt) + 14·bits = 28·(2^(wEmax+wMmax) − 1) + 14·bits`. -/

/-- Base: the Gray lookup-add T-count = two Gray reads + one Cuccaro add. -/
theorem tcount_lookupAddAtOf_Gray (A : Adder) (w W : Nat) (T : Nat → Nat) (bits q_start : Nat) :
    Gate.tcount (lookupAddAtOf_Gray A w W T bits q_start)
      = 2 * (14 * (2 ^ w - 1)) + Gate.tcount (A.circuit bits q_start) := by
  rw [lookupAddAtOf_Gray]
  simp only [Gate.tcount, tcount_grayLookupReadAt]
  ring

/-- Per mul-window STEP T-count on the Gray step (four Toffoli-free copies + one Gray lookup-add). -/
theorem tcount_expWindowStepOfAtMul_Gray (wEmax wMmax wk wMj : Nat) (T : Nat → Nat)
    (bits q_start yBase eBase eOff jOff : Nat) :
    Gate.tcount
        (expWindowStepOfAtMul_Gray cuccaroAdder wEmax wMmax wk wMj T bits q_start yBase eBase eOff jOff)
      = 28 * (2 ^ (wEmax + wMmax) - 1) + 14 * bits := by
  rw [expWindowStepOfAtMul_Gray]
  simp only [Gate.tcount, tcount_copyWindowAt, Nat.zero_add, Nat.add_zero]
  rw [tcount_lookupAddAtOf_Gray,
      show cuccaroAdder.circuit bits q_start = cuccaro_n_bit_adder_full bits q_start from rfl,
      tcount_cuccaro_n_bit_adder_full]
  ring

/-- Per mul-window PASS T-count: `numWin` identical Gray steps. -/
theorem tcount_expWindowPassOfAtMul_Gray (wEmax wMmax wk bits : Nat) (Tfam : Nat → Nat → Nat)
    (q_start yBase eBase eOff numWin : Nat) :
    Gate.tcount
        (expWindowPassOfAtMul_Gray cuccaroAdder wEmax wMmax wk bits Tfam q_start yBase eBase eOff numWin)
      = numWin * (28 * (2 ^ (wEmax + wMmax) - 1) + 14 * bits) := by
  rw [expWindowPassOfAtMul_Gray,
      tcount_foldl_seq_const
        (fun j => expWindowStepOfAtMul_Gray cuccaroAdder wEmax wMmax wk (mulWidths bits wMmax j) (Tfam j)
          bits q_start yBase eBase eOff (prefixW (mulWidths bits wMmax) j))
        (28 * (2 ^ (wEmax + wMmax) - 1) + 14 * bits)
        (fun j => tcount_expWindowStepOfAtMul_Gray wEmax wMmax wk (mulWidths bits wMmax j) (Tfam j) bits
          q_start yBase eBase eOff (prefixW (mulWidths bits wMmax) j))]
  simp [Gate.tcount, List.length_range]

/-- The reduced forward Gray pass has `mulNumWin bits wMmax` mul-windows. -/
theorem tcount_ehWindowPassReducedAtMul_Gray (wEmax wMmax wk g_k N bits eOff : Nat) :
    Gate.tcount (ehWindowPassReducedAtMul_Gray cuccaroAdder wEmax wMmax wk g_k N bits eOff)
      = mulNumWin bits wMmax * (28 * (2 ^ (wEmax + wMmax) - 1) + 14 * bits) := by
  rw [ehWindowPassReducedAtMul_Gray, tcount_expWindowPassOfAtMul_Gray]

/-- The in-place Gray multiply per exponent window: two passes + the Toffoli-free swap. -/
theorem tcount_ehWindowInPlaceReducedAtMul_Gray (wEmax wMmax bits g_k g_kinv N : Nat)
    (w : Nat → Nat) (k : Nat) :
    Gate.tcount (ehWindowInPlaceReducedAtMul_Gray wEmax wMmax bits g_k g_kinv N w k)
      = 2 * mulNumWin bits wMmax * (28 * (2 ^ (wEmax + wMmax) - 1) + 14 * bits) := by
  rw [ehWindowInPlaceReducedAtMul_Gray]
  simp only [Gate.tcount, tcount_accYSwap, Nat.add_zero]
  rw [tcount_ehWindowPassReducedAtMul_Gray, tcount_expWindowPassOfAtMul_Gray]
  ring

/-- The `t`-window in-place Gray fold: `t` identical in-place multiplies. -/
theorem tcount_ehWindowInPlaceReducedFoldAtMul_Gray (wEmax wMmax bits N t : Nat)
    (w gSchedule ginvSchedule : ℕ → ℕ) :
    Gate.tcount (ehWindowInPlaceReducedFoldAtMul_Gray wEmax wMmax bits N t w gSchedule ginvSchedule)
      = t * (2 * mulNumWin bits wMmax * (28 * (2 ^ (wEmax + wMmax) - 1) + 14 * bits)) := by
  rw [ehWindowInPlaceReducedFoldAtMul_Gray,
      tcount_foldl_seq_const
        (fun k => ehWindowInPlaceReducedAtMul_Gray wEmax wMmax bits (gSchedule k) (ginvSchedule k) N w k)
        (2 * mulNumWin bits wMmax * (28 * (2 ^ (wEmax + wMmax) - 1) + 14 * bits))
        (fun k => tcount_ehWindowInPlaceReducedAtMul_Gray wEmax wMmax bits (gSchedule k) (ginvSchedule k)
          N w k)]
  simp [Gate.tcount, List.length_range]

/-- **★★★ THE SAME-OBJECT T-COUNT of the literal `_Gray` two-base modexp oracle** — the exact `Gate` on which
    (c) `ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray_pmDist_le` holds.  `(nY+nX)` exponent windows × 2 passes
    × `mulNumWin` mul-windows × (`28·(2^(wEmax+wMmax) − 1)` Gray-read T + `14·bits` Cuccaro-add T). -/
theorem ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray_tcount
    (wEmax wMmax bits N : Nat) (wY wX : ℕ → ℕ) (nX nY g ginv y_inv y_inv_inv : Nat) :
    Gate.tcount
        (ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv)
      = (nY + nX) * (2 * mulNumWin bits wMmax
          * (28 * (2 ^ (wEmax + wMmax) - 1) + 14 * bits)) := by
  rw [ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray, tcount_ehWindowInPlaceReducedFoldAtMul_Gray]

/-- **★ Toffoli count** = `tcount / 7`, exact since the whole T-count is `7·`. -/
theorem ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray_toffoliCount
    (wEmax wMmax bits N : Nat) (wY wX : ℕ → ℕ) (nX nY g ginv y_inv y_inv_inv : Nat) :
    toffoliCount
        (ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv)
      = (nY + nX) * (2 * mulNumWin bits wMmax
          * (4 * (2 ^ (wEmax + wMmax) - 1) + 2 * bits)) := by
  unfold toffoliCount
  rw [ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray_tcount,
      show (nY + nX) * (2 * mulNumWin bits wMmax
              * (28 * (2 ^ (wEmax + wMmax) - 1) + 14 * bits))
          = 7 * ((nY + nX) * (2 * mulNumWin bits wMmax
              * (4 * (2 ^ (wEmax + wMmax) - 1) + 2 * bits))) from by ring,
      Nat.mul_div_cancel_left _ (by norm_num : 0 < 7)]

/-! ### §SAME-OBJECT WELD — the identical `_Gray` gate is both SEMANTICALLY BOUNDED and COUNTED. -/

/-- **★★★ SAME-OBJECT WELD on the `_Gray` gate.**  On the IDENTICAL term
    `ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray …` BOTH hold: (1) the (c) semantic `pmDist` deviation bound
    (same numeric bound as the faithful oracle, via (b)-final), and (2) the (d) same-object Gray T-count
    (`2·(2^w − 1)` Toffolis/read).  A `def` welding the two proofs by `And.intro` on one term. -/
def ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray_sameObject_weld
    (wEmax wMmax bits N : Nat) (wY wX : ℕ → ℕ) (nX nY g ginv y_inv y_inv_inv cm : Nat) (c : ℕ → ℕ → ℂ)
    (hwMmax : 0 < wMmax) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits)
    (hN : 0 < N) (hnw : 0 < mulNumWin bits wMmax) (hN1 : 1 < N) (hnX : 0 < nX)
    (hgg : g * ginv % N = 1) (hyi : y_inv * y_inv_inv % N = 1)
    (hwC : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax)
    (hbudget : N + (2 ^ cm - 1) * N + mulNumWin bits wMmax * N ≤ 2 ^ bits)
    (hle : prefixW wY nY + prefixW wX nX
      ≤ expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX)) :=
  And.intro
    (ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray_pmDist_le wEmax wMmax bits N wY wX nX nY g ginv y_inv
      y_inv_inv cm c hwMmax hwEM hb1 hN hnw hN1 hnX hgg hyi hwC hbudget hle)
    (ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray_tcount wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv)

/-! ### §CONCRETE — the Gray count at the same `N = 143` capstone params as the faithful witness (1 248 128).
`wEmax=5, wMmax=1, bits=28` ⇒ `wEmax+wMmax=6`, `2^6−1=63`, `mulNumWin 28 1 = 28`, `nY+nX = 2`:
`2·(2·28·(28·63 + 14·28)) = 241 472` T = `34 496` Toffolis (vs the faithful `1 248 128` T / `178 304` Toffoli). -/

/-- Concrete Gray T-count at the witness: `2·2·28·(28·63 + 14·28) = 241 472` T-gates (kernel `decide`). -/
theorem eh_oracle_Gray_tcount_witness :
    Gate.tcount (ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray 5 1 28 143
        (widthsOf 1 5) (widthsOf 5 5) (numWindows 5 5) (numWindows 1 5) 2 72 28 46) = 241472 := by
  rw [ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray_tcount]
  decide

/-- Concrete Gray Toffoli count at the witness: `241 472 / 7 = 34 496` Toffolis (kernel `decide`). -/
theorem eh_oracle_Gray_toffoliCount_witness :
    toffoliCount (ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray 5 1 28 143
        (widthsOf 1 5) (widthsOf 5 5) (numWindows 5 5) (numWindows 1 5) 2 72 28 46) = 34496 := by
  rw [ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray_toffoliCount]
  decide

#verify_clean FormalRV.Audit.GidneyEkera2021.EHGrayOracle.ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray_tcount
#verify_clean FormalRV.Audit.GidneyEkera2021.EHGrayOracle.ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray_toffoliCount
#verify_clean FormalRV.Audit.GidneyEkera2021.EHGrayOracle.ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray_sameObject_weld
#verify_clean FormalRV.Audit.GidneyEkera2021.EHGrayOracle.eh_oracle_Gray_tcount_witness
#verify_clean FormalRV.Audit.GidneyEkera2021.EHGrayOracle.eh_oracle_Gray_toffoliCount_witness

/-! ## R2 remainder — correctness transfer (b)/(c) + count/weld (d) (NOT done here; precise mechanism).

The faithful oracle `ehTwoBaseWindowedInPlaceReducedFoldAtMul` is a concrete def stack that hard-wires
`lookupReadAt` at the bottom (`lookupAddAtOf = lookupReadAt ; A.circuit ; lookupReadAt`
[WindowedCircuit.lean:78] → `expWindowStepOfAtMul` [EHMulFootprint.lean:182] → `expWindowPassOfAtMul` →
`ehWindowInPlaceReducedAtMul` → `…FoldAtMul` → the two-base fold [EHMulFoldTwoBase.lean:212]).  The pmDist
headline `ehTwoBaseWindowedInPlaceReducedFoldAtMul_pmDist_le` [:296] bounds
`pmDist (uc_eval (Gate.toUCom … oracle) * idealState) target`, so the oracle enters ONLY through
`uc_eval (Gate.toUCom … oracle) * idealState` — its action on the (clean) ideal coset-band state.

STEP-0 findings: (i) the read's cleanliness (ctrl set / address = window value / AND-ladder clean) is NOT
exposed as a reusable invariant — it is established inline inside the per-STEP value proof
(`EHMulStep.lean:429,509` invoke `lookupReadAt_selects_word` after the `copyWindow` places the address), so
(b) below must re-establish it (either re-run the step→pass→fold value chain with `grayLookupReadAt_selects`,
or a structural ladder/address-frame argument).  (ii) the stack hard-wires `lookupReadAt` via the SHARED
`lookupAddAtOf` [WindowedCircuit.lean:78]; making it read-parametric changes that signature and breaks the
faithful path + all importers — so a parallel `_Gray` stack (built below) is correct, NOT parametrization.

R2 build (mechanical, mirrors this file's value-bridge up the stack):
  (a) ✅ DONE ABOVE — fresh defs `lookupAddAtOf_Gray / … / ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray`,
      identical to the originals with `grayLookupReadAt` for `lookupReadAt` (genuinely new `Gate` syntax,
      compiles clean).
  (b) BASE RUNG ✅ DONE ABOVE — `lookupAddAtOf_Gray_eq_on_clean`: `applyNat lookupAddAtOf_Gray g = applyNat
      lookupAddAtOf g` on any read-clean `g`.  Proof threads the value-bridge through BOTH Bennett reads:
      read 1 fires it on `g`; the read's `_frame` + the adder's `frame` field both fix ctrl/address/ladder
      (all `≤ 2w < q_start`, below the adder block), so read 2 fires it on the (still-clean) post-adder state.
      A genuine per-read state-equality (NOT `rfl` — the two gates are syntactically distinct).
      LEVEL 1 ✅ DONE ABOVE — `expWindowStepOfAtMul_Gray_eq_of_readclean`: the base rung applied at the step's
      lookup site.  `expWindowStepOfAtMul = copyMul ; copyExp ; lookupAddAtOf ; copyExp ; copyMul`; the copies
      are identical, so given the post-copy state read-clean, the base rung closes the step.  Genuine `applyNat`
      equality (NOT `rfl`).
      1b ✅ DONE ABOVE — `expWindowStepOfAtMul_Gray_eq`: unconditional step equality on a `WorkspaceClean`
      input.  KEY SIMPLIFICATION: the value-bridge fires for WHATEVER the address holds (both reads see the
      same address, act identically; `v` reconstructed via `funbool_to_nat`), so the invariant is MINIMAL —
      `ctrl` set + AND-ladder clean, NOTHING about the address (no `postcopy_decode`, no `y/e` encoding).
      LEVEL 2 ✅ DONE ABOVE — `expWindowPassOfAtMul_Gray_eq` + `..._preserves_workspace`: the pass `foldl`
      induction.  Base `n=0`: both `Gate.I`, equal, workspace-clean preserved (TRUE, not asserted).  Step:
      `ih` gives the prefix equality + a workspace-clean state, on which 1b fires and `..._preserves_workspace`
      (the frame half: copies write only odd address wires, reads `_frame` the ladder, adder is `< q_start`)
      re-establishes the invariant.  Not `rfl`.
      LEVEL 3 ✅ DONE ABOVE — `ehWindowInPlaceReducedAtMul_Gray_eq` + `..._preserves_workspace`: fwd pass ;
      `accYSwap` ; inv pass, composing the level-2 pass lemmas across `accYSwap_preserves_workspace`.
      LEVEL 4 ✅ DONE ABOVE — `ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray_eq` (via
      `ehWindowInPlaceReducedFoldAtMul_Gray_eq_aux`): the FOLD-LEVEL `applyNat` equality — the Gray and faithful
      oracles act IDENTICALLY on any workspace-clean input (a second `foldl` induction, same shape as level 2).
      REMAINING (fully scoped):
        • ORACLE WELL-TYPEDNESS `ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray_wellTyped` — mirror the faithful
          `ehWindowInPlaceReducedFoldAtMul_wellTyped` [EHMulFoldTwoBase:73] with the proven leaf
          `grayLookupReadAt_wellTyped` (discharge `2·w < pos j` from the addend layout).  Needed for Level 5.
        • 5 state-level `uc_eval (toUCom oracle_Gray) · idealState = uc_eval (toUCom oracle) · idealState`:
          apply `uc_eval_toUCom_acts_on_basis` [Correctness.lean:229] per basis state, use the fold-level
          equality (level 4) on each, and resum by linearity over `foldIdealStateAtMul`'s decomposition into
          `f_to_vec (expMulInputAccOfVMul …)` basis states — each of which IS workspace-clean.
      LEVEL 5 HAS NO GAP: `uc_eval_toUCom_acts_on_basis` [Correctness.lean:229] gives `uc_eval (toUCom g)·f_to_vec f
        = f_to_vec (applyNat g f)` for well-typed `g`; the ideal state is a sum of `f_to_vec (expMulInputAccOfVMul …)`
        basis states — so per-basis `applyNat` equality + linearity gives the full-support state equality (the
        faithful `…_on_cosetBandStateTwo` [EHMulTwoCoset.lean:275] already uses exactly this pattern).
  (c) `ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray_pmDist_le` — the faithful `_pmDist_le` with (b) rewritten
      in; statement names the `_Gray` gate, proof references the value-bridge — NOT a re-export of the old bound.
  (d) COUNT (R2): a mirror of `EHOracleTCount.lean` with `toffoliCount_grayLookupReadAt = 2·(2^w−1)` replacing
      the faithful `2·w·2^w`, via the shared `toffoliCount`/`tcount` API (no private counter); same-object weld
      `And.intro (Gray_tcount) (Gray_pmDist)` on the identical `_Gray` term.  Witness (w=6,bits=28):
      241,472 T / 34,496 Toffoli (vs the faithful 1,248,128) — the OLD witness still proves the OLD value.
      ⚠️ This is `2·(2^w−1)`, the asymptotic `w·2^w → 2^w−1` collapse at 2× GE2021's measurement-optimized
      constant `2^w` — NOT the paper's figure.  The end-to-end success capstone still runs on the FAITHFUL
      oracle until (c)+(d) are re-instantiated into it. -/

end FormalRV.Audit.GidneyEkera2021.EHGrayOracle
