/-
  FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryOracleChannel
  ═══════════════════════════════════════════════════════════════════════════════
  TRANSPORT the Bennett density fold ONTO the count-optimal measured-unary step.

  The Bennett reversible fold chain (step → pass → reduced-pass → in-place → …) is
  ALREADY closed in `EHGrayBennettOracleChannel.lean`, every layer a
  conjugation-by-twin (`stepBennettRev` / `passBennettRev`) threading the invariant
  `WorkspaceClean` (ctrl + AND-ladder clean).  R4.2
  (`EHWindowStepMeasuredUnaryTwinConj.lean`) proved that the FOLDABLE measured
  lookup-add STEP `expWindowStepOfAtMulMeasuredUnary` has the SAME twin-conjugation
  density channel (conj by `stepBennettRev`) — but on the STRONGER per-branch
  `CleanWindowStepMeasuredUnary` family (which pins the address and source registers).

  THIS FILE re-does the STEP channel and the PASS/REDUCED-PASS fold at the SAME
  workspace altitude as the Bennett chain, so the two folds mirror each other
  wire-for-wire:

    • D1 `WorkspaceCleanW`    — `WorkspaceClean` PLUS a clean WORD register.
    • D2 `stepBennettRev_preserves_workspaceW` — the twin step preserves it.
    • D3 `expWindowStepOfAtMulMeasuredUnary_channel_workspaceCleanW`
        — the measured-unary STEP channel = conj by `stepBennettRev`, on
          per-branch `WorkspaceCleanW` (NOT the stronger R4.2 hypothesis).  Mirror
          of `stepGrayBennett_channel`, firing R4.2's D2
          `measuredLookupAddUnary_channel_twinConj` (both conclude conj by
          `babbushLookupAddBennettRev`) in the middle; the address value per branch
          is reconstructed via `funbool_to_nat` exactly as `stepGrayBennett_channel`
          does — so NO address-cleanliness is threaded.
    • D4 `passMeasuredUnary` — byte-mirror of `passGrayBennett`, step swapped.
    • D5 `passMeasuredUnary_channel` — pass channel = conj by `passBennettRev`
          (the SAME twin pass), by the SAME window induction, threading
          `WorkspaceCleanW`.
    • D6 `reducedPassMeasuredUnary_channel` — the concrete cuccaro-layout pass,
          generic in the table, instantiating D5 (mirror of `reducedPassBennett_channel`).

  THE ONE GENUINE ADDITION over the Bennett fold: the measured √-release ALWAYS
  clears the word, so the measured step channel = conj by twin needs the WORD
  register clean too.  Hence `WorkspaceCleanW = WorkspaceClean + word-clean`.  The
  address stays agnostic (the read reconstructs its loaded address via
  `funbool_to_nat`), so we do NOT thread address-clean.

  This file is PRE-weld: it does NOT reference `BabbushOracleAncillaWeld`.  Every
  channel is a full outer-product density map; every conclusion is the SAME
  twin-conjugation form (same twin `stepBennettRev`/`passBennettRev`, same args) as
  the Bennett theorems.  Kernel-clean: no `sorry`/`admit`/`native_decide`/new axiom.
-/
import FormalRV.Audit.GidneyEkera2021.Modexp.WindowPass.EHWindowStepMeasuredUnaryTwinConj
import FormalRV.Audit.GidneyEkera2021.Oracle.GrayBennett.EHGrayBennettOracleChannel
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryOracleChannel

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Framework.Gate
open FormalRV.BQAlgo
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.MeasuredBabbushLookupAddShared
open FormalRV.Shor.MeasuredBabbushRead
open FormalRV.Shor.MeasuredBabbushReadChannel
open FormalRV.Shor.MeasuredCoherentUncompute (embedU_gate_on_superposition)
open FormalRV.Shor.MeasuredCoherentCircuit (conj_eq_pushed_superposition)
open FormalRV.Arithmetic.MeasuredSqrtUnlookup.UnaryLookupAdd
  (measuredLookupAddUnary CleanUnaryLookupInput)
open FormalRV.Audit.GidneyEkera2021.EHGrayOracle (WorkspaceClean)
open FormalRV.Audit.GidneyEkera2021.EHWindowStepMeasuredUnary
  (expWindowStepOfAtMulMeasuredUnary concatAddr)
open FormalRV.Audit.GidneyEkera2021.EHWindowStepMeasuredUnaryTwinConj
  (measuredLookupAddUnary_channel_twinConj)
open FormalRV.Audit.GidneyEkera2021.EHGrayBennettOracleChannel
  (stepBennettRev passBennettRev passBennettRev_wellTyped stepBennettRev_cuccaro_wellTyped
   stepBennettRev_preserves_workspace babbushLookupAddBennettRev_preserves_workspace
   accYSwap_preserves_workspace
   ehWindowInPlaceReducedAtMul_BennettRev ehWindowInPlaceReducedAtMul_BennettRev_wellTyped
   ehWindowInPlaceReducedAtMul_BennettRev_preserves_workspace
   foldInPlaceBennettRev foldInPlaceBennettRev_wellTyped foldInPlaceBennettRev_preserves_workspace
   ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev)
open FormalRV.Audit.GidneyEkera2021.EHMulInPlace (expTableInvModNMul)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (concatWidths mixedScheduleV mixedInvScheduleV)
open FormalRV.BQAlgo.WindowedModNShor (wellTyped_foldl_seq_range accYSwap_cuccaro_wellTyped)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulWidths mulNumWin expTableModNMul)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW widthsOf_pos_le)
open FormalRV.BQAlgo.WindowedModNShor (wellTyped_foldl_seq_range)
open Matrix

noncomputable section

/-! ## §0. D1 — the workspace invariant WITH a clean word register.

`WorkspaceCleanW` = `WorkspaceClean` (ctrl set + AND-ladder clean) PLUS the WORD /
Cuccaro-addend register clean.  This is the one genuine strengthening the measured
√-release forces: unlike the Bennett reversible read (word-agnostic), the measured
release ALWAYS clears the word, so the measured step channel = conj by twin only when
the word register began clean.  The address stays UNCONSTRAINED (agnostic). -/

/-- **★ D1 — the word-clean workspace invariant.** -/
def WorkspaceCleanW (wEmax wMmax bits q_start : Nat) (f : Nat → Bool) : Prop :=
  WorkspaceClean wEmax wMmax f ∧ (∀ j, j < bits → f (addendIdx q_start j) = false)

/-! ## §1. D2 — the reversible twin step preserves `WorkspaceCleanW`.

`stepBennettRev` preserves `WorkspaceClean` (ctrl + AND-ladder) by
`stepBennettRev_preserves_workspace`; and it clears / restores the WORD register: the
copies frame the word (they touch only odd address wires), and the twin lookup-add's
CLOSING read XORs `T[addr]` back onto the word (which held exactly `T[addr]`),
returning it to |0…0⟩.  We get the word-clean by re-reading R4.2's crux
`measuredUnary_middle_eq_bennettRev` — which shows the twin lookup-add's net word-map
EQUALS the measured `clearWord ∘ cuccaro ∘ readRev` (word |0⟩) — on the copy-in state,
so on a clean-word input the twin's word output is |0⟩ too. -/

/-- **★ D2 — the reversible twin step preserves `WorkspaceCleanW`.** -/
theorem stepBennettRev_preserves_workspaceW
    (wEmax wMmax wk wMj bits q_start yBase eBase eOff jOff : Nat) (T : Nat → Nat)
    (hwEM : 0 < wEmax + wMmax) (hqlo : 2 * (wEmax + wMmax) < q_start)
    (hwsum : wMj + wk ≤ wEmax + wMmax) (f : Nat → Bool)
    (hwc : WorkspaceCleanW wEmax wMmax bits q_start f) :
    WorkspaceCleanW wEmax wMmax bits q_start
      (Gate.applyNat (stepBennettRev wEmax wMmax wk wMj bits q_start yBase eBase eOff jOff T) f) := by
  set w := wEmax + wMmax with hw
  obtain ⟨hwc_ws, hwc_word⟩ := hwc
  -- the WorkspaceClean half is exactly the Bennett step preservation
  have hws := stepBennettRev_preserves_workspace wEmax wMmax wk wMj bits q_start yBase eBase eOff jOff
    T hqlo f hwc_ws
  refine ⟨hws, ?_⟩
  -- the copy-in state cw = copyExp (copyMul f); copies frame the word (odd address wires)
  set cw : Nat → Bool := Gate.applyNat (copyWindowAt wk (eBase + eOff) 0 wMj)
    (Gate.applyNat (copyWindowAt wMj (yBase + jOff) 0 0) f) with hcw
  -- cw is clean on ctrl / AND / WORD (the copies frame all three)
  have hcw_ctrl : cw ulookup_ctrl_idx = true := by
    rw [hcw, copyWindowAt_frame wk (eBase + eOff) 0 wMj _ ulookup_ctrl_idx
          (fun m _ => by unfold ulookup_ctrl_idx ulookup_address_idx; omega),
        copyWindowAt_frame wMj (yBase + jOff) 0 0 f ulookup_ctrl_idx
          (fun m _ => by unfold ulookup_ctrl_idx ulookup_address_idx; omega)]
    exact hwc_ws.1
  have hcw_and : ∀ k, k < w → cw (ulookup_and_idx k) = false := fun k hk => by
    rw [hcw, copyWindowAt_frame wk (eBase + eOff) 0 wMj _ (ulookup_and_idx k)
          (fun m _ => by unfold ulookup_and_idx ulookup_address_idx; omega),
        copyWindowAt_frame wMj (yBase + jOff) 0 0 f (ulookup_and_idx k)
          (fun m _ => by unfold ulookup_and_idx ulookup_address_idx; omega)]
    exact hwc_ws.2 k hk
  have hcw_word : ∀ j, j < bits → cw (addendIdx q_start j) = false := fun j hj => by
    rw [hcw, copyWindowAt_frame wk (eBase + eOff) 0 wMj _ (addendIdx q_start j)
          (fun m _ => by unfold ulookup_address_idx addendIdx; omega),
        copyWindowAt_frame wMj (yBase + jOff) 0 0 f (addendIdx q_start j)
          (fun m _ => by unfold ulookup_address_idx addendIdx; omega)]
    exact hwc_word j hj
  -- the address value the copies loaded (reconstructed from cw's address bits)
  set v : Nat := funbool_to_nat w (fun m => cw (ulookup_address_idx (w - 1 - m))) with hv
  have hcw_addr : ∀ k, k < w → cw (ulookup_address_idx k) = v.testBit k := fun k hk => by
    rw [hv, funbool_to_nat_testBit w _ k hk]; congr 2; omega
  -- assemble a CleanUnaryLookupInput at address v on the copy-in state cw
  have hclean : CleanUnaryLookupInput w bits q_start T v cw :=
    { hctrl := hcw_ctrl, haddr := hcw_addr, hand := hcw_and, hword := hcw_word
      ha := funbool_to_nat_lt _ _ }
  -- R4.2 crux: the twin lookup-add's net word-map = the measured clearWord ∘ … (word |0⟩)
  have hmid := EHWindowStepMeasuredUnaryTwinConj.measuredUnary_middle_eq_bennettRev
    w bits q_start T v cw hwEM hqlo hclean
  -- the twin STEP's output at the word wire = its lookup-add output, then framed by copyExp/copyMul
  intro j hj
  show Gate.applyNat (copyWindowAt wMj (yBase + jOff) 0 0)
      (Gate.applyNat (copyWindowAt wk (eBase + eOff) 0 wMj)
        (Gate.applyNat (babbushLookupAddBennettRev w bits q_start T) cw)) (addendIdx q_start j) = false
  -- the two copy-backs frame the word (odd address wires only)
  rw [copyWindowAt_frame wMj (yBase + jOff) 0 0 _ (addendIdx q_start j)
        (fun m _ => by unfold ulookup_address_idx addendIdx; omega),
      copyWindowAt_frame wk (eBase + eOff) 0 wMj _ (addendIdx q_start j)
        (fun m _ => by unfold ulookup_address_idx addendIdx; omega)]
  -- rewrite the twin lookup-add output at the word wire by the crux (word cleared)
  rw [← hmid]
  exact EHWindowStepMeasuredUnary.clearWord_word_false (addendIdx q_start) bits
    (fun x y _ _ h => by unfold addendIdx at h; omega) _ j hj

/-! ## §2. D3 — the ADDRESS-AGNOSTIC measured-unary STEP channel.

Same conclusion form and same twin (`stepBennettRev`) as `stepGrayBennett_channel`,
but needing only per-branch `WorkspaceCleanW` (ctrl + AND-ladder + word clean, address
agnostic).  Proof MIRRORS `stepGrayBennett_channel` VERBATIM, except the middle fires
R4.2's D2 `measuredLookupAddUnary_channel_twinConj` (in place of
`babbushLookupAddCohBennett_channel`) — both conclude conj by
`babbushLookupAddBennettRev`, so the surrounding copy-push +
`conj_eq_pushed_superposition (stepBennettRev …)` scaffolding is IDENTICAL.

The one extra step vs `stepGrayBennett_channel`: D2's per-branch
`CleanUnaryLookupInput` needs the copy-in WORD-clean too (`hcw_word`), supplied from
`WorkspaceCleanW`'s word-clean (the copies frame the word). -/

/-- **★ D3 — the address-agnostic measured-unary window-step channel ★** (the SAME
    twin `stepBennettRev` as `stepGrayBennett_channel`, on per-branch
    `WorkspaceCleanW`). -/
theorem expWindowStepOfAtMulMeasuredUnary_channel_workspaceCleanW
    {dim : Nat} {ι : Type*}
    (wEmax wMmax wk wMj bits q_start w1 w2 yBase eBase eOff jOff : Nat) (T : Nat → Nat)
    (s : Finset ι) (α : ι → ℂ) (e : ι → Nat → Bool)
    (hn : 0 < w1 + w2) (hEMeq : wEmax + wMmax = w1 + w2)
    (hq : 2 * (w1 + w2) < q_start) (hdim : q_start + 2 * bits + 1 ≤ dim)
    (hwsum : wMj + wk ≤ wEmax + wMmax)
    (hwt_copyMul : Gate.WellTyped dim (copyWindowAt wMj (yBase + jOff) 0 0))
    (hwt_copyExp : Gate.WellTyped dim (copyWindowAt wk (eBase + eOff) 0 wMj))
    (hwc : ∀ i ∈ s, WorkspaceCleanW wEmax wMmax bits q_start (e i)) :
    c_eval (expWindowStepOfAtMulMeasuredUnary dim wEmax wMmax wk wMj bits q_start w1 w2
        yBase eBase eOff jOff T)
        ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
      = uc_eval (Gate.toUCom dim (stepBennettRev wEmax wMmax wk wMj bits q_start yBase eBase eOff jOff T))
          * ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
          * (uc_eval (Gate.toUCom dim (stepBennettRev wEmax wMmax wk wMj bits q_start yBase eBase eOff jOff T)))ᴴ := by
  -- work at the read width `wEmax + wMmax` (= `w1 + w2` by `hEMeq`)
  have hWn : 0 < wEmax + wMmax := by rw [hEMeq]; exact hn
  have hWq : 2 * (wEmax + wMmax) < q_start := by rw [hEMeq]; exact hq
  -- ════ well-typedness of the Bennett reversible lookup-add + the twin step (verbatim from L2) ════
  have hpos_lt : ∀ j, j < bits → addendIdx q_start j < dim := fun j _ => by unfold addendIdx; omega
  have hpos_high : ∀ j, j < bits → 2 * (wEmax + wMmax) < addendIdx q_start j := fun j _ => by
    unfold addendIdx; omega
  have hwt_lookupRev : Gate.WellTyped dim (babbushLookupAddBennettRev (wEmax + wMmax) bits q_start T) := by
    have hwt_readRev : Gate.WellTyped dim (babbushReadInPlaceRev (wEmax + wMmax) (addendIdx q_start) bits T) :=
      babbushReadInPlaceRev_wellTyped (wEmax + wMmax) bits (addendIdx q_start) T dim hWn (by omega)
        (fun j hj => ⟨hpos_lt j hj, hpos_high j hj⟩)
    exact ⟨⟨hwt_readRev, cuccaro_n_bit_adder_full_wellTyped bits q_start dim (by omega)⟩, hwt_readRev⟩
  have hwt_step : Gate.WellTyped dim (stepBennettRev wEmax wMmax wk wMj bits q_start yBase eBase eOff jOff T) :=
    ⟨⟨⟨⟨hwt_copyMul, hwt_copyExp⟩, hwt_lookupRev⟩, hwt_copyExp⟩, hwt_copyMul⟩
  -- ════ the two post-copy families ════
  set cw1 : ι → Nat → Bool := fun i => Gate.applyNat (copyWindowAt wMj (yBase + jOff) 0 0) (e i)
    with hcw1
  set cw : ι → Nat → Bool := fun i => Gate.applyNat (copyWindowAt wk (eBase + eOff) 0 wMj) (cw1 i)
    with hcw
  -- window value per branch, reconstructed from the loaded address bits (no encoding needed)
  set v : ι → Nat := fun i => funbool_to_nat (wEmax + wMmax)
    (fun m => cw i (ulookup_address_idx (wEmax + wMmax - 1 - m))) with hv
  -- copies frame ctrl (0), the AND-ladder (even) and the WORD (addend); write only address (odd)
  have hcw_ctrl : ∀ i ∈ s, cw i ulookup_ctrl_idx = true := fun i hi => by
    simp only [hcw, hcw1]
    rw [copyWindowAt_frame wk (eBase + eOff) 0 wMj _ ulookup_ctrl_idx
          (fun m _ => by unfold ulookup_ctrl_idx ulookup_address_idx; omega),
        copyWindowAt_frame wMj (yBase + jOff) 0 0 (e i) ulookup_ctrl_idx
          (fun m _ => by unfold ulookup_ctrl_idx ulookup_address_idx; omega)]
    exact (hwc i hi).1.1
  have hcw_and : ∀ i ∈ s, ∀ k, k < wEmax + wMmax → cw i (ulookup_and_idx k) = false := fun i hi k hk => by
    simp only [hcw, hcw1]
    rw [copyWindowAt_frame wk (eBase + eOff) 0 wMj _ (ulookup_and_idx k)
          (fun m _ => by unfold ulookup_and_idx ulookup_address_idx; omega),
        copyWindowAt_frame wMj (yBase + jOff) 0 0 (e i) (ulookup_and_idx k)
          (fun m _ => by unfold ulookup_and_idx ulookup_address_idx; omega)]
    exact (hwc i hi).1.2 k hk
  have hcw_word : ∀ i ∈ s, ∀ j, j < bits → cw i (addendIdx q_start j) = false := fun i hi j hj => by
    simp only [hcw, hcw1]
    rw [copyWindowAt_frame wk (eBase + eOff) 0 wMj _ (addendIdx q_start j)
          (fun m _ => by unfold ulookup_address_idx addendIdx; omega),
        copyWindowAt_frame wMj (yBase + jOff) 0 0 (e i) (addendIdx q_start j)
          (fun m _ => by unfold ulookup_address_idx addendIdx; omega)]
    exact (hwc i hi).2 j hj
  have hcw_addr : ∀ i ∈ s, ∀ k, k < wEmax + wMmax → cw i (ulookup_address_idx k) = (v i).testBit k :=
    fun i hi k hk => by
      simp only [hv]
      rw [funbool_to_nat_testBit (wEmax + wMmax) _ k hk]
      congr 2
      omega
  -- per-branch CleanUnaryLookupInput on the copy-in family (the guard D2 consumes)
  have hclean_mid : ∀ i ∈ s, CleanUnaryLookupInput (wEmax + wMmax) bits q_start T (v i) (cw i) := fun i hi =>
    { hctrl := hcw_ctrl i hi, haddr := hcw_addr i hi, hand := hcw_and i hi
      hword := hcw_word i hi, ha := funbool_to_nat_lt _ _ }
  -- convert the clean guard to the `w1 + w2` read width (= `wEmax + wMmax`) for D2
  have hclean_mid' : ∀ i ∈ s, CleanUnaryLookupInput (w1 + w2) bits q_start T (v i) (cw i) := by
    rw [← hEMeq]; exact hclean_mid
  -- ════ per-block fold equalities ════
  have f1 : ∀ i, Gate.applyNat (copyWindowAt wMj (yBase + jOff) 0 0) (e i) = cw1 i := fun _ => rfl
  have f2 : ∀ i, Gate.applyNat (copyWindowAt wk (eBase + eOff) 0 wMj) (cw1 i) = cw i := fun _ => rfl
  -- ════ THE FOLD ════
  unfold expWindowStepOfAtMulMeasuredUnary
  simp only [c_eval_useq]
  -- copyMul (in)
  rw [embedU_gate_on_superposition (copyWindowAt wMj (yBase + jOff) 0 0) hwt_copyMul s α e]
  simp only [f1]
  -- copyExp (in)
  rw [embedU_gate_on_superposition (copyWindowAt wk (eBase + eOff) 0 wMj) hwt_copyExp s α cw1]
  simp only [f2]
  -- the SELF-CLEAN measured lookup-add — R4.2's D2 twin-conjugation channel (conj by twin).
  -- the unfolded middle reads `measuredLookupAddUnary (wEmax + wMmax) w1 w2 …`; convert its
  -- read-width arg to `w1 + w2` (defeq via `hEMeq`) so D2's object matches, fire D2, convert back.
  rw [hEMeq]
  rw [measuredLookupAddUnary_channel_twinConj w1 w2 bits q_start T s α cw v hn hq hdim hclean_mid']
  rw [← hEMeq]
  rw [conj_eq_pushed_superposition (babbushLookupAddBennettRev (wEmax + wMmax) bits q_start T)
        hwt_lookupRev s α cw]
  -- copyExp (out)
  rw [embedU_gate_on_superposition (copyWindowAt wk (eBase + eOff) 0 wMj) hwt_copyExp s α
        (fun i => Gate.applyNat (babbushLookupAddBennettRev (wEmax + wMmax) bits q_start T) (cw i))]
  -- copyMul (out)
  rw [embedU_gate_on_superposition (copyWindowAt wMj (yBase + jOff) 0 0) hwt_copyMul s α
        (fun i => Gate.applyNat (copyWindowAt wk (eBase + eOff) 0 wMj)
          (Gate.applyNat (babbushLookupAddBennettRev (wEmax + wMmax) bits q_start T) (cw i)))]
  -- ════ REPACKAGE the RHS twin conjugation as the pushed superposition ════
  rw [conj_eq_pushed_superposition (stepBennettRev wEmax wMmax wk wMj bits q_start yBase eBase eOff jOff T)
        hwt_step s α e]
  -- both sides `(∑ α • |X i⟩)(…)ᴴ`; match per-branch images (Gate.applyNat, cw defeq)
  refine congrArg (fun M => M * Mᴴ) (Finset.sum_congr rfl (fun i _ => ?_))
  congr 1

/-! ## §3. D4 — the measured-unary window pass (byte-mirror of `passGrayBennett`). -/

/-- **★ D4 — the measured-unary window pass** (a `BaseCom`): a left fold of
    `expWindowStepOfAtMulMeasuredUnary` over the window count.  Byte-mirror of
    `passGrayBennett`, with the step swapped for the count-optimal measured-unary
    step.  The read-width split `(w1, w2)` is GLOBAL (`wEmax+wMmax = w1+w2`). -/
def passMeasuredUnary (dim wEmax wMmax wk bits q_start w1 w2 yBase eBase eOff numWin : Nat)
    (Tfam : Nat → Nat → Nat) : BaseCom dim :=
  (List.range numWin).foldl
    (fun G j => Com.useq G (expWindowStepOfAtMulMeasuredUnary dim wEmax wMmax wk
      (mulWidths bits wMmax j) bits q_start w1 w2 yBase eBase eOff
      (prefixW (mulWidths bits wMmax) j) (Tfam j)))
    (Com.embedU (Gate.toUCom dim Gate.I))

/-! ## §4. D5 — the pass-fold channel. -/

/-- The twin pass preserves `WorkspaceCleanW` (fold of D2 `stepBennettRev_preserves_workspaceW`). -/
theorem passBennettRev_preserves_workspaceW (wEmax wMmax wk bits q_start yBase eBase eOff numWin : Nat)
    (Tfam : Nat → Nat → Nat) (hwEM : 0 < wEmax + wMmax) (hqlo : 2 * (wEmax + wMmax) < q_start)
    (hwsum : ∀ j, j < numWin → mulWidths bits wMmax j + wk ≤ wEmax + wMmax) :
    ∀ (n : Nat), n ≤ numWin → ∀ (f : Nat → Bool), WorkspaceCleanW wEmax wMmax bits q_start f →
      WorkspaceCleanW wEmax wMmax bits q_start
        (Gate.applyNat (passBennettRev wEmax wMmax wk bits q_start yBase eBase eOff n Tfam) f) := by
  intro n
  induction n with
  | zero => intro _ f hwc; exact hwc
  | succ n ih =>
    intro hn f hwc
    simp only [passBennettRev, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Gate.applyNat_seq]
    exact stepBennettRev_preserves_workspaceW wEmax wMmax wk (mulWidths bits wMmax n) bits q_start
      yBase eBase eOff (prefixW (mulWidths bits wMmax) n) (Tfam n) hwEM hqlo (hwsum n (by omega)) _
      (ih (by omega) f hwc)

/-- **★ D5 — the measured-unary window-pass channel ★.**  On an encoded superposition
    whose every branch is `WorkspaceCleanW`, the measured-unary pass's density channel
    EQUALS the reversible twin `passBennettRev`'s unitary conjugation — coefficients
    and ALL coherences intact.  Fold induction MIRRORING `passGrayBennett_channel`:
    each step fires D3 on the `WorkspaceCleanW` intermediate (preserved by D5's
    `passBennettRev_preserves_workspaceW`), composed via `conj_eq_pushed_superposition`.
    The twin pass `passBennettRev` is the SAME twin as the Bennett fold. -/
theorem passMeasuredUnary_channel
    {dim : Nat} {ι : Type*}
    (wEmax wMmax wk bits q_start w1 w2 yBase eBase eOff numWin : Nat) (Tfam : Nat → Nat → Nat)
    (s : Finset ι) (α : ι → ℂ) (e : ι → Nat → Bool)
    (hn : 0 < w1 + w2) (hEMeq : wEmax + wMmax = w1 + w2)
    (hq : 2 * (w1 + w2) < q_start) (hdim : q_start + 2 * bits + 1 ≤ dim)
    (hwt_step : ∀ j, j < numWin → Gate.WellTyped dim (stepBennettRev wEmax wMmax wk
      (mulWidths bits wMmax j) bits q_start yBase eBase eOff (prefixW (mulWidths bits wMmax) j)
      (Tfam j)))
    (hwt_copyMul : ∀ j, j < numWin → Gate.WellTyped dim
      (copyWindowAt (mulWidths bits wMmax j) (yBase + prefixW (mulWidths bits wMmax) j) 0 0))
    (hwt_copyExp : ∀ j, j < numWin → Gate.WellTyped dim
      (copyWindowAt wk (eBase + eOff) 0 (mulWidths bits wMmax j)))
    (hwsum : ∀ j, j < numWin → mulWidths bits wMmax j + wk ≤ wEmax + wMmax)
    (hwc : ∀ i ∈ s, WorkspaceCleanW wEmax wMmax bits q_start (e i)) :
    ∀ n, n ≤ numWin →
      c_eval (passMeasuredUnary dim wEmax wMmax wk bits q_start w1 w2 yBase eBase eOff n Tfam)
          ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
        = uc_eval (Gate.toUCom dim (passBennettRev wEmax wMmax wk bits q_start yBase eBase eOff n Tfam))
            * ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
            * (uc_eval (Gate.toUCom dim (passBennettRev wEmax wMmax wk bits q_start yBase eBase eOff n Tfam)))ᴴ := by
  have hWn : 0 < wEmax + wMmax := by rw [hEMeq]; exact hn
  have hWq : 2 * (wEmax + wMmax) < q_start := by rw [hEMeq]; exact hq
  intro n
  induction n with
  | zero =>
    intro _
    simp only [passMeasuredUnary, passBennettRev, List.range_zero, List.foldl_nil, c_eval_embedU]
  | succ n ih =>
    intro hn'
    have hn'' : n ≤ numWin := by omega
    have hsplit_m : passMeasuredUnary dim wEmax wMmax wk bits q_start w1 w2 yBase eBase eOff (n + 1) Tfam
        = Com.useq (passMeasuredUnary dim wEmax wMmax wk bits q_start w1 w2 yBase eBase eOff n Tfam)
            (expWindowStepOfAtMulMeasuredUnary dim wEmax wMmax wk (mulWidths bits wMmax n) bits q_start
              w1 w2 yBase eBase eOff (prefixW (mulWidths bits wMmax) n) (Tfam n)) := by
      unfold passMeasuredUnary
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hsplit_u : passBennettRev wEmax wMmax wk bits q_start yBase eBase eOff (n + 1) Tfam
        = Gate.seq (passBennettRev wEmax wMmax wk bits q_start yBase eBase eOff n Tfam)
            (stepBennettRev wEmax wMmax wk (mulWidths bits wMmax n) bits q_start yBase eBase eOff
              (prefixW (mulWidths bits wMmax) n) (Tfam n)) := by
      unfold passBennettRev
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hsplit_m, c_eval_useq, ih hn'']
    have hwt_fold : Gate.WellTyped dim
        (passBennettRev wEmax wMmax wk bits q_start yBase eBase eOff n Tfam) :=
      passBennettRev_wellTyped dim wEmax wMmax wk bits q_start yBase eBase eOff numWin Tfam
        (by omega) hwt_step n hn''
    -- the IH conjugation, repackaged as the pushed superposition over the evolved family
    rw [conj_eq_pushed_superposition (passBennettRev wEmax wMmax wk bits q_start yBase eBase eOff n Tfam)
          hwt_fold s α e]
    set gn : ι → Nat → Bool :=
      fun i => Gate.applyNat (passBennettRev wEmax wMmax wk bits q_start yBase eBase eOff n Tfam) (e i)
      with hgn
    have hgn_wc : ∀ i ∈ s, WorkspaceCleanW wEmax wMmax bits q_start (gn i) := fun i hi =>
      passBennettRev_preserves_workspaceW wEmax wMmax wk bits q_start yBase eBase eOff numWin Tfam
        hWn hWq hwsum n hn'' (e i) (hwc i hi)
    -- fire D3 on the evolved WorkspaceCleanW superposition
    rw [expWindowStepOfAtMulMeasuredUnary_channel_workspaceCleanW wEmax wMmax wk
          (mulWidths bits wMmax n) bits q_start w1 w2 yBase eBase eOff (prefixW (mulWidths bits wMmax) n)
          (Tfam n) s α gn hn hEMeq hq hdim (hwsum n (by omega)) (hwt_copyMul n (by omega))
          (hwt_copyExp n (by omega)) hgn_wc,
        hsplit_u,
        conj_eq_pushed_superposition (stepBennettRev wEmax wMmax wk (mulWidths bits wMmax n) bits
          q_start yBase eBase eOff (prefixW (mulWidths bits wMmax) n) (Tfam n)) (hwt_step n (by omega)) s α gn,
        conj_eq_pushed_superposition (Gate.seq
          (passBennettRev wEmax wMmax wk bits q_start yBase eBase eOff n Tfam)
          (stepBennettRev wEmax wMmax wk (mulWidths bits wMmax n) bits q_start yBase eBase eOff
            (prefixW (mulWidths bits wMmax) n) (Tfam n))) ⟨hwt_fold, hwt_step n (by omega)⟩ s α e]
    -- both sides `(∑ α • |X i⟩)(…)ᴴ`; per-branch images match (Gate.applyNat_seq, gn defeq)
    refine congrArg (fun M => M * Mᴴ) (Finset.sum_congr rfl (fun i _ => ?_))
    congr 1

/-! ## §5. D6 — the reduced-pass channel (concrete cuccaro layout + `expTableModNMul`, generic Tfam). -/

/-- **★ D6 — the measured-unary reduced-pass channel, generic in the table.**  For ANY
    per-window table family `Tfam`, the measured-unary pass at the concrete cuccaro
    layout = the twin conjugation by `passBennettRev` (the SAME twin as
    `reducedPassBennett_channel`), with the per-window `hwt_step` discharged
    unconditionally by `stepBennettRev_cuccaro_wellTyped` (table-independent).  A
    direct instantiation of D5 (`passMeasuredUnary_channel`).  Mirror of
    `reducedPassBennett_channel`, with `w1/w2` = `wEmax/wMmax` (so `hEMeq` is `rfl`). -/
theorem reducedPassMeasuredUnary_channel
    {dim : Nat} {ι : Type*} (wEmax wMmax bits Le : Nat) (w : Nat → Nat) (k : Nat)
    (Tfam : Nat → Nat → Nat) (s : Finset ι) (α : ι → ℂ) (e : ι → Nat → Bool)
    (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits) (hwk : w k ≤ wEmax)
    (hkfit : prefixW w k + w k ≤ Le) (hwMmax : 0 < wMmax)
    (hdim : 1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits + Le ≤ dim)
    (hwc : ∀ i ∈ s, WorkspaceCleanW wEmax wMmax bits (1 + 2 * (wEmax + wMmax)) (e i)) :
    c_eval (passMeasuredUnary dim wEmax wMmax (w k) bits (1 + 2 * (wEmax + wMmax)) wEmax wMmax
        (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
        (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k)
        (mulNumWin bits wMmax) Tfam)
        ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
      = uc_eval (Gate.toUCom dim (passBennettRev wEmax wMmax (w k) bits (1 + 2 * (wEmax + wMmax))
            (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
            (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k)
            (mulNumWin bits wMmax) Tfam))
          * ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
          * (uc_eval (Gate.toUCom dim (passBennettRev wEmax wMmax (w k) bits (1 + 2 * (wEmax + wMmax))
              (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
              (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k)
              (mulNumWin bits wMmax) Tfam)))ᴴ := by
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  -- the per-window twin-step well-typedness (table-independent, discharges D5's hwt_step)
  have hwt_step : ∀ j, j < mulNumWin bits wMmax → Gate.WellTyped dim (stepBennettRev wEmax wMmax
      (w k) (mulWidths bits wMmax j) bits (1 + 2 * (wEmax + wMmax))
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k)
      (prefixW (mulWidths bits wMmax) j) (Tfam j)) :=
    fun j hj => stepBennettRev_cuccaro_wellTyped wEmax wMmax bits Le w (Tfam j) k j dim
      hwEM hb1 hwk hkfit hwMmax hj hdim
  -- the per-window copies' well-typedness (extracted from the twin-step well-typedness)
  have hwt_copyMul : ∀ j, j < mulNumWin bits wMmax → Gate.WellTyped dim
      (copyWindowAt (mulWidths bits wMmax j)
        ((1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits) + prefixW (mulWidths bits wMmax) j) 0 0) :=
    fun j hj => (hwt_step j hj).1.1.1.1
  have hwt_copyExp : ∀ j, j < mulNumWin bits wMmax → Gate.WellTyped dim
      (copyWindowAt (w k) ((1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) + prefixW w k) 0
        (mulWidths bits wMmax j)) :=
    fun j hj => (hwt_step j hj).1.1.1.2
  -- each window width `≤ wMmax`, and `w k ≤ wEmax`, so their sum fits the read width
  have hwsum : ∀ j, j < mulNumWin bits wMmax → mulWidths bits wMmax j + w k ≤ wEmax + wMmax :=
    fun j hj => by
      have := (widthsOf_pos_le bits wMmax hwMmax j hj).2
      simp only [mulWidths] at this ⊢; omega
  exact passMeasuredUnary_channel wEmax wMmax (w k) bits (1 + 2 * (wEmax + wMmax)) wEmax wMmax
    (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
    (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) (mulNumWin bits wMmax)
    Tfam s α e hwEM rfl (by omega) (by omega) hwt_step hwt_copyMul hwt_copyExp hwsum hwc
    (mulNumWin bits wMmax) (le_refl _)

/-! ## §5b. D7 — `accYSwap` preserves `WorkspaceCleanW` (the WORD half added). -/

/-- **★ D7 — `accYSwap` preserves `WorkspaceCleanW`.**  The `WorkspaceClean` half is exactly
    `accYSwap_preserves_workspace`; the WORD half is new: the addend/word wire
    `addendIdx (1+2(wEmax+wMmax)) j = (1+2w)+2j+2` (even offset) is neither an `augendIdx (1+2w) i`
    (`= (1+2w)+2i+1`, odd offset) nor a y-wire `(1+2w)+span+i = (1+2w)+2*bits+1+i`, so `accYSwap`
    FRAMES it (`accYSwap_apply`'s frame `hfr`, the disjointness discharged by parity/omega). -/
theorem accYSwap_preserves_workspaceW (wEmax wMmax bits : Nat) (g : Nat → Bool)
    (hwc : WorkspaceCleanW wEmax wMmax bits (1 + 2 * (wEmax + wMmax)) g) :
    WorkspaceCleanW wEmax wMmax bits (1 + 2 * (wEmax + wMmax))
      (Gate.applyNat (accYSwap cuccaroAdder (wEmax + wMmax) bits) g) := by
  obtain ⟨hwc_ws, hwc_word⟩ := hwc
  refine ⟨accYSwap_preserves_workspace wEmax wMmax bits g hwc_ws, fun j hj => ?_⟩
  have haug : ∀ i, cuccaroAdder.augendIdx (1 + 2 * (wEmax + wMmax)) i
      = 1 + 2 * (wEmax + wMmax) + 2 * i + 1 := fun i => rfl
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  obtain ⟨_, _, hfr⟩ := accYSwap_apply cuccaroAdder (wEmax + wMmax) bits g
    (fun i j _ _ h => cuccaroAdder_augendIdx_inj (1 + 2 * (wEmax + wMmax)) i j h)
  rw [hfr (addendIdx (1 + 2 * (wEmax + wMmax)) j)
        (fun i _ => ⟨by rw [haug i]; simp only [addendIdx]; omega,
          by rw [hspan]; simp only [addendIdx]; omega⟩)]
  exact hwc_word j hj

/-! ## §5c. D8/D9 — the measured-unary in-place window (fwd ; accYSwap ; inv), channel. -/

/-- **★ D8 — the measured-unary in-place window** (a `BaseCom`): forward reduced measured-unary pass ;
    `accYSwap` (unitary) ; inverse reduced measured-unary pass (at `expTableInvModNMul`).  Byte-mirror
    of `ehWindowInPlaceReducedAtMul_GrayBennett` with `passGrayBennett → passMeasuredUnary`
    (`w1/w2 := wEmax/wMmax`). -/
def ehWindowInPlaceReducedAtMulMeasuredUnary (dim wEmax wMmax bits g_k g_kinv N : Nat)
    (w : Nat → Nat) (k : Nat) : BaseCom dim :=
  Com.useq (Com.useq
    (passMeasuredUnary dim wEmax wMmax (w k) bits (1 + 2 * (wEmax + wMmax)) wEmax wMmax
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) (mulNumWin bits wMmax)
      (fun j => expTableModNMul g_k N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) (w k)))
    (Com.embedU (Gate.toUCom dim (accYSwap cuccaroAdder (wEmax + wMmax) bits))))
    (passMeasuredUnary dim wEmax wMmax (w k) bits (1 + 2 * (wEmax + wMmax)) wEmax wMmax
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) (mulNumWin bits wMmax)
      (fun j => expTableInvModNMul g_kinv N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) (w k)))

/-- **★ D9 — the measured-unary in-place window channel ★.**  On a `WorkspaceCleanW` superposition,
    the measured in-place window's density channel EQUALS the reversible twin
    `ehWindowInPlaceReducedAtMul_BennettRev`'s conjugation (the SAME twin as
    `ehWindowInPlaceReducedAtMul_GrayBennett_channel`).  Proof MIRRORS that Bennett L5 theorem: D6
    collapses the forward pass, `accYSwap` pushes through as a unitary, D6 collapses the inverse pass —
    its `WorkspaceCleanW` precondition carried through by `passBennettRev_preserves_workspaceW`
    (forward) then `accYSwap_preserves_workspaceW` (the swap).  The well-typedness sub-proofs are
    byte-identical to the Bennett L5 proof. -/
theorem ehWindowInPlaceReducedAtMulMeasuredUnary_channel
    {dim : Nat} {ι : Type*}
    (wEmax wMmax bits Le g_k g_kinv N : Nat) (w : Nat → Nat) (k : Nat)
    (s : Finset ι) (α : ι → ℂ) (e : ι → Nat → Bool)
    (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits) (hwk : w k ≤ wEmax)
    (hkfit : prefixW w k + w k ≤ Le) (hwMmax : 0 < wMmax)
    (hdim : 1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits + Le ≤ dim)
    (hwc : ∀ i ∈ s, WorkspaceCleanW wEmax wMmax bits (1 + 2 * (wEmax + wMmax)) (e i)) :
    c_eval (ehWindowInPlaceReducedAtMulMeasuredUnary dim wEmax wMmax bits g_k g_kinv N w k)
        ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
      = uc_eval (Gate.toUCom dim (ehWindowInPlaceReducedAtMul_BennettRev wEmax wMmax bits g_k g_kinv N w k))
          * ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
          * (uc_eval (Gate.toUCom dim (ehWindowInPlaceReducedAtMul_BennettRev wEmax wMmax bits g_k g_kinv N w k)))ᴴ := by
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  -- the two twin passes' well-typedness (byte-identical to Bennett L5)
  have hwt_step_fwd : ∀ j, j < mulNumWin bits wMmax → Gate.WellTyped dim (stepBennettRev wEmax wMmax
      (w k) ((mulWidths bits wMmax) j) bits (1 + 2 * (wEmax + wMmax))
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k)
      (prefixW (mulWidths bits wMmax) j)
      (expTableModNMul g_k N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) (w k))) :=
    fun j hj => stepBennettRev_cuccaro_wellTyped wEmax wMmax bits Le w
      (expTableModNMul g_k N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) (w k))
      k j dim hwEM hb1 hwk hkfit hwMmax hj hdim
  have hwt_step_inv : ∀ j, j < mulNumWin bits wMmax → Gate.WellTyped dim (stepBennettRev wEmax wMmax
      (w k) ((mulWidths bits wMmax) j) bits (1 + 2 * (wEmax + wMmax))
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k)
      (prefixW (mulWidths bits wMmax) j)
      (expTableInvModNMul g_kinv N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) (w k))) :=
    fun j hj => stepBennettRev_cuccaro_wellTyped wEmax wMmax bits Le w
      (expTableInvModNMul g_kinv N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) (w k))
      k j dim hwEM hb1 hwk hkfit hwMmax hj hdim
  have hwt_fwd : Gate.WellTyped dim (passBennettRev wEmax wMmax (w k) bits (1 + 2 * (wEmax + wMmax))
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) (mulNumWin bits wMmax)
      (fun j => expTableModNMul g_k N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) (w k))) :=
    passBennettRev_wellTyped dim wEmax wMmax (w k) bits (1 + 2 * (wEmax + wMmax))
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) (mulNumWin bits wMmax)
      _ (by omega) hwt_step_fwd (mulNumWin bits wMmax) (le_refl _)
  have hwt_swap : Gate.WellTyped dim (accYSwap cuccaroAdder (wEmax + wMmax) bits) :=
    accYSwap_cuccaro_wellTyped (wEmax + wMmax) bits dim (by omega)
  have hwt_inv : Gate.WellTyped dim (passBennettRev wEmax wMmax (w k) bits (1 + 2 * (wEmax + wMmax))
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) (mulNumWin bits wMmax)
      (fun j => expTableInvModNMul g_kinv N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) (w k))) :=
    passBennettRev_wellTyped dim wEmax wMmax (w k) bits (1 + 2 * (wEmax + wMmax))
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) (mulNumWin bits wMmax)
      _ (by omega) hwt_step_inv (mulNumWin bits wMmax) (le_refl _)
  have hwt_step : Gate.WellTyped dim (ehWindowInPlaceReducedAtMul_BennettRev wEmax wMmax bits g_k g_kinv N w k) :=
    ⟨⟨hwt_fwd, hwt_swap⟩, hwt_inv⟩
  -- intermediate families: after the forward pass, after the swap
  set g1 : ι → Nat → Bool := fun i => Gate.applyNat (passBennettRev wEmax wMmax (w k) bits
    (1 + 2 * (wEmax + wMmax)) (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
    (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) (mulNumWin bits wMmax)
    (fun j => expTableModNMul g_k N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) (w k))) (e i)
    with hg1
  set g2 : ι → Nat → Bool := fun i => Gate.applyNat (accYSwap cuccaroAdder (wEmax + wMmax) bits) (g1 i)
    with hg2
  have hg1_wc : ∀ i ∈ s, WorkspaceCleanW wEmax wMmax bits (1 + 2 * (wEmax + wMmax)) (g1 i) := fun i hi =>
    passBennettRev_preserves_workspaceW wEmax wMmax (w k) bits (1 + 2 * (wEmax + wMmax))
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) (mulNumWin bits wMmax) _
      (by omega) (by omega)
      (fun j hj => by
        have := (widthsOf_pos_le bits wMmax hwMmax j hj).2
        simp only [mulWidths] at this ⊢; omega)
      (mulNumWin bits wMmax) (le_refl _) (e i) (hwc i hi)
  have hg2_wc : ∀ i ∈ s, WorkspaceCleanW wEmax wMmax bits (1 + 2 * (wEmax + wMmax)) (g2 i) := fun i hi =>
    accYSwap_preserves_workspaceW wEmax wMmax bits (g1 i) (hg1_wc i hi)
  have f1 : ∀ i, Gate.applyNat (passBennettRev wEmax wMmax (w k) bits (1 + 2 * (wEmax + wMmax))
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) (mulNumWin bits wMmax)
      (fun j => expTableModNMul g_k N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) (w k))) (e i)
      = g1 i := fun _ => rfl
  have f2 : ∀ i, Gate.applyNat (accYSwap cuccaroAdder (wEmax + wMmax) bits) (g1 i) = g2 i := fun _ => rfl
  -- ════ THE FOLD ════
  unfold ehWindowInPlaceReducedAtMulMeasuredUnary
  simp only [c_eval_useq]
  -- forward pass (D6)
  rw [reducedPassMeasuredUnary_channel wEmax wMmax bits Le w k
        (fun j => expTableModNMul g_k N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) (w k))
        s α e hwEM hb1 hwk hkfit hwMmax hdim hwc,
      conj_eq_pushed_superposition (passBennettRev wEmax wMmax (w k) bits (1 + 2 * (wEmax + wMmax))
        (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
        (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) (mulNumWin bits wMmax)
        (fun j => expTableModNMul g_k N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) (w k)))
        hwt_fwd s α e]
  simp only [f1]
  -- accYSwap (unitary push)
  rw [embedU_gate_on_superposition (accYSwap cuccaroAdder (wEmax + wMmax) bits) hwt_swap s α g1]
  simp only [f2]
  -- inverse pass (WorkspaceCleanW carried through by the forward + swap preservation)
  rw [reducedPassMeasuredUnary_channel wEmax wMmax bits Le w k
        (fun j => expTableInvModNMul g_kinv N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) (w k))
        s α g2 hwEM hb1 hwk hkfit hwMmax hdim hg2_wc,
      conj_eq_pushed_superposition (passBennettRev wEmax wMmax (w k) bits (1 + 2 * (wEmax + wMmax))
        (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
        (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) (mulNumWin bits wMmax)
        (fun j => expTableInvModNMul g_kinv N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) (w k)))
        hwt_inv s α g2]
  -- ════ REPACKAGE the RHS twin conjugation ════
  rw [conj_eq_pushed_superposition (ehWindowInPlaceReducedAtMul_BennettRev wEmax wMmax bits g_k g_kinv N w k)
        hwt_step s α e]
  refine congrArg (fun M => M * Mᴴ) (Finset.sum_congr rfl (fun i _ => ?_))
  congr 1

/-! ## §5d. D10/D11 — the measured-unary rung-fold (fold of the in-place window), channel. -/

/-- **★ D10 — the measured-unary rung-fold** (a `BaseCom`): a left fold of the measured in-place
    window over the rungs.  Byte-mirror of `foldInPlaceGrayBennett`. -/
def foldInPlaceMeasuredUnary (dim wEmax wMmax bits N t : Nat) (w gSchedule ginvSchedule : ℕ → ℕ) :
    BaseCom dim :=
  (List.range t).foldl
    (fun G k => Com.useq G (ehWindowInPlaceReducedAtMulMeasuredUnary dim wEmax wMmax bits
      (gSchedule k) (ginvSchedule k) N w k))
    (Com.embedU (Gate.toUCom dim Gate.I))

/-- The twin in-place window preserves `WorkspaceCleanW` (`fwd ; swap ; inv`): each layer preserves
    (`passBennettRev_preserves_workspaceW`, `accYSwap_preserves_workspaceW`).  Mirror of
    `ehWindowInPlaceReducedAtMul_BennettRev_preserves_workspace` + the word half. -/
theorem ehWindowInPlaceReducedAtMul_BennettRev_preserves_workspaceW
    (wEmax wMmax bits g_k g_kinv N : Nat) (w : Nat → Nat) (k : Nat) (f : Nat → Bool)
    (hwEM : 0 < wEmax + wMmax) (hwMmax : 0 < wMmax) (hwk : w k ≤ wEmax)
    (hwc : WorkspaceCleanW wEmax wMmax bits (1 + 2 * (wEmax + wMmax)) f) :
    WorkspaceCleanW wEmax wMmax bits (1 + 2 * (wEmax + wMmax))
      (Gate.applyNat (ehWindowInPlaceReducedAtMul_BennettRev wEmax wMmax bits g_k g_kinv N w k) f) := by
  have hwsum : ∀ j, j < mulNumWin bits wMmax → mulWidths bits wMmax j + w k ≤ wEmax + wMmax :=
    fun j hj => by
      have := (widthsOf_pos_le bits wMmax hwMmax j hj).2
      simp only [mulWidths] at this ⊢; omega
  unfold ehWindowInPlaceReducedAtMul_BennettRev
  simp only [Gate.applyNat_seq]
  exact passBennettRev_preserves_workspaceW wEmax wMmax (w k) bits (1 + 2 * (wEmax + wMmax))
    (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
    (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) (mulNumWin bits wMmax) _
    (by omega) (by omega) hwsum (mulNumWin bits wMmax) (le_refl _) _
    (accYSwap_preserves_workspaceW wEmax wMmax bits _
      (passBennettRev_preserves_workspaceW wEmax wMmax (w k) bits (1 + 2 * (wEmax + wMmax))
        (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
        (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) (mulNumWin bits wMmax) _
        (by omega) (by omega) hwsum (mulNumWin bits wMmax) (le_refl _) f hwc))

/-- The twin rung-fold preserves `WorkspaceCleanW` (fold of the per-rung preservation). -/
theorem foldInPlaceBennettRev_preserves_workspaceW (wEmax wMmax bits N T : Nat)
    (w gSchedule ginvSchedule : ℕ → ℕ) (hwEM : 0 < wEmax + wMmax) (hwMmax : 0 < wMmax)
    (hwk : ∀ k, k < T → w k ≤ wEmax) :
    ∀ (n : Nat), n ≤ T → ∀ (f : Nat → Bool), WorkspaceCleanW wEmax wMmax bits (1 + 2 * (wEmax + wMmax)) f →
      WorkspaceCleanW wEmax wMmax bits (1 + 2 * (wEmax + wMmax))
        (Gate.applyNat (foldInPlaceBennettRev wEmax wMmax bits N n w gSchedule ginvSchedule) f) := by
  intro n
  induction n with
  | zero => intro _ f hwc; exact hwc
  | succ n ih =>
    intro hn f hwc
    simp only [foldInPlaceBennettRev, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil, Gate.applyNat_seq]
    exact ehWindowInPlaceReducedAtMul_BennettRev_preserves_workspaceW wEmax wMmax bits
      (gSchedule n) (ginvSchedule n) N w n _ hwEM hwMmax (hwk n (by omega)) (ih (by omega) f hwc)

/-- **★ D11 — the measured-unary rung-fold channel ★.**  On a `WorkspaceCleanW` superposition, the
    measured rung-fold's density channel EQUALS the reversible twin `foldInPlaceBennettRev`'s
    unitary conjugation (the SAME twin as `foldInPlaceGrayBennett_channel`).  Fold induction MIRRORING
    `foldInPlaceGrayBennett_channel`: each rung fires D9 on the `WorkspaceCleanW` intermediate
    (preserved by `foldInPlaceBennettRev_preserves_workspaceW`), composed via
    `conj_eq_pushed_superposition`. -/
theorem foldInPlaceMeasuredUnary_channel
    {dim : Nat} {ι : Type*}
    (wEmax wMmax bits Le N : Nat) (w gSchedule ginvSchedule : ℕ → ℕ) (T : Nat)
    (s : Finset ι) (α : ι → ℂ) (e : ι → Nat → Bool)
    (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits) (hwMmax : 0 < wMmax)
    (hdim : 1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits + Le ≤ dim)
    (hwk : ∀ k, k < T → w k ≤ wEmax) (hkfit : ∀ k, k < T → prefixW w k + w k ≤ Le)
    (hwc : ∀ i ∈ s, WorkspaceCleanW wEmax wMmax bits (1 + 2 * (wEmax + wMmax)) (e i)) :
    ∀ n, n ≤ T →
      c_eval (foldInPlaceMeasuredUnary dim wEmax wMmax bits N n w gSchedule ginvSchedule)
          ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
        = uc_eval (Gate.toUCom dim (foldInPlaceBennettRev wEmax wMmax bits N n w gSchedule ginvSchedule))
            * ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
            * (uc_eval (Gate.toUCom dim (foldInPlaceBennettRev wEmax wMmax bits N n w gSchedule ginvSchedule)))ᴴ := by
  intro n
  induction n with
  | zero =>
    intro _
    simp only [foldInPlaceMeasuredUnary, foldInPlaceBennettRev, List.range_zero, List.foldl_nil,
      c_eval_embedU]
  | succ n ih =>
    intro hn
    have hn' : n ≤ T := by omega
    have hsplit_m : foldInPlaceMeasuredUnary dim wEmax wMmax bits N (n + 1) w gSchedule ginvSchedule
        = Com.useq (foldInPlaceMeasuredUnary dim wEmax wMmax bits N n w gSchedule ginvSchedule)
            (ehWindowInPlaceReducedAtMulMeasuredUnary dim wEmax wMmax bits
              (gSchedule n) (ginvSchedule n) N w n) := by
      unfold foldInPlaceMeasuredUnary
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hsplit_u : foldInPlaceBennettRev wEmax wMmax bits N (n + 1) w gSchedule ginvSchedule
        = Gate.seq (foldInPlaceBennettRev wEmax wMmax bits N n w gSchedule ginvSchedule)
            (ehWindowInPlaceReducedAtMul_BennettRev wEmax wMmax bits
              (gSchedule n) (ginvSchedule n) N w n) := by
      unfold foldInPlaceBennettRev
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hsplit_m, c_eval_useq, ih hn']
    have hwt_fold : Gate.WellTyped dim
        (foldInPlaceBennettRev wEmax wMmax bits N n w gSchedule ginvSchedule) :=
      foldInPlaceBennettRev_wellTyped dim wEmax wMmax bits Le N w gSchedule ginvSchedule n
        hwEM hb1 hwMmax hdim (fun k hk => hwk k (by omega)) (fun k hk => hkfit k (by omega))
    rw [conj_eq_pushed_superposition
          (foldInPlaceBennettRev wEmax wMmax bits N n w gSchedule ginvSchedule) hwt_fold s α e]
    set gn : ι → Nat → Bool :=
      fun i => Gate.applyNat (foldInPlaceBennettRev wEmax wMmax bits N n w gSchedule ginvSchedule) (e i)
      with hgn
    have hgn_wc : ∀ i ∈ s, WorkspaceCleanW wEmax wMmax bits (1 + 2 * (wEmax + wMmax)) (gn i) := fun i hi =>
      foldInPlaceBennettRev_preserves_workspaceW wEmax wMmax bits N T w gSchedule ginvSchedule
        hwEM hwMmax hwk n hn' (e i) (hwc i hi)
    have hwt_rung : Gate.WellTyped dim (ehWindowInPlaceReducedAtMul_BennettRev wEmax wMmax bits
        (gSchedule n) (ginvSchedule n) N w n) :=
      ehWindowInPlaceReducedAtMul_BennettRev_wellTyped wEmax wMmax bits Le
        (gSchedule n) (ginvSchedule n) N w n dim hwEM hb1 (hwk n (by omega)) (hkfit n (by omega))
        hwMmax hdim
    rw [ehWindowInPlaceReducedAtMulMeasuredUnary_channel wEmax wMmax bits Le
          (gSchedule n) (ginvSchedule n) N w n s α gn hwEM hb1 (hwk n (by omega)) (hkfit n (by omega))
          hwMmax hdim hgn_wc,
        hsplit_u,
        conj_eq_pushed_superposition (ehWindowInPlaceReducedAtMul_BennettRev wEmax wMmax bits
          (gSchedule n) (ginvSchedule n) N w n) hwt_rung s α gn,
        conj_eq_pushed_superposition (Gate.seq
          (foldInPlaceBennettRev wEmax wMmax bits N n w gSchedule ginvSchedule)
          (ehWindowInPlaceReducedAtMul_BennettRev wEmax wMmax bits
            (gSchedule n) (ginvSchedule n) N w n)) ⟨hwt_fold, hwt_rung⟩ s α e]
    refine congrArg (fun M => M * Mᴴ) (Finset.sum_congr rfl (fun i _ => ?_))
    congr 1

/-! ## §5e. D12/D13 — THE HEADLINE: the two-base measured-unary EH oracle channel. -/

/-- **★ D12 — the measured two-base EH oracle** (a `BaseCom`): `foldInPlaceMeasuredUnary` at the
    concatenated width schedule + mixed base schedules over the `nY + nX` rungs.  Byte-mirror of
    `ehTwoBaseWindowedInPlaceReducedFoldAtMul_GrayBennett`. -/
def ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnary (dim wEmax wMmax bits N : Nat)
    (wY wX : ℕ → ℕ) (nX nY g ginv y_inv y_inv_inv : Nat) : BaseCom dim :=
  foldInPlaceMeasuredUnary dim wEmax wMmax bits N (nY + nX)
    (concatWidths wY wX nY)
    (mixedScheduleV g y_inv (concatWidths wY wX nY) nY)
    (mixedInvScheduleV ginv y_inv_inv (concatWidths wY wX nY) nY)

/-- **★ D13 — THE HEADLINE: the two-base measured-unary EH oracle channel ★.**  On a
    `WorkspaceCleanW` superposition, the full measured two-base EH oracle's density channel EQUALS the
    reversible twin `ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev`'s unitary conjugation —
    coefficients and ALL coherences intact.  This is the SAME two-base twin, with the SAME argument
    list, as `ehTwoBaseWindowedInPlaceReducedFoldAtMul_GrayBennett_channel`; the twin the pipeline +
    success capstone already consume.  A direct instantiation of D11 (`foldInPlaceMeasuredUnary_channel`)
    at `t := nY + nX` with the concatenated width schedule + mixed base schedules — mirror of
    `ehTwoBaseWindowedInPlaceReducedFoldAtMul_GrayBennett_channel` exactly. -/
theorem ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnary_channel
    {dim : Nat} {ι : Type*}
    (wEmax wMmax bits Le N : Nat) (wY wX : ℕ → ℕ) (nX nY g ginv y_inv y_inv_inv : Nat)
    (s : Finset ι) (α : ι → ℂ) (e : ι → Nat → Bool)
    (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits) (hwMmax : 0 < wMmax)
    (hdim : 1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits + Le ≤ dim)
    (hwk : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax)
    (hkfit : ∀ k, k < nY + nX → prefixW (concatWidths wY wX nY) k + concatWidths wY wX nY k ≤ Le)
    (hwc : ∀ i ∈ s, WorkspaceCleanW wEmax wMmax bits (1 + 2 * (wEmax + wMmax)) (e i)) :
    c_eval (ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnary dim wEmax wMmax bits N
        wY wX nX nY g ginv y_inv y_inv_inv)
        ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
      = uc_eval (Gate.toUCom dim (ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev wEmax wMmax bits N
            wY wX nX nY g ginv y_inv y_inv_inv))
          * ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
          * (uc_eval (Gate.toUCom dim (ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev wEmax wMmax
              bits N wY wX nX nY g ginv y_inv y_inv_inv)))ᴴ := by
  unfold ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnary
    ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev
  exact foldInPlaceMeasuredUnary_channel wEmax wMmax bits Le N (concatWidths wY wX nY)
    (mixedScheduleV g y_inv (concatWidths wY wX nY) nY)
    (mixedInvScheduleV ginv y_inv_inv (concatWidths wY wX nY) nY) (nY + nX)
    s α e hwEM hb1 hwMmax hdim hwk hkfit hwc (nY + nX) (le_refl _)

/-! ## §6. Non-vacuity — a concrete `WorkspaceCleanW` state. -/

/-- Non-vacuity of D1/D2/D3's word-clean workspace invariant (`WorkspaceCleanW`):
    the all-|0⟩-but-ctrl state (`wEmax = 1`, `wMmax = 0`, `bits = 1`, `q_start = 4`)
    has ctrl set, its AND-ladder clean, and its word register clean. -/
example :
    WorkspaceCleanW 1 0 1 4 (fun p => decide (p = ulookup_ctrl_idx)) := by
  refine ⟨⟨by simp, ?_⟩, ?_⟩
  · intro k hk; obtain rfl : k = 0 := by omega
    simp only [ulookup_and_idx, ulookup_ctrl_idx]; decide
  · intro j hj; obtain rfl : j = 0 := by omega
    simp only [addendIdx, ulookup_ctrl_idx]; decide

/-! ## §7. Kernel-cleanliness certificates. -/

#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryOracleChannel.stepBennettRev_preserves_workspaceW
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryOracleChannel.expWindowStepOfAtMulMeasuredUnary_channel_workspaceCleanW
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryOracleChannel.passBennettRev_preserves_workspaceW
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryOracleChannel.passMeasuredUnary_channel
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryOracleChannel.reducedPassMeasuredUnary_channel
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryOracleChannel.accYSwap_preserves_workspaceW
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryOracleChannel.ehWindowInPlaceReducedAtMulMeasuredUnary_channel
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryOracleChannel.ehWindowInPlaceReducedAtMul_BennettRev_preserves_workspaceW
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryOracleChannel.foldInPlaceBennettRev_preserves_workspaceW
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryOracleChannel.foldInPlaceMeasuredUnary_channel
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryOracleChannel.ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnary_channel

end -- noncomputable section

end FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryOracleChannel
