/-
  FormalRV.Audit.GidneyEkera2021.EHGrayBennettOracleChannel — the h_channel discharge, layer by layer.
  ════════════════════════════════════════════════════════════════════════════════════════════

  Density-lift of the GE2021 Gray oracle, mirroring its VALUE-correctness chain (EHGrayOracle.lean) at
  the density-CHANNEL level.  Each measured layer's channel = the reversible twin's unitary
  conjugation over the encoded superposition (coherences intact), built by folding
  `babbushLookupAddCohBennett_channel` (STEP 7.5, L1) up through the copy/pass/fold structure via
  `embedU_gate_on_superposition` / `conj_eq_pushed_superposition`.

  KEY SIMPLIFICATION (from the _Gray value chain): the channel equality needs ONLY the AND-ladder
  clean (`babbushReadInPlace_channel` is address-independent), and the address's window value is
  reconstructed per branch via `funbool_to_nat` — so NO window-encoding invariant (`ModNStepInv`
  analogue) is needed, only `WorkspaceClean` (ctrl + AND-ladder clean), exactly as
  `expWindowStepOfAtMul_Gray_eq` does at the value level.

  THIS FILE (this round):
    • L2  `stepGrayBennett_channel`  — the window step (copyMul ; copyExp ; babbushLookupAddCohBennett ;
      copyExp ; copyMul), mirroring `expWindowStepOfAtMul_Gray_eq` + `physMeasWindowedModNStep_channel`.

  REMAINING to h_channel: L3 pass-fold, L4 reduced-pass, L5 in-place (fwd;swap;inv), L6 rung-fold,
  L7 two-base, then the from-|0…0⟩ pipeline weld (init;[oracle];bit-reverse;QFT) — each a mechanical
  mirror of the corresponding _Gray value lemma.

  No `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Shor.MeasuredBabbushLookupAddShared
import FormalRV.Shor.MeasuredCoherentCircuit
import FormalRV.Audit.GidneyEkera2021.Oracle.GrayOracle.EHGrayOracle
import FormalRV.Audit.GidneyEkera2021.Modexp.MulPass.EHMulInPlace
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHGrayBennettOracleChannel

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
open FormalRV.Audit.GidneyEkera2021.EHGrayOracle (WorkspaceClean expWindowStepOfAtMul_Gray_cuccaro_wellTyped)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulWidths mulNumWin expTableModNMul)
open FormalRV.Audit.GidneyEkera2021.EHMulInPlace (expTableInvModNMul)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW concatWidths mixedScheduleV mixedInvScheduleV)
open FormalRV.BQAlgo.WindowedModNShor (wellTyped_foldl_seq_range accYSwap_cuccaro_wellTyped)
open Matrix

noncomputable section

/-! ## §0. L3 prerequisite — the reversible twin step preserves `WorkspaceClean`.

    The invariant the pass-fold threads: ctrl stays set, the AND-ladder returns clean.  Mirrors
    `expWindowStepOfAtMul_preserves_workspace` but with `babbushLookupAddBennettRev`'s ctrl-frame +
    AND-clear (the Bennett read frames ctrl off the word and re-clears its own AND-ladder). -/

/-- The Bennett reversible read frames the ctrl wire and re-clears the AND-ladder on a clean input:
    the reversible read agrees with the measured read (`babbushReadInPlaceRev_agrees`), which frames
    ctrl (`unaryQROMPos_frame`) and clears the ladder (`unaryQROMPos_anc_cleared`). -/
private theorem readRev_ctrl_and (w W : Nat) (pos : Nat → Nat) (T : Nat → Nat) (f : Nat → Bool)
    (hpos_high : ∀ j, j < W → 2 * w < pos j)
    (hand : ∀ k, k < w → f (ulookup_and_idx k) = false) :
    Gate.applyNat (babbushReadInPlaceRev w pos W T) f ulookup_ctrl_idx = f ulookup_ctrl_idx
    ∧ (∀ k, k < w → Gate.applyNat (babbushReadInPlaceRev w pos W T) f (ulookup_and_idx k) = false) := by
  rw [babbushReadInPlaceRev_agrees w W pos T f hpos_high hand]
  refine ⟨?_, fun k hk => ?_⟩
  · exact unaryQROMPos_frame ulookup_address_idx ulookup_and_idx pos W T w ulookup_ctrl_idx 0 f
      ulookup_ctrl_idx
      (fun j hj => by have := hpos_high j hj; simp only [ulookup_ctrl_idx]; omega)
      (fun i _ => by simp only [ulookup_ctrl_idx, ulookup_and_idx]; omega)
  · exact unaryQROMPos_anc_cleared ulookup_address_idx ulookup_and_idx pos W T
      (fun i i' h => by simp only [ulookup_and_idx] at h; omega) w ulookup_ctrl_idx 0 f k hk

/-- **The Bennett reversible lookup-add preserves ctrl + AND-ladder.**  `read ; add ; read`: read 1
    clears the ladder + frames ctrl; the Cuccaro add frames both (below `q_start`); read 2 clears the
    ladder + frames ctrl again. -/
theorem babbushLookupAddBennettRev_preserves_workspace (w bits q_start : Nat) (T : Nat → Nat)
    (hqlo : 2 * w < q_start) (g : Nat → Bool)
    (hand : ∀ k, k < w → g (ulookup_and_idx k) = false) :
    Gate.applyNat (babbushLookupAddBennettRev w bits q_start T) g ulookup_ctrl_idx
        = g ulookup_ctrl_idx
    ∧ (∀ k, k < w → Gate.applyNat (babbushLookupAddBennettRev w bits q_start T) g (ulookup_and_idx k)
        = false) := by
  have hpos_high : ∀ j, j < bits → 2 * w < addendIdx q_start j := fun j _ => by
    unfold addendIdx; omega
  set s1 := Gate.applyNat (babbushReadInPlaceRev w (addendIdx q_start) bits T) g with hs1
  obtain ⟨hs1_ctrl, hs1_and⟩ := readRev_ctrl_and w bits (addendIdx q_start) T g hpos_high hand
  set s2 := Gate.applyNat (cuccaro_n_bit_adder_full bits q_start) s1 with hs2
  have hs2_ctrl : s2 ulookup_ctrl_idx = g ulookup_ctrl_idx := by
    rw [hs2, cuccaro_n_bit_adder_full_frame_below bits q_start s1 _
      (by simp only [ulookup_ctrl_idx]; omega)]; exact hs1_ctrl
  have hs2_and : ∀ k, k < w → s2 (ulookup_and_idx k) = false := fun k hk => by
    rw [hs2, cuccaro_n_bit_adder_full_frame_below bits q_start s1 _
      (by simp only [ulookup_and_idx]; omega)]; exact hs1_and k hk
  obtain ⟨hs3_ctrl, hs3_and⟩ := readRev_ctrl_and w bits (addendIdx q_start) T s2 hpos_high hs2_and
  refine ⟨?_, fun k hk => ?_⟩
  · show Gate.applyNat (babbushReadInPlaceRev w (addendIdx q_start) bits T) s2 ulookup_ctrl_idx = _
    rw [hs3_ctrl, hs2_ctrl]
  · show Gate.applyNat (babbushReadInPlaceRev w (addendIdx q_start) bits T) s2 (ulookup_and_idx k) = _
    exact hs3_and k hk

/-! ## §1. L2 — the measured window step and its reversible twin. -/

/-- **The measured Gray-Bennett window step** (a `BaseCom`): the two copies (multiplicand + exponent
    window loads) embedded as unitaries, the COUNT-OPTIMAL coherent Bennett lookup-add in the middle,
    then the two copies uncomputed.  The density companion of `expWindowStepOfAtMul_Gray`. -/
def stepGrayBennett (dim wEmax wMmax wk wMj bits q_start yBase eBase eOff jOff : Nat)
    (T : Nat → Nat) : BaseCom dim :=
  Com.useq (Com.useq (Com.useq (Com.useq
    (Com.embedU (Gate.toUCom dim (copyWindowAt wMj (yBase + jOff) 0 0)))
    (Com.embedU (Gate.toUCom dim (copyWindowAt wk (eBase + eOff) 0 wMj))))
    (babbushLookupAddCohBennett dim (wEmax + wMmax) bits q_start T))
    (Com.embedU (Gate.toUCom dim (copyWindowAt wk (eBase + eOff) 0 wMj))))
    (Com.embedU (Gate.toUCom dim (copyWindowAt wMj (yBase + jOff) 0 0)))

/-- **The reversible twin** — a pure `Gate`: `expWindowStepOfAtMul_Gray` with the Gray lookup-add
    replaced by the Bennett reversible lookup-add `babbushLookupAddBennettRev`. -/
def stepBennettRev (wEmax wMmax wk wMj bits q_start yBase eBase eOff jOff : Nat)
    (T : Nat → Nat) : Gate :=
  Gate.seq (Gate.seq (Gate.seq (Gate.seq
    (copyWindowAt wMj (yBase + jOff) 0 0)
    (copyWindowAt wk (eBase + eOff) 0 wMj))
    (babbushLookupAddBennettRev (wEmax + wMmax) bits q_start T))
    (copyWindowAt wk (eBase + eOff) 0 wMj))
    (copyWindowAt wMj (yBase + jOff) 0 0)

/-- **★ L3 PREREQUISITE — `stepBennettRev` preserves `WorkspaceClean`.**  The copies write only the
    (odd) address wires — framing ctrl and the (even) AND-ladder — and the Bennett lookup-add
    preserves both; so the whole step maps `WorkspaceClean` inputs to `WorkspaceClean` outputs. -/
theorem stepBennettRev_preserves_workspace
    (wEmax wMmax wk wMj bits q_start yBase eBase eOff jOff : Nat) (T : Nat → Nat)
    (hqlo : 2 * (wEmax + wMmax) < q_start) (f : Nat → Bool)
    (hwc : WorkspaceClean wEmax wMmax f) :
    WorkspaceClean wEmax wMmax
      (Gate.applyNat (stepBennettRev wEmax wMmax wk wMj bits q_start yBase eBase eOff jOff T) f) := by
  set w := wEmax + wMmax with hw
  set cw : Nat → Bool := Gate.applyNat (copyWindowAt wk (eBase + eOff) 0 wMj)
    (Gate.applyNat (copyWindowAt wMj (yBase + jOff) 0 0) f) with hcw
  have hcw_ctrl : cw ulookup_ctrl_idx = true := by
    rw [hcw, copyWindowAt_frame wk (eBase + eOff) 0 wMj _ ulookup_ctrl_idx
          (fun m _ => by unfold ulookup_ctrl_idx ulookup_address_idx; omega),
        copyWindowAt_frame wMj (yBase + jOff) 0 0 f ulookup_ctrl_idx
          (fun m _ => by unfold ulookup_ctrl_idx ulookup_address_idx; omega)]
    exact hwc.1
  have hcw_and : ∀ k, k < w → cw (ulookup_and_idx k) = false := fun k hk => by
    rw [hcw, copyWindowAt_frame wk (eBase + eOff) 0 wMj _ (ulookup_and_idx k)
          (fun m _ => by unfold ulookup_and_idx ulookup_address_idx; omega),
        copyWindowAt_frame wMj (yBase + jOff) 0 0 f (ulookup_and_idx k)
          (fun m _ => by unfold ulookup_and_idx ulookup_address_idx; omega)]
    exact hwc.2 k hk
  obtain ⟨hla_ctrl, hla_and⟩ :=
    babbushLookupAddBennettRev_preserves_workspace w bits q_start T hqlo cw hcw_and
  set la : Nat → Bool := Gate.applyNat (babbushLookupAddBennettRev w bits q_start T) cw with hla
  refine ⟨?_, fun k hk => ?_⟩
  · show Gate.applyNat (copyWindowAt wMj (yBase + jOff) 0 0)
        (Gate.applyNat (copyWindowAt wk (eBase + eOff) 0 wMj) la) ulookup_ctrl_idx = true
    rw [copyWindowAt_frame wMj (yBase + jOff) 0 0 _ ulookup_ctrl_idx
          (fun m _ => by unfold ulookup_ctrl_idx ulookup_address_idx; omega),
        copyWindowAt_frame wk (eBase + eOff) 0 wMj _ ulookup_ctrl_idx
          (fun m _ => by unfold ulookup_ctrl_idx ulookup_address_idx; omega), hla_ctrl, hcw_ctrl]
  · show Gate.applyNat (copyWindowAt wMj (yBase + jOff) 0 0)
        (Gate.applyNat (copyWindowAt wk (eBase + eOff) 0 wMj) la) (ulookup_and_idx k) = false
    rw [copyWindowAt_frame wMj (yBase + jOff) 0 0 _ (ulookup_and_idx k)
          (fun m _ => by unfold ulookup_and_idx ulookup_address_idx; omega),
        copyWindowAt_frame wk (eBase + eOff) 0 wMj _ (ulookup_and_idx k)
          (fun m _ => by unfold ulookup_and_idx ulookup_address_idx; omega)]
    exact hla_and k hk

/-! ## §2. L2 channel. -/

/-- **★ L2 — the window-step channel ★.**  On an encoded superposition whose every branch is
    `WorkspaceClean` (ctrl set, AND-ladder clean — the MINIMAL invariant the fold threads, per
    `expWindowStepOfAtMul_Gray_eq`), the measured Gray-Bennett step's density channel EQUALS the
    reversible twin `stepBennettRev`'s unitary conjugation — coefficients and ALL coherences intact.
    Composed from `babbushLookupAddCohBennett_channel` (L1) + the copies pushed through as unitaries
    (`embedU_gate_on_superposition`); the address window value is reconstructed per branch via
    `funbool_to_nat` (so `haddr`/`hv` need no window-encoding). -/
theorem stepGrayBennett_channel
    {dim : Nat} {ι : Type*}
    (wEmax wMmax wk wMj bits q_start yBase eBase eOff jOff : Nat) (T : Nat → Nat)
    (s : Finset ι) (α : ι → ℂ) (e : ι → Nat → Bool)
    (hwEM : 0 < wEmax + wMmax) (hq : 2 * (wEmax + wMmax) < q_start)
    (hdim : q_start + 2 * bits + 1 ≤ dim)
    (hwt_copyMul : Gate.WellTyped dim (copyWindowAt wMj (yBase + jOff) 0 0))
    (hwt_copyExp : Gate.WellTyped dim (copyWindowAt wk (eBase + eOff) 0 wMj))
    (hwc : ∀ i ∈ s, WorkspaceClean wEmax wMmax (e i)) :
    c_eval (stepGrayBennett dim wEmax wMmax wk wMj bits q_start yBase eBase eOff jOff T)
        ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
      = uc_eval (Gate.toUCom dim (stepBennettRev wEmax wMmax wk wMj bits q_start yBase eBase eOff jOff T))
          * ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
          * (uc_eval (Gate.toUCom dim (stepBennettRev wEmax wMmax wk wMj bits q_start yBase eBase eOff jOff T)))ᴴ := by
  set w := wEmax + wMmax with hw
  -- ════ well-typedness of the Bennett reversible lookup-add + the twin step ════
  have hpos_lt : ∀ j, j < bits → addendIdx q_start j < dim := fun j _ => by unfold addendIdx; omega
  have hpos_high : ∀ j, j < bits → 2 * w < addendIdx q_start j := fun j _ => by
    unfold addendIdx; omega
  have hwt_lookupRev : Gate.WellTyped dim (babbushLookupAddBennettRev w bits q_start T) := by
    have hwt_readRev : Gate.WellTyped dim (babbushReadInPlaceRev w (addendIdx q_start) bits T) :=
      babbushReadInPlaceRev_wellTyped w bits (addendIdx q_start) T dim hwEM (by omega)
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
  set v : ι → Nat := fun i => funbool_to_nat w (fun m => cw i (ulookup_address_idx (w - 1 - m)))
    with hv
  -- copies frame ctrl (0) and the AND-ladder (even wires); they write only address wires (odd)
  have hcw_ctrl : ∀ i ∈ s, cw i ulookup_ctrl_idx = true := fun i hi => by
    simp only [hcw, hcw1]
    rw [copyWindowAt_frame wk (eBase + eOff) 0 wMj _ ulookup_ctrl_idx
          (fun m _ => by unfold ulookup_ctrl_idx ulookup_address_idx; omega),
        copyWindowAt_frame wMj (yBase + jOff) 0 0 (e i) ulookup_ctrl_idx
          (fun m _ => by unfold ulookup_ctrl_idx ulookup_address_idx; omega)]
    exact (hwc i hi).1
  have hcw_and : ∀ i ∈ s, ∀ k, k < w → cw i (ulookup_and_idx k) = false := fun i hi k hk => by
    simp only [hcw, hcw1]
    rw [copyWindowAt_frame wk (eBase + eOff) 0 wMj _ (ulookup_and_idx k)
          (fun m _ => by unfold ulookup_and_idx ulookup_address_idx; omega),
        copyWindowAt_frame wMj (yBase + jOff) 0 0 (e i) (ulookup_and_idx k)
          (fun m _ => by unfold ulookup_and_idx ulookup_address_idx; omega)]
    exact (hwc i hi).2 k hk
  have hcw_addr : ∀ i ∈ s, ∀ k, k < w → cw i (ulookup_address_idx k) = (v i).testBit k :=
    fun i hi k hk => by
      simp only [hv]
      rw [funbool_to_nat_testBit w _ k hk]
      congr 2
      omega
  -- ════ per-block fold equalities ════
  have f1 : ∀ i, Gate.applyNat (copyWindowAt wMj (yBase + jOff) 0 0) (e i) = cw1 i := fun _ => rfl
  have f2 : ∀ i, Gate.applyNat (copyWindowAt wk (eBase + eOff) 0 wMj) (cw1 i) = cw i := fun _ => rfl
  -- ════ THE FOLD ════
  unfold stepGrayBennett
  simp only [c_eval_useq]
  -- copyMul (in)
  rw [embedU_gate_on_superposition (copyWindowAt wMj (yBase + jOff) 0 0) hwt_copyMul s α e]
  simp only [f1]
  -- copyExp (in)
  rw [embedU_gate_on_superposition (copyWindowAt wk (eBase + eOff) 0 wMj) hwt_copyExp s α cw1]
  simp only [f2]
  -- the Bennett coherent lookup-add (L1) on the loaded superposition
  rw [babbushLookupAddCohBennett_channel w bits q_start T s α cw v hwEM hq hdim
        (fun i hi => funbool_to_nat_lt _ _) hcw_ctrl hcw_addr hcw_and,
      conj_eq_pushed_superposition (babbushLookupAddBennettRev w bits q_start T) hwt_lookupRev s α cw]
  -- copyExp (out)
  rw [embedU_gate_on_superposition (copyWindowAt wk (eBase + eOff) 0 wMj) hwt_copyExp s α
        (fun i => Gate.applyNat (babbushLookupAddBennettRev w bits q_start T) (cw i))]
  -- copyMul (out)
  rw [embedU_gate_on_superposition (copyWindowAt wMj (yBase + jOff) 0 0) hwt_copyMul s α
        (fun i => Gate.applyNat (copyWindowAt wk (eBase + eOff) 0 wMj)
          (Gate.applyNat (babbushLookupAddBennettRev w bits q_start T) (cw i)))]
  -- ════ REPACKAGE the RHS twin conjugation as the pushed superposition ════
  rw [conj_eq_pushed_superposition (stepBennettRev wEmax wMmax wk wMj bits q_start yBase eBase eOff jOff T)
        hwt_step s α e]
  -- both sides are `(∑ α • |X i⟩)(…)ᴴ`; match per-branch images
  refine congrArg (fun M => M * Mᴴ) (Finset.sum_congr rfl (fun i _ => ?_))
  congr 1

/-! ## §3. L3 — the pass-fold channel. -/

/-- **The measured Gray-Bennett window pass** (a `BaseCom`): a left fold of `stepGrayBennett` over the
    window count.  The density companion of `expWindowPassOfAtMul_Gray`. -/
def passGrayBennett (dim wEmax wMmax wk bits q_start yBase eBase eOff numWin : Nat)
    (Tfam : Nat → Nat → Nat) : BaseCom dim :=
  (List.range numWin).foldl
    (fun G j => Com.useq G (stepGrayBennett dim wEmax wMmax wk (mulWidths bits wMmax j) bits q_start
      yBase eBase eOff (prefixW (mulWidths bits wMmax) j) (Tfam j)))
    (Com.embedU (Gate.toUCom dim Gate.I))

/-- The reversible twin pass — a fold of `stepBennettRev`. -/
def passBennettRev (wEmax wMmax wk bits q_start yBase eBase eOff numWin : Nat)
    (Tfam : Nat → Nat → Nat) : Gate :=
  (List.range numWin).foldl
    (fun G j => Gate.seq G (stepBennettRev wEmax wMmax wk (mulWidths bits wMmax j) bits q_start
      yBase eBase eOff (prefixW (mulWidths bits wMmax) j) (Tfam j)))
    Gate.I

/-- The twin pass preserves `WorkspaceClean` (fold of `stepBennettRev_preserves_workspace`). -/
theorem passBennettRev_preserves_workspace (wEmax wMmax wk bits q_start yBase eBase eOff : Nat)
    (Tfam : Nat → Nat → Nat) (hqlo : 2 * (wEmax + wMmax) < q_start) :
    ∀ (n : Nat) (f : Nat → Bool), WorkspaceClean wEmax wMmax f →
      WorkspaceClean wEmax wMmax
        (Gate.applyNat (passBennettRev wEmax wMmax wk bits q_start yBase eBase eOff n Tfam) f) := by
  intro n
  induction n with
  | zero => intro f hwc; exact hwc
  | succ n ih =>
    intro f hwc
    simp only [passBennettRev, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Gate.applyNat_seq]
    exact stepBennettRev_preserves_workspace wEmax wMmax wk (mulWidths bits wMmax n) bits q_start
      yBase eBase eOff (prefixW (mulWidths bits wMmax) n) (Tfam n) hqlo _ (ih f hwc)

/-- Well-typedness of the twin pass prefix (fold of well-typed steps). -/
theorem passBennettRev_wellTyped (dim wEmax wMmax wk bits q_start yBase eBase eOff numWin : Nat)
    (Tfam : Nat → Nat → Nat) (hdim : 0 < dim)
    (hwt_step : ∀ j, j < numWin → Gate.WellTyped dim (stepBennettRev wEmax wMmax wk
      (mulWidths bits wMmax j) bits q_start yBase eBase eOff (prefixW (mulWidths bits wMmax) j)
      (Tfam j))) :
    ∀ n, n ≤ numWin →
      Gate.WellTyped dim (passBennettRev wEmax wMmax wk bits q_start yBase eBase eOff n Tfam) := by
  intro n hn
  unfold passBennettRev
  apply wellTyped_foldl_seq_range _ n dim hdim
  intro j hj
  exact hwt_step j (by omega)

/-- **★ L3 — the window-pass channel ★.**  On an encoded superposition whose every branch is
    `WorkspaceClean`, the measured Gray-Bennett pass's density channel EQUALS the reversible twin
    `passBennettRev`'s unitary conjugation — coefficients and ALL coherences intact.  Fold induction
    mirroring `expWindowPassOfAtMul_Gray_eq_aux` (value) + `physMeasWindowedModNMul_channel_gen`
    (Shor density precedent): each step fires L2 on the `WorkspaceClean` intermediate (preserved by
    `passBennettRev_preserves_workspace`), composed via `conj_eq_pushed_superposition`. -/
theorem passGrayBennett_channel
    {dim : Nat} {ι : Type*}
    (wEmax wMmax wk bits q_start yBase eBase eOff numWin : Nat) (Tfam : Nat → Nat → Nat)
    (s : Finset ι) (α : ι → ℂ) (e : ι → Nat → Bool)
    (hwEM : 0 < wEmax + wMmax) (hqlo : 2 * (wEmax + wMmax) < q_start)
    (hdim : q_start + 2 * bits + 1 ≤ dim)
    (hwt_step : ∀ j, j < numWin → Gate.WellTyped dim (stepBennettRev wEmax wMmax wk
      (mulWidths bits wMmax j) bits q_start yBase eBase eOff (prefixW (mulWidths bits wMmax) j)
      (Tfam j)))
    (hwc : ∀ i ∈ s, WorkspaceClean wEmax wMmax (e i)) :
    ∀ n, n ≤ numWin →
      c_eval (passGrayBennett dim wEmax wMmax wk bits q_start yBase eBase eOff n Tfam)
          ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
        = uc_eval (Gate.toUCom dim (passBennettRev wEmax wMmax wk bits q_start yBase eBase eOff n Tfam))
            * ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
            * (uc_eval (Gate.toUCom dim (passBennettRev wEmax wMmax wk bits q_start yBase eBase eOff n Tfam)))ᴴ := by
  intro n
  induction n with
  | zero =>
    intro _
    simp only [passGrayBennett, passBennettRev, List.range_zero, List.foldl_nil, c_eval_embedU]
  | succ n ih =>
    intro hn
    have hn' : n ≤ numWin := by omega
    have hsplit_m : passGrayBennett dim wEmax wMmax wk bits q_start yBase eBase eOff (n + 1) Tfam
        = Com.useq (passGrayBennett dim wEmax wMmax wk bits q_start yBase eBase eOff n Tfam)
            (stepGrayBennett dim wEmax wMmax wk (mulWidths bits wMmax n) bits q_start yBase eBase eOff
              (prefixW (mulWidths bits wMmax) n) (Tfam n)) := by
      unfold passGrayBennett
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hsplit_u : passBennettRev wEmax wMmax wk bits q_start yBase eBase eOff (n + 1) Tfam
        = Gate.seq (passBennettRev wEmax wMmax wk bits q_start yBase eBase eOff n Tfam)
            (stepBennettRev wEmax wMmax wk (mulWidths bits wMmax n) bits q_start yBase eBase eOff
              (prefixW (mulWidths bits wMmax) n) (Tfam n)) := by
      unfold passBennettRev
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hsplit_m, c_eval_useq, ih hn']
    have hwt_fold : Gate.WellTyped dim
        (passBennettRev wEmax wMmax wk bits q_start yBase eBase eOff n Tfam) :=
      passBennettRev_wellTyped dim wEmax wMmax wk bits q_start yBase eBase eOff numWin Tfam
        (by omega) hwt_step n hn'
    -- the IH conjugation, repackaged as the pushed superposition over the evolved family
    rw [conj_eq_pushed_superposition (passBennettRev wEmax wMmax wk bits q_start yBase eBase eOff n Tfam)
          hwt_fold s α e]
    set gn : ι → Nat → Bool :=
      fun i => Gate.applyNat (passBennettRev wEmax wMmax wk bits q_start yBase eBase eOff n Tfam) (e i)
      with hgn
    have hgn_wc : ∀ i ∈ s, WorkspaceClean wEmax wMmax (gn i) := fun i hi =>
      passBennettRev_preserves_workspace wEmax wMmax wk bits q_start yBase eBase eOff Tfam hqlo n
        (e i) (hwc i hi)
    have hwt_stepn := hwt_step n (by omega)
    -- fire L2 on the evolved WorkspaceClean superposition
    rw [stepGrayBennett_channel wEmax wMmax wk (mulWidths bits wMmax n) bits q_start yBase eBase eOff
          (prefixW (mulWidths bits wMmax) n) (Tfam n) s α gn hwEM hqlo hdim
          hwt_stepn.1.1.1.1 hwt_stepn.1.1.1.2 hgn_wc,
        hsplit_u,
        conj_eq_pushed_superposition (stepBennettRev wEmax wMmax wk (mulWidths bits wMmax n) bits
          q_start yBase eBase eOff (prefixW (mulWidths bits wMmax) n) (Tfam n)) hwt_stepn s α gn,
        conj_eq_pushed_superposition (Gate.seq
          (passBennettRev wEmax wMmax wk bits q_start yBase eBase eOff n Tfam)
          (stepBennettRev wEmax wMmax wk (mulWidths bits wMmax n) bits q_start yBase eBase eOff
            (prefixW (mulWidths bits wMmax) n) (Tfam n))) ⟨hwt_fold, hwt_stepn⟩ s α e]
    -- both sides `(∑ α • |X i⟩)(…)ᴴ`; per-branch images match (Gate.applyNat_seq, gn defeq)
    refine congrArg (fun M => M * Mᴴ) (Finset.sum_congr rfl (fun i _ => ?_))
    congr 1

/-! ## §4. L4 — the reduced-pass channel (concrete `expTableModNMul` table + cuccaro layout). -/

/-- **Concrete step well-typedness** at the cuccaro layout: the copies come from the Gray step's
    well-typedness (identical gates), the Bennett lookup-add from `babbushReadInPlaceRev_wellTyped` +
    the Cuccaro adder.  Mirrors `expWindowStepOfAtMul_Gray_cuccaro_wellTyped`, swapping the lookup-add
    — this discharges L3's deferred `hwt_step`. -/
theorem stepBennettRev_cuccaro_wellTyped (wEmax wMmax bits Le : Nat) (w : Nat → Nat) (T : Nat → Nat)
    (k j dim : Nat) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits) (hwk : w k ≤ wEmax)
    (hkfit : prefixW w k + w k ≤ Le) (hwMmax : 0 < wMmax) (hj : j < mulNumWin bits wMmax)
    (hdim : 1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits + Le ≤ dim) :
    Gate.WellTyped dim (stepBennettRev wEmax wMmax (w k) ((mulWidths bits wMmax) j) bits
      (1 + 2 * (wEmax + wMmax))
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k)
      (prefixW (mulWidths bits wMmax) j) T) := by
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  have hgray := expWindowStepOfAtMul_Gray_cuccaro_wellTyped wEmax wMmax bits Le w T k j dim
    hwEM hb1 hwk hkfit hwMmax hj hdim
  have hLa : Gate.WellTyped dim
      (babbushLookupAddBennettRev (wEmax + wMmax) bits (1 + 2 * (wEmax + wMmax)) T) := by
    have hwt_readRev := babbushReadInPlaceRev_wellTyped (wEmax + wMmax) bits
      (addendIdx (1 + 2 * (wEmax + wMmax))) T dim hwEM (by omega)
      (fun l hl => ⟨by unfold addendIdx; omega, by unfold addendIdx; omega⟩)
    exact ⟨⟨hwt_readRev,
      cuccaro_n_bit_adder_full_wellTyped bits (1 + 2 * (wEmax + wMmax)) dim (by omega)⟩, hwt_readRev⟩
  exact ⟨⟨⟨⟨hgray.2, hgray.1.2⟩, hLa⟩, hgray.1.2⟩, hgray.2⟩

/-- **The measured reduced-pass** (a `BaseCom`): `passGrayBennett` at the `expTableModNMul` table and
    the pinned cuccaro layout.  The density companion of `ehWindowPassReducedAtMul_Gray`. -/
def ehWindowPassReducedAtMul_GrayBennett (dim wEmax wMmax wk g_k N bits eOff : Nat) : BaseCom dim :=
  passGrayBennett dim wEmax wMmax wk bits (1 + 2 * (wEmax + wMmax))
    (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
    (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) eOff (mulNumWin bits wMmax)
    (fun j => expTableModNMul g_k N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) wk)

/-- The reversible twin reduced-pass. -/
def ehWindowPassReducedAtMul_BennettRev (wEmax wMmax wk g_k N bits eOff : Nat) : Gate :=
  passBennettRev wEmax wMmax wk bits (1 + 2 * (wEmax + wMmax))
    (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
    (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) eOff (mulNumWin bits wMmax)
    (fun j => expTableModNMul g_k N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) wk)

/-- **★ L4 — the reduced-pass channel ★ (hwt_step DISCHARGED).**  On a `WorkspaceClean` superposition,
    the measured reduced-pass's density channel EQUALS the reversible twin's conjugation — coherences
    intact.  A direct instantiation of L3 (`passGrayBennett_channel`) at the concrete table + cuccaro
    layout, with the per-window `hwt_step` discharged unconditionally by `stepBennettRev_cuccaro_wellTyped`
    (so the pass channel is now gated only on the mechanical layout bound `hdim`). -/
theorem ehWindowPassReducedAtMul_GrayBennett_channel
    {dim : Nat} {ι : Type*}
    (wEmax wMmax bits Le g_k N : Nat) (w : Nat → Nat) (k : Nat)
    (s : Finset ι) (α : ι → ℂ) (e : ι → Nat → Bool)
    (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits) (hwk : w k ≤ wEmax)
    (hkfit : prefixW w k + w k ≤ Le) (hwMmax : 0 < wMmax)
    (hdim : 1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits + Le ≤ dim)
    (hwc : ∀ i ∈ s, WorkspaceClean wEmax wMmax (e i)) :
    c_eval (ehWindowPassReducedAtMul_GrayBennett dim wEmax wMmax (w k) g_k N bits (prefixW w k))
        ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
      = uc_eval (Gate.toUCom dim
            (ehWindowPassReducedAtMul_BennettRev wEmax wMmax (w k) g_k N bits (prefixW w k)))
          * ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
          * (uc_eval (Gate.toUCom dim
              (ehWindowPassReducedAtMul_BennettRev wEmax wMmax (w k) g_k N bits (prefixW w k))))ᴴ := by
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  exact passGrayBennett_channel wEmax wMmax (w k) bits (1 + 2 * (wEmax + wMmax))
    (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
    (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) (mulNumWin bits wMmax)
    (fun j => expTableModNMul g_k N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) (w k))
    s α e hwEM (by omega) (by omega)
    (fun j hj => stepBennettRev_cuccaro_wellTyped wEmax wMmax bits Le w
      (expTableModNMul g_k N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) (w k))
      k j dim hwEM hb1 hwk hkfit hwMmax hj hdim)
    hwc (mulNumWin bits wMmax) (le_refl _)

/-! ## §5. L5 — the in-place window channel (forward ; accYSwap ; inverse). -/

/-- **★ L5 PREREQUISITE — `accYSwap` preserves `WorkspaceClean`.**  The swap exchanges the accumulator
    (`≥ 1+2(wEmax+wMmax)`) and the multiplicand register (higher) — both strictly above the ctrl (0)
    and the AND-ladder (`≤ 2(wEmax+wMmax)`), so it FRAMES them.  Via `accYSwap_apply`'s frame. -/
theorem accYSwap_preserves_workspace (wEmax wMmax bits : Nat) (g : Nat → Bool)
    (hwc : WorkspaceClean wEmax wMmax g) :
    WorkspaceClean wEmax wMmax (Gate.applyNat (accYSwap cuccaroAdder (wEmax + wMmax) bits) g) := by
  have haug : ∀ i, cuccaroAdder.augendIdx (1 + 2 * (wEmax + wMmax)) i
      = 1 + 2 * (wEmax + wMmax) + 2 * i + 1 := fun i => rfl
  obtain ⟨_, _, hfr⟩ := accYSwap_apply cuccaroAdder (wEmax + wMmax) bits g
    (fun i j _ _ h => cuccaroAdder_augendIdx_inj (1 + 2 * (wEmax + wMmax)) i j h)
  refine ⟨?_, fun k hk => ?_⟩
  · rw [hfr ulookup_ctrl_idx (fun i _ => ⟨by rw [haug i]; simp only [ulookup_ctrl_idx]; omega,
        by simp only [ulookup_ctrl_idx]; omega⟩)]
    exact hwc.1
  · rw [hfr (ulookup_and_idx k) (fun i _ => ⟨by rw [haug i]; simp only [ulookup_and_idx]; omega,
        by simp only [ulookup_and_idx]; omega⟩)]
    exact hwc.2 k hk

/-- **The reduced-pass channel, generic in the table** (L4 generalised): for ANY per-window table
    family `Tfam`, the measured pass at the concrete cuccaro layout = the twin conjugation, with
    `hwt_step` discharged by `stepBennettRev_cuccaro_wellTyped` (table-independent). -/
theorem reducedPassBennett_channel
    {dim : Nat} {ι : Type*} (wEmax wMmax bits Le : Nat) (w : Nat → Nat) (k : Nat)
    (Tfam : Nat → Nat → Nat) (s : Finset ι) (α : ι → ℂ) (e : ι → Nat → Bool)
    (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits) (hwk : w k ≤ wEmax)
    (hkfit : prefixW w k + w k ≤ Le) (hwMmax : 0 < wMmax)
    (hdim : 1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits + Le ≤ dim)
    (hwc : ∀ i ∈ s, WorkspaceClean wEmax wMmax (e i)) :
    c_eval (passGrayBennett dim wEmax wMmax (w k) bits (1 + 2 * (wEmax + wMmax))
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
  exact passGrayBennett_channel wEmax wMmax (w k) bits (1 + 2 * (wEmax + wMmax))
    (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
    (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) (mulNumWin bits wMmax)
    Tfam s α e hwEM (by omega) (by omega)
    (fun j hj => stepBennettRev_cuccaro_wellTyped wEmax wMmax bits Le w (Tfam j) k j dim
      hwEM hb1 hwk hkfit hwMmax hj hdim)
    hwc (mulNumWin bits wMmax) (le_refl _)

/-- **The measured in-place window** (a `BaseCom`): forward reduced-pass ; `accYSwap` (unitary) ;
    inverse reduced-pass (at the `expTableInvModNMul` table).  Density companion of
    `ehWindowInPlaceReducedAtMul_Gray`. -/
def ehWindowInPlaceReducedAtMul_GrayBennett (dim wEmax wMmax bits g_k g_kinv N : Nat)
    (w : Nat → Nat) (k : Nat) : BaseCom dim :=
  Com.useq (Com.useq
    (passGrayBennett dim wEmax wMmax (w k) bits (1 + 2 * (wEmax + wMmax))
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) (mulNumWin bits wMmax)
      (fun j => expTableModNMul g_k N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) (w k)))
    (Com.embedU (Gate.toUCom dim (accYSwap cuccaroAdder (wEmax + wMmax) bits))))
    (passGrayBennett dim wEmax wMmax (w k) bits (1 + 2 * (wEmax + wMmax))
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) (mulNumWin bits wMmax)
      (fun j => expTableInvModNMul g_kinv N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) (w k)))

/-- The reversible twin in-place window. -/
def ehWindowInPlaceReducedAtMul_BennettRev (wEmax wMmax bits g_k g_kinv N : Nat)
    (w : Nat → Nat) (k : Nat) : Gate :=
  Gate.seq (Gate.seq
    (passBennettRev wEmax wMmax (w k) bits (1 + 2 * (wEmax + wMmax))
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) (mulNumWin bits wMmax)
      (fun j => expTableModNMul g_k N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) (w k)))
    (accYSwap cuccaroAdder (wEmax + wMmax) bits))
    (passBennettRev wEmax wMmax (w k) bits (1 + 2 * (wEmax + wMmax))
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) (mulNumWin bits wMmax)
      (fun j => expTableInvModNMul g_kinv N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) (w k)))

/-- **★ L5 — the in-place window channel ★.**  On a `WorkspaceClean` superposition, the measured
    in-place window's density channel EQUALS the reversible twin's conjugation — coherences intact.
    A 3-block compose (mirroring `babbushLookupAddCohBennett_channel`): L4 collapses the forward pass;
    `accYSwap` pushes through as a unitary (`embedU_gate_on_superposition`); L4 collapses the inverse
    pass — its `WorkspaceClean` precondition carried through by `passBennettRev_preserves_workspace`
    (forward) then `accYSwap_preserves_workspace` (the swap). -/
theorem ehWindowInPlaceReducedAtMul_GrayBennett_channel
    {dim : Nat} {ι : Type*}
    (wEmax wMmax bits Le g_k g_kinv N : Nat) (w : Nat → Nat) (k : Nat)
    (s : Finset ι) (α : ι → ℂ) (e : ι → Nat → Bool)
    (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits) (hwk : w k ≤ wEmax)
    (hkfit : prefixW w k + w k ≤ Le) (hwMmax : 0 < wMmax)
    (hdim : 1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits + Le ≤ dim)
    (hwc : ∀ i ∈ s, WorkspaceClean wEmax wMmax (e i)) :
    c_eval (ehWindowInPlaceReducedAtMul_GrayBennett dim wEmax wMmax bits g_k g_kinv N w k)
        ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
      = uc_eval (Gate.toUCom dim (ehWindowInPlaceReducedAtMul_BennettRev wEmax wMmax bits g_k g_kinv N w k))
          * ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
          * (uc_eval (Gate.toUCom dim (ehWindowInPlaceReducedAtMul_BennettRev wEmax wMmax bits g_k g_kinv N w k)))ᴴ := by
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  -- the two twin passes' well-typedness (needed for repackaging)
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
  have hg1_wc : ∀ i ∈ s, WorkspaceClean wEmax wMmax (g1 i) := fun i hi =>
    passBennettRev_preserves_workspace wEmax wMmax (w k) bits (1 + 2 * (wEmax + wMmax))
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) _ (by omega)
      (mulNumWin bits wMmax) (e i) (hwc i hi)
  have hg2_wc : ∀ i ∈ s, WorkspaceClean wEmax wMmax (g2 i) := fun i hi =>
    accYSwap_preserves_workspace wEmax wMmax bits (g1 i) (hg1_wc i hi)
  have f1 : ∀ i, Gate.applyNat (passBennettRev wEmax wMmax (w k) bits (1 + 2 * (wEmax + wMmax))
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) (mulNumWin bits wMmax)
      (fun j => expTableModNMul g_k N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) (w k))) (e i)
      = g1 i := fun _ => rfl
  have f2 : ∀ i, Gate.applyNat (accYSwap cuccaroAdder (wEmax + wMmax) bits) (g1 i) = g2 i := fun _ => rfl
  -- ════ THE FOLD ════
  unfold ehWindowInPlaceReducedAtMul_GrayBennett
  simp only [c_eval_useq]
  -- forward pass
  rw [reducedPassBennett_channel wEmax wMmax bits Le w k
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
  -- inverse pass (WorkspaceClean carried through by the forward + swap preservation)
  rw [reducedPassBennett_channel wEmax wMmax bits Le w k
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

/-! ## §6. L6 — the rung-fold channel (fold of the in-place window over the rungs). -/

/-- **L6 per-rung prerequisite — the in-place twin preserves `WorkspaceClean`.**  `fwd ; swap ; inv`:
    the forward pass preserves (`passBennettRev_preserves_workspace`), the swap preserves
    (`accYSwap_preserves_workspace`), the inverse pass preserves again — all disjoint from
    ctrl/AND-ladder. -/
theorem ehWindowInPlaceReducedAtMul_BennettRev_preserves_workspace
    (wEmax wMmax bits g_k g_kinv N : Nat) (w : Nat → Nat) (k : Nat) (f : Nat → Bool)
    (hwc : WorkspaceClean wEmax wMmax f) :
    WorkspaceClean wEmax wMmax
      (Gate.applyNat (ehWindowInPlaceReducedAtMul_BennettRev wEmax wMmax bits g_k g_kinv N w k) f) := by
  unfold ehWindowInPlaceReducedAtMul_BennettRev
  simp only [Gate.applyNat_seq]
  exact passBennettRev_preserves_workspace wEmax wMmax (w k) bits (1 + 2 * (wEmax + wMmax))
    (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
    (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) _ (by omega)
    (mulNumWin bits wMmax) _
    (accYSwap_preserves_workspace wEmax wMmax bits _
      (passBennettRev_preserves_workspace wEmax wMmax (w k) bits (1 + 2 * (wEmax + wMmax))
        (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
        (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) _ (by omega)
        (mulNumWin bits wMmax) f hwc))

/-- **L6 per-rung prerequisite — the in-place twin is well-typed** at the cuccaro layout (its two
    passes fold well-typed steps via `stepBennettRev_cuccaro_wellTyped`; the swap via
    `accYSwap_cuccaro_wellTyped`).  Same construction L5 does inline. -/
theorem ehWindowInPlaceReducedAtMul_BennettRev_wellTyped
    (wEmax wMmax bits Le g_k g_kinv N : Nat) (w : Nat → Nat) (k dim : Nat)
    (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits) (hwk : w k ≤ wEmax)
    (hkfit : prefixW w k + w k ≤ Le) (hwMmax : 0 < wMmax)
    (hdim : 1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits + Le ≤ dim) :
    Gate.WellTyped dim (ehWindowInPlaceReducedAtMul_BennettRev wEmax wMmax bits g_k g_kinv N w k) := by
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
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
  exact ⟨⟨hwt_fwd, hwt_swap⟩, hwt_inv⟩

/-- **The measured rung-fold** (a `BaseCom`): a left fold of the measured in-place window over the
    rungs.  The density companion of `ehWindowInPlaceReducedFoldAtMul_Gray`. -/
def foldInPlaceGrayBennett (dim wEmax wMmax bits N t : Nat) (w gSchedule ginvSchedule : ℕ → ℕ) :
    BaseCom dim :=
  (List.range t).foldl
    (fun G k => Com.useq G (ehWindowInPlaceReducedAtMul_GrayBennett dim wEmax wMmax bits
      (gSchedule k) (ginvSchedule k) N w k))
    (Com.embedU (Gate.toUCom dim Gate.I))

/-- The reversible twin rung-fold. -/
def foldInPlaceBennettRev (wEmax wMmax bits N t : Nat) (w gSchedule ginvSchedule : ℕ → ℕ) : Gate :=
  (List.range t).foldl
    (fun G k => Gate.seq G (ehWindowInPlaceReducedAtMul_BennettRev wEmax wMmax bits
      (gSchedule k) (ginvSchedule k) N w k))
    Gate.I

/-- The twin rung-fold preserves `WorkspaceClean` (fold of the per-rung preservation). -/
theorem foldInPlaceBennettRev_preserves_workspace (wEmax wMmax bits N : Nat)
    (w gSchedule ginvSchedule : ℕ → ℕ) :
    ∀ (t : Nat) (f : Nat → Bool), WorkspaceClean wEmax wMmax f →
      WorkspaceClean wEmax wMmax
        (Gate.applyNat (foldInPlaceBennettRev wEmax wMmax bits N t w gSchedule ginvSchedule) f) := by
  intro t
  induction t with
  | zero => intro f hwc; exact hwc
  | succ t ih =>
    intro f hwc
    simp only [foldInPlaceBennettRev, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil, Gate.applyNat_seq]
    exact ehWindowInPlaceReducedAtMul_BennettRev_preserves_workspace wEmax wMmax bits
      (gSchedule t) (ginvSchedule t) N w t _ (ih f hwc)

/-- Well-typedness of the twin rung-fold prefix (fold of well-typed in-place windows). -/
theorem foldInPlaceBennettRev_wellTyped (dim wEmax wMmax bits Le N : Nat)
    (w gSchedule ginvSchedule : ℕ → ℕ) (t : Nat)
    (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits) (hwMmax : 0 < wMmax)
    (hdim : 1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits + Le ≤ dim)
    (hwk : ∀ k, k < t → w k ≤ wEmax) (hkfit : ∀ k, k < t → prefixW w k + w k ≤ Le) :
    Gate.WellTyped dim (foldInPlaceBennettRev wEmax wMmax bits N t w gSchedule ginvSchedule) := by
  unfold foldInPlaceBennettRev
  apply wellTyped_foldl_seq_range _ t dim (by omega)
  intro k hk
  exact ehWindowInPlaceReducedAtMul_BennettRev_wellTyped wEmax wMmax bits Le
    (gSchedule k) (ginvSchedule k) N w k dim hwEM hb1 (hwk k hk) (hkfit k hk) hwMmax hdim

/-- **★ L6 — the rung-fold channel ★.**  On a `WorkspaceClean` superposition, the measured rung-fold's
    density channel EQUALS the reversible twin `foldInPlaceBennettRev`'s unitary conjugation —
    coefficients and ALL coherences intact.  Fold induction one level above L3
    (`passGrayBennett_channel`): each rung fires L5 (`ehWindowInPlaceReducedAtMul_GrayBennett_channel`)
    on the `WorkspaceClean` intermediate (preserved by `foldInPlaceBennettRev_preserves_workspace`),
    composed via `conj_eq_pushed_superposition`.  This is the density companion of the value fold
    `ehWindowInPlaceReducedFoldAtMul_Gray`. -/
theorem foldInPlaceGrayBennett_channel
    {dim : Nat} {ι : Type*}
    (wEmax wMmax bits Le N : Nat) (w gSchedule ginvSchedule : ℕ → ℕ) (T : Nat)
    (s : Finset ι) (α : ι → ℂ) (e : ι → Nat → Bool)
    (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits) (hwMmax : 0 < wMmax)
    (hdim : 1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits + Le ≤ dim)
    (hwk : ∀ k, k < T → w k ≤ wEmax) (hkfit : ∀ k, k < T → prefixW w k + w k ≤ Le)
    (hwc : ∀ i ∈ s, WorkspaceClean wEmax wMmax (e i)) :
    ∀ n, n ≤ T →
      c_eval (foldInPlaceGrayBennett dim wEmax wMmax bits N n w gSchedule ginvSchedule)
          ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
        = uc_eval (Gate.toUCom dim (foldInPlaceBennettRev wEmax wMmax bits N n w gSchedule ginvSchedule))
            * ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
            * (uc_eval (Gate.toUCom dim (foldInPlaceBennettRev wEmax wMmax bits N n w gSchedule ginvSchedule)))ᴴ := by
  intro n
  induction n with
  | zero =>
    intro _
    simp only [foldInPlaceGrayBennett, foldInPlaceBennettRev, List.range_zero, List.foldl_nil,
      c_eval_embedU]
  | succ n ih =>
    intro hn
    have hn' : n ≤ T := by omega
    have hsplit_m : foldInPlaceGrayBennett dim wEmax wMmax bits N (n + 1) w gSchedule ginvSchedule
        = Com.useq (foldInPlaceGrayBennett dim wEmax wMmax bits N n w gSchedule ginvSchedule)
            (ehWindowInPlaceReducedAtMul_GrayBennett dim wEmax wMmax bits
              (gSchedule n) (ginvSchedule n) N w n) := by
      unfold foldInPlaceGrayBennett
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
    have hgn_wc : ∀ i ∈ s, WorkspaceClean wEmax wMmax (gn i) := fun i hi =>
      foldInPlaceBennettRev_preserves_workspace wEmax wMmax bits N w gSchedule ginvSchedule n
        (e i) (hwc i hi)
    have hwt_rung : Gate.WellTyped dim (ehWindowInPlaceReducedAtMul_BennettRev wEmax wMmax bits
        (gSchedule n) (ginvSchedule n) N w n) :=
      ehWindowInPlaceReducedAtMul_BennettRev_wellTyped wEmax wMmax bits Le
        (gSchedule n) (ginvSchedule n) N w n dim hwEM hb1 (hwk n (by omega)) (hkfit n (by omega))
        hwMmax hdim
    rw [ehWindowInPlaceReducedAtMul_GrayBennett_channel wEmax wMmax bits Le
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

/-! ## §7. L7 — the two-base wrapper channel (the full measured EH oracle). -/

/-- **The measured two-base EH oracle** (a `BaseCom`): `foldInPlaceGrayBennett` at the concatenated
    width schedule + mixed base schedules over the `nY + nX` rungs.  Density companion of
    `ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray`. -/
def ehTwoBaseWindowedInPlaceReducedFoldAtMul_GrayBennett (dim wEmax wMmax bits N : Nat)
    (wY wX : ℕ → ℕ) (nX nY g ginv y_inv y_inv_inv : Nat) : BaseCom dim :=
  foldInPlaceGrayBennett dim wEmax wMmax bits N (nY + nX)
    (concatWidths wY wX nY)
    (mixedScheduleV g y_inv (concatWidths wY wX nY) nY)
    (mixedInvScheduleV ginv y_inv_inv (concatWidths wY wX nY) nY)

/-- The reversible twin two-base EH oracle. -/
def ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev (wEmax wMmax bits N : Nat)
    (wY wX : ℕ → ℕ) (nX nY g ginv y_inv y_inv_inv : Nat) : Gate :=
  foldInPlaceBennettRev wEmax wMmax bits N (nY + nX)
    (concatWidths wY wX nY)
    (mixedScheduleV g y_inv (concatWidths wY wX nY) nY)
    (mixedInvScheduleV ginv y_inv_inv (concatWidths wY wX nY) nY)

/-- **★ L7 — the two-base oracle channel ★.**  On a `WorkspaceClean` superposition, the full measured
    two-base EH oracle's density channel EQUALS the reversible twin's unitary conjugation —
    coefficients and ALL coherences intact.  A direct instantiation of L6
    (`foldInPlaceGrayBennett_channel`) at `t := nY + nX` with the concatenated width schedule + mixed
    base schedules; the per-rung width bounds `hwk`/`hkfit` are exactly the hypotheses the value-level
    `_Gray` two-base lemma carries (`EHGrayOracle` :625-626, `EHGrayCapstone` :59). -/
theorem ehTwoBaseWindowedInPlaceReducedFoldAtMul_GrayBennett_channel
    {dim : Nat} {ι : Type*}
    (wEmax wMmax bits Le N : Nat) (wY wX : ℕ → ℕ) (nX nY g ginv y_inv y_inv_inv : Nat)
    (s : Finset ι) (α : ι → ℂ) (e : ι → Nat → Bool)
    (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits) (hwMmax : 0 < wMmax)
    (hdim : 1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits + Le ≤ dim)
    (hwk : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax)
    (hkfit : ∀ k, k < nY + nX → prefixW (concatWidths wY wX nY) k + concatWidths wY wX nY k ≤ Le)
    (hwc : ∀ i ∈ s, WorkspaceClean wEmax wMmax (e i)) :
    c_eval (ehTwoBaseWindowedInPlaceReducedFoldAtMul_GrayBennett dim wEmax wMmax bits N
        wY wX nX nY g ginv y_inv y_inv_inv)
        ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
      = uc_eval (Gate.toUCom dim (ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev wEmax wMmax bits N
            wY wX nX nY g ginv y_inv y_inv_inv))
          * ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
          * (uc_eval (Gate.toUCom dim (ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev wEmax wMmax
              bits N wY wX nX nY g ginv y_inv y_inv_inv)))ᴴ := by
  unfold ehTwoBaseWindowedInPlaceReducedFoldAtMul_GrayBennett
    ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev
  exact foldInPlaceGrayBennett_channel wEmax wMmax bits Le N (concatWidths wY wX nY)
    (mixedScheduleV g y_inv (concatWidths wY wX nY) nY)
    (mixedInvScheduleV ginv y_inv_inv (concatWidths wY wX nY) nY) (nY + nX)
    s α e hwEM hb1 hwMmax hdim hwk hkfit hwc (nY + nX) (le_refl _)

end

/-! ## §8. Kernel-cleanliness gate. -/

#verify_clean readRev_ctrl_and
#verify_clean babbushLookupAddBennettRev_preserves_workspace
#verify_clean stepBennettRev_preserves_workspace
#verify_clean stepGrayBennett_channel
#verify_clean passBennettRev_preserves_workspace
#verify_clean passGrayBennett_channel
#verify_clean stepBennettRev_cuccaro_wellTyped
#verify_clean ehWindowPassReducedAtMul_GrayBennett_channel
#verify_clean accYSwap_preserves_workspace
#verify_clean reducedPassBennett_channel
#verify_clean ehWindowInPlaceReducedAtMul_GrayBennett_channel
#verify_clean ehWindowInPlaceReducedAtMul_BennettRev_preserves_workspace
#verify_clean ehWindowInPlaceReducedAtMul_BennettRev_wellTyped
#verify_clean foldInPlaceBennettRev_preserves_workspace
#verify_clean foldInPlaceBennettRev_wellTyped
#verify_clean foldInPlaceGrayBennett_channel
#verify_clean ehTwoBaseWindowedInPlaceReducedFoldAtMul_GrayBennett_channel

end FormalRV.Audit.GidneyEkera2021.EHGrayBennettOracleChannel
