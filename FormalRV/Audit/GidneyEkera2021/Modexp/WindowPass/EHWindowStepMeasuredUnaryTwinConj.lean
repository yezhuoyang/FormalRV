/-
  FormalRV.Audit.GidneyEkera2021.EHWindowStepMeasuredUnaryTwinConj
  ═══════════════════════════════════════════════════════════════════════════════
  R4.2 — bridge the paper-EXACT, FOLDABLE measured lookup-add window step
  (`expWindowStepOfAtMulMeasuredUnary`, self-clean read ; cuccaro ; SHARED √-release,
  exact 2.58e9 count) to the SAME twin-CONJUGATION form as the already-welded
  reversible Bennett step (`stepGrayBennett_channel`), so the whole Bennett density
  chain (step → pass → … → two-base oracle → pipeline → from-|0…0⟩ measured-density
  success ≥ 1/8 − ε) can transport ONTO the count-optimal measured-unary gadget.

  ## The value crux (D1)

  Both gadgets net-map to a `clearWord ∘ cuccaro ∘ readRev` (measured) vs
  `readRev ∘ cuccaro ∘ readRev` (reversible twin `babbushLookupAddBennettRev`)
  middle.  On a CLEAN-WORD loaded input the measured √-release ALWAYS clears the
  word to |0⟩, and the reversible twin's 2nd read XORs `T[addr]` back onto the word
  (which holds EXACTLY `T[addr]`), clearing it to |0⟩ too — and frames every OTHER
  wire.  So the two middles agree wire-by-wire.  `measuredUnary_middle_eq_bennettRev`
  proves this equality; it legitimately needs the STRONGER clean input (word + AND +
  address clean), NOT just `WorkspaceClean` — the measured release ALWAYS clears the
  word, so it equals the twin's 2nd read ONLY when the word held exactly `T[addr]`.

  ## D2 / D3 — the twin-conjugation channels

  `measuredLookupAddUnary_channel_twinConj`: the count-optimal measured gadget's
  density channel = conjugation by `babbushLookupAddBennettRev` (SAME twin as
  `babbushLookupAddCohBennett_channel`), on a per-branch `CleanUnaryLookupInput`.

  `expWindowStepOfAtMulMeasuredUnary_channel_twinConj`: the count-optimal measured
  window step's density channel = conjugation by `stepBennettRev` — the SAME
  twin-conjugation conclusion as `stepGrayBennett_channel`, on the stronger per-branch
  `CleanWindowStepMeasuredUnary` family.  Proof: reuse
  `expWindowStepOfAtMulMeasuredUnary_channel` (R4.1) to land on the `stepNetUnary`
  output family, rewrite each branch's map to `applyNat (stepBennettRev …)` via the
  middle crux D1 (the copy layers are byte-identical), then fold via
  `conj_eq_pushed_superposition (stepBennettRev …)`.

  This file is PRE-weld: it does NOT reference `BabbushOracleAncillaWeld`.
  Kernel-clean: no `sorry`/`admit`/`native_decide`/new axiom; `#verify_clean` all.
-/
import FormalRV.Audit.GidneyEkera2021.Modexp.WindowPass.EHWindowStepMeasuredUnary
import FormalRV.Audit.GidneyEkera2021.Oracle.GrayBennett.EHGrayBennettOracleChannel
import FormalRV.Shor.MeasuredBabbushLookupAddShared
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHWindowStepMeasuredUnaryTwinConj

open FormalRV.Framework
open FormalRV.Framework.Gate
open FormalRV.Framework.BaseCom
open FormalRV.BQAlgo
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.MeasuredLookupUncompute (clearWord clearWord_apply_ne)
open FormalRV.Shor.MeasuredCoherentUncompute (embedU_gate_on_superposition)
open FormalRV.Shor.MeasuredCoherentCircuit (conj_eq_pushed_superposition)
open FormalRV.Shor.MeasUncompute (EGate)
open FormalRV.Shor.MeasuredBabbushRead (babbushReadInPlace babbushReadInPlace_selects)
open FormalRV.Shor.MeasuredBabbushReadChannel
  (babbushReadInPlaceRev babbushReadInPlaceRev_agrees babbushReadInPlaceRev_wellTyped)
open FormalRV.Shor.MeasuredBabbushLookupAddShared
  (babbushLookupAddBennettRev babbushLookupAddCohBennett babbushLookupAddCohBennett_channel)
open FormalRV.Arithmetic.MeasuredSqrtUnlookup.UnaryLookupAdd
  (measuredLookupAddUnary measuredLookupAddUnary_channel CleanUnaryLookupInput)
open FormalRV.Audit.GidneyEkera2021.EHWindowStepMeasuredUnary
  (expWindowStepOfAtMulMeasuredUnary stepNetUnary CleanWindowStepMeasuredUnary
   concatAddr copyIn_clean_measuredUnary expWindowStepOfAtMulMeasuredUnary_channel)
open FormalRV.Audit.GidneyEkera2021.EHGrayBennettOracleChannel
  (stepBennettRev stepGrayBennett stepGrayBennett_channel)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulWidths mulNumWin)
open Matrix

noncomputable section

/-! ## §1. D1 — THE VALUE CRUX: the measured middle's net word-map = the Bennett twin's action.

On a `CleanUnaryLookupInput` (ctrl set, address = `v`'s bits, AND clean, word clean, `v < 2^w`),
the measured middle `clearWord ∘ cuccaro ∘ readRev` equals the reversible twin
`babbushLookupAddBennettRev = readRev ; cuccaro ; readRev` applied to the same input.

`babbushLookupAddBennettRev` unfolds (`applyNat_seq`) to `readRev (cuccaro (readRev cw))`.  On
`g2 := cuccaro (readRev cw)` the word holds `T[v]` (the 1st read loaded it, cuccaro preserved the
addend); the 2nd `readRev` XORs `T[v]` back onto the word → `false` (= `clearWord`) via
`babbushReadInPlace_selects` (transported through `babbushReadInPlaceRev_agrees`), and FRAMES every
OTHER wire — exactly what `clearWord` does (touches only the word).  Case split: word wire vs not. -/

/-- **★ D1 — the measured middle net-map EQUALS the reversible Bennett twin.** -/
theorem measuredUnary_middle_eq_bennettRev
    (w bits q_start : Nat) (T : Nat → Nat) (v : Nat) (cw : Nat → Bool)
    (hw : 0 < w) (hq : 2 * w < q_start)
    (hclean : CleanUnaryLookupInput w bits q_start T v cw) :
    clearWord (addendIdx q_start) bits
        (Gate.applyNat (cuccaro_n_bit_adder_full bits q_start)
          (Gate.applyNat (babbushReadInPlaceRev w (addendIdx q_start) bits T) cw))
      = Gate.applyNat (babbushLookupAddBennettRev w bits q_start T) cw := by
  -- addend position facts
  have hpos_high : ∀ j, j < bits → 2 * w < addendIdx q_start j := fun j _ => by
    unfold addendIdx; omega
  have hpos_inj : ∀ j k, j < bits → k < bits →
      addendIdx q_start j = addendIdx q_start k → j = k := fun j k _ _ h => by
    unfold addendIdx at h; omega
  have hctrl_ne : ∀ k, k < bits → ulookup_ctrl_idx ≠ addendIdx q_start k := fun k _ => by
    unfold ulookup_ctrl_idx addendIdx; omega
  have haddr_ne : ∀ i, i < w → ∀ k, k < bits → ulookup_address_idx i ≠ addendIdx q_start k :=
    fun i _ k _ => by unfold ulookup_address_idx addendIdx; omega
  have hand_ne : ∀ i, i < w → ∀ k, k < bits → ulookup_and_idx i ≠ addendIdx q_start k :=
    fun i _ k _ => by unfold ulookup_and_idx addendIdx; omega
  -- ── g1 = readRev cw (1st read loads T[v], frames everything else) ──
  set g1 : Nat → Bool := Gate.applyNat (babbushReadInPlaceRev w (addendIdx q_start) bits T) cw
    with hg1
  have hg1_eq : g1 = EGate.applyNat (babbushReadInPlace w (addendIdx q_start) bits T) cw := by
    rw [hg1]
    exact babbushReadInPlaceRev_agrees w bits (addendIdx q_start) T cw hpos_high
      (fun k hk => hclean.hand k hk)
  have hsel1 :
      (∀ j, j < bits → EGate.applyNat (babbushReadInPlace w (addendIdx q_start) bits T) cw
          (addendIdx q_start j) = xor (cw (addendIdx q_start j)) ((T v).testBit j))
      ∧ (∀ p, (∀ j, j < bits → p ≠ addendIdx q_start j) →
          EGate.applyNat (babbushReadInPlace w (addendIdx q_start) bits T) cw p = cw p) :=
    babbushReadInPlace_selects w bits T (addendIdx q_start) cw v hw hclean.ha
      hclean.hctrl hclean.haddr hclean.hand hpos_high hpos_inj
  have hg1_ctrl : g1 ulookup_ctrl_idx = true := by
    rw [hg1_eq, hsel1.2 _ (fun k hk => hctrl_ne k hk)]; exact hclean.hctrl
  have hg1_addr : ∀ k, k < w → g1 (ulookup_address_idx k) = v.testBit k := fun k hk => by
    rw [hg1_eq, hsel1.2 _ (fun l hl => haddr_ne k hk l hl)]; exact hclean.haddr k hk
  have hg1_and : ∀ k, k < w → g1 (ulookup_and_idx k) = false := fun k hk => by
    rw [hg1_eq, hsel1.2 _ (fun l hl => hand_ne k hk l hl)]; exact hclean.hand k hk
  have hg1_addend : ∀ j, j < bits → g1 (addendIdx q_start j) = (T v).testBit j := fun j hj => by
    rw [hg1_eq, hsel1.1 j hj, hclean.hword j hj, Bool.false_xor]
  -- ── g2 = cuccaro g1 (frames read registers below q_start, preserves the loaded addend) ──
  set g2 : Nat → Bool := Gate.applyNat (cuccaro_n_bit_adder_full bits q_start) g1 with hg2
  have hg2_ctrl : g2 ulookup_ctrl_idx = true := by
    rw [hg2, cuccaro_n_bit_adder_full_frame_below bits q_start g1 _
      (by simp only [ulookup_ctrl_idx]; omega)]; exact hg1_ctrl
  have hg2_addr : ∀ k, k < w → g2 (ulookup_address_idx k) = v.testBit k := fun k hk => by
    rw [hg2, cuccaro_n_bit_adder_full_frame_below bits q_start g1 _
      (by simp only [ulookup_address_idx]; omega)]; exact hg1_addr k hk
  have hg2_and : ∀ k, k < w → g2 (ulookup_and_idx k) = false := fun k hk => by
    rw [hg2, cuccaro_n_bit_adder_full_frame_below bits q_start g1 _
      (by simp only [ulookup_and_idx]; omega)]; exact hg1_and k hk
  have hg2_addend : ∀ j, j < bits → g2 (addendIdx q_start j) = (T v).testBit j := fun j hj => by
    rw [hg2]
    show Gate.applyNat (cuccaro_n_bit_adder_full bits q_start) g1 (q_start + 2 * j + 2) = _
    rw [(cuccaro_n_bit_adder_full_correct bits q_start g1).2.2 j hj]; exact hg1_addend j hj
  -- ── the 2nd read = the twin's release: selection facts on g2 ──
  have hg3_eq : Gate.applyNat (babbushReadInPlaceRev w (addendIdx q_start) bits T) g2
      = EGate.applyNat (babbushReadInPlace w (addendIdx q_start) bits T) g2 :=
    babbushReadInPlaceRev_agrees w bits (addendIdx q_start) T g2 hpos_high hg2_and
  have hsel2 :
      (∀ j, j < bits → EGate.applyNat (babbushReadInPlace w (addendIdx q_start) bits T) g2
          (addendIdx q_start j) = xor (g2 (addendIdx q_start j)) ((T v).testBit j))
      ∧ (∀ p, (∀ j, j < bits → p ≠ addendIdx q_start j) →
          EGate.applyNat (babbushReadInPlace w (addendIdx q_start) bits T) g2 p = g2 p) :=
    babbushReadInPlace_selects w bits T (addendIdx q_start) g2 v hw hclean.ha
      hg2_ctrl hg2_addr hg2_and hpos_high hpos_inj
  -- ── the RHS unfolds to readRev (cuccaro (readRev cw)) = readRev g2 ──
  have hRHS : Gate.applyNat (babbushLookupAddBennettRev w bits q_start T) cw
      = Gate.applyNat (babbushReadInPlaceRev w (addendIdx q_start) bits T) g2 := by
    simp only [babbushLookupAddBennettRev, Gate.applyNat_seq]; rfl
  rw [hRHS]
  -- ── wire-by-wire: word wire → both false ; off the word → both = g2 ──
  funext p
  by_cases hword : ∃ J, J < bits ∧ p = addendIdx q_start J
  · obtain ⟨J, hJ, rfl⟩ := hword
    -- LHS: clearWord clears the word wire
    rw [FormalRV.Audit.GidneyEkera2021.EHWindowStepMeasuredUnary.clearWord_word_false
          (addendIdx q_start) bits (fun x y _ _ h => by unfold addendIdx at h; omega) g2 J hJ]
    -- RHS: 2nd read XORs T[v] onto the word (which holds T[v]) → false
    rw [hg3_eq, hsel2.1 J hJ, hg2_addend J hJ, Bool.xor_self]
  · simp only [not_exists, not_and] at hword
    -- LHS: clearWord frames off the word
    rw [clearWord_apply_ne (addendIdx q_start) bits g2 p (fun k hk => hword k hk)]
    -- RHS: 2nd read frames off the addend
    rw [hg3_eq, hsel2.2 p (fun j hj => hword j hj)]

/-! ## §2. D2 — the count-optimal GADGET's twin-conjugation channel.

Same conclusion form as `babbushLookupAddCohBennett_channel`, but for the measured `measuredLookupAddUnary`.
Route: `measuredLookupAddUnary_channel` (R4.1) lands on the `clearWord ∘ cuccaro ∘ readRev` output
family; rewrite each branch by D1 to `applyNat (babbushLookupAddBennettRev …) (e i)`, then fold via
`conj_eq_pushed_superposition (babbushLookupAddBennettRev …)`. -/

/-- **★ D2 — the count-optimal measured lookup-add gadget's twin-conjugation channel.** -/
theorem measuredLookupAddUnary_channel_twinConj
    {dim : Nat} {ι : Type*} (w1 w2 bits q_start : Nat) (T : Nat → Nat)
    (s : Finset ι) (α : ι → ℂ) (e : ι → Nat → Bool) (a : ι → Nat)
    (hw : 0 < w1 + w2) (hq : 2 * (w1 + w2) < q_start)
    (hdim : q_start + 2 * bits + 1 ≤ dim)
    (hclean : ∀ i ∈ s, CleanUnaryLookupInput (w1 + w2) bits q_start T (a i) (e i)) :
    c_eval (measuredLookupAddUnary (w1 + w2) w1 w2 bits q_start T dim)
        ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
      = uc_eval (Gate.toUCom dim (babbushLookupAddBennettRev (w1 + w2) bits q_start T))
          * ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
          * (uc_eval (Gate.toUCom dim (babbushLookupAddBennettRev (w1 + w2) bits q_start T)))ᴴ := by
  set w := w1 + w2 with hwdef
  -- addend / read well-typedness of the twin (as in `stepGrayBennett_channel`:200-204)
  have hpos_lt : ∀ j, j < bits → addendIdx q_start j < dim := fun j _ => by unfold addendIdx; omega
  have hpos_high : ∀ j, j < bits → 2 * w < addendIdx q_start j := fun j _ => by
    unfold addendIdx; omega
  have hwt_readRev : Gate.WellTyped dim (babbushReadInPlaceRev w (addendIdx q_start) bits T) :=
    babbushReadInPlaceRev_wellTyped w bits (addendIdx q_start) T dim hw (by omega)
      (fun j hj => ⟨hpos_lt j hj, hpos_high j hj⟩)
  have hwt_twin : Gate.WellTyped dim (babbushLookupAddBennettRev w bits q_start T) :=
    ⟨⟨hwt_readRev, cuccaro_n_bit_adder_full_wellTyped bits q_start dim (by omega)⟩, hwt_readRev⟩
  -- R4.1 gadget channel: LHS = (∑ α • |clearWord ∘ cuccaro ∘ readRev (eᵢ)⟩)(…)ᴴ
  rw [measuredLookupAddUnary_channel w1 w2 bits q_start T s α e a hw hq hdim hclean]
  -- each branch: clearWord ∘ cuccaro ∘ readRev = applyNat twin (D1)
  have hbranch : ∀ i ∈ s,
      clearWord (addendIdx q_start) bits
          (Gate.applyNat (cuccaro_n_bit_adder_full bits q_start)
            (Gate.applyNat (babbushReadInPlaceRev w (addendIdx q_start) bits T) (e i)))
        = Gate.applyNat (babbushLookupAddBennettRev w bits q_start T) (e i) := fun i hi =>
    measuredUnary_middle_eq_bennettRev w bits q_start T (a i) (e i) hw hq (hclean i hi)
  have hsum : (∑ i ∈ s, α i • f_to_vec dim
        (clearWord (addendIdx q_start) bits
          (Gate.applyNat (cuccaro_n_bit_adder_full bits q_start)
            (Gate.applyNat (babbushReadInPlaceRev w (addendIdx q_start) bits T) (e i)))))
      = ∑ i ∈ s, α i • f_to_vec dim
          (Gate.applyNat (babbushLookupAddBennettRev w bits q_start T) (e i)) :=
    Finset.sum_congr rfl (fun i hi => by rw [hbranch i hi])
  rw [hsum]
  -- fold the twin conjugation back
  rw [conj_eq_pushed_superposition (babbushLookupAddBennettRev w bits q_start T) hwt_twin s α e]

/-! ## §3. D3 — the count-optimal STEP's twin-conjugation channel.

Same conclusion form as `stepGrayBennett_channel`, but for the measured-unary step
`expWindowStepOfAtMulMeasuredUnary`.  Route (the "easiest" one in the brief):
`expWindowStepOfAtMulMeasuredUnary_channel` (R4.1) lands on the `stepNetUnary` output family;
per branch, `stepNetUnary … (e i) = applyNat (stepBennettRev …) (e i)` because the copy layers are
byte-identical and the MIDDLES agree by D1 (discharged on the copy-in family via
`copyIn_clean_measuredUnary`); then fold via `conj_eq_pushed_superposition (stepBennettRev …)`. -/

/-- **★ D3 — the count-optimal measured-unary window step's twin-conjugation channel**
    (the SAME twin `stepBennettRev` as `stepGrayBennett_channel`). -/
theorem expWindowStepOfAtMulMeasuredUnary_channel_twinConj
    {dim : Nat} {ι : Type*}
    (w : Nat → Nat) (wEmax wMmax bits q_start w1 w2 yBase eBase : Nat)
    (T : Nat → Nat) (k j : Nat)
    (s : Finset ι) (α : ι → ℂ) (e : ι → Nat → Bool) (yv ev : ι → Nat)
    (hn : 0 < w1 + w2) (hEMeq : wEmax + wMmax = w1 + w2)
    (hq : 2 * (w1 + w2) < q_start) (hdim : q_start + 2 * bits + 1 ≤ dim)
    (hwt_copyMul : Gate.WellTyped dim (copyWindowAt ((mulWidths bits wMmax) j) (yBase + prefixW (mulWidths bits wMmax) j) 0 0))
    (hwt_copyExp : Gate.WellTyped dim (copyWindowAt (w k) (eBase + prefixW w k) 0 ((mulWidths bits wMmax) j)))
    (hjfit : j < mulNumWin bits wMmax)
    (hwsum : (mulWidths bits wMmax) j + w k ≤ wEmax + wMmax)
    (hySrc : 2 * (0 + (mulWidths bits wMmax) j) ≤ yBase + prefixW (mulWidths bits wMmax) j)
    (heSrc : 2 * ((mulWidths bits wMmax) j + w k) ≤ eBase + prefixW w k)
    (haddr_word : ∀ t j', t < wEmax + wMmax → j' < bits → ulookup_address_idx t ≠ addendIdx q_start j')
    (haddr_lt : ∀ i ∈ s, concatAddr wMmax (w k) ((mulWidths bits wMmax) j) w bits (yv i) (ev i) k j < 2 ^ (wEmax + wMmax))
    (hclean : ∀ i ∈ s, CleanWindowStepMeasuredUnary wEmax wMmax (w k) ((mulWidths bits wMmax) j) bits q_start
      yBase eBase (prefixW w k) (prefixW (mulWidths bits wMmax) j) (yv i) (ev i) (e i)) :
    c_eval (expWindowStepOfAtMulMeasuredUnary dim wEmax wMmax (w k) ((mulWidths bits wMmax) j) bits q_start w1 w2
        yBase eBase (prefixW w k) (prefixW (mulWidths bits wMmax) j) T)
        ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
      = uc_eval (Gate.toUCom dim (stepBennettRev wEmax wMmax (w k) ((mulWidths bits wMmax) j) bits q_start
            yBase eBase (prefixW w k) (prefixW (mulWidths bits wMmax) j) T))
          * ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
          * (uc_eval (Gate.toUCom dim (stepBennettRev wEmax wMmax (w k) ((mulWidths bits wMmax) j) bits q_start
              yBase eBase (prefixW w k) (prefixW (mulWidths bits wMmax) j) T)))ᴴ := by
  set wMj := (mulWidths bits wMmax) j with hwMj
  set jOff := prefixW (mulWidths bits wMmax) j with hjOff
  set eOff := prefixW w k with heOff
  -- W abbreviates the read width; `hEMeq : wEmax + wMmax = w1 + w2` connects it to `hn`/`hq`.
  have hWn : 0 < wEmax + wMmax := by rw [hEMeq]; exact hn
  have hWq : 2 * (wEmax + wMmax) < q_start := by rw [hEMeq]; exact hq
  -- ── well-typedness of the reversible twin step `stepBennettRev` (as in stepGrayBennett_channel:200-206) ──
  have hpos_lt : ∀ jj, jj < bits → addendIdx q_start jj < dim := fun jj _ => by
    unfold addendIdx; omega
  have hpos_high : ∀ jj, jj < bits → 2 * (wEmax + wMmax) < addendIdx q_start jj := fun jj _ => by
    unfold addendIdx; omega
  have hwt_readRev : Gate.WellTyped dim (babbushReadInPlaceRev (wEmax + wMmax) (addendIdx q_start) bits T) :=
    babbushReadInPlaceRev_wellTyped (wEmax + wMmax) bits (addendIdx q_start) T dim hWn (by omega)
      (fun jj hjj => ⟨hpos_lt jj hjj, hpos_high jj hjj⟩)
  have hwt_lookupRev : Gate.WellTyped dim (babbushLookupAddBennettRev (wEmax + wMmax) bits q_start T) :=
    ⟨⟨hwt_readRev, cuccaro_n_bit_adder_full_wellTyped bits q_start dim (by omega)⟩, hwt_readRev⟩
  have hwt_step : Gate.WellTyped dim
      (stepBennettRev wEmax wMmax (w k) wMj bits q_start yBase eBase eOff jOff T) :=
    ⟨⟨⟨⟨hwt_copyMul, hwt_copyExp⟩, hwt_lookupRev⟩, hwt_copyExp⟩, hwt_copyMul⟩
  -- ── R4.1 gadget-step channel: LHS = (∑ α • |stepNetUnary (eᵢ)⟩)(…)ᴴ ──
  rw [expWindowStepOfAtMulMeasuredUnary_channel w wEmax wMmax bits q_start w1 w2 yBase eBase T k j
        s α e yv ev hn hEMeq hq hdim hwt_copyMul hwt_copyExp hjfit hwsum hySrc heSrc haddr_word
        haddr_lt hclean]
  -- ── per branch: stepNetUnary = applyNat stepBennettRev (copy layers identical; middles agree by D1) ──
  have hbranch : ∀ i ∈ s,
      stepNetUnary w wEmax wMmax bits q_start yBase eBase T k j (e i)
        = Gate.applyNat (stepBennettRev wEmax wMmax (w k) wMj bits q_start yBase eBase eOff jOff T) (e i) := by
    intro i hi
    -- the copy-in family and its clean guard (produces a CleanUnaryLookupInput at concatAddr)
    have hcm := copyIn_clean_measuredUnary w wEmax wMmax bits q_start yBase eBase
      (yv i) (ev i) k j T (e i) hjfit hwsum hySrc heSrc haddr_word (haddr_lt i hi) (hclean i hi)
    -- name the copy-in state cw = copyExp (copyMul (e i))
    set cw : Nat → Bool :=
      Gate.applyNat (copyWindowAt (w k) (eBase + eOff) 0 wMj)
        (Gate.applyNat (copyWindowAt wMj (yBase + jOff) 0 0) (e i)) with hcwdef
    -- D1 on the copy-in state: the two middles agree
    have hmid := measuredUnary_middle_eq_bennettRev (wEmax + wMmax) bits q_start T
      (concatAddr wMmax (w k) wMj w bits (yv i) (ev i) k j) cw hWn hWq hcm
    -- unfold both sides; copy layers match, middles = D1
    show Gate.applyNat (copyWindowAt wMj (yBase + jOff) 0 0)
          (Gate.applyNat (copyWindowAt (w k) (eBase + eOff) 0 wMj)
            (clearWord (addendIdx q_start) bits
              (Gate.applyNat (cuccaro_n_bit_adder_full bits q_start)
                (Gate.applyNat (babbushReadInPlaceRev (wEmax + wMmax) (addendIdx q_start) bits T) cw)))) = _
    rw [hmid]
    simp only [stepBennettRev, babbushLookupAddBennettRev, Gate.applyNat_seq]
    rfl
  have hsum : (∑ i ∈ s, α i • f_to_vec dim
        (stepNetUnary w wEmax wMmax bits q_start yBase eBase T k j (e i)))
      = ∑ i ∈ s, α i • f_to_vec dim
          (Gate.applyNat (stepBennettRev wEmax wMmax (w k) wMj bits q_start yBase eBase eOff jOff T) (e i)) :=
    Finset.sum_congr rfl (fun i hi => by rw [hbranch i hi])
  rw [hsum]
  -- fold the twin conjugation back
  rw [conj_eq_pushed_superposition
        (stepBennettRev wEmax wMmax (w k) wMj bits q_start yBase eBase eOff jOff T) hwt_step s α e]

/-! ## §4. Non-vacuity — a concrete clean window-step / clean-unary input (reusing R4.1's layouts). -/

/-- Non-vacuity of D1/D2's clean guard (`CleanUnaryLookupInput`, with a NONZERO looked-up value),
    reusing `MeasuredLookupAddUnary`'s layout (`w = 1`, `bits = 1`, `a = 0`, `T ≡ 1`, `q_start = 4`). -/
example :
    CleanUnaryLookupInput 1 1 4 (fun _ => 1) 0 (fun p => decide (p = ulookup_ctrl_idx)) := by
  refine
    { hctrl := by simp
      haddr := ?_
      hand := ?_
      hword := ?_
      ha := by decide }
  · intro k hk; obtain rfl : k = 0 := by omega
    simp only [ulookup_address_idx, ulookup_ctrl_idx]; decide
  · intro k hk; obtain rfl : k = 0 := by omega
    simp only [ulookup_and_idx, ulookup_ctrl_idx]; decide
  · intro j hj; obtain rfl : j = 0 := by omega
    simp only [addendIdx, ulookup_ctrl_idx]; decide

/-- Non-vacuity of D3's clean window-step guard (`CleanWindowStepMeasuredUnary`), reusing R4.1's
    layout (`wEmax = 1`, `wMmax = 0`, `wk = 1`, `wMj = 0`, `bits = 1`, `q_start = 4`). -/
example :
    CleanWindowStepMeasuredUnary 1 0 1 0 1 4 10 12 0 0 0 0
      (fun p => decide (p = ulookup_ctrl_idx)) := by
  refine
    { hctrl := by simp
      hand := ?_
      haddr_cl := ?_
      hword := ?_
      hy := ?_
      he := ?_ }
  · intro k hk; obtain rfl : k = 0 := by omega
    simp only [ulookup_and_idx, ulookup_ctrl_idx]; decide
  · intro t ht; obtain rfl : t = 0 := by omega
    simp only [ulookup_address_idx, ulookup_ctrl_idx]; decide
  · intro j hj; obtain rfl : j = 0 := by omega
    simp only [addendIdx, ulookup_ctrl_idx]; decide
  · intro i hi; omega
  · intro i hi; obtain rfl : i = 0 := by omega
    simp only [ulookup_ctrl_idx]; decide

/-! ## §5. Kernel-cleanliness certificates. -/

#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowStepMeasuredUnaryTwinConj.measuredUnary_middle_eq_bennettRev
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowStepMeasuredUnaryTwinConj.measuredLookupAddUnary_channel_twinConj
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowStepMeasuredUnaryTwinConj.expWindowStepOfAtMulMeasuredUnary_channel_twinConj

end -- noncomputable section

end FormalRV.Audit.GidneyEkera2021.EHWindowStepMeasuredUnaryTwinConj
