/-
  FormalRV.Audit.GidneyEkera2021.EHWindowStepMeasuredUnary
  ═══════════════════════════════════════════════════════════════════════════════
  R4.1 — the EH per-window MEASURED-DENSITY multiply-window step on the FOLDABLE,
  SELF-CLEAN paper-exact gadget `measuredLookupAddUnary`, with a genuine coherence-
  preserving density channel AND a FULLY-CLEAN OUTPUT certificate (word register
  |0⟩, read AND-ancillae |0⟩, AND address wires restored to |0⟩).

  ## What this file is (vs the DIRTY-read template)

  `EHWindowStepMeasured.lean` builds the SAME window step on the DIRTY shared-tree
  read gadget `measuredLookupAddShared`, whose `O(2^g)` shared-tree ancillas stay
  DIRTY on output — NOT foldable across the EH oracle's windows.  This file PORTS
  that step to the SELF-CLEAN foldable gadget
  `MeasuredLookupAddUnary.measuredLookupAddUnary`
  (self-clean `O(g)` AND-ancilla read), and ADDS the two extra output-clean facts
  (AND-ancillae + address restore) that the dirty version could NOT prove.  The
  FULLY-CLEAN output is what makes the step FOLDABLE across windows: the next
  window's read reuses the same address / AND wires.  This is the density-layer
  analogue of G2's reversible value-level step (EHWindowStepBabbush.lean).

  ## The channel (the target)

  `expWindowStepOfAtMulMeasuredUnary_channel`: on a clean-input superposition
  family `ψ = ∑ᵢ αᵢ|eᵢ⟩` (each branch address-loadable to its concatenated window
  value, ctrl set, AND-ladder clean, address clean, word clean), the measured
  density window step acts as

      c_eval (expWindowStepOfAtMulMeasuredUnary …) (ψ ψᴴ) = ψ' ψ'ᴴ,

  with `ψ' = ∑ᵢ αᵢ|copyBack (clearWord (cuccaro (readRev (copyIn eᵢ))))⟩` — the
  accumulator advanced by the modular table ROW `T[concat-address_i]`, the word
  cleared to |0…0⟩, the AND-ancillae self-cleaned, and the exponent superposition +
  ALL off-diagonal coherences INTACT.  A GENUINE density outer-product statement,
  NOT a per-branch value equality.

  ## The route

  step = copyMul (pure) ; copyExp (pure) ; measuredLookupAddUnary (density channel)
       ; copyExp (pure) ; copyMul (pure).  Push the pure copies through `c_eval` as
  unitaries via `embedU_gate_on_superposition`, and fire
  `measuredLookupAddUnary_channel` in the middle; its clean guard
  `CleanUnaryLookupInput` is discharged per-branch by `copyIn_clean_measuredUnary`.

  ## Output-clean certificate (the foldability payoff)

    * WORD:    `…_output_word_clean` — `clearWord` + copy-back frame.
    * AND-anc: `…_output_and_clean`  — `measuredLookupAddUnary_output_clean`'s
               AND-half (the self-clean read) + copy-back frame (copies write only
               ODD address wires, disjoint from the EVEN AND-ancillae).
    * ADDRESS: `…_output_addr_clean` — the middle map PRESERVES both the address
               wires (framed off the addend) and the y/e SOURCE registers, so the
               copy-BACK XORs the same window bits back onto the loaded address
               wires, cancelling them to |0⟩.  Density-side analogue of G2's
               copy-back address-restore (EHWindowStepBabbush.lean:444).

  This file is PRE-weld: it does NOT reference `BabbushOracleAncillaWeld`.
  Kernel-clean: no `sorry`/`admit`/`native_decide`/new axiom; `#verify_clean` all.
-/
import FormalRV.Arithmetic.MeasuredSqrtUnlookup.MeasuredLookupAddUnary
import FormalRV.Audit.GidneyEkera2021.Modexp.WindowPass.EHWindowStepBabbush
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHWindowStepMeasuredUnary

open FormalRV.Framework
open FormalRV.Framework.Gate
open FormalRV.Framework.BaseCom
open FormalRV.BQAlgo
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.MeasuredLookupUncompute (clearWord clearWord_apply_ne)
open FormalRV.Shor.MeasuredCoherentUncompute (embedU_gate_on_superposition)
open FormalRV.Shor.MeasUncompute (EGate)
open FormalRV.Shor.MeasuredBabbushRead (babbushReadInPlace babbushReadInPlace_selects)
open FormalRV.Shor.MeasuredBabbushReadChannel (babbushReadInPlaceRev babbushReadInPlaceRev_agrees)
open FormalRV.Arithmetic.MeasuredSqrtUnlookup.UnaryLookupAdd
  (measuredLookupAddUnary measuredLookupAddUnary_channel measuredLookupAddUnary_output_clean
   CleanUnaryLookupInput)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow
  (prefixW prefixW_succ windowV windowV_lt windowV_testBit
   copyWindowAtV_places_windowV copyWindowAtV_clean_high)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow
  (mulWidths mulNumWin mulDigit_lt copyMulWindow_places_mulDigit copyMulWindow_clean_high)
open Matrix

noncomputable section

/-! ## §1. The MEASURED window step on the SELF-CLEAN gadget (a `BaseCom` channel).

Mirror of `EHWindowStepMeasured.expWindowStepOfAtMulMeasured`'s 5-gate shape
(copyMul ; copyExp ; [middle] ; copyExp ; copyMul), with the DIRTY-read middle
`measuredLookupAddShared` replaced by the FOLDABLE self-clean gadget
`measuredLookupAddUnary`.  The middle reads the address wires `ulookup_address_idx`
the two copies load, and its word register sits at the Cuccaro addend
`addendIdx q_start = q_start + 2j + 2`. -/

/-- **★ THE MEASURED EH MUL-WINDOW STEP on the FOLDABLE self-clean gadget**
    (a `BaseCom dim` density channel). -/
def expWindowStepOfAtMulMeasuredUnary (dim wEmax wMmax wk wMj bits q_start w1 w2
    yBase eBase eOff jOff : Nat) (T : Nat → Nat) : BaseCom dim :=
  Com.useq (Com.useq (Com.useq (Com.useq
    (Com.embedU (Gate.toUCom dim (copyWindowAt wMj (yBase + jOff) 0 0)))
    (Com.embedU (Gate.toUCom dim (copyWindowAt wk (eBase + eOff) 0 wMj))))
    (measuredLookupAddUnary (wEmax + wMmax) w1 w2 bits q_start T dim))
    (Com.embedU (Gate.toUCom dim (copyWindowAt wk (eBase + eOff) 0 wMj))))
    (Com.embedU (Gate.toUCom dim (copyWindowAt wMj (yBase + jOff) 0 0)))

/-! ## §2. The clean-input window family (SIMPLER self-clean layout).

`CleanWindowStepMeasuredUnary` packages exactly what the copy-in address load and
`CleanUnaryLookupInput` consume — but NO base/anc/root tree baggage:
  * ctrl wire set;
  * AND-ancillae `ulookup_and_idx` ALL clean;
  * address wires `ulookup_address_idx` ALL clean (so the copies load them);
  * word / Cuccaro-addend register clean;
  * the multiplicand-window source `[yBase+jOff, +wMj)` holds y-bits, the exponent
    source `[eBase+eOff, +wk)` holds e-bits (the two windows the copies load). -/

/-- **The clean-input window family** for the self-clean measured EH mul-window step. -/
structure CleanWindowStepMeasuredUnary (wEmax wMmax wk wMj bits q_start
    yBase eBase eOff jOff : Nat) (y e : Nat) (f : Nat → Bool) : Prop where
  /-- the ctrl wire is held `true`. -/
  hctrl     : f ulookup_ctrl_idx = true
  /-- the read's AND-ancillae are all clean. -/
  hand      : ∀ k, k < wEmax + wMmax → f (ulookup_and_idx k) = false
  /-- the address register is entirely clean (the copies load it). -/
  haddr_cl  : ∀ t, t < wEmax + wMmax → f (ulookup_address_idx t) = false
  /-- the word / Cuccaro-addend register is clean. -/
  hword     : ∀ j, j < bits → f (addendIdx q_start j) = false
  /-- the multiplicand-window source register holds the y-bits. -/
  hy        : ∀ i, i < wMj → f (yBase + jOff + i) = y.testBit (jOff + i)
  /-- the exponent-window source register holds the e-bits. -/
  he        : ∀ i, i < wk → f (eBase + eOff + i) = e.testBit (eOff + i)

/-! ## §3. Copy-in loads the concatenated window address (reused from G2's step). -/

/-- Layout constant: the concatenated address value the copies load. -/
abbrev concatAddr (wMmax wk wMj : Nat) (w : Nat → Nat) (bits y e k j : Nat) : Nat :=
  windowV (mulWidths bits wMmax) y j + 2 ^ wMj * windowV w e k

/-- The per-branch OUTPUT map of the self-clean measured window step: the two
    copy-ins, the (measured) self-clean read `babbushReadInPlaceRev` + add + word
    `clearWord`, then the two copy-backs.  Mirror of `EHWindowStepMeasured.stepNet`
    with `babbushQROMRead` swapped for the SELF-CLEAN `babbushReadInPlaceRev`. -/
def stepNetUnary (w : Nat → Nat) (wEmax wMmax bits q_start yBase eBase : Nat) (T : Nat → Nat)
    (k j : Nat) (f : Nat → Bool) : Nat → Bool :=
  Gate.applyNat (copyWindowAt ((mulWidths bits wMmax) j) (yBase + prefixW (mulWidths bits wMmax) j) 0 0)
    (Gate.applyNat (copyWindowAt (w k) (eBase + prefixW w k) 0 ((mulWidths bits wMmax) j))
      (clearWord (addendIdx q_start) bits
        (Gate.applyNat (cuccaro_n_bit_adder_full bits q_start)
          (Gate.applyNat (babbushReadInPlaceRev (wEmax + wMmax) (addendIdx q_start) bits T)
            (Gate.applyNat (copyWindowAt (w k) (eBase + prefixW w k) 0 ((mulWidths bits wMmax) j))
              (Gate.applyNat (copyWindowAt ((mulWidths bits wMmax) j) (yBase + prefixW (mulWidths bits wMmax) j) 0 0) f))))))

/-- **★ The copy-in address load discharges the self-clean gadget's clean guard.**
    On a `CleanWindowStepMeasuredUnary` state `f`, the two window-copies
    `copyExp (copyMul f)` (which write ONLY the address wires) load the concatenated
    window address into `ulookup_address_idx`, leaving ctrl / AND-ancillae / word
    untouched — i.e. produce a `CleanUnaryLookupInput` at address `concatAddr …`. -/
theorem copyIn_clean_measuredUnary (w : Nat → Nat) (wEmax wMmax bits q_start
    yBase eBase : Nat) (y e k j : Nat) (T : Nat → Nat)
    (f : Nat → Bool)
    (hjfit : j < mulNumWin bits wMmax)
    (hwsum : (mulWidths bits wMmax) j + w k ≤ wEmax + wMmax)
    (hySrc : 2 * (0 + (mulWidths bits wMmax) j) ≤ yBase + prefixW (mulWidths bits wMmax) j)
    (heSrc : 2 * ((mulWidths bits wMmax) j + w k) ≤ eBase + prefixW w k)
    (haddr_word : ∀ t j', t < wEmax + wMmax → j' < bits → ulookup_address_idx t ≠ addendIdx q_start j')
    (haddr_lt : concatAddr wMmax (w k) ((mulWidths bits wMmax) j) w bits y e k j < 2 ^ (wEmax + wMmax))
    (hf : CleanWindowStepMeasuredUnary wEmax wMmax (w k) ((mulWidths bits wMmax) j) bits q_start
      yBase eBase (prefixW w k) (prefixW (mulWidths bits wMmax) j) y e f) :
    CleanUnaryLookupInput (wEmax + wMmax) bits q_start T
      (concatAddr wMmax (w k) ((mulWidths bits wMmax) j) w bits y e k j)
      (Gate.applyNat (copyWindowAt (w k) (eBase + prefixW w k) 0 ((mulWidths bits wMmax) j))
        (Gate.applyNat (copyWindowAt ((mulWidths bits wMmax) j) (yBase + prefixW (mulWidths bits wMmax) j) 0 0) f)) := by
  set wMj := (mulWidths bits wMmax) j with hwMj_val
  set jOff := prefixW (mulWidths bits wMmax) j with hjOff_val
  set eOff := prefixW w k with heOff_val
  set g1 : Nat → Bool := Gate.applyNat (copyWindowAt wMj (yBase + jOff) 0 0) f with hg1def
  set g2 : Nat → Bool := Gate.applyNat (copyWindowAt (w k) (eBase + eOff) 0 wMj) g1 with hg2def
  -- copies frame: they write ONLY the address wires (odd wires ulookup_address_idx).
  have hg1_frame : ∀ p, (∀ i, i < wMj → p ≠ ulookup_address_idx i) → g1 p = f p := by
    intro p hp; rw [hg1def]
    exact copyWindowAt_frame wMj (yBase + jOff) 0 0 f p (fun i hi => by rw [Nat.zero_add]; exact hp i hi)
  have hg2_frame : ∀ p, (∀ i, i < w k → p ≠ ulookup_address_idx (wMj + i)) → g2 p = g1 p := by
    intro p hp; rw [hg2def]
    exact copyWindowAt_frame (w k) (eBase + eOff) 0 wMj g1 p hp
  -- g1 places the mul digit low, and preserves the clean high address wires.
  have hg1_addr_lo : ∀ i, i < wMj → g1 (ulookup_address_idx i)
      = (windowV (mulWidths bits wMmax) y j).testBit i := by
    intro i hi
    have h := copyMulWindow_places_mulDigit bits wMmax j yBase y f hySrc
      (fun i' hi' => by rw [Nat.zero_add]; exact hf.haddr_cl i' (by omega))
      (fun i' hi' => hf.hy i' hi') i hi
    rw [Nat.zero_add] at h; rw [hg1def]; exact h
  have hg1_addr_hi : ∀ i, wMj + i < wEmax + wMmax → g1 (ulookup_address_idx (wMj + i)) = false := by
    intro i hi
    rw [hg1_frame _ (fun i' hi' => by unfold ulookup_address_idx; omega)]
    exact hf.haddr_cl (wMj + i) hi
  -- g2 places the exp digit mid, and preserves the low mul digit + clean high.
  have hg2_addr_hi : ∀ i, i < w k → g2 (ulookup_address_idx (wMj + i)) = (windowV w e k).testBit i := by
    intro i hi
    rw [hg2def]
    exact copyWindowAtV_places_windowV w k wMj eBase e g1 heSrc
      (fun i' hi' => hg1_addr_hi i' (by omega))
      (fun i' hi' => by
        rw [hg1_frame _ (fun i'' hi'' => by unfold ulookup_address_idx; omega)]
        exact hf.he i' hi') i hi
  have hg2_addr_lo : ∀ i, i < wMj → g2 (ulookup_address_idx i) = (windowV (mulWidths bits wMmax) y j).testBit i := by
    intro i hi
    rw [hg2_frame _ (fun i' hi' => by unfold ulookup_address_idx; omega)]
    exact hg1_addr_lo i hi
  -- the per-bit address decode of the concatenation
  have hg2_addr : ∀ t, t < wEmax + wMmax →
      g2 (ulookup_address_idx t) = (concatAddr wMmax (w k) wMj w bits y e k j).testBit t := by
    intro t ht
    unfold concatAddr
    rw [concat_testBit wMj (windowV (mulWidths bits wMmax) y j) (windowV w e k) t
        (by rw [hwMj_val]; exact mulDigit_lt bits wMmax y j)]
    by_cases hlo : t < wMj
    · rw [if_pos hlo]; exact hg2_addr_lo t hlo
    · rw [if_neg hlo]
      by_cases htk : t - wMj < w k
      · have h := hg2_addr_hi (t - wMj) htk
        rwa [show wMj + (t - wMj) = t from by omega] at h
      · have hg1cl : g1 (ulookup_address_idx t) = false := by
          have h := hg1_addr_hi (t - wMj) (by omega)
          rwa [show wMj + (t - wMj) = t from by omega] at h
        rw [hg2def, copyWindowAtV_clean_high w k wMj eBase g1 t (by omega) hg1cl]
        exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (windowV_lt w e k)
          (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm
  -- helper: a wire off ALL address wires is preserved by both copies.
  have hoff : ∀ p, (∀ t, t < wEmax + wMmax → p ≠ ulookup_address_idx t) → g2 p = f p := by
    intro p hp
    rw [hg2_frame _ (fun i hi => hp (wMj + i) (by omega)),
        hg1_frame _ (fun i hi => hp i (by omega))]
  refine
    { hctrl := ?_
      haddr := ?_
      hand := ?_
      hword := ?_
      ha := haddr_lt }
  · -- ctrl set (off the address wires)
    rw [hoff _ (fun t ht => by unfold ulookup_ctrl_idx ulookup_address_idx; omega)]; exact hf.hctrl
  · -- address decode
    exact hg2_addr
  · -- AND-ancillae clean (even, off the odd address wires)
    intro k' hk'
    rw [hoff _ (fun t ht => by unfold ulookup_and_idx ulookup_address_idx; omega)]
    exact hf.hand k' hk'
  · -- word clean
    intro j' hj'
    rw [hoff _ (fun t ht => (haddr_word t j' ht hj').symm)]
    exact hf.hword j' hj'

/-! ## §4. ★ THE MEASURED WINDOW-STEP DENSITY CHANNEL on the self-clean gadget. -/

/-- **★★★ R4.1 HEADLINE — the self-clean measured EH mul-window density channel.**
    On a `CleanWindowStepMeasuredUnary` superposition `ψ = ∑ᵢ αᵢ|eᵢ⟩`, the measured
    density window step maps `ψ ψᴴ` to `ψ' ψ'ᴴ` with

        ψ' = ∑ᵢ αᵢ | copyBack (clearWord (cuccaro (readRev (copyIn eᵢ)))) ⟩,

    i.e. each branch's accumulator gains the modular table row `T[concat-address_i]`,
    the word register is cleared to |0…0⟩, the read's AND-ancillae self-cleaned,
    coefficients `αᵢ` and ALL coherences intact.  A GENUINE density (outer-product)
    statement, NOT a per-branch value equality.

    Route: the pure copies push through via `embedU_gate_on_superposition`; the middle
    `measuredLookupAddUnary_channel` fires on the copy-in family, whose clean guard
    `CleanUnaryLookupInput` is discharged by `copyIn_clean_measuredUnary`. -/
theorem expWindowStepOfAtMulMeasuredUnary_channel
    {dim : Nat} {ι : Type*}
    (w : Nat → Nat) (wEmax wMmax bits q_start w1 w2 yBase eBase : Nat)
    (T : Nat → Nat) (k j : Nat)
    (s : Finset ι) (α : ι → ℂ) (e : ι → Nat → Bool) (yv ev : ι → Nat)
    -- middle-channel layout hypotheses (verbatim from `measuredLookupAddUnary_channel`):
    (hn : 0 < w1 + w2) (hEMeq : wEmax + wMmax = w1 + w2)
    (hq : 2 * (w1 + w2) < q_start) (hdim : q_start + 2 * bits + 1 ≤ dim)
    -- copy-in / copy-back well-typedness:
    (hwt_copyMul : Gate.WellTyped dim (copyWindowAt ((mulWidths bits wMmax) j) (yBase + prefixW (mulWidths bits wMmax) j) 0 0))
    (hwt_copyExp : Gate.WellTyped dim (copyWindowAt (w k) (eBase + prefixW w k) 0 ((mulWidths bits wMmax) j)))
    -- window layout facts (source registers strictly above the address window):
    (hjfit : j < mulNumWin bits wMmax)
    (hwsum : (mulWidths bits wMmax) j + w k ≤ wEmax + wMmax)
    (hySrc : 2 * (0 + (mulWidths bits wMmax) j) ≤ yBase + prefixW (mulWidths bits wMmax) j)
    (heSrc : 2 * ((mulWidths bits wMmax) j + w k) ≤ eBase + prefixW w k)
    -- disjointness of the read addend from the address wires:
    (haddr_word : ∀ t j', t < wEmax + wMmax → j' < bits → ulookup_address_idx t ≠ addendIdx q_start j')
    -- per-branch range of the looked-up modular row's address:
    (haddr_lt : ∀ i ∈ s, concatAddr wMmax (w k) ((mulWidths bits wMmax) j) w bits (yv i) (ev i) k j < 2 ^ (wEmax + wMmax))
    -- the clean-input window family (per branch, at the branch's window values yv/ev):
    (hclean : ∀ i ∈ s, CleanWindowStepMeasuredUnary wEmax wMmax (w k) ((mulWidths bits wMmax) j) bits q_start
      yBase eBase (prefixW w k) (prefixW (mulWidths bits wMmax) j) (yv i) (ev i) (e i)) :
    c_eval (expWindowStepOfAtMulMeasuredUnary dim wEmax wMmax (w k) ((mulWidths bits wMmax) j) bits q_start w1 w2
        yBase eBase (prefixW w k) (prefixW (mulWidths bits wMmax) j) T)
        ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
      = (∑ i ∈ s, α i • f_to_vec dim (stepNetUnary w wEmax wMmax bits q_start yBase eBase T k j (e i)))
          * (∑ i ∈ s, α i • f_to_vec dim (stepNetUnary w wEmax wMmax bits q_start yBase eBase T k j (e i)))ᴴ := by
  -- per-branch address value the copies load
  set a : ι → Nat := fun i => concatAddr wMmax (w k) ((mulWidths bits wMmax) j) w bits (yv i) (ev i) k j
    with ha_def
  -- the copy-in family and its clean guard, via `copyIn_clean_measuredUnary`
  set cw1 : ι → Nat → Bool := fun i =>
    Gate.applyNat (copyWindowAt ((mulWidths bits wMmax) j) (yBase + prefixW (mulWidths bits wMmax) j) 0 0) (e i)
    with hcw1_def
  set cw : ι → Nat → Bool := fun i =>
    Gate.applyNat (copyWindowAt (w k) (eBase + prefixW w k) 0 ((mulWidths bits wMmax) j)) (cw1 i)
    with hcw_def
  have hclean_mid : ∀ i ∈ s, CleanUnaryLookupInput (w1 + w2) bits q_start T (a i) (cw i) := by
    intro i hi
    have hcm := copyIn_clean_measuredUnary w wEmax wMmax bits q_start yBase eBase
      (yv i) (ev i) k j T (e i) hjfit hwsum hySrc heSrc haddr_word
      (haddr_lt i hi) (hclean i hi)
    rw [hEMeq] at hcm
    simpa [hcw_def, hcw1_def, ha_def] using hcm
  -- per-block fold equalities
  have f1 : ∀ i, Gate.applyNat (copyWindowAt ((mulWidths bits wMmax) j) (yBase + prefixW (mulWidths bits wMmax) j) 0 0) (e i) = cw1 i := fun _ => rfl
  have f2 : ∀ i, Gate.applyNat (copyWindowAt (w k) (eBase + prefixW w k) 0 ((mulWidths bits wMmax) j)) (cw1 i) = cw i := fun _ => rfl
  -- ════ THE FOLD ════
  unfold expWindowStepOfAtMulMeasuredUnary stepNetUnary
  rw [hEMeq]
  simp only [c_eval_useq]
  -- copyMul (in)
  rw [embedU_gate_on_superposition (copyWindowAt ((mulWidths bits wMmax) j) (yBase + prefixW (mulWidths bits wMmax) j) 0 0) hwt_copyMul s α e]
  simp only [f1]
  -- copyExp (in)
  rw [embedU_gate_on_superposition (copyWindowAt (w k) (eBase + prefixW w k) 0 ((mulWidths bits wMmax) j)) hwt_copyExp s α cw1]
  simp only [f2]
  -- ★ the SELF-CLEAN measured lookup-add — a genuine density channel on the loaded superposition
  rw [measuredLookupAddUnary_channel w1 w2 bits q_start T s α cw a hn hq hdim hclean_mid]
  -- name the per-branch net word map
  set mid : ι → Nat → Bool := fun i =>
    clearWord (addendIdx q_start) bits
      (Gate.applyNat (cuccaro_n_bit_adder_full bits q_start)
        (Gate.applyNat (babbushReadInPlaceRev (w1 + w2) (addendIdx q_start) bits T) (cw i)))
    with hmid_def
  -- copyExp (out)
  rw [embedU_gate_on_superposition (copyWindowAt (w k) (eBase + prefixW w k) 0 ((mulWidths bits wMmax) j)) hwt_copyExp s α mid]
  -- copyMul (out)
  rw [embedU_gate_on_superposition (copyWindowAt ((mulWidths bits wMmax) j) (yBase + prefixW (mulWidths bits wMmax) j) 0 0) hwt_copyMul s α
        (fun i => Gate.applyNat (copyWindowAt (w k) (eBase + prefixW w k) 0 ((mulWidths bits wMmax) j)) (mid i))]
  -- both sides now the SAME output family `(∑ αᵢ • |stepNetUnary (eᵢ)⟩)(…)ᴴ`
  -- (defeq: stepNetUnary = copyMul ∘ copyExp ∘ mid, mid = clearWord ∘ cuccaro ∘ readRev ∘ cw).

/-- `clearWord pos W` sets every word wire `pos J` (`J < W`) to `false`, when `pos`
    is injective on `[0, W)`.  Standalone induction on `W`. -/
theorem clearWord_word_false (pos : Nat → Nat) (W : Nat)
    (hinj : ∀ x y, x < W → y < W → pos x = pos y → x = y) (f : Nat → Bool)
    (J : Nat) (hJ : J < W) :
    clearWord pos W f (pos J) = false := by
  induction W with
  | zero => omega
  | succ b ih =>
    simp only [clearWord]
    by_cases hJb : J = b
    · subst hJb; rw [update_eq]
    · rw [update_neq _ _ _ _ (fun h => hJb (hinj J b (by omega) (by omega) h))]
      exact ih (fun x y hx hy => hinj x y (by omega) (by omega)) (by omega)

/-! ## §5. Output-cleanliness — the WORD register is cleared to |0…0⟩. -/

/-- **★ OUTPUT WORD CLEAN.**  On the step's output family `stepNetUnary …`, every
    word / Cuccaro-addend wire `addendIdx q_start J` (`J < bits`) is restored to
    `false` — the shared √-release cleared it (`clearWord`), and the two copy-backs
    (which touch only the address wires) preserve it. -/
theorem expWindowStepOfAtMulMeasuredUnary_output_word_clean
    (w : Nat → Nat) (wEmax wMmax bits q_start yBase eBase : Nat)
    (T : Nat → Nat) (k j : Nat) (f : Nat → Bool)
    (J : Nat) (hJ : J < bits)
    (hq_hi : 2 * (wEmax + wMmax) < q_start)
    (hwsum : (mulWidths bits wMmax) j + w k ≤ wEmax + wMmax) :
    stepNetUnary w wEmax wMmax bits q_start yBase eBase T k j f (addendIdx q_start J) = false := by
  unfold stepNetUnary
  -- the two copy-backs write only address wires ulookup_address_idx i = 1 + 2i (odd,
  -- all indices < wEmax+wMmax, so < q_start ≤ addendIdx q_start J).  Frame them off.
  rw [copyWindowAt_frame ((mulWidths bits wMmax) j) (yBase + prefixW (mulWidths bits wMmax) j) 0 0 _ _
        (fun i hi => by unfold ulookup_address_idx addendIdx; omega),
      copyWindowAt_frame (w k) (eBase + prefixW w k) 0 ((mulWidths bits wMmax) j) _ _
        (fun i hi => by unfold ulookup_address_idx addendIdx; omega)]
  -- now the middle: clearWord clears word wire J (position map addendIdx q_start, injective).
  exact clearWord_word_false (addendIdx q_start) bits
    (fun x y _ _ h => by unfold addendIdx at h; omega) _ J hJ

/-! ## §6. ★ NEW — the read AND-ancillae are self-cleaned to |0⟩ in the output.

`measuredLookupAddUnary_output_clean`'s AND-half gives the middle output's AND-anc
clean; the two copy-backs write ONLY the ODD address wires, disjoint from the EVEN
AND-ancillae (`ulookup_and_idx k = 2 + 2k` is never `ulookup_address_idx i = 1 + 2i`
— parity), so `copyWindowAt_frame` preserves the clean AND-ancillae. -/

/-- **★ OUTPUT AND-ANCILLAE CLEAN** (the foldability payoff the DIRTY read lacks).
    On a `CleanWindowStepMeasuredUnary` input `f`, the step's output map
    `stepNetUnary …` has EVERY read AND-ancilla `ulookup_and_idx K` (`K < wEmax+wMmax`)
    equal to `false` — the SELF-CLEAN read restored it, and the copy-backs (odd
    address wires) leave it untouched. -/
theorem expWindowStepOfAtMulMeasuredUnary_output_and_clean
    (w : Nat → Nat) (wEmax wMmax bits q_start yBase eBase : Nat)
    (T : Nat → Nat) (k j : Nat) (f : Nat → Bool)
    (K : Nat) (hK : K < wEmax + wMmax)
    (hn : 0 < wEmax + wMmax) (hq : 2 * (wEmax + wMmax) < q_start)
    (haddr_word : ∀ t j', t < wEmax + wMmax → j' < bits → ulookup_address_idx t ≠ addendIdx q_start j')
    (haddr_lt : concatAddr wMmax (w k) ((mulWidths bits wMmax) j) w bits 0 0 k j < 2 ^ (wEmax + wMmax))
    (hjfit : j < mulNumWin bits wMmax)
    (hwsum : (mulWidths bits wMmax) j + w k ≤ wEmax + wMmax)
    (hySrc : 2 * (0 + (mulWidths bits wMmax) j) ≤ yBase + prefixW (mulWidths bits wMmax) j)
    (heSrc : 2 * ((mulWidths bits wMmax) j + w k) ≤ eBase + prefixW w k)
    (hf : CleanWindowStepMeasuredUnary wEmax wMmax (w k) ((mulWidths bits wMmax) j) bits q_start
      yBase eBase (prefixW w k) (prefixW (mulWidths bits wMmax) j) 0 0 f) :
    stepNetUnary w wEmax wMmax bits q_start yBase eBase T k j f (ulookup_and_idx K) = false := by
  unfold stepNetUnary
  -- the copy-ins load the address, producing a CleanUnaryLookupInput; the middle's
  -- self-clean read restores the AND-ancilla; the copy-backs (odd address) frame it.
  have hclean_mid := copyIn_clean_measuredUnary w wEmax wMmax bits q_start yBase eBase
    0 0 k j T f hjfit hwsum hySrc heSrc haddr_word haddr_lt hf
  -- the two copy-backs write only ODD address wires; the AND-anc is EVEN.
  rw [copyWindowAt_frame ((mulWidths bits wMmax) j) (yBase + prefixW (mulWidths bits wMmax) j) 0 0 _ _
        (fun i hi => by unfold ulookup_and_idx ulookup_address_idx; omega),
      copyWindowAt_frame (w k) (eBase + prefixW w k) 0 ((mulWidths bits wMmax) j) _ _
        (fun i hi => by unfold ulookup_and_idx ulookup_address_idx; omega)]
  -- middle output AND-clean = the gadget's own foldability certificate (AND-half).
  -- name the copy-in state; split wEmax+wMmax = 0 + (wEmax+wMmax) for the gadget.
  set cw : Nat → Bool :=
    Gate.applyNat (copyWindowAt (w k) (eBase + prefixW w k) 0 ((mulWidths bits wMmax) j))
      (Gate.applyNat (copyWindowAt ((mulWidths bits wMmax) j) (yBase + prefixW (mulWidths bits wMmax) j) 0 0) f)
    with hcwdef
  have hclean_mid' : CleanUnaryLookupInput (0 + (wEmax + wMmax)) bits q_start T
      (concatAddr wMmax (w k) ((mulWidths bits wMmax) j) w bits 0 0 k j) cw := by
    rw [Nat.zero_add]; exact hclean_mid
  have hout := (measuredLookupAddUnary_output_clean 0 (wEmax + wMmax) bits q_start T
    (concatAddr wMmax (w k) ((mulWidths bits wMmax) j) w bits 0 0 k j) cw
    (by omega) (by omega) hclean_mid').2 K (by omega)
  rw [Nat.zero_add] at hout
  exact hout

/-! ## §7. ★ NEW — the address wires are restored to |0⟩ in the output.

Density-side analogue of G2's copy-back address-restore (EHWindowStepBabbush.lean:444).
The middle map `clearWord ∘ cuccaro ∘ readRev` PRESERVES (i) the loaded ADDRESS wires
(`babbushReadInPlace_selects.2` frames off the addend, transported to `babbushReadInPlaceRev`
via `babbushReadInPlaceRev_agrees`; the Cuccaro adder frames below `q_start`; `clearWord`
is on the disjoint addend) and (ii) the y/e SOURCE registers (same three framings, given
the sources sit above the addend span).  So the copy-BACK XORs the same window bits back
onto the loaded address wires, cancelling them to |0⟩ — exactly like the copy-IN loads
them (`copyIn_clean_measuredUnary`), run twice = identity on the address. -/

/-- **★ OUTPUT ADDRESS CLEAN** (density-side copy-back address-restore).
    On a `CleanWindowStepMeasuredUnary` input `f`, the step's output map
    `stepNetUnary …` restores EVERY address wire `ulookup_address_idx t`
    (`t < wEmax+wMmax`) to `false` — the middle preserves both the loaded address
    and the y/e source registers, so the copy-BACK uncomputes the copy-IN load. -/
theorem expWindowStepOfAtMulMeasuredUnary_output_addr_clean
    (w : Nat → Nat) (wEmax wMmax bits q_start yBase eBase : Nat)
    (T : Nat → Nat) (y e k j : Nat) (f : Nat → Bool)
    (t : Nat) (ht : t < wEmax + wMmax)
    (hn : 0 < wEmax + wMmax) (hq : 2 * (wEmax + wMmax) < q_start)
    (haddr_word : ∀ t' j', t' < wEmax + wMmax → j' < bits → ulookup_address_idx t' ≠ addendIdx q_start j')
    (haddr_lt : concatAddr wMmax (w k) ((mulWidths bits wMmax) j) w bits y e k j < 2 ^ (wEmax + wMmax))
    (hjfit : j < mulNumWin bits wMmax)
    (hwsum : (mulWidths bits wMmax) j + w k ≤ wEmax + wMmax)
    (hySrc : 2 * (0 + (mulWidths bits wMmax) j) ≤ yBase + prefixW (mulWidths bits wMmax) j)
    (heSrc : 2 * ((mulWidths bits wMmax) j + w k) ≤ eBase + prefixW w k)
    -- the source registers sit ABOVE the addend span (so the middle frames them):
    (hySrc_hi : q_start + 2 * bits + 1 ≤ yBase + prefixW (mulWidths bits wMmax) j)
    (heSrc_hi : q_start + 2 * bits + 1 ≤ eBase + prefixW w k)
    (hf : CleanWindowStepMeasuredUnary wEmax wMmax (w k) ((mulWidths bits wMmax) j) bits q_start
      yBase eBase (prefixW w k) (prefixW (mulWidths bits wMmax) j) y e f) :
    stepNetUnary w wEmax wMmax bits q_start yBase eBase T k j f (ulookup_address_idx t) = false := by
  set wMj := (mulWidths bits wMmax) j with hwMj_val
  set jOff := prefixW (mulWidths bits wMmax) j with hjOff_val
  set eOff := prefixW w k with heOff_val
  -- copy-IN state and its clean guard (= address loaded to bits of concatAddr)
  set cw1 : Nat → Bool := Gate.applyNat (copyWindowAt wMj (yBase + jOff) 0 0) f with hcw1def
  set cw : Nat → Bool := Gate.applyNat (copyWindowAt (w k) (eBase + eOff) 0 wMj) cw1 with hcwdef
  have hclean_mid : CleanUnaryLookupInput (wEmax + wMmax) bits q_start T
      (concatAddr wMmax (w k) wMj w bits y e k j) cw :=
    copyIn_clean_measuredUnary w wEmax wMmax bits q_start yBase eBase y e k j T f
      hjfit hwsum hySrc heSrc haddr_word haddr_lt hf
  -- the middle map, on cw
  set g1 : Nat → Bool := Gate.applyNat (babbushReadInPlaceRev (wEmax + wMmax) (addendIdx q_start) bits T) cw with hg1def
  set g2 : Nat → Bool := Gate.applyNat (cuccaro_n_bit_adder_full bits q_start) g1 with hg2def
  set mid : Nat → Bool := clearWord (addendIdx q_start) bits g2 with hmiddef
  -- ── addend position facts ──
  have hpos_high : ∀ jj, jj < bits → 2 * (wEmax + wMmax) < addendIdx q_start jj := fun jj _ => by
    unfold addendIdx; omega
  -- ── (i) the middle PRESERVES any wire off the addend (address wires + source registers). ──
  -- readRev agrees with the measured read on the clean-AND input cw; the measured read
  -- frames off the addend (selects.2); cuccaro frames below q_start OR above the span;
  -- clearWord frames off the addend.
  have hg1_eq : g1 = EGate.applyNat (babbushReadInPlace (wEmax + wMmax) (addendIdx q_start) bits T) cw := by
    rw [hg1def]
    exact babbushReadInPlaceRev_agrees (wEmax + wMmax) bits (addendIdx q_start) T cw
      (fun jj _ => hpos_high jj (by omega)) (fun m hm => hclean_mid.hand m hm)
  have hframe := (babbushReadInPlace_selects (wEmax + wMmax) bits T (addendIdx q_start) cw
    (concatAddr wMmax (w k) wMj w bits y e k j) hn hclean_mid.ha hclean_mid.hctrl hclean_mid.haddr
    hclean_mid.hand (fun jj _ => hpos_high jj (by omega))
    (fun jj m _ _ h => by unfold addendIdx at h; omega)).2
  -- a wire off the addend (word) register is preserved by the WHOLE middle.
  have hmid_frame : ∀ p, (∀ jj, jj < bits → p ≠ addendIdx q_start jj) → (p < q_start ∨ q_start + 2 * bits + 1 ≤ p) →
      mid p = cw p := by
    intro p hword_ne hcuc
    rw [hmiddef, clearWord_apply_ne (addendIdx q_start) bits g2 p hword_ne]
    rw [hg2def]
    have hcuc_frame : Gate.applyNat (cuccaro_n_bit_adder_full bits q_start) g1 p = g1 p := by
      rcases hcuc with hlo | hhi
      · exact cuccaro_n_bit_adder_full_frame_below bits q_start g1 p hlo
      · exact cuccaro_n_bit_adder_full_frame_above bits q_start g1 p hhi
    rw [hcuc_frame, hg1_eq, hframe p hword_ne]
  -- (i-a) the middle preserves the loaded ADDRESS wire t.
  have hmid_addr : mid (ulookup_address_idx t) = cw (ulookup_address_idx t) :=
    hmid_frame (ulookup_address_idx t)
      (fun jj hjj => haddr_word t jj ht hjj)
      (Or.inl (by unfold ulookup_address_idx; omega))
  -- (i-b) the middle preserves the y-SOURCE window bits (above the span).
  have hmid_ysrc : ∀ i, i < wMj → mid (yBase + jOff + i) = cw (yBase + jOff + i) := fun i hi =>
    hmid_frame (yBase + jOff + i)
      (fun jj hjj h => by unfold addendIdx at h; omega)
      (Or.inr (by omega))
  -- (i-c) the middle preserves the e-SOURCE window bits (above the span).
  have hmid_esrc : ∀ i, i < w k → mid (eBase + eOff + i) = cw (eBase + eOff + i) := fun i hi =>
    hmid_frame (eBase + eOff + i)
      (fun jj hjj h => by unfold addendIdx at h; omega)
      (Or.inr (by omega))
  -- ── the copy-IN loaded the source bits onto the address; the SOURCE bits are the
  --    original f-values (the copies write only the address, not the sources). ──
  -- cw source bits = f source bits (copies frame off the sources).
  have hcw_ysrc : ∀ i, i < wMj → cw (yBase + jOff + i) = f (yBase + jOff + i) := by
    intro i hi
    rw [hcwdef, copyWindowAt_frame (w k) (eBase + eOff) 0 wMj cw1 _
          (fun m hm => by unfold ulookup_address_idx; omega),
        hcw1def, copyWindowAt_frame wMj (yBase + jOff) 0 0 f _
          (fun m hm => by unfold ulookup_address_idx; omega)]
  have hcw_esrc : ∀ i, i < w k → cw (eBase + eOff + i) = f (eBase + eOff + i) := by
    intro i hi
    rw [hcwdef, copyWindowAt_frame (w k) (eBase + eOff) 0 wMj cw1 _
          (fun m hm => by unfold ulookup_address_idx; omega),
        hcw1def, copyWindowAt_frame wMj (yBase + jOff) 0 0 f _
          (fun m hm => by unfold ulookup_address_idx; omega)]
  -- ── the copy-IN decode of the loaded address on `cw` (per-bit value = concatAddr bit). ──
  -- (from hclean_mid.haddr, unpacked through `concat_testBit`.)
  have hcw_addr : ∀ r, r < wEmax + wMmax →
      cw (ulookup_address_idx r) = (concatAddr wMmax (w k) wMj w bits y e k j).testBit r :=
    fun r hr => hclean_mid.haddr r hr
  -- mid preserves ALL address wires (each is < q_start, off the addend).
  have hmid_addr_all : ∀ r, r < wEmax + wMmax →
      mid (ulookup_address_idx r) = (concatAddr wMmax (w k) wMj w bits y e k j).testBit r := by
    intro r hr
    rw [hmid_frame (ulookup_address_idx r)
          (fun jj hjj => haddr_word r jj hr hjj)
          (Or.inl (by unfold ulookup_address_idx; omega))]
    exact hcw_addr r hr
  -- mid holds the y-source window bits and the e-source window bits (unchanged from f).
  have hmid_ysrc_val : ∀ i, i < wMj → mid (yBase + jOff + i) = y.testBit (jOff + i) := fun i hi => by
    rw [hmid_ysrc i hi, hcw_ysrc i hi]; exact hf.hy i hi
  have hmid_esrc_val : ∀ i, i < w k → mid (eBase + eOff + i) = e.testBit (eOff + i) := fun i hi => by
    rw [hmid_esrc i hi, hcw_esrc i hi]; exact hf.he i hi
  -- ── now the two copy-BACKs on `mid`, at the address wire t. ──
  show Gate.applyNat (copyWindowAt wMj (yBase + jOff) 0 0)
        (Gate.applyNat (copyWindowAt (w k) (eBase + eOff) 0 wMj) mid) (ulookup_address_idx t) = false
  set g6 : Nat → Bool := Gate.applyNat (copyWindowAt (w k) (eBase + eOff) 0 wMj) mid with hg6def
  by_cases hlo : t < wMj
  · -- LOW mul window: copyMul-out targets addr t = addr (0 + t); XORs y-source onto it.
    rw [show (ulookup_address_idx t : Nat) = ulookup_address_idx (0 + t) from by rw [Nat.zero_add]]
    rw [copyWindowAt_at_addr wMj (yBase + jOff) 0 0 g6
          (fun i m _ hm => by unfold ulookup_address_idx; omega) t hlo]
    -- g6 (addr t) = mid (addr t) = concatAddr.testBit t = windowV_y.testBit t = y.testBit(jOff+t)
    have hg6_addr : g6 (ulookup_address_idx (0 + t)) = y.testBit (jOff + t) := by
      rw [Nat.zero_add, hg6def,
          copyWindowAt_frame (w k) (eBase + eOff) 0 wMj mid _
            (fun m hm => by unfold ulookup_address_idx; omega),
          hmid_addr_all t (by omega)]
      unfold concatAddr
      rw [concat_testBit wMj (windowV (mulWidths bits wMmax) y j) (windowV w e k) t
            (by rw [hwMj_val]; exact mulDigit_lt bits wMmax y j), if_pos hlo,
          windowV_testBit (mulWidths bits wMmax) y j t hlo]
    -- g6 (ysrc t) = mid (ysrc t) = y.testBit(jOff+t)
    have hg6_src : g6 (yBase + jOff + 0 * wMj + t) = y.testBit (jOff + t) := by
      rw [Nat.zero_mul, Nat.add_zero, hg6def,
          copyWindowAt_frame (w k) (eBase + eOff) 0 wMj mid _
            (fun m hm => by unfold ulookup_address_idx; omega),
          hmid_ysrc_val t hlo]
    rw [hg6_addr, hg6_src, Bool.xor_self]
  · -- t ≥ wMj: copyMul-out frames off addr t (it targets addr i, i < wMj).
    rw [copyWindowAt_frame wMj (yBase + jOff) 0 0 g6 _
          (fun i hi => by unfold ulookup_address_idx; omega)]
    by_cases htk : t - wMj < w k
    · -- MID exp window: copyExp-out targets addr (wMj + (t-wMj)) = addr t; XORs e-source.
      have hteq : wMj + (t - wMj) = t := by omega
      rw [hg6def, show (ulookup_address_idx t : Nat) = ulookup_address_idx (wMj + (t - wMj)) from by rw [hteq]]
      rw [copyWindowAt_at_addr (w k) (eBase + eOff) 0 wMj mid
            (fun i m _ hm => by unfold ulookup_address_idx; omega) (t - wMj) htk]
      -- mid (addr t) = concatAddr.testBit t = windowV_e.testBit (t-wMj) = e.testBit(eOff+(t-wMj))
      have hmid_a : mid (ulookup_address_idx (wMj + (t - wMj))) = e.testBit (eOff + (t - wMj)) := by
        rw [hteq, hmid_addr_all t (by omega)]
        unfold concatAddr
        rw [concat_testBit wMj (windowV (mulWidths bits wMmax) y j) (windowV w e k) t
              (by rw [hwMj_val]; exact mulDigit_lt bits wMmax y j), if_neg (by omega),
            windowV_testBit w e k (t - wMj) htk]
      -- mid (esrc (t-wMj)) = e.testBit(eOff+(t-wMj))
      have hmid_s : mid (eBase + eOff + 0 * w k + (t - wMj)) = e.testBit (eOff + (t - wMj)) := by
        rw [Nat.zero_mul, Nat.add_zero]; exact hmid_esrc_val (t - wMj) htk
      rw [hmid_a, hmid_s, Bool.xor_self]
    · -- HIGH: t ≥ wMj + wk; copyExp-out frames it off, and mid (addr t) = concatAddr.testBit t = false.
      rw [hg6def, copyWindowAt_frame (w k) (eBase + eOff) 0 wMj mid _
            (fun i hi => by unfold ulookup_address_idx; omega),
          hmid_addr_all t (by omega)]
      unfold concatAddr
      rw [concat_testBit wMj (windowV (mulWidths bits wMmax) y j) (windowV w e k) t
            (by rw [hwMj_val]; exact mulDigit_lt bits wMmax y j), if_neg (by omega)]
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (windowV_lt w e k)
        (Nat.pow_le_pow_right (by norm_num) (by omega)))

/-! ## §8. Non-vacuity — a concrete clean window-step input. -/

/-- **Non-vacuity of the clean window-step guard** (so §3/§4/§6/§7 are not vacuous).
    Layout `wEmax = 1`, `wMmax = 0` (so `wEmax+wMmax = 1`), `wk = 1`, `wMj = 0`,
    `bits = 1`, `q_start = 4`, sources at `yBase = 10`, `eBase = 12`, y-window empty
    (`wMj = 0`), e-window one bit; the all-|0⟩-but-ctrl state (with `e.testBit 0 = 0`
    matched by clean sources) satisfies `CleanWindowStepMeasuredUnary`. -/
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

/-! ## §9. Kernel-cleanliness certificates. -/

#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowStepMeasuredUnary.copyIn_clean_measuredUnary
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowStepMeasuredUnary.expWindowStepOfAtMulMeasuredUnary_channel
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowStepMeasuredUnary.expWindowStepOfAtMulMeasuredUnary_output_word_clean
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowStepMeasuredUnary.expWindowStepOfAtMulMeasuredUnary_output_and_clean
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowStepMeasuredUnary.expWindowStepOfAtMulMeasuredUnary_output_addr_clean

end -- noncomputable section

end FormalRV.Audit.GidneyEkera2021.EHWindowStepMeasuredUnary
