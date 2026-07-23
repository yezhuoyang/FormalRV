/-
  FormalRV.Audit.GidneyEkera2021.EHMulFootprint — Round 72 Deliverables A/B: the BITS-WIDE variable-multiplication
  footprint + the swap leg WITHOUT `hbits : numWin*wM=bits`.

  The Round-71 audit pinned the ROOT of the `numWin*wM=bits` dependency at `accYSwapV_expMulInputAccOfV`
  (`EHWindowInPlaceReducedAt.lean:200`): the acc↔y swap physically IDENTIFIES the `bits`-wide augend with the
  `numWin*wM`-wide `encodeReg` y-register, and `encodeReg_at … (numWin*wM) v i (by omega)` needs `i<numWin*wM`
  from `i<bits`, closable ONLY via `hbits`.

  This file removes that dependency at its root by giving the y/multiplicand register the SAME width as the
  accumulator, `bits` (NOT `numWin*wM`) — the natural home for the partial-multiplication windows `mulWidths bits
  wMmax` (Round 71).  The footprint `expMulInputAccOfVMul` drops the `numWin` parameter; the swap
  `accYSwapVMul_expMulInputAccOfVMul` is the exact analogue of `accYSwapV_expMulInputAccOfV` with `numWin*wM → bits`,
  and — because both swapped fields are now `bits`-wide — carries NO `hbits`.  A `Gate.applyNat` theorem on the REAL
  `accYSwap cuccaroAdder (wEmax+wM) bits` gate (the same gate; it was always intrinsically `bits`-wide on both sides).

  Kernel-clean; no `sorry`/`native_decide`/new axioms.  Resource counting remains forbidden.
-/
import FormalRV.Audit.GidneyEkera2021.Modexp.WindowInPlace.EHWindowInPlaceReducedAt
import FormalRV.Audit.GidneyEkera2021.Modexp.MulFold.EHMulPartialWindow
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHMulFootprint

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.WindowedCircuit (accYSwap writeReg writeReg_at writeReg_frame
  cuccaroAdder_augendIdx_inj accYSwap_apply encodeReg_at encodeReg copyWindowAt lookupAddAtOf
  copyWindowAt_wellTyped lookupAddAtOf_cuccaro_wellTyped)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow
  (encodeReg_offset_bit prefixW windowV copyWindowAtV_places_windowV)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow
  (mulWidths copyMulWindow_places_mulDigit copyMulWindow_clean_high expTableModNMul expTableModNMul_row_actual)
open FormalRV.Shor.WindowedCircuit (copyWindowAt_frame ulookup_address_idx_ne)

/-! ### Deliverable A — the bits-wide variable-multiplication footprint. -/

/-- **★★ Deliverable A — the BITS-WIDE exponent-pass input store.**  Control set; `y` encoded in the y-register
    of width `bits` (NOT `numWin·wM`) at `yBase = 1+2(wEmax+wM)+A.span bits`; the exponent `e` encoded in the
    `Le`-bit register at `yBase + bits`.  Same shape as `expMulInputOfV` but the y-register width is `bits`, so
    it exactly matches the accumulator/augend width — and the multiplication windows `mulWidths bits wMmax` tile
    it exactly (`prefixW_mulWidths`).  NO `numWin` parameter. -/
def expMulInputOfVMul (A : Adder) (wEmax wM bits Le y e : Nat) : Nat → Bool := fun p =>
  if p = ulookup_ctrl_idx then true
  else if p < 1 + 2 * (wEmax + wM) + A.span bits + bits then
    encodeReg (1 + 2 * (wEmax + wM) + A.span bits) bits y p
  else encodeReg (1 + 2 * (wEmax + wM) + A.span bits + bits) Le e p

theorem expMulInputOfVMul_ctrl (A : Adder) (wEmax wM bits Le y e : Nat) :
    expMulInputOfVMul A wEmax wM bits Le y e ulookup_ctrl_idx = true := by
  unfold expMulInputOfVMul; rw [if_pos rfl]

theorem expMulInputOfVMul_low (A : Adder) (wEmax wM bits Le y e p : Nat)
    (hp0 : p ≠ ulookup_ctrl_idx) (hpy : p < 1 + 2 * (wEmax + wM) + A.span bits) :
    expMulInputOfVMul A wEmax wM bits Le y e p = false := by
  unfold expMulInputOfVMul encodeReg
  rw [if_neg hp0, if_pos (by omega), if_neg (by omega)]

theorem expMulInputOfVMul_y (A : Adder) (wEmax wM bits Le y e p : Nat)
    (hp0 : p ≠ ulookup_ctrl_idx) (hp : p < 1 + 2 * (wEmax + wM) + A.span bits + bits) :
    expMulInputOfVMul A wEmax wM bits Le y e p
      = encodeReg (1 + 2 * (wEmax + wM) + A.span bits) bits y p := by
  unfold expMulInputOfVMul; rw [if_neg hp0, if_pos hp]

theorem expMulInputOfVMul_e (A : Adder) (wEmax wM bits Le y e p : Nat)
    (hp : 1 + 2 * (wEmax + wM) + A.span bits + bits ≤ p) :
    expMulInputOfVMul A wEmax wM bits Le y e p
      = encodeReg (1 + 2 * (wEmax + wM) + A.span bits + bits) Le e p := by
  unfold expMulInputOfVMul; rw [if_neg (by unfold ulookup_ctrl_idx; omega), if_neg (by omega)]

/-- **★★ Deliverable A — the BITS-WIDE nonzero-accumulator input**: `expMulInputOfVMul` with `acc₀` written into
    the augend register (width `bits`). -/
def expMulInputAccOfVMul (A : Adder) (wEmax wM bits Le acc₀ y e : Nat) : Nat → Bool :=
  writeReg (A.augendIdx (1 + 2 * (wEmax + wM))) bits acc₀
    (expMulInputOfVMul A wEmax wM bits Le y e)

/-- **★ Deliverable A readout — ACCUMULATOR** register: augend bit `i` (`i < bits`) is `acc₀.testBit i`. -/
theorem expMulInputAccOfVMul_acc (wEmax wM bits Le acc₀ y e i : Nat) (hi : i < bits) :
    expMulInputAccOfVMul cuccaroAdder wEmax wM bits Le acc₀ y e
        (cuccaroAdder.augendIdx (1 + 2 * (wEmax + wM)) i) = acc₀.testBit i := by
  unfold expMulInputAccOfVMul
  exact writeReg_at _ bits acc₀ _
    (fun a b _ _ h => cuccaroAdder_augendIdx_inj (1 + 2 * (wEmax + wM)) a b h) i hi

/-- **★★ Deliverable A readout — Y/MULTIPLICAND** register (the hbits-removal point): y-register bit `i`
    (`i < bits`) at position `yBase + i` is `y.testBit i`, via `encodeReg_at … bits … i hi` — `i < bits` is used
    DIRECTLY (no `i < numWin*wM` / `hbits`). -/
theorem expMulInputAccOfVMul_y (wEmax wM bits Le acc₀ y e i : Nat) (hi : i < bits) :
    expMulInputAccOfVMul cuccaroAdder wEmax wM bits Le acc₀ y e
        (1 + 2 * (wEmax + wM) + cuccaroAdder.span bits + i) = y.testBit i := by
  unfold expMulInputAccOfVMul
  rw [writeReg_frame _ _ _ _ _ (fun k _ heq => by
        have : cuccaroAdder.augendIdx (1 + 2 * (wEmax + wM)) k = 1 + 2 * (wEmax + wM) + 2 * k + 1 := rfl
        have hsp : cuccaroAdder.span bits = 2 * bits + 1 := rfl
        omega),
      expMulInputOfVMul_y cuccaroAdder wEmax wM bits Le y e _
        (by unfold ulookup_ctrl_idx; omega) (by omega)]
  exact encodeReg_at (1 + 2 * (wEmax + wM) + cuccaroAdder.span bits) bits y i hi

/-- **★ Deliverable A readout — EXPONENT** register: exponent bit `i` (`i < Le`) at position `yBase + bits + i`
    is `e.testBit i`. -/
theorem expMulInputAccOfVMul_e (wEmax wM bits Le acc₀ y e i : Nat) (hi : i < Le) :
    expMulInputAccOfVMul cuccaroAdder wEmax wM bits Le acc₀ y e
        (1 + 2 * (wEmax + wM) + cuccaroAdder.span bits + bits + i) = e.testBit i := by
  unfold expMulInputAccOfVMul
  rw [writeReg_frame _ _ _ _ _ (fun k _ heq => by
        have : cuccaroAdder.augendIdx (1 + 2 * (wEmax + wM)) k = 1 + 2 * (wEmax + wM) + 2 * k + 1 := rfl
        have hsp : cuccaroAdder.span bits = 2 * bits + 1 := rfl
        omega),
      expMulInputOfVMul_e cuccaroAdder wEmax wM bits Le y e _
        (by have hsp : cuccaroAdder.span bits = 2 * bits + 1 := rfl; omega)]
  exact encodeReg_at (1 + 2 * (wEmax + wM) + cuccaroAdder.span bits + bits) Le e i hi

/-- **★ Deliverable A readout — OFF-AUGEND frame**: off the augend block the accumulator write is invisible, so
    the footprint reduces to the plain `expMulInputOfVMul` (y/exponent only). -/
theorem expMulInputAccOfVMul_offAugend (wEmax wM bits Le acc₀ y e p : Nat)
    (hp : ∀ i, i < bits → p ≠ cuccaroAdder.augendIdx (1 + 2 * (wEmax + wM)) i) :
    expMulInputAccOfVMul cuccaroAdder wEmax wM bits Le acc₀ y e p
      = expMulInputOfVMul cuccaroAdder wEmax wM bits Le y e p := by
  unfold expMulInputAccOfVMul
  exact writeReg_frame _ _ _ _ _ (fun i hi h => hp i hi h)

/-! ### Deliverable B — the swap leg, rebuilt WITHOUT `hbits`. -/

/-- **★★★ Deliverable B (MAIN) — the BITS-WIDE EH layout SWAP leg, with NO `numWin*wM=bits`.**  `accYSwap
    cuccaroAdder (wEmax+wM) bits` exchanges the accumulator (augend) and multiplicand (y-register) fields
    bit-for-bit — now BOTH `bits`-wide — mapping `expMulInputAccOfVMul … acc₀ y e ↦ expMulInputAccOfVMul … y acc₀
    e` (EXPONENT `e` PRESERVED).  The exact analogue of `accYSwapV_expMulInputAccOfV` with the y-register width
    `numWin*wM` replaced by `bits`; the `encodeReg_at … bits … i hi` y-readout uses `i < bits` DIRECTLY, so NO
    `hbits` hypothesis is needed.  A `Gate.applyNat` theorem on the REAL swap gate. -/
theorem accYSwapVMul_expMulInputAccOfVMul (wEmax wM bits Le acc₀ y e : Nat) :
    Gate.applyNat (accYSwap cuccaroAdder (wEmax + wM) bits)
        (expMulInputAccOfVMul cuccaroAdder wEmax wM bits Le acc₀ y e)
      = expMulInputAccOfVMul cuccaroAdder wEmax wM bits Le y acc₀ e := by
  have hinj : ∀ i j, i < bits → j < bits →
      cuccaroAdder.augendIdx (1 + 2 * (wEmax + wM)) i
        = cuccaroAdder.augendIdx (1 + 2 * (wEmax + wM)) j → i = j :=
    fun i j _ _ h => cuccaroAdder_augendIdx_inj (1 + 2 * (wEmax + wM)) i j h
  obtain ⟨hsw_acc, hsw_y, hsw_fr⟩ := accYSwap_apply cuccaroAdder (wEmax + wM) bits
    (expMulInputAccOfVMul cuccaroAdder wEmax wM bits Le acc₀ y e) hinj
  have hindep : ∀ (u v p : Nat),
      (∀ i, i < bits → p ≠ 1 + 2 * (wEmax + wM) + cuccaroAdder.span bits + i) →
      expMulInputOfVMul cuccaroAdder wEmax wM bits Le u e p
        = expMulInputOfVMul cuccaroAdder wEmax wM bits Le v e p := by
    intro u v p hp
    have hsp : cuccaroAdder.span bits = 2 * bits + 1 := rfl
    by_cases hc : p = ulookup_ctrl_idx
    · rw [hc, expMulInputOfVMul_ctrl, expMulInputOfVMul_ctrl]
    · by_cases hlow : p < 1 + 2 * (wEmax + wM) + cuccaroAdder.span bits
      · rw [expMulInputOfVMul_low cuccaroAdder wEmax wM bits Le u e p hc hlow,
            expMulInputOfVMul_low cuccaroAdder wEmax wM bits Le v e p hc hlow]
      · have hhigh : 1 + 2 * (wEmax + wM) + cuccaroAdder.span bits + bits ≤ p := by
          by_contra hcon
          exact hp (p - (1 + 2 * (wEmax + wM) + cuccaroAdder.span bits)) (by omega) (by omega)
        rw [expMulInputOfVMul_e cuccaroAdder wEmax wM bits Le u e p hhigh,
            expMulInputOfVMul_e cuccaroAdder wEmax wM bits Le v e p hhigh]
  funext p
  by_cases hA : ∃ i, i < bits ∧ p = cuccaroAdder.augendIdx (1 + 2 * (wEmax + wM)) i
  · obtain ⟨i, hi, rfl⟩ := hA
    rw [hsw_acc i hi, expMulInputAccOfVMul_y wEmax wM bits Le acc₀ y e i hi,
        expMulInputAccOfVMul_acc wEmax wM bits Le y acc₀ e i hi]
  · by_cases hY : ∃ i, i < bits ∧ p = 1 + 2 * (wEmax + wM) + cuccaroAdder.span bits + i
    · obtain ⟨i, hi, rfl⟩ := hY
      rw [hsw_y i hi, expMulInputAccOfVMul_acc wEmax wM bits Le acc₀ y e i hi,
          expMulInputAccOfVMul_y wEmax wM bits Le y acc₀ e i hi]
    · simp only [not_exists, not_and] at hA hY
      rw [hsw_fr p (fun i hi => ⟨hA i hi, hY i hi⟩)]
      show expMulInputAccOfVMul cuccaroAdder wEmax wM bits Le acc₀ y e p
        = expMulInputAccOfVMul cuccaroAdder wEmax wM bits Le y acc₀ e p
      unfold expMulInputAccOfVMul
      rw [writeReg_frame _ _ _ _ _ (fun i hi h => hA i hi h),
          writeReg_frame _ _ _ _ _ (fun i hi h => hA i hi h)]
      exact hindep y acc₀ p hY

/-! ### Deliverable C — the variable-multiplication-window step skeleton. -/

/-- **★★ Deliverable C — the variable-MULTIPLICATION-window step gate.**  Same 5-gate shape as
    `EHPartialWindow.expWindowStepOfAt`, but the MULTIPLICAND window has VARIABLE width `wMj` (`= mulWidths bits
    wMmax j`) copied from OFFSET `jOff` (`= prefixW (mulWidths bits wMmax) j`, as LOCAL window `0`) into the LOW
    lookup-address bits `[0, wMj)`; the exponent window (width `wk`) is copied to destination `wMj` (bits `[wMj,
    wMj+wk)`); the lookup uses the FIXED max width `wEmax + wMmax` (so the address workspace is stable across
    windows, unused high bits clean); the table is `expTableModNMul`.  A real syntactic `Gate`. -/
def expWindowStepOfAtMul (A : Adder) (wEmax wMmax wk wMj : Nat) (T : Nat → Nat)
    (bits q_start yBase eBase eOff jOff : Nat) : Gate :=
  Gate.seq (Gate.seq (Gate.seq (Gate.seq
    (copyWindowAt wMj (yBase + jOff) 0 0)
    (copyWindowAt wk (eBase + eOff) 0 wMj))
    (lookupAddAtOf A (wEmax + wMmax) bits T bits q_start))
    (copyWindowAt wk (eBase + eOff) 0 wMj))
    (copyWindowAt wMj (yBase + jOff) 0 0)

/-- **★★ Deliverable C — the variable-multiplication step is WELL-TYPED** on `dim` qubits.  Mirror of
    `expWindowStepOfAt_wellTyped`: the multiplicand copy (width `wMj`, dest `0`), the exponent copy (width `wk`,
    dest `wMj`), and the fixed-width lookup-add are each well-typed, and the step is their 5-fold `Gate.seq`. -/
theorem expWindowStepOfAtMul_wellTyped (A : Adder) (wEmax wMmax wk wMj : Nat) (T : Nat → Nat)
    (bits q_start yBase eBase eOff jOff dim : Nat) (h0 : 0 < dim)
    (hMulSrc : ∀ i, i < wMj → (yBase + jOff) + 0 * wMj + i < dim)
    (hMulAddr : ∀ i, i < wMj → 1 + 2 * (0 + i) < yBase + jOff)
    (hExpSrc : ∀ i, i < wk → (eBase + eOff) + 0 * wk + i < dim)
    (hExpAddr : ∀ i, i < wk → 1 + 2 * (wMj + i) < eBase + eOff)
    (hLa : Gate.WellTyped dim (lookupAddAtOf A (wEmax + wMmax) bits T bits q_start)) :
    Gate.WellTyped dim (expWindowStepOfAtMul A wEmax wMmax wk wMj T bits q_start yBase eBase eOff jOff) := by
  have hMul := copyWindowAt_wellTyped wMj (yBase + jOff) 0 0 dim h0 hMulSrc hMulAddr
  have hExp := copyWindowAt_wellTyped wk (eBase + eOff) 0 wMj dim h0 hExpSrc hExpAddr
  exact ⟨⟨⟨⟨hMul, hExp⟩, hLa⟩, hExp⟩, hMul⟩

/-- **★★★ Deliverable C/D — the SELECTED lookup ROW for the variable-multiplication step IS the canonical `< N`
    reduced offset.**  The multiplicand copy (`copyMulWindow_places_mulDigit`) places `windowV (mulWidths bits
    wMmax) y j` into the low address bits and the exponent copy (`copyWindowAtV_places_windowV` at destination
    `wMj = mulWidths j`) places `windowV w e k` above it, so the lookup address is the concatenation `windowV
    (mulWidths) y j + 2^(mulWidths j) · windowV w e k`; the table `expTableModNMul` at that address is
    (`expTableModNMul_row_actual`) exactly `(g_k^(windowV w e k) · 2^(prefixW mulWidths j) · windowV (mulWidths)
    y j) mod N`.  This connects the two REAL address copies to the reduced row — the arithmetic content of the
    variable-multiplication branch step (the full `Gate.applyNat` branch-sum through the whole 5-gate `Gate.seq`
    is the mechanical remaining composition). -/
theorem expWindowStepOfAtMul_selected_row (g_k N bits wMmax j : Nat) (w : ℕ → ℕ) (y e k : ℕ) :
    expTableModNMul g_k N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) (w k)
        (windowV (mulWidths bits wMmax) y j + 2 ^ (mulWidths bits wMmax) j * windowV w e k)
      = (g_k ^ windowV w e k * 2 ^ prefixW (mulWidths bits wMmax) j
          * windowV (mulWidths bits wMmax) y j) % N :=
  expTableModNMul_row_actual g_k N bits wMmax j w y e k

/-- **★★★ Deliverable A (Round 73) — the POST-COPY lookup-address DECODE, on the REAL copy gates.**  After the
    first two gates of `expWindowStepOfAtMul` (the multiplicand copy `copyWindowAt (mulWidths j) (yBase + prefixW
    mulWidths j) 0 0` then the exponent copy `copyWindowAt (w k) (eBase + prefixW w k) 0 (mulWidths j)`), applied
    to a clean-address footprint that encodes `y` at `yBase` and `e` at `eBase`, the lookup address decodes to the
    CONCATENATION of the two variable-window digits: bits `[0, mulWidths j)` hold `windowV (mulWidths) y j`, bits
    `[mulWidths j, mulWidths j + w k)` hold `windowV w e k`, and every higher bit stays clean.  A `Gate.applyNat`
    theorem on the real copy gates (`copyMulWindow_places_mulDigit` + `copyWindowAtV_places_windowV`, welded by
    the `copyWindowAt_frame` disjointness), NOT table arithmetic — the circuit→address bridge feeding
    `expTableModNMul_row_actual`. -/
theorem expWindowStepOfAtMul_postcopy_decode (bits wMmax j yBase eBase : Nat) (w : ℕ → ℕ) (y e k : ℕ)
    (f : Nat → Bool)
    (hMulSrc : 2 * (0 + (mulWidths bits wMmax) j) ≤ yBase + prefixW (mulWidths bits wMmax) j)
    (hExpSrc : 2 * ((mulWidths bits wMmax) j + w k) ≤ eBase + prefixW w k)
    (hCleanLow : ∀ i, i < (mulWidths bits wMmax) j → f (ulookup_address_idx (0 + i)) = false)
    (hCleanHigh : ∀ r, (mulWidths bits wMmax) j ≤ r → f (ulookup_address_idx r) = false)
    (hEncY : ∀ i, i < (mulWidths bits wMmax) j →
      f (yBase + prefixW (mulWidths bits wMmax) j + i) = y.testBit (prefixW (mulWidths bits wMmax) j + i))
    (hEncE : ∀ i, i < w k → f (eBase + prefixW w k + i) = e.testBit (prefixW w k + i)) :
    (∀ i, i < (mulWidths bits wMmax) j →
        Gate.applyNat (copyWindowAt (w k) (eBase + prefixW w k) 0 ((mulWidths bits wMmax) j))
          (Gate.applyNat (copyWindowAt ((mulWidths bits wMmax) j)
            (yBase + prefixW (mulWidths bits wMmax) j) 0 0) f)
          (ulookup_address_idx (0 + i)) = (windowV (mulWidths bits wMmax) y j).testBit i)
    ∧ (∀ i, i < w k →
        Gate.applyNat (copyWindowAt (w k) (eBase + prefixW w k) 0 ((mulWidths bits wMmax) j))
          (Gate.applyNat (copyWindowAt ((mulWidths bits wMmax) j)
            (yBase + prefixW (mulWidths bits wMmax) j) 0 0) f)
          (ulookup_address_idx ((mulWidths bits wMmax) j + i)) = (windowV w e k).testBit i)
    ∧ (∀ r, (mulWidths bits wMmax) j + w k ≤ r →
        Gate.applyNat (copyWindowAt (w k) (eBase + prefixW w k) 0 ((mulWidths bits wMmax) j))
          (Gate.applyNat (copyWindowAt ((mulWidths bits wMmax) j)
            (yBase + prefixW (mulWidths bits wMmax) j) 0 0) f)
          (ulookup_address_idx r) = false) := by
  set g1 : Nat → Bool := Gate.applyNat (copyWindowAt ((mulWidths bits wMmax) j)
    (yBase + prefixW (mulWidths bits wMmax) j) 0 0) f with hg1
  -- g1 (mul copy) facts: places the mul digit low, is clean high, and frames the exponent source.
  have hg1_low : ∀ i, i < (mulWidths bits wMmax) j →
      g1 (ulookup_address_idx (0 + i)) = (windowV (mulWidths bits wMmax) y j).testBit i :=
    fun i hi => copyMulWindow_places_mulDigit bits wMmax j yBase y f hMulSrc hCleanLow hEncY i hi
  have hg1_high : ∀ r, (mulWidths bits wMmax) j ≤ r → g1 (ulookup_address_idx r) = false :=
    fun r hr => copyMulWindow_clean_high bits wMmax j yBase f r (by omega) (hCleanHigh r hr)
  have hg1_e : ∀ i, i < w k →
      g1 (eBase + prefixW w k + i) = e.testBit (prefixW w k + i) := by
    intro i hi
    rw [hg1, copyWindowAt_frame ((mulWidths bits wMmax) j) (yBase + prefixW (mulWidths bits wMmax) j) 0 0 f
          (eBase + prefixW w k + i) (fun i' hi' => by unfold ulookup_address_idx; omega)]
    exact hEncE i hi
  refine ⟨?_, ?_, ?_⟩
  · -- mul digit survives the exponent copy (which frames the low address bits)
    intro i hi
    rw [copyWindowAt_frame (w k) (eBase + prefixW w k) 0 ((mulWidths bits wMmax) j) g1
          (ulookup_address_idx (0 + i))
          (fun i' hi' => ulookup_address_idx_ne (0 + i) ((mulWidths bits wMmax) j + i') (by omega))]
    exact hg1_low i hi
  · -- exponent digit is placed by the exponent copy on g1 (clean high, exponent source intact)
    intro i hi
    exact copyWindowAtV_places_windowV w k ((mulWidths bits wMmax) j) eBase e g1 hExpSrc
      (fun i' hi' => hg1_high ((mulWidths bits wMmax) j + i') (by omega)) hg1_e i hi
  · -- top bits: clean after both copies
    intro r hr
    rw [copyWindowAt_frame (w k) (eBase + prefixW w k) 0 ((mulWidths bits wMmax) j) g1
          (ulookup_address_idx r)
          (fun i' hi' => ulookup_address_idx_ne r ((mulWidths bits wMmax) j + i') (by omega))]
    exact hg1_high r (by omega)

#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulFootprint.expWindowStepOfAtMul_postcopy_decode
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulFootprint.expWindowStepOfAtMul_wellTyped
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulFootprint.expWindowStepOfAtMul_selected_row
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulFootprint.expMulInputAccOfVMul_acc
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulFootprint.expMulInputAccOfVMul_y
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulFootprint.expMulInputAccOfVMul_e
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulFootprint.expMulInputAccOfVMul_offAugend
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulFootprint.accYSwapVMul_expMulInputAccOfVMul

end FormalRV.Audit.GidneyEkera2021.EHMulFootprint
