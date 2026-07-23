/-
  FormalRV.Audit.GidneyEkera2021.EHMulStep — Deliverables C + D (this round): the MULTIPLICATIVE
  in-place step, and the PRECISE BLOCKER for the addressed (coherent) modexp oracle.

  ★ THE PIVOT (round 25 refuted the additive fold).  The GE2021 modexp oracle carries a MULTIPLICATIVE
  residue `R (k+1) e = (R k e · a_k) % N`, `a_k = (gSchedule k)^(window wE e k)`, and (Deliverable E,
  `ExpWindowPassReduced.mulResidue_eq_modpow`) `R numExpWin e = g^e % N`.  Its one-window step is
  `acc ↦ (acc · a_k) % N` (in place).

  ★ Deliverable C — IDENTIFY the syntactic in-place multiplicative step.  `InPlaceMulDataAt.inPlaceMulDataAt
  w bits N numWin c cinv` is a REAL reversible in-place modular multiply: on an `encodeDataZeroAnc` data
  band carrying `x < N`, its `Gate.applyNat` action leaves the band carrying `(c · x) % N`, scratch clean,
  well-typed (`InPlaceMulDataAt.inPlaceMulDataAt_apply`), for a CLASSICAL multiplier `c` with inverse
  `cinv` (`c·cinv ≡ 1`).  `inPlaceMulDataAt_realizes_mulStep` below instantiates `c := a_k` and shows the
  band realises EXACTLY the `mulResidue` step `x ↦ (x · a_k) % N` — the actual `Gate`, not a shadow state.

  ★ Deliverable D — the PRECISE BLOCKER (theorem-shaped).  The two ingredients the modexp oracle needs are
  each present but NOT combined in any single syntactic gate:
    (i)  `ExpWindowPassReduced.ehWindowPassReduced` reads the exponent window k COHERENTLY as address bits
         (`expWindowStepOf` copies the exponent register into the lookup address) — but its branch action is
         an ADD `r ↦ (r + a_k·y) % N` (out-of-place lookup-add), NOT a multiply
         (`ehWindowPassReduced_on_cosetBandState_R`; round-25 `additive_ne_multiplicative_witness` shows
         `1+∑ ≠ ∏`).
    (ii) `inPlaceMulDataAt` (here) is an in-place MULTIPLY `x ↦ (c·x)%N` — but `c` is a CLASSICAL PARAMETER;
         the gate's footprint has NO exponent register, so `c` is NOT selected by any exponent window.
  The missing step is the PAPER-FAITHFUL COMBINED-ADDRESS in-place multiplier: GE2021 (main.tex l.581-582,
  l.1012-1015) includes the exponent-window bits DIRECTLY IN THE LOOKUP ADDRESSES of the multiplication's
  windowed lookup-adds (NOT a separate "load the whole multiplier, then controlled-multiply" QROM detour).
  The template is `WindowedCircuit.expWindowInPlaceOf` (`pass(fwd) ; accYSwap ; pass(inv)`, proven mod-2^bits
  by `expWindowInPlace_correct`), and `EHWindowInPlaceReduced.ehWindowInPlaceReduced` (this round) is its
  REDUCED mod-`N` (coset) analogue whose forward leg IS the round-24 `ehWindowPassReduced`.  What remains is
  the mod-`N` COSET in-place correctness (the swap+uncompute clearing in the coset representation) — see the
  `EHWindowInPlaceReduced` header.  Everything downstream (the residue arithmetic `mulResidue_eq_modpow`, the
  per-branch off-bad `DataRelabelAgreeOff_R`, the summed transfer `…_summed_good_transfer_R`) is already in
  place to consume it once that coset in-place step lands.

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Audit.GidneyEkera2021.Modexp.WindowPass.InPlaceMulDataAt
import FormalRV.Audit.GidneyEkera2021.Modexp.WindowPass.ExpWindowPassReduced
import FormalRV.Audit.GidneyEkera2021.Modexp.MulPass.EHMulFootprint
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHMulStep

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.WindowedArith (window window_lt)
open FormalRV.Audit.GidneyEkera2021.InPlaceMulDataAt
  (DataMulReady inPlaceMulDataAt inPlaceMulDataAt_apply Dmul)
open FormalRV.Shor.WindowedCircuit
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow
  (prefixW prefixW_succ windowV windowV_lt windowV_testBit windowV_mod
   encodeReg_offset_bit copyWindowAtV_places_windowV copyWindowAtV_clean_high widthsOf_pos_le)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow
  (mulWidths mulNumWin mulDigit_lt expTableModNMul expTableModNMul_row_actual
   copyMulWindow_places_mulDigit copyMulWindow_clean_high)
open FormalRV.Audit.GidneyEkera2021.EHMulFootprint
  (expMulInputOfVMul expMulInputOfVMul_ctrl expMulInputOfVMul_low expMulInputOfVMul_y
   expMulInputOfVMul_e expWindowStepOfAtMul)

/-- **★★ Deliverable C — the syntactic in-place MULTIPLICATIVE step realises the `mulResidue` step.**
    With the classical per-window multiplier `a_k = (gSchedule k)^(window w e k) % N` (and its inverse
    `cinv`), the ACTUAL gate `inPlaceMulDataAt … a_k cinv`, on an `encodeDataZeroAnc` band carrying the
    residue `r < N`, leaves the band carrying `(r · a_k) % N` — exactly one step of the multiplicative
    recurrence `ExpWindowPassReduced.mulResidue` (Deliverable E).  Well-typed, so `uc_eval`-liftable.
    ⚠ `a_k` is a CLASSICAL argument here (see the file header / Deliverable D blocker). -/
theorem inPlaceMulDataAt_realizes_mulStep
    (w bits N numWin k e r cinv anc : Nat) (gSchedule : ℕ → ℕ) (f : Nat → Bool)
    (hw : 0 < w) (hbits : 0 < bits) (hbw : numWin * w = bits)
    (hN_pos : 0 < N) (hN2 : 2 * N ≤ 2 ^ bits) (hr : r < N)
    (hcinv : cinv < N)
    (hinv : (gSchedule k) ^ window w e k % N * cinv % N = 1)
    (hf : DataMulReady w bits anc r f) :
    (∀ j, j < bits →
        Gate.applyNat
            (inPlaceMulDataAt w bits N numWin ((gSchedule k) ^ window w e k % N) cinv) f j
          = encodeDataZeroAnc bits anc ((r * (gSchedule k) ^ window w e k) % N) j)
      ∧ Gate.WellTyped (Dmul w bits)
          (inPlaceMulDataAt w bits N numWin ((gSchedule k) ^ window w e k % N) cinv) := by
  have hap := inPlaceMulDataAt_apply w bits N numWin ((gSchedule k) ^ window w e k % N) cinv anc r f
    hw hbits hbw hN_pos hN2 hr hcinv hinv hf
  have harith : (gSchedule k) ^ window w e k % N * r % N
      = r * (gSchedule k) ^ window w e k % N := by
    rw [Nat.mul_comm ((gSchedule k) ^ window w e k % N) r, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  exact ⟨fun j hj => by rw [hap.1 j hj, harith], hap.2.2.2.2⟩

#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulStep.inPlaceMulDataAt_realizes_mulStep

/-! ═══════════════════════════════════════════════════════════════════════════════════════════════
    ### Deliverable — the BITS-WIDE variable-MULTIPLICATION-window step branch-sum (NO `numWin*wM=bits`).

    Port of `EHPartialWindow.expWindowStepOfAt_branch_step` to the bits-wide variable-mul footprint
    (`EHMulFootprint.expMulInputOfVMul` / `expWindowStepOfAtMul`).  The fixed mul WINDOW width `wM`
    (the template's address split) becomes the VARIABLE `wMj := (mulWidths bits wMmax) j`; the
    workspace/pad `wM` becomes the SEPARATE parameter `wMmax` (adder block base `1+2·(wEmax+wMmax)`,
    lookup workspace `wEmax+wMmax`); the y-register width `numWin·wM` becomes `bits`.  The mul digit
    `window wM y j` becomes `windowV (mulWidths bits wMmax) y j` (related to `y`'s bits by
    `windowV_testBit`).  There is NO `hbits : numWin*wM = bits` in these theorems.
    ═══════════════════════════════════════════════════════════════════════════════════════════════ -/

/-- **The bits-wide variable-mul pass invariant** (port of `EHPartialWindow.ExpStepInvV`): frame off the
    adder block, addend clean, ancillas clean, augend decodes to the partial sum `s % 2^bits` — over the
    `EHMulFootprint.expMulInputOfVMul` store (y-register width `bits`, workspace `wEmax+wMmax`, exponent
    register free width `Le`).  NO `numWin` parameter. -/
def ExpStepInvVMul (A : Adder) (wEmax wMmax bits Le y e s : Nat) (g : Nat → Bool) : Prop :=
  (∀ p, ¬ inBlock (1 + 2 * (wEmax + wMmax)) (A.span bits) p →
      g p = expMulInputOfVMul A wEmax wMmax bits Le y e p)
  ∧ (∀ i, i < bits → g (A.addendIdx (1 + 2 * (wEmax + wMmax)) i) = false)
  ∧ A.ancClean g bits (1 + 2 * (wEmax + wMmax))
  ∧ decodeReg (A.augendIdx (1 + 2 * (wEmax + wMmax))) bits g = s % 2 ^ bits

/-- **Bits-wide variable-mul invariant initialization** (partial sum `0`), port of `expStepInvV_init`. -/
theorem ExpStepInvVMul_init (A : Adder) (wEmax wMmax bits Le y e : Nat)
    (hclean : A.ancClean (expMulInputOfVMul A wEmax wMmax bits Le y e) bits (1 + 2 * (wEmax + wMmax))) :
    ExpStepInvVMul A wEmax wMmax bits Le y e 0
      (expMulInputOfVMul A wEmax wMmax bits Le y e) := by
  refine ⟨fun p _ => rfl, ?_, hclean, ?_⟩
  · intro i hi
    have hblk := A.addendIdx_inBlock bits (1 + 2 * (wEmax + wMmax)) i hi
    unfold inBlock at hblk
    exact expMulInputOfVMul_low A wEmax wMmax bits Le y e _
      (by unfold ulookup_ctrl_idx; omega) (by omega)
  · rw [decodeReg_eq_zero _ bits _ (fun i hi => by
        have hblk := A.augendIdx_inBlock bits (1 + 2 * (wEmax + wMmax)) i hi
        unfold inBlock at hblk
        exact expMulInputOfVMul_low A wEmax wMmax bits Le y e _
          (by unfold ulookup_ctrl_idx; omega) (by omega)),
      Nat.zero_mod]

#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulStep.ExpStepInvVMul_init

/-- **★★★ HEADLINE — the bits-wide variable-MULTIPLICATION-window step branch-sum.**  For any mul window
    width `wMj = (mulWidths bits wMmax) j ≤ wMmax` and exponent window width `w k ≤ wEmax`, applying the
    variable-mul step `Gate.applyNat (expWindowStepOfAtMul A wEmax wMmax (w k) wMj T bits q_start yBase
    eBase (prefixW w k) (prefixW mulWidths j))` to an `ExpStepInvVMul` branch state advances the
    accumulator by the table ROW at the concatenated address `windowV (mulWidths) y j + 2^wMj · windowV w
    e k` — preserving the bits-wide y and exponent registers.  Direct port of
    `EHPartialWindow.expWindowStepOfAt_branch_step`, splitting the address at the VARIABLE `wMj` instead
    of the fixed `wM`, reading the mul digit `windowV (mulWidths) y j` (via `windowV_testBit` from the
    `bits`-wide y-register) instead of `window wM y j`.  NO `hbits : numWin*wM = bits`. -/
theorem expWindowStepOfAtMul_branch_step (A : Adder) (w : Nat → Nat)
    (wEmax wMmax bits r Le y e k j : Nat) (T : Nat → Nat)
    (hwMmax : 0 < wMmax) (hjfit : j < mulNumWin bits wMmax)
    (hwk : w k ≤ wEmax) (hkfit : prefixW w k + w k ≤ Le)
    (hrow : T (windowV (mulWidths bits wMmax) y j + 2 ^ (mulWidths bits wMmax) j * windowV w e k) = r)
    (s : Nat) (g : Nat → Bool)
    (hg : ExpStepInvVMul A wEmax wMmax bits Le y e s g) :
    ExpStepInvVMul A wEmax wMmax bits Le y e (s + r)
      (Gate.applyNat
        (expWindowStepOfAtMul A wEmax wMmax (w k) ((mulWidths bits wMmax) j) T bits
          (1 + 2 * (wEmax + wMmax))
          (1 + 2 * (wEmax + wMmax) + A.span bits)
          (1 + 2 * (wEmax + wMmax) + A.span bits + bits) (prefixW w k)
          (prefixW (mulWidths bits wMmax) j)) g) := by
  -- Abbreviations mirroring the template (wM → wMj, workspace wM → wMmax, y-width numWin*wM → bits).
  have hwMj_pos : 0 < (mulWidths bits wMmax) j := (widthsOf_pos_le bits wMmax hwMmax j hjfit).1
  have hwMj_le : (mulWidths bits wMmax) j ≤ wMmax := (widthsOf_pos_le bits wMmax hwMmax j hjfit).2
  -- the mul source base (yBase + prefixW mulWidths j) and exp source base (eBase + prefixW w k)
  obtain ⟨hF, hD, hC, hV⟩ := hg
  simp only [expWindowStepOfAtMul, lookupAddAtOf, Gate.applyNat_seq]
  set g1 : Nat → Bool :=
    Gate.applyNat (copyWindowAt ((mulWidths bits wMmax) j)
      (1 + 2 * (wEmax + wMmax) + A.span bits + prefixW (mulWidths bits wMmax) j) 0 0) g with hg1def
  set g2 : Nat → Bool :=
    Gate.applyNat (copyWindowAt (w k)
      (1 + 2 * (wEmax + wMmax) + A.span bits + bits + prefixW w k) 0 ((mulWidths bits wMmax) j)) g1
    with hg2def
  set g3 : Nat → Bool :=
    Gate.applyNat (lookupReadAt (wEmax + wMmax) (A.addendIdx (1 + 2 * (wEmax + wMmax))) bits T) g2
    with hg3def
  set g4 : Nat → Bool :=
    Gate.applyNat (A.circuit bits (1 + 2 * (wEmax + wMmax))) g3 with hg4def
  set g5 : Nat → Bool :=
    Gate.applyNat (lookupReadAt (wEmax + wMmax) (A.addendIdx (1 + 2 * (wEmax + wMmax))) bits T) g4
    with hg5def
  set g6 : Nat → Bool :=
    Gate.applyNat (copyWindowAt (w k)
      (1 + 2 * (wEmax + wMmax) + A.span bits + bits + prefixW w k) 0 ((mulWidths bits wMmax) j)) g5
    with hg6def
  set g7 : Nat → Bool :=
    Gate.applyNat (copyWindowAt ((mulWidths bits wMmax) j)
      (1 + 2 * (wEmax + wMmax) + A.span bits + prefixW (mulWidths bits wMmax) j) 0 0) g6 with hg7def
  -- ── Standing zone facts ────────────────────────────────────────────────
  have hctrlM : ∀ i k', i < (mulWidths bits wMmax) j → k' < (mulWidths bits wMmax) j →
      (1 + 2 * (wEmax + wMmax) + A.span bits + prefixW (mulWidths bits wMmax) j) + 0 * (mulWidths bits wMmax) j + i
        ≠ ulookup_address_idx (0 + k') :=
    copyWindowAt_ctrl_ne ((mulWidths bits wMmax) j)
      (1 + 2 * (wEmax + wMmax) + A.span bits + prefixW (mulWidths bits wMmax) j) 0 0 (by omega)
  have hctrlE : ∀ i k', i < w k → k' < w k →
      (1 + 2 * (wEmax + wMmax) + A.span bits + bits + prefixW w k) + 0 * (w k) + i
        ≠ ulookup_address_idx ((mulWidths bits wMmax) j + k') :=
    copyWindowAt_ctrl_ne (w k)
      (1 + 2 * (wEmax + wMmax) + A.span bits + bits + prefixW w k) 0 ((mulWidths bits wMmax) j) (by omega)
  have hpos_high : ∀ l, l < bits →
      2 * (wEmax + wMmax) < A.addendIdx (1 + 2 * (wEmax + wMmax)) l := by
    intro l hl
    have hblk := A.addendIdx_inBlock bits (1 + 2 * (wEmax + wMmax)) l hl
    unfold inBlock at hblk
    omega
  have hpos_inj : ∀ l m, l < bits → m < bits →
      A.addendIdx (1 + 2 * (wEmax + wMmax)) l = A.addendIdx (1 + 2 * (wEmax + wMmax)) m → l = m :=
    fun l m _ _ h => A.addendIdx_inj (1 + 2 * (wEmax + wMmax)) l m h
  have hctrl_ne_pos : ∀ l, l < bits →
      ulookup_ctrl_idx ≠ A.addendIdx (1 + 2 * (wEmax + wMmax)) l := by
    intro l hl
    have := hpos_high l hl
    unfold ulookup_ctrl_idx
    omega
  have haddr_ne_pos : ∀ i, i < wEmax + wMmax → ∀ l, l < bits →
      ulookup_address_idx i ≠ A.addendIdx (1 + 2 * (wEmax + wMmax)) l := by
    intro i hi l hl
    have := hpos_high l hl
    unfold ulookup_address_idx
    omega
  have hand_ne_pos : ∀ i, i < wEmax + wMmax → ∀ l, l < bits →
      ulookup_and_idx i ≠ A.addendIdx (1 + 2 * (wEmax + wMmax)) l := by
    intro i hi l hl
    have := hpos_high l hl
    unfold ulookup_and_idx
    omega
  have hctrl_out : ¬ inBlock (1 + 2 * (wEmax + wMmax)) (A.span bits) ulookup_ctrl_idx := by
    unfold inBlock ulookup_ctrl_idx
    omega
  have haddr_out : ∀ i, i < wEmax + wMmax →
      ¬ inBlock (1 + 2 * (wEmax + wMmax)) (A.span bits) (ulookup_address_idx i) := by
    intro i hi
    unfold inBlock ulookup_address_idx
    omega
  have hand_out : ∀ i, i < wEmax + wMmax →
      ¬ inBlock (1 + 2 * (wEmax + wMmax)) (A.span bits) (ulookup_and_idx i) := by
    intro i hi
    unfold inBlock ulookup_and_idx
    omega
  have hy_out : ∀ i, i < (mulWidths bits wMmax) j →
      ¬ inBlock (1 + 2 * (wEmax + wMmax)) (A.span bits)
        ((1 + 2 * (wEmax + wMmax) + A.span bits + prefixW (mulWidths bits wMmax) j) + 0 * (mulWidths bits wMmax) j + i) := by
    intro i hi
    unfold inBlock
    omega
  have he_out : ∀ i, i < w k →
      ¬ inBlock (1 + 2 * (wEmax + wMmax)) (A.span bits)
        (1 + 2 * (wEmax + wMmax) + A.span bits + bits + prefixW w k + i) := by
    intro i hi
    unfold inBlock
    omega
  have hy_ne_pos : ∀ i, i < (mulWidths bits wMmax) j → ∀ l, l < bits →
      (1 + 2 * (wEmax + wMmax) + A.span bits + prefixW (mulWidths bits wMmax) j) + 0 * (mulWidths bits wMmax) j + i
        ≠ A.addendIdx (1 + 2 * (wEmax + wMmax)) l := by
    intro i hi l hl
    have hblk := A.addendIdx_inBlock bits (1 + 2 * (wEmax + wMmax)) l hl
    unfold inBlock at hblk
    omega
  have he_ne_pos : ∀ i, i < w k → ∀ l, l < bits →
      (1 + 2 * (wEmax + wMmax) + A.span bits + bits + prefixW w k + i)
        ≠ A.addendIdx (1 + 2 * (wEmax + wMmax)) l := by
    intro i hi l hl
    have hblk := A.addendIdx_inBlock bits (1 + 2 * (wEmax + wMmax)) l hl
    unfold inBlock at hblk
    omega
  have haug_ne_addr : ∀ l, l < bits → ∀ i, i < wEmax + wMmax →
      A.augendIdx (1 + 2 * (wEmax + wMmax)) l ≠ ulookup_address_idx i := by
    intro l hl i hi
    have hblk := A.augendIdx_inBlock bits (1 + 2 * (wEmax + wMmax)) l hl
    unfold inBlock at hblk
    unfold ulookup_address_idx
    omega
  have hadd_ne_addr : ∀ l, l < bits → ∀ i, i < wEmax + wMmax →
      A.addendIdx (1 + 2 * (wEmax + wMmax)) l ≠ ulookup_address_idx i := by
    intro l hl i hi
    have := hpos_high l hl
    unfold ulookup_address_idx
    omega
  -- ── g (pre-step) register values, from the frame conjunct ─────────────
  have hg_addr_clean : ∀ i, i < wEmax + wMmax → g (ulookup_address_idx i) = false := by
    intro i hi
    rw [hF _ (haddr_out i hi)]
    exact expMulInputOfVMul_low A wEmax wMmax bits Le y e _
      (by unfold ulookup_ctrl_idx ulookup_address_idx; omega)
      (by unfold ulookup_address_idx; omega)
  have hg_y : ∀ i, i < (mulWidths bits wMmax) j →
      g (1 + 2 * (wEmax + wMmax) + A.span bits + prefixW (mulWidths bits wMmax) j + i)
        = y.testBit (prefixW (mulWidths bits wMmax) j + i) := by
    intro i hi
    have hfit : prefixW (mulWidths bits wMmax) j + i < bits := by
      have hp : prefixW (mulWidths bits wMmax) j + (mulWidths bits wMmax) j
          = prefixW (mulWidths bits wMmax) (j + 1) := (prefixW_succ (mulWidths bits wMmax) j).symm
      have hmono : prefixW (mulWidths bits wMmax) (j + 1)
          ≤ prefixW (mulWidths bits wMmax) (mulNumWin bits wMmax) :=
        EHPartialWindow.prefixW_mono (mulWidths bits wMmax) (by omega)
      have htot : prefixW (mulWidths bits wMmax) (mulNumWin bits wMmax) = bits :=
        EHMulPartialWindow.prefixW_mulWidths bits wMmax hwMmax
      omega
    rw [hF _ (by unfold inBlock; omega)]
    rw [expMulInputOfVMul_y A wEmax wMmax bits Le y e _
        (by unfold ulookup_ctrl_idx; omega) (by omega)]
    have := encodeReg_offset_bit (1 + 2 * (wEmax + wMmax) + A.span bits) bits y
      (prefixW (mulWidths bits wMmax) j) i hfit
    rw [show (1 + 2 * (wEmax + wMmax) + A.span bits) + prefixW (mulWidths bits wMmax) j + i
          = 1 + 2 * (wEmax + wMmax) + A.span bits + prefixW (mulWidths bits wMmax) j + i from by omega] at this
    exact this
  have hg_e_read : ∀ i, i < w k →
      g (1 + 2 * (wEmax + wMmax) + A.span bits + bits + prefixW w k + i)
        = e.testBit (prefixW w k + i) := by
    intro i hi
    rw [hF _ (he_out i hi),
        expMulInputOfVMul_e A wEmax wMmax bits Le y e _ (by omega),
        encodeReg_offset_bit (1 + 2 * (wEmax + wMmax) + A.span bits + bits) Le e
          (prefixW w k) i (by omega)]
  -- ── g₁ = copy mul-window (variable width `wMj`, offset `prefixW mulWidths j`, dest 0) ─
  have hg1_frame : ∀ p, (∀ i, i < (mulWidths bits wMmax) j → p ≠ ulookup_address_idx i) →
      g1 p = g p := by
    intro p hp
    rw [hg1def]
    exact copyWindowAt_frame ((mulWidths bits wMmax) j)
      (1 + 2 * (wEmax + wMmax) + A.span bits + prefixW (mulWidths bits wMmax) j) 0 0 g p
      (fun i hi => by rw [Nat.zero_add]; exact hp i hi)
  have hg1_addr_lo : ∀ i, i < (mulWidths bits wMmax) j →
      g1 (ulookup_address_idx i) = (windowV (mulWidths bits wMmax) y j).testBit i := by
    intro i hi
    have h := copyMulWindow_places_mulDigit bits wMmax j (1 + 2 * (wEmax + wMmax) + A.span bits) y g
      (by omega)
      (fun i' hi' => by rw [Nat.zero_add]; exact hg_addr_clean i' (by omega))
      (fun i' hi' => hg_y i' hi') i hi
    rw [Nat.zero_add] at h
    rw [hg1def]; exact h
  have hg1_addr_hi : ∀ i, (mulWidths bits wMmax) j + i < wEmax + wMmax →
      g1 (ulookup_address_idx ((mulWidths bits wMmax) j + i)) = false := by
    intro i hi
    rw [hg1_frame _ (fun i' hi' => by unfold ulookup_address_idx; omega)]
    exact hg_addr_clean ((mulWidths bits wMmax) j + i) (by omega)
  have hg1_ctrl : g1 ulookup_ctrl_idx = true := by
    rw [hg1_frame _ (fun i hi => by unfold ulookup_ctrl_idx ulookup_address_idx; omega),
        hF _ hctrl_out]
    exact expMulInputOfVMul_ctrl A wEmax wMmax bits Le y e
  have hg1_and : ∀ i, i < wEmax + wMmax → g1 (ulookup_and_idx i) = false := by
    intro i hi
    rw [hg1_frame _ (fun i' hi' => by unfold ulookup_and_idx ulookup_address_idx; omega),
        hF _ (hand_out i hi)]
    exact expMulInputOfVMul_low A wEmax wMmax bits Le y e _
      (by unfold ulookup_ctrl_idx ulookup_and_idx; omega)
      (by unfold ulookup_and_idx; omega)
  have hg1_addend : ∀ l, l < bits →
      g1 (A.addendIdx (1 + 2 * (wEmax + wMmax)) l) = false := by
    intro l hl
    rw [hg1_frame _ (fun i hi => hadd_ne_addr l hl i (by omega))]
    exact hD l hl
  have hg1_aug : ∀ l, l < bits →
      g1 (A.augendIdx (1 + 2 * (wEmax + wMmax)) l)
        = g (A.augendIdx (1 + 2 * (wEmax + wMmax)) l) :=
    fun l hl => hg1_frame _ (fun i hi => haug_ne_addr l hl i (by omega))
  have hg1_e : ∀ i, i < w k →
      g1 (1 + 2 * (wEmax + wMmax) + A.span bits + bits + prefixW w k + i)
        = g (1 + 2 * (wEmax + wMmax) + A.span bits + bits + prefixW w k + i) :=
    fun i hi => hg1_frame _ (fun i' hi' => by unfold ulookup_address_idx; omega)
  -- ── g₂ = copy exp-window (variable width `w k`, offset `prefixW w k`, dest `wMj`) ───
  have hg2_frame : ∀ p, (∀ i, i < w k → p ≠ ulookup_address_idx ((mulWidths bits wMmax) j + i)) →
      g2 p = g1 p := by
    intro p hp
    rw [hg2def]
    exact copyWindowAt_frame (w k)
      (1 + 2 * (wEmax + wMmax) + A.span bits + bits + prefixW w k) 0 ((mulWidths bits wMmax) j) g1 p hp
  have hg2_addr_hi : ∀ i, i < w k →
      g2 (ulookup_address_idx ((mulWidths bits wMmax) j + i)) = (windowV w e k).testBit i := by
    intro i hi
    rw [hg2def]
    exact copyWindowAtV_places_windowV w k ((mulWidths bits wMmax) j)
      (1 + 2 * (wEmax + wMmax) + A.span bits + bits) e g1
      (by omega)
      (fun i' hi' => hg1_addr_hi i' (by omega))
      (fun i' hi' => (hg1_e i' hi').trans (hg_e_read i' hi'))
      i hi
  have hg2_addr_lo : ∀ i, i < (mulWidths bits wMmax) j →
      g2 (ulookup_address_idx i) = (windowV (mulWidths bits wMmax) y j).testBit i := by
    intro i hi
    rw [hg2_frame _ (fun i' hi' => by unfold ulookup_address_idx; omega)]
    exact hg1_addr_lo i hi
  have hg2_addr : ∀ i, i < wEmax + wMmax →
      g2 (ulookup_address_idx i)
        = (windowV (mulWidths bits wMmax) y j + 2 ^ (mulWidths bits wMmax) j * windowV w e k).testBit i := by
    intro i hi
    rw [concat_testBit ((mulWidths bits wMmax) j) (windowV (mulWidths bits wMmax) y j) (windowV w e k) i
        (mulDigit_lt bits wMmax y j)]
    by_cases hilo : i < (mulWidths bits wMmax) j
    · rw [if_pos hilo]
      exact hg2_addr_lo i hilo
    · rw [if_neg hilo]
      by_cases hik : i - (mulWidths bits wMmax) j < w k
      · have h := hg2_addr_hi (i - (mulWidths bits wMmax) j) hik
        rwa [show (mulWidths bits wMmax) j + (i - (mulWidths bits wMmax) j) = i from by omega] at h
      · have hg1cl : g1 (ulookup_address_idx i) = false := by
          have h := hg1_addr_hi (i - (mulWidths bits wMmax) j) (by omega)
          rwa [show (mulWidths bits wMmax) j + (i - (mulWidths bits wMmax) j) = i from by omega] at h
        rw [hg2def,
            copyWindowAtV_clean_high w k ((mulWidths bits wMmax) j)
              (1 + 2 * (wEmax + wMmax) + A.span bits + bits) g1 i (by omega) hg1cl]
        exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (windowV_lt w e k)
          (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm
  have hg2_ctrl : g2 ulookup_ctrl_idx = true := by
    rw [hg2_frame _ (fun i hi => by unfold ulookup_ctrl_idx ulookup_address_idx; omega)]
    exact hg1_ctrl
  have hg2_and : ∀ i, i < wEmax + wMmax → g2 (ulookup_and_idx i) = false := by
    intro i hi
    rw [hg2_frame _ (fun i' hi' => by unfold ulookup_and_idx ulookup_address_idx; omega)]
    exact hg1_and i hi
  have hg2_addend : ∀ l, l < bits →
      g2 (A.addendIdx (1 + 2 * (wEmax + wMmax)) l) = false := by
    intro l hl
    rw [hg2_frame _ (fun i hi => hadd_ne_addr l hl ((mulWidths bits wMmax) j + i) (by omega))]
    exact hg1_addend l hl
  have hg2_aug : ∀ l, l < bits →
      g2 (A.augendIdx (1 + 2 * (wEmax + wMmax)) l)
        = g (A.augendIdx (1 + 2 * (wEmax + wMmax)) l) := by
    intro l hl
    rw [hg2_frame _ (fun i hi => haug_ne_addr l hl ((mulWidths bits wMmax) j + i) (by omega))]
    exact hg1_aug l hl
  -- ── g₃ = QROM read: table `T`'s row lands in the addend ───────────────
  have hwT : 0 < wEmax + wMmax := by omega
  have hvconcat : windowV (mulWidths bits wMmax) y j + 2 ^ (mulWidths bits wMmax) j * windowV w e k
      < 2 ^ (wEmax + wMmax) := by
    have h := concat_lt wEmax ((mulWidths bits wMmax) j)
      (windowV (mulWidths bits wMmax) y j) (windowV w e k)
      (mulDigit_lt bits wMmax y j)
      (lt_of_lt_of_le (windowV_lt w e k) (Nat.pow_le_pow_right (by norm_num) hwk))
    exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hg3_addend : ∀ l, l < bits →
      g3 (A.addendIdx (1 + 2 * (wEmax + wMmax)) l) = r.testBit l := by
    intro l hl
    rw [hg3def,
        lookupReadAt_selects_word (wEmax + wMmax) bits T
          (A.addendIdx (1 + 2 * (wEmax + wMmax))) g2
          (windowV (mulWidths bits wMmax) y j + 2 ^ (mulWidths bits wMmax) j * windowV w e k)
          hwT hvconcat hg2_ctrl hg2_addr hg2_and hpos_high hpos_inj l hl,
        hg2_addend l hl, Bool.false_xor, hrow]
  have hg3_frame : ∀ p, (∀ l, l < bits → p ≠ A.addendIdx (1 + 2 * (wEmax + wMmax)) l) →
      g3 p = g2 p := by
    intro p hp
    rw [hg3def]
    exact lookupReadAt_frame (wEmax + wMmax) bits T
      (A.addendIdx (1 + 2 * (wEmax + wMmax))) g2 hpos_high p hp
  have hg3_ctrl : g3 ulookup_ctrl_idx = true := by
    rw [hg3_frame _ hctrl_ne_pos]
    exact hg2_ctrl
  have hg3_addr : ∀ i, i < wEmax + wMmax →
      g3 (ulookup_address_idx i)
        = (windowV (mulWidths bits wMmax) y j + 2 ^ (mulWidths bits wMmax) j * windowV w e k).testBit i := by
    intro i hi
    rw [hg3_frame _ (haddr_ne_pos i hi)]
    exact hg2_addr i hi
  have hg3_and : ∀ i, i < wEmax + wMmax → g3 (ulookup_and_idx i) = false := by
    intro i hi
    rw [hg3_frame _ (hand_ne_pos i hi)]
    exact hg2_and i hi
  have hg3_aug : ∀ l, l < bits →
      g3 (A.augendIdx (1 + 2 * (wEmax + wMmax)) l)
        = g (A.augendIdx (1 + 2 * (wEmax + wMmax)) l) := by
    intro l hl
    rw [hg3_frame _ (fun m _ => A.augend_addend_disjoint (1 + 2 * (wEmax + wMmax)) l m)]
    exact hg2_aug l hl
  have hg3_clean : A.ancClean g3 bits (1 + 2 * (wEmax + wMmax)) := by
    refine A.ancClean_ext bits (1 + 2 * (wEmax + wMmax)) g g3 ?_ hC
    intro p hin hoff
    rw [hg3_frame p (fun l hl => (hoff l hl).2),
        hg2_frame p (fun i hi => by
          unfold inBlock at hin
          unfold ulookup_address_idx
          omega),
        hg1_frame p (fun i hi => by
          unfold inBlock at hin
          unfold ulookup_address_idx
          omega)]
  -- ── g₄ = the adder ─────────────────────────────────────────────────────
  have hg4_dec : decodeReg (A.augendIdx (1 + 2 * (wEmax + wMmax))) bits g4
      = (s + r) % 2 ^ bits := by
    rw [hg4def, A.sumCorrect bits (1 + 2 * (wEmax + wMmax)) g3 hg3_clean,
        decodeReg_ext (A.augendIdx (1 + 2 * (wEmax + wMmax))) bits g3 g hg3_aug, hV,
        decodeReg_eq_mod_of_testBit (A.addendIdx (1 + 2 * (wEmax + wMmax))) bits
          r g3 hg3_addend,
        ← Nat.add_mod]
  have hg4_addend : ∀ l, l < bits →
      g4 (A.addendIdx (1 + 2 * (wEmax + wMmax)) l) = r.testBit l := by
    intro l hl
    rw [hg4def, A.addendRestored bits (1 + 2 * (wEmax + wMmax)) g3 hg3_clean l hl]
    exact hg3_addend l hl
  have hg4_clean : A.ancClean g4 bits (1 + 2 * (wEmax + wMmax)) :=
    A.ancRestored bits (1 + 2 * (wEmax + wMmax)) g3 hg3_clean
  have hg4_frame : ∀ p, ¬ inBlock (1 + 2 * (wEmax + wMmax)) (A.span bits) p →
      g4 p = g3 p := by
    intro p hp
    rw [hg4def]
    exact A.frame bits (1 + 2 * (wEmax + wMmax)) g3 p hp
  have hg4_ctrl : g4 ulookup_ctrl_idx = true := by
    rw [hg4_frame _ hctrl_out]
    exact hg3_ctrl
  have hg4_addr : ∀ i, i < wEmax + wMmax →
      g4 (ulookup_address_idx i)
        = (windowV (mulWidths bits wMmax) y j + 2 ^ (mulWidths bits wMmax) j * windowV w e k).testBit i := by
    intro i hi
    rw [hg4_frame _ (haddr_out i hi)]
    exact hg3_addr i hi
  have hg4_and : ∀ i, i < wEmax + wMmax → g4 (ulookup_and_idx i) = false := by
    intro i hi
    rw [hg4_frame _ (hand_out i hi)]
    exact hg3_and i hi
  -- ── g₅ = QROM read again: the addend register is cleared ──────────────
  have hg5_addend : ∀ l, l < bits →
      g5 (A.addendIdx (1 + 2 * (wEmax + wMmax)) l) = false := by
    intro l hl
    rw [hg5def,
        lookupReadAt_selects_word (wEmax + wMmax) bits T
          (A.addendIdx (1 + 2 * (wEmax + wMmax))) g4
          (windowV (mulWidths bits wMmax) y j + 2 ^ (mulWidths bits wMmax) j * windowV w e k)
          hwT hvconcat hg4_ctrl hg4_addr hg4_and hpos_high hpos_inj l hl,
        hg4_addend l hl, hrow, Bool.xor_self]
  have hg5_frame : ∀ p, (∀ l, l < bits → p ≠ A.addendIdx (1 + 2 * (wEmax + wMmax)) l) →
      g5 p = g4 p := by
    intro p hp
    rw [hg5def]
    exact lookupReadAt_frame (wEmax + wMmax) bits T
      (A.addendIdx (1 + 2 * (wEmax + wMmax))) g4 hpos_high p hp
  have hg5_clean : A.ancClean g5 bits (1 + 2 * (wEmax + wMmax)) := by
    refine A.ancClean_ext bits (1 + 2 * (wEmax + wMmax)) g4 g5 ?_ hg4_clean
    intro p _ hoff
    exact (hg5_frame p (fun l hl => (hoff l hl).2)).symm
  have hg5_aug : ∀ l, l < bits →
      g5 (A.augendIdx (1 + 2 * (wEmax + wMmax)) l)
        = g4 (A.augendIdx (1 + 2 * (wEmax + wMmax)) l) :=
    fun l hl => hg5_frame _
      (fun m _ => A.augend_addend_disjoint (1 + 2 * (wEmax + wMmax)) l m)
  have hg5_addr : ∀ i, i < wEmax + wMmax →
      g5 (ulookup_address_idx i)
        = (windowV (mulWidths bits wMmax) y j + 2 ^ (mulWidths bits wMmax) j * windowV w e k).testBit i := by
    intro i hi
    rw [hg5_frame _ (haddr_ne_pos i hi)]
    exact hg4_addr i hi
  have hg5_e_read : ∀ i, i < w k →
      g5 (1 + 2 * (wEmax + wMmax) + A.span bits + bits + prefixW w k + i)
        = e.testBit (prefixW w k + i) := by
    intro i hi
    rw [hg5_frame _ (he_ne_pos i hi), hg4_frame _ (he_out i hi),
        hg3_frame _ (he_ne_pos i hi),
        hg2_frame _ (fun i' hi' => by unfold ulookup_address_idx; omega),
        hg1_e i hi]
    exact hg_e_read i hi
  have hg5_y : ∀ i, i < (mulWidths bits wMmax) j →
      g5 (1 + 2 * (wEmax + wMmax) + A.span bits + prefixW (mulWidths bits wMmax) j + i)
        = y.testBit (prefixW (mulWidths bits wMmax) j + i) := by
    intro i hi
    rw [hg5_frame _ (fun l hl => by
          have h := hy_ne_pos i hi l hl; rwa [Nat.zero_mul, Nat.add_zero] at h),
        hg4_frame _ (by
          have h := hy_out i hi; rwa [Nat.zero_mul, Nat.add_zero] at h),
        hg3_frame _ (fun l hl => by
          have h := hy_ne_pos i hi l hl; rwa [Nat.zero_mul, Nat.add_zero] at h),
        hg2_frame _ (fun i' hi' => by unfold ulookup_address_idx; omega),
        hg1_frame _ (fun i' hi' => by
          have h := hctrlM i i' hi hi'
          rwa [Nat.zero_mul, Nat.add_zero, Nat.zero_add] at h)]
    exact hg_y i hi
  -- ── g₆ = uncopy exp-window ─────────────────────────────────────────────
  have hg6_frame : ∀ p, (∀ i, i < w k → p ≠ ulookup_address_idx ((mulWidths bits wMmax) j + i)) →
      g6 p = g5 p := by
    intro p hp
    rw [hg6def]
    exact copyWindowAt_frame (w k)
      (1 + 2 * (wEmax + wMmax) + A.span bits + bits + prefixW w k) 0 ((mulWidths bits wMmax) j) g5 p hp
  have hg6_addr_hi : ∀ i, i < w k →
      g6 (ulookup_address_idx ((mulWidths bits wMmax) j + i)) = false := by
    intro i hi
    rw [hg6def,
        copyWindowAt_at_addr (w k)
          (1 + 2 * (wEmax + wMmax) + A.span bits + bits + prefixW w k) 0 ((mulWidths bits wMmax) j) g5 hctrlE i hi,
        show (1 + 2 * (wEmax + wMmax) + A.span bits + bits + prefixW w k) + 0 * (w k) + i
              = 1 + 2 * (wEmax + wMmax) + A.span bits + bits + prefixW w k + i from by omega,
        hg5_e_read i hi]
    have h := hg5_addr ((mulWidths bits wMmax) j + i) (by omega)
    rw [concat_testBit ((mulWidths bits wMmax) j) (windowV (mulWidths bits wMmax) y j) (windowV w e k)
          ((mulWidths bits wMmax) j + i) (mulDigit_lt bits wMmax y j), if_neg (by omega),
        show (mulWidths bits wMmax) j + i - (mulWidths bits wMmax) j = i from by omega] at h
    rw [h, windowV_testBit w e k i hi, Bool.xor_self]
  have hg6_addr_lo : ∀ i, i < (mulWidths bits wMmax) j →
      g6 (ulookup_address_idx i) = (windowV (mulWidths bits wMmax) y j).testBit i := by
    intro i hi
    rw [hg6_frame _ (fun i' hi' => by unfold ulookup_address_idx; omega)]
    have h := hg5_addr i (by omega)
    rw [concat_testBit ((mulWidths bits wMmax) j) (windowV (mulWidths bits wMmax) y j) (windowV w e k) i
          (mulDigit_lt bits wMmax y j), if_pos hi] at h
    exact h
  have hg6_y : ∀ i, i < (mulWidths bits wMmax) j →
      g6 (1 + 2 * (wEmax + wMmax) + A.span bits + prefixW (mulWidths bits wMmax) j + i)
        = y.testBit (prefixW (mulWidths bits wMmax) j + i) := by
    intro i hi
    rw [hg6_frame _ (fun i' hi' => by unfold ulookup_address_idx; omega)]
    exact hg5_y i hi
  -- ── g₇ = uncopy mul-window ─────────────────────────────────────────────
  have hg7_frame : ∀ p, (∀ i, i < (mulWidths bits wMmax) j → p ≠ ulookup_address_idx i) →
      g7 p = g6 p := by
    intro p hp
    rw [hg7def]
    exact copyWindowAt_frame ((mulWidths bits wMmax) j)
      (1 + 2 * (wEmax + wMmax) + A.span bits + prefixW (mulWidths bits wMmax) j) 0 0 g6 p
      (fun i hi => by rw [Nat.zero_add]; exact hp i hi)
  have hg7_addr_lo : ∀ i, i < (mulWidths bits wMmax) j → g7 (ulookup_address_idx i) = false := by
    intro i hi
    have h := copyWindowAt_at_addr ((mulWidths bits wMmax) j)
      (1 + 2 * (wEmax + wMmax) + A.span bits + prefixW (mulWidths bits wMmax) j) 0 0 g6
      hctrlM i hi
    rw [Nat.zero_add] at h
    rw [hg7def, h, hg6_addr_lo i hi]
    have hsrc : (1 + 2 * (wEmax + wMmax) + A.span bits + prefixW (mulWidths bits wMmax) j) + 0 * (mulWidths bits wMmax) j + i
          = 1 + 2 * (wEmax + wMmax) + A.span bits + prefixW (mulWidths bits wMmax) j + i := by omega
    rw [hsrc, hg6_y i hi, ← windowV_testBit (mulWidths bits wMmax) y j i hi, Bool.xor_self]
  -- ── Reassemble the invariant for g₇ ───────────────────────────────────
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (F) frame off the block.
    intro p hp
    by_cases hplo : ∃ i, i < (mulWidths bits wMmax) j ∧ p = ulookup_address_idx i
    · obtain ⟨i, hi, rfl⟩ := hplo
      rw [hg7_addr_lo i hi]
      exact (expMulInputOfVMul_low A wEmax wMmax bits Le y e _
        (by unfold ulookup_ctrl_idx ulookup_address_idx; omega)
        (by unfold ulookup_address_idx; omega)).symm
    · push Not at hplo
      by_cases hphi : ∃ i, i < w k ∧ p = ulookup_address_idx ((mulWidths bits wMmax) j + i)
      · obtain ⟨i, hi, rfl⟩ := hphi
        rw [hg7_frame _ (fun i' hi' => by unfold ulookup_address_idx; omega),
            hg6_addr_hi i hi]
        exact (expMulInputOfVMul_low A wEmax wMmax bits Le y e _
          (by unfold ulookup_ctrl_idx ulookup_address_idx; omega)
          (by unfold ulookup_address_idx; omega)).symm
      · push Not at hphi
        have hp_ne_pos : ∀ l, l < bits →
            p ≠ A.addendIdx (1 + 2 * (wEmax + wMmax)) l :=
          fun l hl heq =>
            hp (heq ▸ A.addendIdx_inBlock bits (1 + 2 * (wEmax + wMmax)) l hl)
        rw [hg7_frame p hplo,
            hg6_frame p hphi, hg5_frame p hp_ne_pos,
            hg4_frame p hp, hg3_frame p hp_ne_pos, hg2_frame p hphi,
            hg1_frame p hplo]
        exact hF p hp
  · -- (D) the addend register is clean again.
    intro l hl
    rw [hg7_frame _ (fun i hi => hadd_ne_addr l hl i (by omega)),
        hg6_frame _ (fun i hi => hadd_ne_addr l hl ((mulWidths bits wMmax) j + i) (by omega))]
    exact hg5_addend l hl
  · -- (C) the ancilla block is clean again.
    refine A.ancClean_ext bits (1 + 2 * (wEmax + wMmax)) g5 g7 ?_ hg5_clean
    intro p hin _
    rw [hg7_frame p (fun i hi => by
          unfold inBlock at hin
          unfold ulookup_address_idx
          omega),
        hg6_frame p (fun i hi => by
          unfold inBlock at hin
          unfold ulookup_address_idx
          omega)]
  · -- (V) the augend register decodes to the new partial sum.
    rw [decodeReg_ext (A.augendIdx (1 + 2 * (wEmax + wMmax))) bits g7 g5
          (fun l hl => by
            rw [hg7_frame _ (fun i hi => haug_ne_addr l hl i (by omega)),
                hg6_frame _ (fun i hi => haug_ne_addr l hl ((mulWidths bits wMmax) j + i) (by omega))]),
        decodeReg_ext (A.augendIdx (1 + 2 * (wEmax + wMmax))) bits g5 g4 hg5_aug]
    exact hg4_dec

#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulStep.expWindowStepOfAtMul_branch_step

end FormalRV.Audit.GidneyEkera2021.EHMulStep
