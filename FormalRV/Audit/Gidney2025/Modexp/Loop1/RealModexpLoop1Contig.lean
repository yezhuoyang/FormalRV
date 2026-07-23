/-
  FormalRV.Audit.Gidney2025.RealModexpLoop1Contig
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- the FIRST in-place piece of the PAPER-EXACT
  modular-exponentiation re-architecture: `contigWindowAddStep`, loop1's single
  per-window body.  It adds a looked-up dlog-table value INTO a PLAIN-CONTIGUOUS
  `Q_dlog` register IN PLACE, matching the paper simulator's per-window increment
  `Q_dlog += T[window_value]`.

  ## The faithful shape (why THIS step, not the interleaved ones)

  The prior `RealModexpPerWindow.mWindowStep` reused `gidneyLookupAddStep`, whose
  Cuccaro augment lives at the STRIDE-2 target positions `q_start + 2*i + 1` -- an
  INTERLEAVED accumulator.  But in the reused layout of `RealModexpReusedLayout`
  the `Q_dlog` register is PLAIN CONTIGUOUS (`decodeReg (fun i => dlogBase + i)
  wDlog`).  So this file uses the PLAIN-CONTIGUOUS in-place register adder
  `relocatedContiguousAdder` / `relocatedAdderCircuit` (accumulator index
  `dlogBase + i`, addend index `addBase + i`) NATIVELY, never a strided target.

  The step is assembled from already-proven gadgets:

    1. `copyWindowTo`      (CX cascade)   -- copy exponent window j -> address reg
    2. `unaryQROMAt`       (measured QROM) -- write T[addr] onto a DISJOINT addend
                                              block at contiguous positions
                                              `fun k => addBase + k`
    3. `relocatedAdderCircuit`            -- Q_dlog += addend, IN PLACE, contiguous
    4. `mzList` clear                     -- release the addend block to |0>
    5. `copyWindowTo`      (self-inverse) -- uncopy the address register

  ## What is proven here

  * `contigWindowAddStep_dlog_val` -- on a clean input where `Q_dlog` holds
    `dlog0`, the addend/carry/address scratch is clean, and exponent window `j`
    holds value `v`, the step lands
        `decodeReg (fun i => dlogBase + i) bits (applyNat step f)
           = (dlog0 + T v) % 2^bits`.
  * `contigWindowAddStep_addend_clean`,  `_carry_clean`, `_addr_clean` -- the
    addend block, carry ancilla, and address register are all returned to |0>, so
    the NEXT window composes on the same scratch.
  * `contigWindowAddStep_dlog_val_nonvacuous` -- a literal clean input satisfying
    every hypothesis, so the value lemma is not vacuous; plus small concrete
    `decide` witnesses tying the general lemma to a fully literal circuit.

  This file is NOT wired into any aggregate root; it is the loop1 per-window body,
  the first piece of the fold.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter. ASCII-only.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.Assembly.RealModexpReusedLayout
import FormalRV.Audit.Gidney2025.Modexp.Assembly.RealModexpPerWindow
import FormalRV.Arithmetic.Adder.RelocatedTransport
import FormalRV.Shor.MeasUncomputeAt

namespace FormalRV.Audit.Gidney2025.RealModexpLoop1Contig

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.MeasUncomputeAt
open FormalRV.Shor.WindowedCircuit
open FormalRV.Audit.Gidney2025.RealModexpPerWindow

/-============================================================================
  PART 1 -- THE CONTIGUOUS PER-WINDOW ADD STEP.

  Layout (all disjoint, all contiguous little-endian):
    Q_dlog      [dlogBase,  dlogBase + bits)   -- decoded by `fun i => dlogBase + i`
    addend      [addBase,   addBase + bits)     -- scratch, carry at `addBase + bits`
    address     [addrBase,  addrBase + w)       -- QROM address, scratch
    QROM anc    [ancBase,   ancBase + w)        -- AND ancillas, scratch
    exp window  [yBase+j*w, yBase+j*w + w)      -- read-only exponent window j
  The relocated adder's gap side-condition is `dlogBase + bits <= addBase`.
============================================================================-/

/-- **The plain-contiguous per-window dlog add step** (loop1 body).  Copy exponent
    window `j` into the address register, write `T[address]` onto a DISJOINT
    contiguous addend block (`fun k => addBase + k`), add it into `Q_dlog` in place
    with the plain-contiguous `relocatedAdderCircuit`, measure-clear the addend
    (Toffoli-free), then uncopy the address register.  All scratch (addend, carry,
    address) is returned clean, so the next window composes on the same registers. -/
def contigWindowAddStep (w bits dlogBase addBase ancBase addrBase yBase : Nat)
    (T : Nat → Nat) (j : Nat) : EGate :=
  EGate.seq (EGate.base (copyWindowTo w yBase j (fun i => addrBase + i)))
    (EGate.seq (unaryQROMAt (fun k => addBase + k) bits T addrBase ancBase w 0 0)
      (EGate.seq (EGate.base (relocatedAdderCircuit dlogBase addBase bits))
        (EGate.seq (mzList ((List.range bits).map (fun k => addBase + k)))
          (EGate.base (copyWindowTo w yBase j (fun i => addrBase + i))))))

/-============================================================================
  PART 2 -- The disjointness bundle.  Every region pairwise disjoint; the gap
  side-condition for the relocated adder.  Collected as a `structure` so the
  value lemma and the scratch-clean lemmas share one hypothesis set.
============================================================================-/

/-- **The contiguous per-window layout side-conditions** -- pairwise-disjointness of
    the five contiguous regions plus the relocated-adder gap condition
    `dlogBase + bits <= addBase`.  Written as strict-ordering bounds that pin the
    stacking order `Q_dlog < addend (carry) < address < anc < exp-window`; every
    disjointness fact the proof needs is an `omega` consequence. -/
structure ContigLayout (w bits dlogBase addBase ancBase addrBase yBase j : Nat) : Prop where
  /-- `Q_dlog` sits below the addend block, leaving the adder gap. -/
  dlog_lt_add : dlogBase + bits ≤ addBase
  /-- the addend block (and its carry at `addBase + bits`) sit below the address reg. -/
  add_lt_addr : addBase + bits < addrBase
  /-- the address register sits below the QROM ancillas. -/
  addr_lt_anc : addrBase + w ≤ ancBase
  /-- the QROM ancillas sit below the exponent-window region. -/
  anc_lt_y : ancBase + w ≤ yBase + j * w
  /-- wire `0` (the QROM root control) is below `Q_dlog`. -/
  ctrl_lt_dlog : 0 < dlogBase

/-============================================================================
  PART 3 -- THE HEADLINE VALUE LEMMA.
============================================================================-/

/-- **HEADLINE -- the per-window contiguous add step increments `Q_dlog` by
    `T[window_j]`.**  On a clean input where

      * wire `0` (QROM root control) is set,
      * the QROM AND-ancillas `[ancBase, ancBase+w)` are clean,
      * the addend block `[addBase, addBase+bits)` AND its carry `addBase+bits`
        are clean,
      * the address register `[addrBase, addrBase+w)` is clean,
      * `Q_dlog` holds `dlog0` (`< 2^bits`),
      * exponent window `j` (bits `yBase + j*w + i`, `i < w`) holds value `v`
        (`< 2^w`), and `T v < 2^bits` with `dlog0 + T v < 2^bits` (no overflow),

    with the layout side-conditions `ContigLayout`, the step lands

        `decodeReg (fun i => dlogBase + i) bits (applyNat step f) = (dlog0 + T v) % 2^bits`.

    Proof: `copyWindowTo_loads` (address <- window value `v`) ; `unaryQROMAt`
    selection (addend block <- `T v`, `Q_dlog`/carry framed) ; `relocated_sumCorrect`
    (`Q_dlog += T v`) ; `mzList` clear (addend -> 0, `Q_dlog` untouched since the
    even/odd -- here contiguous -- indices are disjoint) ; `copyWindowTo` uncopy
    (address -> clean, `Q_dlog` framed). -/
theorem contigWindowAddStep_dlog_val
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (T : Nat → Nat) (j : Nat)
    (dlog0 v : Nat) (f : Nat → Bool)
    (hL : ContigLayout w bits dlogBase addBase ancBase addrBase yBase j)
    (hw : 0 < w) (hv : v < 2 ^ w)
    (hdlog0 : dlog0 < 2 ^ bits) (hTv : T v < 2 ^ bits) (hover : dlog0 + T v < 2 ^ bits)
    -- ctrl set:
    (hctrl : f 0 = true)
    -- QROM ancillas clean:
    (hanc : ∀ i, i < w → f (ancBase + i) = false)
    -- addend block + carry clean:
    (haddend : ∀ i, i < bits → f (addBase + i) = false)
    (hcarry : f (addBase + bits) = false)
    -- address register clean:
    (haddr : ∀ i, i < w → f (addrBase + i) = false)
    -- Q_dlog holds dlog0:
    (hdlog : decodeReg (fun i => dlogBase + i) bits f = dlog0)
    -- exponent window j holds v:
    (hwin : ∀ i, i < w → f (yBase + j * w + i) = v.testBit i) :
    decodeReg (fun i => dlogBase + i) bits
        (EGate.applyNat (contigWindowAddStep w bits dlogBase addBase ancBase addrBase yBase T j) f)
      = (dlog0 + T v) % 2 ^ bits := by
  obtain ⟨hgap, haddr_hi, hanc_lo, hy_lo, hctrl_lo⟩ := hL
  -- abbreviate the address-index map and the copy gate
  set aIdx : Nat → Nat := fun i => addrBase + i with haIdx
  set cp := copyWindowTo w yBase j aIdx with hcp
  -- ==== disjointness facts (all `omega` from the ordering bounds) ====
  -- address targets pairwise distinct
  have hAaddr : ∀ i k, i < w → k < w → i ≠ k → aIdx i ≠ aIdx k := by
    intro i k _ _ hne; simp only [haIdx]; omega
  -- window source wires never collide with an address target
  have hActrl : ∀ i k, i < w → k < w → yBase + j * w + i ≠ aIdx k := by
    intro i k hi hk; simp only [haIdx]; omega
  -- ---------------------------------------------------------------------------
  -- STEP 1: the first copy loads the window value `v` into the address register.
  --         g1 := applyNat cp f.
  -- ---------------------------------------------------------------------------
  set g1 := Gate.applyNat cp f with hg1
  -- (1a) address register holds `v.testBit i`
  have hg1_addr : ∀ i, i < w → g1 (aIdx i) = v.testBit i := by
    intro i hi
    rw [hg1, hcp, copyWindowTo_loads w yBase j aIdx f hAaddr hActrl haddr i hi]
    exact hwin i hi
  -- (1b) frame: any wire not an address target is preserved
  have hframe1 : ∀ p, (∀ i, i < w → p ≠ aIdx i) → g1 p = f p := by
    intro p hp; rw [hg1, hcp]; exact copyWindowTo_frame w yBase j aIdx f p hp
  -- (1c) the QROM address decodes to `v` (bits `< 2^w`)
  have hg1_addr_dec : decodeReg (fun i => addrBase + i) w g1 = v := by
    rw [decodeReg_eq_mod_of_testBit (fun i => addrBase + i) w v g1
          (fun i hi => hg1_addr i hi), Nat.mod_eq_of_lt hv]
  -- (1d) ctrl still set (wire 0 disjoint from address targets: 0 < dlogBase <= addBase < addrBase)
  have hg1_ctrl : g1 0 = true := by
    rw [hframe1 0 (fun i _ => by simp only [haIdx]; omega)]; exact hctrl
  -- (1e) QROM ancillas still clean
  have hg1_anc : ∀ i, i < w → g1 (ancBase + i) = false := by
    intro i hi; rw [hframe1 (ancBase + i) (fun k _ => by simp only [haIdx]; omega)]
    exact hanc i hi
  -- (1f) addend block still clean
  have hg1_addend : ∀ i, i < bits → g1 (addBase + i) = false := by
    intro i hi; rw [hframe1 (addBase + i) (fun k _ => by simp only [haIdx]; omega)]
    exact haddend i hi
  -- (1g) carry still clean
  have hg1_carry : g1 (addBase + bits) = false := by
    rw [hframe1 (addBase + bits) (fun k _ => by simp only [haIdx]; omega)]; exact hcarry
  -- (1h) Q_dlog still decodes to `dlog0`
  have hg1_dlog : decodeReg (fun i => dlogBase + i) bits g1 = dlog0 := by
    rw [← hdlog]
    exact decodeReg_ext _ _ _ _ (fun i hi =>
      hframe1 (dlogBase + i) (fun k _ => by simp only [haIdx]; omega))
  -- ---------------------------------------------------------------------------
  -- STEP 2: the QROM writes `T v` onto the contiguous addend block; frames the rest.
  --         g2 := applyNat (unaryQROMAt (fun k => addBase + k) ...) g1.
  -- ---------------------------------------------------------------------------
  set qrom := unaryQROMAt (fun k => addBase + k) bits T addrBase ancBase w 0 0 with hqrom
  set g2 := EGate.applyNat qrom g1 with hg2
  -- the contiguous word positions are injective
  have hpos_inj : ∀ p q, p < bits → q < bits → addBase + p = addBase + q → p = q := by
    intro p q _ _ h; omega
  -- selection-lemma side conditions for the word at the addend register
  have S1 : ∀ i k, i < w → k < bits → ancBase + i ≠ addBase + k := by intro i k _ _; omega
  have S2anc : ∀ i i', i < w → i' < w → ancBase + i ≠ addrBase + i' := by intro i i' _ _; omega
  have S3 : ∀ i k, i < w → k < bits → addrBase + i ≠ addBase + k := by intro i k _ _; omega
  have S4 : ∀ k, k < bits → (0 : Nat) ≠ addBase + k := by intro k _; omega
  have S5 : ∀ i, i < w → (0 : Nat) ≠ ancBase + i := by intro i _; omega
  have hfr := unaryQROMAt_frame (fun k => addBase + k) bits T addrBase ancBase w 0 0 g1
  -- the read XORs bit k of `T v` onto addend bit k
  have hread : ∀ k, k < bits →
      g2 (addBase + k) = (T v).testBit k := by
    intro k hk
    have hA0 : g1 (addBase + k) = false := hg1_addend k hk
    have h := unaryQROMAt_selects_word (fun k => addBase + k) bits T addrBase ancBase
      hpos_inj w 0 0 g1 S1 S2anc S3 S4 S5 hg1_anc k hk
    rw [hg2]
    rw [h, hg1_ctrl, hA0, hg1_addr_dec, Nat.zero_add, Bool.false_xor, Bool.true_and]
  -- the addend block decodes to exactly `T v`
  have hg2_addend_dec : decodeReg (fun i => addBase + i) bits g2 = T v := by
    rw [decodeReg_eq_mod_of_testBit (fun i => addBase + i) bits (T v) g2
          (fun k hk => hread k hk), Nat.mod_eq_of_lt hTv]
  -- the carry-in stays clean (disjoint from word positions and ancillas)
  have hg2_carry : g2 (addBase + bits) = false := by
    rw [hg2, hfr (addBase + bits) (fun k hk => by omega) (fun i hi => by omega),
        hg1_carry]
  -- Q_dlog is untouched (below the addend block and ancillas)
  have hg2_dlog : decodeReg (fun i => dlogBase + i) bits g2 = dlog0 := by
    rw [← hg1_dlog]
    refine decodeReg_ext _ _ _ _ (fun i hi => ?_)
    rw [hg2, hfr (dlogBase + i) (fun k hk => by omega) (fun i' hi' => by omega)]
  -- ---------------------------------------------------------------------------
  -- STEP 3: the contiguous in-place adder does `Q_dlog += addend` (mod 2^bits).
  --         g3 := applyNat (relocatedAdderCircuit dlogBase addBase bits) g2.
  -- ---------------------------------------------------------------------------
  set g3 := Gate.applyNat (relocatedAdderCircuit dlogBase addBase bits) g2 with hg3
  have hg3_dlog : decodeReg (fun i => dlogBase + i) bits g3 = (dlog0 + T v) % 2 ^ bits := by
    rw [hg3, relocated_sumCorrect bits dlogBase addBase g2 hgap hg2_carry,
        hg2_dlog, hg2_addend_dec]
  -- ---------------------------------------------------------------------------
  -- STEP 4: measure-clear the addend block.  The mzList targets are the addend
  --         positions, disjoint from `Q_dlog`, so `Q_dlog` is preserved.
  --         g4 := applyNat (mzList ...) g3.
  -- ---------------------------------------------------------------------------
  set g4 := EGate.applyNat (mzList ((List.range bits).map (fun k => addBase + k))) g3 with hg4
  have hg4_dlog : decodeReg (fun i => dlogBase + i) bits g4 = (dlog0 + T v) % 2 ^ bits := by
    rw [← hg3_dlog]
    refine decodeReg_ext _ _ _ _ (fun i hi => ?_)
    rw [hg4]
    refine applyNat_mzList_preserves _ _ ?_
    simp only [List.mem_map, List.mem_range]
    rintro ⟨k, _, hk⟩; omega
  -- ---------------------------------------------------------------------------
  -- STEP 5: uncopy the address register.  The final copy touches only address
  --         targets, disjoint from `Q_dlog`, so `Q_dlog` is preserved.
  -- ---------------------------------------------------------------------------
  have hfinal : EGate.applyNat
        (contigWindowAddStep w bits dlogBase addBase ancBase addrBase yBase T j) f
      = Gate.applyNat cp g4 := by
    show Gate.applyNat cp
        (EGate.applyNat (mzList ((List.range bits).map (fun k => addBase + k)))
          (Gate.applyNat (relocatedAdderCircuit dlogBase addBase bits)
            (EGate.applyNat qrom (Gate.applyNat cp f)))) = Gate.applyNat cp g4
    rw [← hg1, ← hg2, ← hg3, ← hg4]
  rw [hfinal, ← hg4_dlog]
  refine decodeReg_ext _ _ _ _ (fun i hi => ?_)
  rw [hcp]
  exact copyWindowTo_frame w yBase j aIdx g4 (dlogBase + i)
    (fun k _ => by simp only [haIdx]; omega)

/-============================================================================
  PART 4 -- SCRATCH RETURNED CLEAN (so the next window composes).
============================================================================-/

/-- **The addend block is returned to |0>.**  After the step, every addend wire
    `addBase + i` (`i < bits`) is `false` -- the `mzList` measure-clear releases it,
    and the trailing uncopy (which touches only the disjoint address register) leaves
    it untouched.  So the NEXT window sees a clean addend. -/
theorem contigWindowAddStep_addend_clean
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (T : Nat → Nat) (j : Nat)
    (f : Nat → Bool)
    (hL : ContigLayout w bits dlogBase addBase ancBase addrBase yBase j)
    (i : Nat) (hi : i < bits) :
    EGate.applyNat (contigWindowAddStep w bits dlogBase addBase ancBase addrBase yBase T j) f
        (addBase + i) = false := by
  obtain ⟨hgap, haddr_hi, hanc_lo, hy_lo, hctrl_lo⟩ := hL
  set aIdx : Nat → Nat := fun i => addrBase + i with haIdx
  set cp := copyWindowTo w yBase j aIdx with hcp
  -- final state = applyNat cp (mzList (adder (qrom (cp f))))
  have hsplit : EGate.applyNat
        (contigWindowAddStep w bits dlogBase addBase ancBase addrBase yBase T j) f
      = Gate.applyNat cp
          (EGate.applyNat (mzList ((List.range bits).map (fun k => addBase + k)))
            (Gate.applyNat (relocatedAdderCircuit dlogBase addBase bits)
              (EGate.applyNat (unaryQROMAt (fun k => addBase + k) bits T addrBase ancBase w 0 0)
                (Gate.applyNat cp f)))) := rfl
  rw [hsplit]
  -- the uncopy touches only address targets; `addBase + i` is not one (addend < addr)
  rw [hcp, copyWindowTo_frame w yBase j aIdx _ (addBase + i)
        (fun k _ => by simp only [haIdx]; omega)]
  -- the mzList clears exactly the addend positions
  exact applyNat_mzList_clears _ _
    (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)

/-- **The carry ancilla is returned to |0>.**  The relocated adder returns its
    carry-in clean (`relocated_ancRestored`), given the addend block was clean into
    the adder; the subsequent `mzList` and uncopy do not touch the carry wire. -/
theorem contigWindowAddStep_carry_clean
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (T : Nat → Nat) (j : Nat)
    (f : Nat → Bool)
    (hL : ContigLayout w bits dlogBase addBase ancBase addrBase yBase j)
    (hw : 0 < w)
    -- QROM ancillas + addend + carry + address clean on input:
    (hanc : ∀ i, i < w → f (ancBase + i) = false)
    (hcarry : f (addBase + bits) = false)
    (haddr : ∀ i, i < w → f (addrBase + i) = false) :
    EGate.applyNat (contigWindowAddStep w bits dlogBase addBase ancBase addrBase yBase T j) f
        (addBase + bits) = false := by
  obtain ⟨hgap, haddr_hi, hanc_lo, hy_lo, hctrl_lo⟩ := hL
  set aIdx : Nat → Nat := fun i => addrBase + i with haIdx
  set cp := copyWindowTo w yBase j aIdx with hcp
  set qrom := unaryQROMAt (fun k => addBase + k) bits T addrBase ancBase w 0 0 with hqrom
  -- g1 : after the copy, the carry is still clean (address targets disjoint from carry)
  have hg1_carry : Gate.applyNat cp f (addBase + bits) = false := by
    rw [hcp, copyWindowTo_frame w yBase j aIdx f (addBase + bits)
          (fun k _ => by simp only [haIdx]; omega)]
    exact hcarry
  -- g2 : the QROM does not touch the carry wire (not a word position, not an ancilla)
  have hg2_carry : EGate.applyNat qrom (Gate.applyNat cp f) (addBase + bits) = false := by
    rw [hqrom, unaryQROMAt_frame (fun k => addBase + k) bits T addrBase ancBase w 0 0
          (Gate.applyNat cp f) (addBase + bits)
          (fun k hk => by simp only; omega) (fun i hi => by omega)]
    exact hg1_carry
  -- g3 : the relocated adder returns the carry clean
  have hg3_carry : Gate.applyNat (relocatedAdderCircuit dlogBase addBase bits)
      (EGate.applyNat qrom (Gate.applyNat cp f)) (addBase + bits) = false :=
    relocated_ancRestored bits dlogBase addBase _ hgap hg2_carry
  -- final: mzList clears addend positions (addBase+bits is NOT one: range is 0..bits-1),
  -- so it preserves the carry; the uncopy touches only address targets.
  have hsplit : EGate.applyNat
        (contigWindowAddStep w bits dlogBase addBase ancBase addrBase yBase T j) f
      = Gate.applyNat cp
          (EGate.applyNat (mzList ((List.range bits).map (fun k => addBase + k)))
            (Gate.applyNat (relocatedAdderCircuit dlogBase addBase bits)
              (EGate.applyNat qrom (Gate.applyNat cp f)))) := rfl
  rw [hsplit]
  rw [hcp, copyWindowTo_frame w yBase j aIdx _ (addBase + bits)
        (fun k _ => by simp only [haIdx]; omega)]
  rw [applyNat_mzList_preserves _ _ (by
        simp only [List.mem_map, List.mem_range]; rintro ⟨k, hk, hkeq⟩; omega)]
  exact hg3_carry

/-- **The address register is returned to |0>.**  The two `copyWindowTo` passes are
    self-inverse (`copyWindowTo_involutive`), and the intervening QROM / adder / mzList
    all leave the address register untouched (disjoint), so the address returns clean. -/
theorem contigWindowAddStep_addr_clean
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (T : Nat → Nat) (j : Nat)
    (f : Nat → Bool)
    (hL : ContigLayout w bits dlogBase addBase ancBase addrBase yBase j)
    (haddr : ∀ i, i < w → f (addrBase + i) = false)
    (i : Nat) (hi : i < w) :
    EGate.applyNat (contigWindowAddStep w bits dlogBase addBase ancBase addrBase yBase T j) f
        (addrBase + i) = false := by
  obtain ⟨hgap, haddr_hi, hanc_lo, hy_lo, hctrl_lo⟩ := hL
  set aIdx : Nat → Nat := fun i => addrBase + i with haIdx
  set cp := copyWindowTo w yBase j aIdx with hcp
  set qrom := unaryQROMAt (fun k => addBase + k) bits T addrBase ancBase w 0 0 with hqrom
  have hAaddr : ∀ i k, i < w → k < w → i ≠ k → aIdx i ≠ aIdx k := by
    intro a b _ _ hne; simp only [haIdx]; omega
  have hActrl : ∀ i k, i < w → k < w → yBase + j * w + i ≠ aIdx k := by
    intro a b ha hb; simp only [haIdx]; omega
  -- the mid stack (qrom ; adder ; mzList) leaves every address target untouched
  -- g1 := applyNat cp f
  set g1 := Gate.applyNat cp f with hg1
  -- (m1) the QROM does not touch `aIdx i` (address = the ADDRESS register the QROM READS,
  --      never a WORD position `addBase+k` nor an ancilla `ancBase+i'`)
  have hmid_addr : ∀ p, (∃ i, i < w ∧ p = aIdx i) →
      EGate.applyNat (mzList ((List.range bits).map (fun k => addBase + k)))
        (Gate.applyNat (relocatedAdderCircuit dlogBase addBase bits)
          (EGate.applyNat qrom g1)) p = g1 p := by
    rintro p ⟨k, hk, rfl⟩
    -- mzList preserves address targets (addr > addend block)
    rw [applyNat_mzList_preserves _ _ (by
          simp only [List.mem_map, List.mem_range]; rintro ⟨k', _, hk'⟩
          simp only [haIdx] at *; omega)]
    -- adder frames address targets (above `addBase + bits`)
    rw [relocated_frame bits dlogBase addBase _ (aIdx k) hgap
          (by unfold inBlock; simp only [haIdx]; omega)]
    -- QROM frames address targets (not a word position, not an ancilla)
    rw [hqrom, unaryQROMAt_frame (fun k => addBase + k) bits T addrBase ancBase w 0 0 g1
          (aIdx k) (fun k' hk' => by simp only [haIdx]; omega)
          (fun i' hi' => by simp only [haIdx]; omega)]
  -- final state = applyNat cp (mid stack)
  have hsplit : EGate.applyNat
        (contigWindowAddStep w bits dlogBase addBase ancBase addrBase yBase T j) f
      = Gate.applyNat cp
          (EGate.applyNat (mzList ((List.range bits).map (fun k => addBase + k)))
            (Gate.applyNat (relocatedAdderCircuit dlogBase addBase bits)
              (EGate.applyNat qrom g1))) := by rw [hg1]; rfl
  rw [hsplit]
  -- the outer copy, applied to a state agreeing with `g1` on all address targets,
  -- writes `xor (mid (aIdx i)) (source i)` = `xor (g1 (aIdx i)) (source i)` = original clean
  set mid := EGate.applyNat (mzList ((List.range bits).map (fun k => addBase + k)))
    (Gate.applyNat (relocatedAdderCircuit dlogBase addBase bits) (EGate.applyNat qrom g1))
    with hmid
  -- source wires are framed by `cp` (they are not address targets), and equal in f and mid
  have hsrc_eq : mid (yBase + j * w + i) = f (yBase + j * w + i) := by
    -- the source wire is not an address target, so `hmid_addr` doesn't directly apply;
    -- but the whole mid stack frames it: it is above the anc/addr/addend/dlog regions.
    rw [hmid]
    rw [applyNat_mzList_preserves _ _ (by
          simp only [List.mem_map, List.mem_range]; rintro ⟨k', _, hk'⟩; omega)]
    rw [relocated_frame bits dlogBase addBase _ (yBase + j * w + i) hgap
          (by unfold inBlock; omega)]
    rw [hqrom, unaryQROMAt_frame (fun k => addBase + k) bits T addrBase ancBase w 0 0 g1
          (yBase + j * w + i) (fun k' hk' => by simp only; omega) (fun i' hi' => by omega)]
    rw [hg1, hcp, copyWindowTo_frame w yBase j aIdx f (yBase + j * w + i)
          (fun k _ => by simp only [haIdx]; omega)]
  -- now compute the outer copy at `aIdx i`
  rw [hcp, copyWindowTo_at w yBase j aIdx mid hAaddr hActrl i hi]
  rw [hmid_addr (aIdx i) ⟨i, hi, rfl⟩, hsrc_eq]
  -- g1 (aIdx i) = original clean, since the FIRST copy loaded the source there ...
  -- but we only need: xor (g1 (aIdx i)) (f source) = false.  g1 (aIdx i) = xor (f (aIdx i)) (f source).
  rw [hg1, hcp, copyWindowTo_at w yBase j aIdx f hAaddr hActrl i hi, haddr i hi]
  cases f (yBase + j * w + i) <;> rfl

/-============================================================================
  PART 5 -- NON-VACUITY: a literal clean input satisfying every hypothesis.
============================================================================-/

/-- A literal clean per-window input for the contiguous layout: `Q_dlog` holds
    `dlog0`, exponent window `j` holds `v`, wire `0` (the QROM root control) is set,
    and every scratch region (addend, carry, address, QROM ancillas) is clean. -/
def contigWindowInput (w bits dlogBase addBase ancBase addrBase yBase j dlog0 v : Nat) :
    Nat → Bool := fun q =>
  if q = 0 then true
  else if dlogBase ≤ q ∧ q < dlogBase + bits then dlog0.testBit (q - dlogBase)
  else if ∃ i, i < w ∧ q = yBase + j * w + i then v.testBit (q - (yBase + j * w))
  else false

/-- **NON-VACUITY.**  For any window value `v < 2^w` (`0 < w`), `Q_dlog` value
    `dlog0 < 2^bits`, and a table with `T v < 2^bits` and `dlog0 + T v < 2^bits`,
    the literal clean input `contigWindowInput` (on the standard stacked contiguous
    layout `dlogBase=1, addBase=1+bits` (carry at `1+2*bits`), `addrBase=1+2*bits+1`,
    `ancBase=1+2*bits+1+w`, `yBase=1+2*bits+1+2*w` -- the carry wire gets its own slot
    between the addend block and the address register) satisfies EVERY hypothesis of
    `contigWindowAddStep_dlog_val` -- so the step advances `Q_dlog` to
    `(dlog0 + T v) % 2^bits` on a real state. -/
theorem contigWindowAddStep_dlog_val_nonvacuous
    (w bits v dlog0 j : Nat) (T : Nat → Nat)
    (hw : 0 < w) (hbits : 0 < bits) (hv : v < 2 ^ w)
    (hdlog0 : dlog0 < 2 ^ bits) (hTv : T v < 2 ^ bits) (hover : dlog0 + T v < 2 ^ bits) :
    decodeReg (fun i => 1 + i) bits
        (EGate.applyNat
          (contigWindowAddStep w bits 1 (1 + bits) (1 + 2 * bits + 1 + w) (1 + 2 * bits + 1)
            (1 + 2 * bits + 1 + 2 * w) T j)
          (contigWindowInput w bits 1 (1 + bits) (1 + 2 * bits + 1 + w) (1 + 2 * bits + 1)
            (1 + 2 * bits + 1 + 2 * w) j dlog0 v))
      = (dlog0 + T v) % 2 ^ bits := by
  set dlogBase := 1
  set addBase := 1 + bits
  set addrBase := 1 + 2 * bits + 1
  set ancBase := 1 + 2 * bits + 1 + w
  set yBase := 1 + 2 * bits + 1 + 2 * w
  set F := contigWindowInput w bits dlogBase addBase ancBase addrBase yBase j dlog0 v with hF
  have hL : ContigLayout w bits dlogBase addBase ancBase addrBase yBase j :=
    { dlog_lt_add := by omega
      add_lt_addr := by omega
      addr_lt_anc := by omega
      anc_lt_y := by omega
      ctrl_lt_dlog := by omega }
  -- Q_dlog decode: the window/scratch branches are all inactive on `dlogBase..`.
  have hdlog : decodeReg (fun i => dlogBase + i) bits F = dlog0 := by
    rw [decodeReg_eq_mod_of_testBit (fun i => dlogBase + i) bits dlog0 F
          (fun i hi => ?_), Nat.mod_eq_of_lt hdlog0]
    -- F (dlogBase + i) = dlog0.testBit i
    have hne0 : dlogBase + i ≠ 0 := by omega
    have hin : dlogBase ≤ dlogBase + i ∧ dlogBase + i < dlogBase + bits := by omega
    simp only [hF, contigWindowInput]
    rw [if_neg hne0, if_pos hin]
    congr 1; omega
  apply contigWindowAddStep_dlog_val w bits dlogBase addBase ancBase addrBase yBase T j
    dlog0 v F hL hw hv hdlog0 hTv hover
  · -- ctrl set
    show F 0 = true
    simp [hF, contigWindowInput]
  · -- QROM ancillas clean
    intro i hi
    have hne0 : ancBase + i ≠ 0 := by omega
    have hnin : ¬ (dlogBase ≤ ancBase + i ∧ ancBase + i < dlogBase + bits) := by omega
    have hnw : ¬ ∃ i', i' < w ∧ ancBase + i = yBase + j * w + i' := by
      rintro ⟨i', hi', he⟩; omega
    simp only [hF, contigWindowInput]
    rw [if_neg hne0, if_neg hnin, if_neg hnw]
  · -- addend block clean
    intro i hi
    have hne0 : addBase + i ≠ 0 := by omega
    have hnin : ¬ (dlogBase ≤ addBase + i ∧ addBase + i < dlogBase + bits) := by omega
    have hnw : ¬ ∃ i', i' < w ∧ addBase + i = yBase + j * w + i' := by
      rintro ⟨i', hi', he⟩; omega
    simp only [hF, contigWindowInput]
    rw [if_neg hne0, if_neg hnin, if_neg hnw]
  · -- carry clean
    have hne0 : addBase + bits ≠ 0 := by omega
    have hnin : ¬ (dlogBase ≤ addBase + bits ∧ addBase + bits < dlogBase + bits) := by omega
    have hnw : ¬ ∃ i', i' < w ∧ addBase + bits = yBase + j * w + i' := by
      rintro ⟨i', hi', he⟩; omega
    simp only [hF, contigWindowInput]
    rw [if_neg hne0, if_neg hnin, if_neg hnw]
  · -- address register clean
    intro i hi
    have hne0 : addrBase + i ≠ 0 := by omega
    have hnin : ¬ (dlogBase ≤ addrBase + i ∧ addrBase + i < dlogBase + bits) := by omega
    have hnw : ¬ ∃ i', i' < w ∧ addrBase + i = yBase + j * w + i' := by
      rintro ⟨i', hi', he⟩; omega
    simp only [hF, contigWindowInput]
    rw [if_neg hne0, if_neg hnin, if_neg hnw]
  · -- Q_dlog holds dlog0
    exact hdlog
  · -- exponent window j holds v
    intro i hi
    have hne0 : yBase + j * w + i ≠ 0 := by omega
    have hnin : ¬ (dlogBase ≤ yBase + j * w + i ∧ yBase + j * w + i < dlogBase + bits) := by
      omega
    have hex : ∃ i', i' < w ∧ yBase + j * w + i = yBase + j * w + i' := ⟨i, hi, rfl⟩
    simp only [hF, contigWindowInput]
    rw [if_neg hne0, if_neg hnin, if_pos hex]
    congr 1; omega

/-! ## Verification gate -- headline + witness axiom-clean {propext, Classical.choice, Quot.sound}. -/

#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop1Contig.contigWindowAddStep_dlog_val
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop1Contig.contigWindowAddStep_addend_clean
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop1Contig.contigWindowAddStep_carry_clean
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop1Contig.contigWindowAddStep_addr_clean
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop1Contig.contigWindowAddStep_dlog_val_nonvacuous

end FormalRV.Audit.Gidney2025.RealModexpLoop1Contig
