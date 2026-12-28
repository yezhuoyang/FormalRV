import FormalRV.Arithmetic.Windowed.WindowedLookupSelect
import FormalRV.Arithmetic.Windowed.WindowedCopySemantics
import FormalRV.Arithmetic.Adder.Cuccaro
import FormalRV.Arithmetic.Adder.Gidney

/-!
# Adder-generic value correctness of the windowed multiplier

This module proves `windowedMulCircuitOf_correct`: for any adder `A` meeting the layout-parametric
`Adder` interface, the windowed multiplier `windowedMulCircuitOf A w bits a numWin`, run on the
input state `mulInputOf A w bits numWin y` (ctrl set, `y` encoded in the y-register, everything else
clean), leaves `(a · y) mod 2^bits` in the accumulator, provided `0 < w`, `y < 2^(w·numWin)` and the
adder's ancilla block starts clean. The proof is an induction over the window steps with the
four-part invariant `StepInv` (frame, clean addend, clean ancillas, accumulator value), which each
copy, read, add, unread and uncopy step preserves (`stepInv_stepT`, `stepInv_foldT`) by the
selection and frame lemmas of `WindowedLookupSelect` and `WindowedCopySemantics`;
`WindowedArith.windowed_mul` closes it. The corollaries `windowedMulCircuit_correct_cuccaro` and
`windowedMulCircuit_correct_gidney` discharge the clean-ancilla precondition for the Cuccaro and
Gidney adders.

After `j` window steps the state `g` satisfies `StepInv`: (F) `g` agrees with the input off the
adder block; (D) the addend register is all `false`; (C) the adder's ancilla block is clean
(`A.ancClean`); (V) the augend register decodes to `(Σ_{k<j} a·(2^w)^k·windowₖ(y)) mod 2^bits`. The
accumulator is read by `decodeAccOf A` with the adder block starting at `1 + 2*w`. The file uses no
`sorry`, `native_decide` or axioms beyond the standard ones.
-/

namespace FormalRV.Shor.WindowedCircuit

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.Arithmetic

/-! ## §1. The generic input state. -/

/-- The input store for the generic windowed multiplier over adder `A`:
    control qubit set, integer `y` encoded in the y-register at
    `yBase = 1 + 2w + A.span bits`, everything else clean.
    (Generic version of the Cuccaro-shaped `mulInput`.) -/
def mulInputOf (A : Adder) (w bits numWin y : Nat) : Nat → Bool := fun p =>
  if p = ulookup_ctrl_idx then true
  else FormalRV.QParam.Ex1.bandAssign (1 + 2 * w + A.span bits) (numWin * w) y p

/-- `mulInputOf` reads `true` at the control qubit. -/
theorem mulInputOf_ctrl (A : Adder) (w bits numWin y : Nat) :
    mulInputOf A w bits numWin y ulookup_ctrl_idx = true := by
  unfold mulInputOf
  rw [ite_eq_left rfl]

/-- `mulInputOf` reads `false` at every non-control position below the
    y-register (`p < yBase = 1 + 2w + A.span bits`). -/
theorem mulInputOf_low (A : Adder) (w bits numWin y p : Nat)
    (hp0 : p ≠ ulookup_ctrl_idx) (hpy : p < 1 + 2 * w + A.span bits) :
    mulInputOf A w bits numWin y p = false := by
  unfold mulInputOf FormalRV.QParam.Ex1.bandAssign
  rw [ite_eq_right hp0, ite_eq_right (by omega)]

/-- Off the control qubit, `mulInputOf` is the `FormalRV.QParam.Ex1.bandAssign` encoding of `y`. -/
theorem mulInputOf_eq_encodeReg (A : Adder) (w bits numWin y p : Nat)
    (hp : p ≠ ulookup_ctrl_idx) :
    mulInputOf A w bits numWin y p
      = FormalRV.QParam.Ex1.bandAssign (1 + 2 * w + A.span bits) (numWin * w) y p := by
  unfold mulInputOf
  rw [ite_eq_right hp]

/-! ## §2. Decoding a register holding the bits of `M`: `decodeReg = M % 2^n`.

`decodeReg_eq_mod_of_testBit` and `decodeReg_eq_zero` live beside `decodeReg` in
`Arithmetic/Adder.lean` (namespace `FormalRV.Arithmetic`, opened here). -/

/-! ## §3. The window-step invariant. -/

/-- **The window-step invariant.**  After some number of window-steps starting
    from `mulInputOf A w bits numWin y`, the state `g` satisfies:
    * (F) frame: `g` agrees with the input off the adder block
      `[1+2w, 1+2w + A.span bits)` — in particular ctrl is set, the lookup's
      address/AND registers are clean, and the y-register still encodes `y`;
    * (D) the addend register is clean;
    * (C) the adder's ancilla block is clean;
    * (V) the augend register decodes to `s % 2^bits` (the partial sum so far). -/
def StepInv (A : Adder) (w bits numWin y s : Nat) (g : Nat → Bool) : Prop :=
  (∀ p, ¬ inBlock (1 + 2 * w) (A.span bits) p →
      g p = mulInputOf A w bits numWin y p)
  ∧ (∀ i, i < bits → g (A.addendIdx (1 + 2 * w) i) = false)
  ∧ A.ancClean g bits (1 + 2 * w)
  ∧ decodeReg (A.augendIdx (1 + 2 * w)) bits g = s % 2 ^ bits

/-- **Invariant initialization.**  The input state satisfies the invariant with
    partial sum `0`. -/
theorem stepInv_init (A : Adder) (w bits numWin y : Nat)
    (hclean : A.ancClean (mulInputOf A w bits numWin y) bits (1 + 2 * w)) :
    StepInv A w bits numWin y 0 (mulInputOf A w bits numWin y) := by
  refine ⟨fun p _ => rfl, ?_, hclean, ?_⟩
  · -- (D): the addend register reads false (in-block, below the y-register).
    intro i hi
    have hblk := A.addendIdx_inBlock bits (1 + 2 * w) i hi
    unfold inBlock at hblk
    exact mulInputOf_low A w bits numWin y _
      (by unfold ulookup_ctrl_idx; omega) (by omega)
  · -- (V): the augend register reads false, so it decodes to 0 = 0 % 2^bits.
    rw [decodeReg_eq_zero _ bits _ (fun i hi => by
      have hblk := A.augendIdx_inBlock bits (1 + 2 * w) i hi
      unfold inBlock at hblk
      exact mulInputOf_low A w bits numWin y _
        (by unfold ulookup_ctrl_idx; omega) (by omega)),
      Nat.zero_mod]

/-! ## §4. The window step preserves the invariant.

One window step is five sub-gates: copy the window into the address register, read the table word
into the addend, run the adder, read again (clearing the addend), uncopy the window. The proof uses
two facts about the read, collected in `ReadsTable`, so it holds for every table read that has
them. -/

/-- The gate `read` XORs the word `T v` onto the wires `pos k` (`k < bits`) when the address
register holds `v < 2 ^ w`, the control is set and the AND register is clean, and it changes no
other wire. -/
structure ReadsTable (w bits : Nat) (T pos : Nat → Nat) (read : Gate) : Prop where
  word : ∀ (g : Nat → Bool) (v : Nat), v < 2 ^ w → g ulookup_ctrl_idx = true →
    (∀ i, i < w → g (ulookup_address_idx i) = v.testBit i) →
    (∀ i, i < w → g (ulookup_and_idx i) = false) →
    ∀ k, k < bits → Gate.applyNat read g (pos k) = xor (g (pos k)) ((T v).testBit k)
  frame : ∀ (g : Nat → Bool) (p : Nat), (∀ k, k < bits → p ≠ pos k) → Gate.applyNat read g p = g p

/-- The addend register of the standard layout lies above the lookup registers. -/
theorem addendIdx_high (A : Adder) (w bits k : Nat) (hk : k < bits) :
    2 * w < A.addendIdx (1 + 2 * w) k := by
  have hblk := A.addendIdx_inBlock bits (1 + 2 * w) k hk
  unfold inBlock at hblk
  omega

/-- The per-row read `lookupReadAt` reads its table onto the addend register. -/
theorem readsTable_lookupReadAt (A : Adder) (w bits : Nat) (T : Nat → Nat) (hw : 0 < w) :
    ReadsTable w bits T (A.addendIdx (1 + 2 * w))
      (lookupReadAt w (A.addendIdx (1 + 2 * w)) bits T) where
  word g v hv hctrl haddr hand :=
    lookupReadAt_selects_word w bits T _ g v hw hv hctrl haddr hand (addendIdx_high A w bits)
      fun k l _ _ h ↦ A.addendIdx_inj (1 + 2 * w) k l h
  frame g p hp := lookupReadAt_frame w bits T _ g (addendIdx_high A w bits) p hp

/-- One window step (copy, read, add, read, uncopy) preserves `StepInv` and adds the table entry of
window `j` of `y` to the partial sum, for every gate `read` that reads the table `T`. -/
theorem stepInv_of_readsTable (A : Adder) (w bits : Nat) (T : Nat → Nat) (numWin y : Nat)
    {read : Gate} (hread : ReadsTable w bits T (A.addendIdx (1 + 2 * w)) read)
    (j : Nat) (hj : j < numWin) (s : Nat) (g : Nat → Bool)
    (hg : StepInv A w bits numWin y s g) :
    StepInv A w bits numWin y (s + T (WindowedArith.window w y j))
      (Gate.applyNat
        (Gate.seq (Gate.seq (copyWindow w (1 + 2 * w + A.span bits) j)
          (Gate.seq (Gate.seq read (A.circuit bits (1 + 2 * w))) read))
          (copyWindow w (1 + 2 * w + A.span bits) j)) g) := by
  obtain ⟨hF, hD, hC, hV⟩ := hg
  -- Expose the five-fold composition.
  simp only [Gate.applyNat_seq]
  set g1 : Nat → Bool :=
    Gate.applyNat (copyWindow w (1 + 2 * w + A.span bits) j) g with hg1def
  set g2 : Nat → Bool := Gate.applyNat read g1 with hg2def
  set g3 : Nat → Bool := Gate.applyNat (A.circuit bits (1 + 2 * w)) g2 with hg3def
  set g4 : Nat → Bool := Gate.applyNat read g3 with hg4def
  set g5 : Nat → Bool :=
    Gate.applyNat (copyWindow w (1 + 2 * w + A.span bits) j) g4 with hg5def
  -- Standing zone facts
  -- CX controls (y-wires) are never address wires.
  have hctrl_addr : ∀ i k, i < w → k < w →
      (1 + 2 * w + A.span bits) + j * w + i ≠ ulookup_address_idx k :=
    ctrl_ne_addr_of_le_yBase w (1 + 2 * w + A.span bits) j (by omega)
  -- The addend positions sit above the lookup zone.
  have hpos_high : ∀ k, k < bits → 2 * w < A.addendIdx (1 + 2 * w) k := addendIdx_high A w bits
  -- The ctrl / address / AND wires are never addend positions.
  have hctrl_ne_pos : ∀ k, k < bits →
      ulookup_ctrl_idx ≠ A.addendIdx (1 + 2 * w) k := by
    intro k hk
    have := hpos_high k hk
    unfold ulookup_ctrl_idx
    omega
  have haddr_ne_pos : ∀ i, i < w → ∀ k, k < bits →
      ulookup_address_idx i ≠ A.addendIdx (1 + 2 * w) k := by
    intro i hi k hk
    have := hpos_high k hk
    unfold ulookup_address_idx
    omega
  have hand_ne_pos : ∀ i, i < w → ∀ k, k < bits →
      ulookup_and_idx i ≠ A.addendIdx (1 + 2 * w) k := by
    intro i hi k hk
    have := hpos_high k hk
    unfold ulookup_and_idx
    omega
  -- The lookup zone lies below the block; the y-register lies above it.
  have hctrl_out : ¬ inBlock (1 + 2 * w) (A.span bits) ulookup_ctrl_idx := by
    unfold inBlock ulookup_ctrl_idx
    omega
  have haddr_out : ∀ i, i < w →
      ¬ inBlock (1 + 2 * w) (A.span bits) (ulookup_address_idx i) := by
    intro i hi
    unfold inBlock ulookup_address_idx
    omega
  have hand_out : ∀ i, i < w →
      ¬ inBlock (1 + 2 * w) (A.span bits) (ulookup_and_idx i) := by
    intro i hi
    unfold inBlock ulookup_and_idx
    omega
  have hy_out : ∀ i, i < w →
      ¬ inBlock (1 + 2 * w) (A.span bits) ((1 + 2 * w + A.span bits) + j * w + i) := by
    intro i hi
    unfold inBlock
    omega
  -- The y-wires are never addend positions (addend is in-block, y is above).
  have hy_ne_pos : ∀ i, i < w → ∀ k, k < bits →
      (1 + 2 * w + A.span bits) + j * w + i ≠ A.addendIdx (1 + 2 * w) k := by
    intro i hi k hk
    have hblk := A.addendIdx_inBlock bits (1 + 2 * w) k hk
    unfold inBlock at hblk
    omega
  -- The augend positions are never address wires (they sit at/above the base).
  have haug_ne_addr : ∀ i, i < bits → ∀ k, k < w →
      A.augendIdx (1 + 2 * w) i ≠ ulookup_address_idx k := by
    intro i hi k hk
    have hblk := A.augendIdx_inBlock bits (1 + 2 * w) i hi
    unfold inBlock at hblk
    unfold ulookup_address_idx
    omega
  -- The addend positions are never address wires.
  have hadd_ne_addr : ∀ i, i < bits → ∀ k, k < w →
      A.addendIdx (1 + 2 * w) i ≠ ulookup_address_idx k := by
    intro i hi k hk
    have := hpos_high i hi
    unfold ulookup_address_idx
    omega
  -- g (pre-step) register values, from the frame conjunct
  have hg_addr_clean : ∀ i, i < w → g (ulookup_address_idx i) = false := by
    intro i hi
    rw [hF _ (haddr_out i hi)]
    exact mulInputOf_low A w bits numWin y _
      (by unfold ulookup_ctrl_idx ulookup_address_idx; omega)
      (by unfold ulookup_address_idx; omega)
  have hg_y : ∀ i, i < w →
      g ((1 + 2 * w + A.span bits) + j * w + i)
        = FormalRV.QParam.Ex1.bandAssign (1 + 2 * w + A.span bits) (numWin * w) y
            ((1 + 2 * w + A.span bits) + j * w + i) := by
    intro i hi
    rw [hF _ (hy_out i hi)]
    exact mulInputOf_eq_encodeReg A w bits numWin y _
      (by unfold ulookup_ctrl_idx; omega)
  -- ── g₁ = copyWindow: the address register receives the window digit ───
  have hg1_addr : ∀ i, i < w →
      g1 (ulookup_address_idx i) = (WindowedArith.window w y j).testBit i :=
    fun i hi => copyWindow_loads_window w (1 + 2 * w + A.span bits) numWin y j g
      hctrl_addr hg_addr_clean hg_y hj i hi
  have hg1_frame : ∀ p, (∀ i, i < w → p ≠ ulookup_address_idx i) → g1 p = g p :=
    fun p hp => copyWindow_frame w (1 + 2 * w + A.span bits) j g p hp
  have hg1_ctrl : g1 ulookup_ctrl_idx = true := by
    rw [hg1_frame _ (fun i hi => by unfold ulookup_ctrl_idx ulookup_address_idx; omega),
        hF _ hctrl_out]
    exact mulInputOf_ctrl A w bits numWin y
  have hg1_and : ∀ i, i < w → g1 (ulookup_and_idx i) = false := by
    intro i hi
    rw [hg1_frame _ (fun k hk => by unfold ulookup_and_idx ulookup_address_idx; omega),
        hF _ (hand_out i hi)]
    exact mulInputOf_low A w bits numWin y _
      (by unfold ulookup_ctrl_idx ulookup_and_idx; omega)
      (by unfold ulookup_and_idx; omega)
  have hg1_addend : ∀ i, i < bits → g1 (A.addendIdx (1 + 2 * w) i) = false := by
    intro i hi
    rw [hg1_frame _ (fun k hk => (hadd_ne_addr i hi k hk)),
        hD i hi]
  have hg1_aug : ∀ i, i < bits →
      g1 (A.augendIdx (1 + 2 * w) i) = g (A.augendIdx (1 + 2 * w) i) :=
    fun i hi => hg1_frame _ (fun k hk => haug_ne_addr i hi k hk)
  -- g₂ = the read: the table row lands in the addend register
  have hvlt : WindowedArith.window w y j < 2 ^ w := WindowedArith.window_lt w y j
  have hg2_addend : ∀ i, i < bits →
      g2 (A.addendIdx (1 + 2 * w) i)
        = (T (WindowedArith.window w y j)).testBit i := by
    intro i hi
    rw [hg2def,
        hread.word g1 (WindowedArith.window w y j) hvlt hg1_ctrl hg1_addr hg1_and i hi,
        hg1_addend i hi, Bool.false_xor]
  have hg2_frame : ∀ p, (∀ k, k < bits → p ≠ A.addendIdx (1 + 2 * w) k) →
      g2 p = g1 p :=
    hread.frame g1
  have hg2_ctrl : g2 ulookup_ctrl_idx = true := by
    rw [hg2_frame _ hctrl_ne_pos]
    exact hg1_ctrl
  have hg2_addr : ∀ i, i < w →
      g2 (ulookup_address_idx i) = (WindowedArith.window w y j).testBit i := by
    intro i hi
    rw [hg2_frame _ (haddr_ne_pos i hi)]
    exact hg1_addr i hi
  have hg2_and : ∀ i, i < w → g2 (ulookup_and_idx i) = false := by
    intro i hi
    rw [hg2_frame _ (hand_ne_pos i hi)]
    exact hg1_and i hi
  have hg2_aug : ∀ i, i < bits →
      g2 (A.augendIdx (1 + 2 * w) i) = g (A.augendIdx (1 + 2 * w) i) := by
    intro i hi
    rw [hg2_frame _ (fun k _ => A.augend_addend_disjoint (1 + 2 * w) i k)]
    exact hg1_aug i hi
  -- The read/copy only touched out-of-block wires and the addend, so the
  -- ancilla block is still clean.
  have hg2_clean : A.ancClean g2 bits (1 + 2 * w) := by
    refine A.ancClean_ext bits (1 + 2 * w) g g2 ?_ hC
    intro p hin hoff
    rw [hg2_frame p (fun k hk => (hoff k hk).2),
        hg1_frame p (fun k hk => by
          unfold inBlock at hin
          unfold ulookup_address_idx
          omega)]
  -- ── g₃ = the adder: augend ← augend + row, addend restored ────────────
  have hg3_dec : decodeReg (A.augendIdx (1 + 2 * w)) bits g3
      = (s + T (WindowedArith.window w y j)) % 2 ^ bits := by
    rw [hg3def, A.sumCorrect bits (1 + 2 * w) g2 hg2_clean,
        decodeReg_ext (A.augendIdx (1 + 2 * w)) bits g2 g hg2_aug, hV,
        decodeReg_eq_mod_of_testBit (A.addendIdx (1 + 2 * w)) bits
          (T (WindowedArith.window w y j)) g2 hg2_addend,
        ← Nat.add_mod]
  have hg3_addend : ∀ i, i < bits →
      g3 (A.addendIdx (1 + 2 * w) i)
        = (T (WindowedArith.window w y j)).testBit i := by
    intro i hi
    rw [hg3def, A.addendRestored bits (1 + 2 * w) g2 hg2_clean i hi]
    exact hg2_addend i hi
  have hg3_clean : A.ancClean g3 bits (1 + 2 * w) :=
    A.ancRestored bits (1 + 2 * w) g2 hg2_clean
  have hg3_frame : ∀ p, ¬ inBlock (1 + 2 * w) (A.span bits) p → g3 p = g2 p :=
    fun p hp => A.frame bits (1 + 2 * w) g2 p hp
  have hg3_ctrl : g3 ulookup_ctrl_idx = true := by
    rw [hg3_frame _ hctrl_out]
    exact hg2_ctrl
  have hg3_addr : ∀ i, i < w →
      g3 (ulookup_address_idx i) = (WindowedArith.window w y j).testBit i := by
    intro i hi
    rw [hg3_frame _ (haddr_out i hi)]
    exact hg2_addr i hi
  have hg3_and : ∀ i, i < w → g3 (ulookup_and_idx i) = false := by
    intro i hi
    rw [hg3_frame _ (hand_out i hi)]
    exact hg2_and i hi
  -- g₄ = the read again: the addend register is cleared
  have hg4_addend : ∀ i, i < bits → g4 (A.addendIdx (1 + 2 * w) i) = false := by
    intro i hi
    rw [hg4def,
        hread.word g3 (WindowedArith.window w y j) hvlt hg3_ctrl hg3_addr hg3_and i hi,
        hg3_addend i hi, Bool.xor_self]
  have hg4_frame : ∀ p, (∀ k, k < bits → p ≠ A.addendIdx (1 + 2 * w) k) →
      g4 p = g3 p :=
    hread.frame g3
  have hg4_clean : A.ancClean g4 bits (1 + 2 * w) := by
    refine A.ancClean_ext bits (1 + 2 * w) g3 g4 ?_ hg3_clean
    intro p _ hoff
    exact (hg4_frame p (fun k hk => (hoff k hk).2)).symm
  have hg4_aug : ∀ i, i < bits →
      g4 (A.augendIdx (1 + 2 * w) i) = g3 (A.augendIdx (1 + 2 * w) i) :=
    fun i hi => hg4_frame _ (fun k _ => A.augend_addend_disjoint (1 + 2 * w) i k)
  have hg4_addr : ∀ i, i < w →
      g4 (ulookup_address_idx i) = (WindowedArith.window w y j).testBit i := by
    intro i hi
    rw [hg4_frame _ (haddr_ne_pos i hi)]
    exact hg3_addr i hi
  have hg4_y : ∀ i, i < w →
      g4 ((1 + 2 * w + A.span bits) + j * w + i)
        = FormalRV.QParam.Ex1.bandAssign (1 + 2 * w + A.span bits) (numWin * w) y
            ((1 + 2 * w + A.span bits) + j * w + i) := by
    intro i hi
    rw [hg4_frame _ (hy_ne_pos i hi), hg3_frame _ (hy_out i hi),
        hg2_frame _ (hy_ne_pos i hi),
        hg1_frame _ (fun k hk => hctrl_addr i k hi hk)]
    exact hg_y i hi
  -- g₅ = copyWindow again: the address register is cleared
  have hg5_addr : ∀ i, i < w → g5 (ulookup_address_idx i) = false := by
    intro i hi
    rw [hg5def,
        copyWindow_at_addr w (1 + 2 * w + A.span bits) j g4 hctrl_addr i hi,
        hg4_addr i hi, hg4_y i hi,
        encodeReg_window_bit (1 + 2 * w + A.span bits) w numWin y j i hi hj,
        Bool.xor_self]
  have hg5_frame : ∀ p, (∀ i, i < w → p ≠ ulookup_address_idx i) → g5 p = g4 p :=
    fun p hp => copyWindow_frame w (1 + 2 * w + A.span bits) j g4 p hp
  -- Reassemble the invariant for g₅
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (F) frame off the block.
    intro p hp
    by_cases hpaddr : ∃ i, i < w ∧ p = ulookup_address_idx i
    · obtain ⟨i, hi, rfl⟩ := hpaddr
      rw [hg5_addr i hi]
      exact (mulInputOf_low A w bits numWin y _
        (by unfold ulookup_ctrl_idx ulookup_address_idx; omega)
        (by unfold ulookup_address_idx; omega)).symm
    · push Not at hpaddr
      have hp_ne_pos : ∀ k, k < bits → p ≠ A.addendIdx (1 + 2 * w) k :=
        fun k hk heq => hp (heq ▸ A.addendIdx_inBlock bits (1 + 2 * w) k hk)
      rw [hg5_frame p hpaddr, hg4_frame p hp_ne_pos, hg3_frame p hp,
          hg2_frame p hp_ne_pos, hg1_frame p hpaddr]
      exact hF p hp
  · -- (D) the addend register is clean again.
    intro i hi
    rw [hg5_frame _ (fun k hk => hadd_ne_addr i hi k hk)]
    exact hg4_addend i hi
  · -- (C) the ancilla block is clean again.
    refine A.ancClean_ext bits (1 + 2 * w) g4 g5 ?_ hg4_clean
    intro p hin _
    exact (hg5_frame p (fun k hk => by
      unfold inBlock at hin
      unfold ulookup_address_idx
      omega)).symm
  · -- (V) the augend register decodes to the new partial sum.
    rw [decodeReg_ext (A.augendIdx (1 + 2 * w)) bits g5 g4
          (fun i hi => hg5_frame _ (fun k hk => haug_ne_addr i hi k hk)),
        decodeReg_ext (A.augendIdx (1 + 2 * w)) bits g4 g3 hg4_aug]
    exact hg3_dec

/-- One table-generic window step with the per-row read preserves `StepInv`. -/
theorem stepInv_stepT (A : Adder) (w bits : Nat) (T : Nat → Nat) (numWin y : Nat)
    (hw : 0 < w)
    (j : Nat) (hj : j < numWin) (s : Nat) (g : Nat → Bool)
    (hg : StepInv A w bits numWin y s g) :
    StepInv A w bits numWin y (s + T (WindowedArith.window w y j))
      (Gate.applyNat
        (windowStepTOf A w bits T bits (1 + 2 * w) (1 + 2 * w + A.span bits) j)
        g) :=
  stepInv_of_readsTable A w bits T numWin y (readsTable_lookupReadAt A w bits T hw) j hj s g hg

/-- One step of the multiplier by `a` preserves `StepInv`: the table `v ↦ a·(2^w)^j·v` in
`stepInv_stepT`. -/
theorem stepInv_step (A : Adder) (w bits a numWin y : Nat) (hw : 0 < w)
    (j : Nat) (hj : j < numWin) (s : Nat) (g : Nat → Bool)
    (hg : StepInv A w bits numWin y s g) :
    StepInv A w bits numWin y (s + a * (2 ^ w) ^ j * WindowedArith.window w y j)
      (Gate.applyNat
        (windowStepOf A w bits a bits (1 + 2 * w) (1 + 2 * w + A.span bits) j)
        g) :=
  stepInv_stepT A w bits (fun v => a * (2 ^ w) ^ j * v) numWin y hw j hj s g hg

/-! ## §5. The fold: the invariant holds after every prefix of window-steps. -/

/-- If step `j` adds `f j` to the partial sum of `StepInv`, the first `n` steps, run from a state
with partial sum `s`, reach the partial sum `s + Σ_{k<n} f k`. -/
theorem stepInv_foldl (A : Adder) (w bits numWin y : Nat) (step : Nat → Gate) (f : Nat → Nat)
    (hstep : ∀ j, j < numWin → ∀ s g, StepInv A w bits numWin y s g →
      StepInv A w bits numWin y (s + f j) (Gate.applyNat (step j) g))
    {s : Nat} {g : Nat → Bool} (hg : StepInv A w bits numWin y s g) :
    ∀ n, n ≤ numWin →
      StepInv A w bits numWin y (s + ∑ k ∈ Finset.range n, f k)
        (Gate.applyNat ((List.range n).foldl (fun g j ↦ Gate.seq g (step j)) Gate.I) g)
  | 0, _ => by simpa using hg
  | n + 1, hn => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Gate.applyNat_seq,
      Finset.sum_range_succ, ← Nat.add_assoc]
    exact hstep n hn _ _ (stepInv_foldl A w bits numWin y step f hstep hg n (by omega))

/-- The first `n ≤ numWin` table-generic window steps reach the partial sum
`Σ_{k<n} Tfam k (windowₖ(y))`. The multiplier by `a` is `Tfam k v = a·(2^w)^k·v`; the reduced coset
multiplier is `Tfam := tableValue a N w`. -/
theorem stepInv_foldT (A : Adder) (w bits : Nat) (Tfam : Nat → Nat → Nat) (numWin y : Nat)
    (hw : 0 < w)
    (hclean : A.ancClean (mulInputOf A w bits numWin y) bits (1 + 2 * w)) :
    ∀ n, n ≤ numWin →
      StepInv A w bits numWin y
        (∑ k ∈ Finset.range n, Tfam k (WindowedArith.window w y k))
        (Gate.applyNat
          (windowedMulTOf A w bits Tfam bits (1 + 2 * w) (1 + 2 * w + A.span bits) n)
          (mulInputOf A w bits numWin y)) := fun n hn ↦ by
  have h := stepInv_foldl A w bits numWin y _ _
    (fun j hj s g hg ↦ stepInv_stepT A w bits (Tfam j) numWin y hw j hj s g hg)
    (stepInv_init A w bits numWin y hclean) n hn
  rw [Nat.zero_add] at h
  exact h

/-- The first `n ≤ numWin` steps of the multiplier by `a` reach `Σ_{k<n} a·(2^w)^k·windowₖ(y)`. -/
theorem stepInv_fold (A : Adder) (w bits a numWin y : Nat) (hw : 0 < w)
    (hclean : A.ancClean (mulInputOf A w bits numWin y) bits (1 + 2 * w)) :
    ∀ n, n ≤ numWin →
      StepInv A w bits numWin y
        (∑ k ∈ Finset.range n, a * (2 ^ w) ^ k * WindowedArith.window w y k)
        (Gate.applyNat
          (windowedMulOf A w bits a bits (1 + 2 * w) (1 + 2 * w + A.span bits) n)
          (mulInputOf A w bits numWin y)) :=
  stepInv_foldT A w bits (fun k v => a * (2 ^ w) ^ k * v) numWin y hw hclean

/-! ## §6. The headline: adder-generic windowed-multiplier value correctness. -/

/-- The table entries `a·(2^w)^k·windowₖ(y)` of all windows sum to `a·y`. -/
theorem sum_window_mul (w numWin a y : Nat) (hy : y < 2 ^ (w * numWin)) :
    (∑ k ∈ Finset.range numWin, a * (2 ^ w) ^ k * WindowedArith.window w y k) = a * y := by
  rw [WindowedArith.windowed_mul w numWin a y (by rw [← pow_mul]; exact hy)]
  exact Finset.sum_congr rfl (fun k _ => by ring)

/-- A state that satisfies `StepInv` with the full sum `Σ_{k<numWin} a·(2^w)^k·windowₖ(y)` holds
`(a·y) mod 2^bits` in the accumulator. -/
theorem decodeAccOf_of_stepInv (A : Adder) (w bits a numWin y : Nat) (hy : y < 2 ^ (w * numWin))
    {g : Nat → Bool}
    (hg : StepInv A w bits numWin y
      (∑ k ∈ Finset.range numWin, a * (2 ^ w) ^ k * WindowedArith.window w y k) g) :
    decodeAccOf A g (1 + 2 * w) bits = (a * y) % 2 ^ bits :=
  sum_window_mul w numWin a y hy ▸ hg.2.2.2

/-- **Headline — adder-generic windowed-multiplier value theorem.**
    For any adder `A` (Cuccaro, Gidney, …), the full windowed multiplier
    `windowedMulCircuitOf A w bits a numWin`, run on the encoded input
    `mulInputOf A w bits numWin y` (ctrl set, `y` in the y-register,
    everything else clean), leaves `(a·y) mod 2^bits` in the accumulator —
    provided `0 < w`, `y < 2^(w·numWin)`, and the adder's ancilla block
    starts clean. -/
theorem windowedMulCircuitOf_correct (A : Adder) (w bits a numWin y : Nat)
    (hw : 0 < w) (hy : y < 2 ^ (w * numWin))
    (hclean : A.ancClean (mulInputOf A w bits numWin y) bits (1 + 2 * w)) :
    decodeAccOf A (Gate.applyNat (windowedMulCircuitOf A w bits a numWin)
        (mulInputOf A w bits numWin y)) (1 + 2 * w) bits
      = (a * y) % 2 ^ bits :=
  decodeAccOf_of_stepInv A w bits a numWin y hy
    (stepInv_fold A w bits a numWin y hw hclean numWin le_rfl)

/-! ## §7. Instance corollaries: the `ancClean` precondition holds concretely. -/

/-- The input state has a clean Cuccaro ancilla: the carry-in wire `1 + 2w` lies below the
y-register. -/
theorem ancClean_mulInputOf_cuccaro (w bits numWin y : Nat) :
    cuccaroAdder.ancClean (mulInputOf cuccaroAdder w bits numWin y) bits (1 + 2 * w) := by
  show mulInputOf cuccaroAdder w bits numWin y (1 + 2 * w) = false
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  exact mulInputOf_low cuccaroAdder w bits numWin y _
    (by unfold ulookup_ctrl_idx; omega) (by omega)

/-- The input state has clean Gidney ancillas: the carry wires `(1 + 2w) + 3i + 2` lie below the
y-register. -/
theorem ancClean_mulInputOf_gidney (w bits numWin y : Nat) :
    gidneyAdder.ancClean (mulInputOf gidneyAdder w bits numWin y) bits (1 + 2 * w) := by
  show ∀ i, i < bits →
    mulInputOf gidneyAdder w bits numWin y (1 + 2 * w + 3 * i + 2) = false
  intro i hi
  have hspan : gidneyAdder.span bits = 3 * bits + 2 := rfl
  exact mulInputOf_low gidneyAdder w bits numWin y _
    (by unfold ulookup_ctrl_idx; omega) (by omega)

/-- The windowed multiplier over the Cuccaro adder leaves `(a·y) mod 2^bits` in the accumulator. -/
theorem windowedMulCircuit_correct_cuccaro (w bits a numWin y : Nat)
    (hw : 0 < w) (hy : y < 2 ^ (w * numWin)) :
    decodeAccOf cuccaroAdder
        (Gate.applyNat (windowedMulCircuitOf cuccaroAdder w bits a numWin)
          (mulInputOf cuccaroAdder w bits numWin y)) (1 + 2 * w) bits
      = (a * y) % 2 ^ bits :=
  windowedMulCircuitOf_correct cuccaroAdder w bits a numWin y hw hy
    (ancClean_mulInputOf_cuccaro w bits numWin y)

/-- The windowed multiplier over the Gidney adder leaves `(a·y) mod 2^bits` in the accumulator. -/
theorem windowedMulCircuit_correct_gidney (w bits a numWin y : Nat)
    (hw : 0 < w) (hy : y < 2 ^ (w * numWin)) :
    decodeAccOf gidneyAdder
        (Gate.applyNat (windowedMulCircuitOf gidneyAdder w bits a numWin)
          (mulInputOf gidneyAdder w bits numWin y)) (1 + 2 * w) bits
      = (a * y) % 2 ^ bits :=
  windowedMulCircuitOf_correct gidneyAdder w bits a numWin y hw hy
    (ancClean_mulInputOf_gidney w bits numWin y)

end FormalRV.Shor.WindowedCircuit
