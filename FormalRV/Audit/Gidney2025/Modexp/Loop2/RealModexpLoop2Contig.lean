/-
  FormalRV.Audit.Gidney2025.RealModexpLoop2Contig
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- the IN-PLACE COMPRESS of the plain-contiguous
  Q_dlog register down to `Q_dlog mod (p-1)` in the low bits.  This is loop2, the
  genuinely-new-circuit piece of the paper-exact modexp re-architecture: a binary
  long-division that compresses the wide dlog accumulator into `nlow` low bits
  holding the residue mod `p-1`, IN PLACE on the SAME `Q_dlog` register (so that
  `unloop2` can reverse it for register reuse), NOT a recompute-from-exponent.

  ## The paper operation (detailed_example_code.py:128-153)

    n = bits
    while n > nlow:
      n -= 1
      threshold = (p-1) << (n - nlow)
      Q_dlog[: n+1] -= threshold                       -- subtract from low n+1 bits
      Q_dlog[: n]   += Q_dlog[n].ghz_lookup(threshold) -- top-bit(n)-gated add-back

  For each surplus high bit position `n` (from `bits-1` down to `nlow`): subtract
  the shifted threshold from the low `n+1` bits (mod `2^(n+1)`), then, gated on the
  register's own bit `n` (the borrow flag), add the same threshold back into the low
  `n` bits (mod `2^n`).  This is one step of restoring binary long division.

  ## NUMERICAL CROSS-CHECK (done FIRST, before any proof -- see the report)

  The EXACT gate-level per-step arithmetic model (subtract low `n+1` mod `2^(n+1)`;
  gated-add low `n` mod `2^n`; NO bit-clear) was `#eval`-validated to give
  `decodeReg(low nlow) = D mod (p-1)` for EVERY `D < (p-1) * 2^(bits-nlow)`, across
  10 moduli (`p-1 in {2,4,6,10,12,16,22,30,46,96}`).  KEY HONEST FINDING: the paper
  does NOT clear the high bits `[nlow,bits)` -- they hold the long-division quotient
  residue (e.g. D=0 -> full register 56, low3=0=0%4).  `unloop2` (the reverse) cleans
  them.  So this file's HONEST guarantee is on the LOW `nlow` bits ONLY; it does NOT
  claim the high bits are cleared.  The validity side-condition `D < (p-1) *
  2^(bits-nlow)` is load-bearing (for `D >= (p-1) * 2^(bits-nlow)` the top long-
  division step overflows and the result is off by a multiple of `p-1`).

  ## What THIS file delivers

    * `prepMasked` / `prepConst` -- the two addend-preparation cascades (a `flag`-
      gated CX cascade, and an unconditional X cascade), with `_frame`, `_at`,
      `_involutive` value lemmas.  These realise "prepare a (masked) constant into a
      clean, disjoint contiguous addend block" -- the const-add/subtract idiom.

    * `contigSubConstGate` -- subtract the constant `c` from the low `n+1` contiguous
      bits `[dlogBase, dlogBase+n+1)` in place, mod `2^(n+1)`, via prepare-`2^(n+1)-c`
      ; `relocatedAdderCircuit` ; unprepare.  VALUE: `contigSubConstGate_val`.

    * `contigGatedAddBackGate` -- gated on bit `dlogBase+n`, add the constant `c` to
      the low `n` bits `[dlogBase, dlogBase+n)` in place, mod `2^n`, via masked-prepare
      ; `relocatedAdderCircuit` ; unprepare.  VALUE: `contigGatedAddBackGate_val`.

    * `contigCompressStep` -- the two gates at threshold `(p-1) << (n-nlow)`; ONE-STEP
      REGISTER VALUE `contigCompressStep_val` (the literal per-step register update on the
      real Cuccaro circuit = the exact arithmetic `stepLowN`).

    * `rowLoop2Contig` -- the fold of `contigCompressStep` over `n` from `bits-1` down
      to `nlow`.

    * `compressReg` / `compressReg_mod` -- the arithmetic compress fold and its FULLY
      PROVEN mod-(p-1) headline: `compressReg D bits nlow p % 2^nlow = D mod (p-1)` for
      every `D < (p-1)*2^(bits-nlow)`, via the restoring-division invariant
      (`compressFold_invariant`) whose crux is the per-step closed form `rstep_closed`
      (`x |-> if x >= c then x - c else x`).

  ## HONEST STOP (this round) -- ONE remaining seam

  Everything is proven EXCEPT the one CIRCUIT-FOLD lemma linking the syntactic circuit
  fold `rowLoop2Contig` to the arithmetic fold `compressReg` (that the whole-row circuit
  applied to a clean-scratch input reproduces `compressReg` on the low bits).  Its
  per-step ingredient `contigCompressStep_val` (circuit step = `stepLowN` on the low
  bits) and the PART-4 scratch-clean/frame lemmas are ALL proven; the fold splice is
  structurally identical to `RealModexpLoop1ContigFold`'s fold (each step advances the
  register value and returns the scratch clean), and is the only piece not assembled
  here.  So the ARITHMETIC correctness of the compress (`compressReg_mod`) and the
  PER-STEP circuit correctness (`contigCompressStep_val`) are both DONE; the remaining
  work is the circuit-side fold induction ONLY.

  KEY FAITHFULNESS FINDING (from the numeric cross-check): the paper's loop2 does NOT
  clear the high bits `[nlow,bits)` -- they hold the long-division quotient residue
  (cleaned by the reverse `unloop2`).  The guarantee is on the LOW `nlow` bits ONLY, and
  the validity regime `D < (p-1)*2^(bits-nlow)` is load-bearing.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only.
  NOT wired into any aggregate root.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.Assembly.RealModexpReusedLayout
import FormalRV.Arithmetic.Adder.RelocatedTransport
import FormalRV.Arithmetic.Windowed.WindowedModN.Reduction
import FormalRV.Arithmetic.Windowed.WindowedInPlace

namespace FormalRV.Audit.Gidney2025.RealModexpLoop2Contig

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.WindowedCircuit

/-============================================================================
  PART 1 -- The two addend-preparation cascades.

  A CONSTANT / MASKED-constant is prepared into a clean, disjoint contiguous
  addend block `[addBase, addBase+n)`, then consumed by `relocatedAdderCircuit`,
  then un-prepared (both cascades are self-inverse).  `prepMasked` gates every
  written bit on a control wire (the top-bit gate); `prepConst` writes the bits
  of an unconditional constant.
============================================================================-/

/-- **Masked-constant CX cascade.**  For each `i < n` with `c.testBit i`, a
    `CX ctrlIdx (addBase+i)`.  On a clean addend block it writes `c` gated by the
    control wire `ctrlIdx`; re-applied it clears (CX involutive). -/
def prepMasked (ctrlIdx addBase c n : Nat) : Gate :=
  (List.range n).foldl
    (fun g i => Gate.seq g (if c.testBit i then Gate.CX ctrlIdx (addBase + i) else Gate.I)) Gate.I

/-- **Unconditional-constant X cascade.**  For each `i < n` with `c.testBit i`, an
    `X (addBase+i)`.  On a clean addend block it writes `c` (`= encodeReg addBase n
    c`); re-applied it clears (X involutive). -/
def prepConst (addBase c n : Nat) : Gate :=
  (List.range n).foldl
    (fun g i => Gate.seq g (if c.testBit i then Gate.X (addBase + i) else Gate.I)) Gate.I

/-- refold helper for `prepMasked`. -/
theorem prepMasked_unfold (ctrlIdx addBase c n : Nat) (f : Nat → Bool) (p : Nat) :
    Gate.applyNat ((List.range n).foldl
      (fun g i => Gate.seq g (if c.testBit i then Gate.CX ctrlIdx (addBase + i) else Gate.I)) Gate.I) f p
    = Gate.applyNat (prepMasked ctrlIdx addBase c n) f p := rfl

/-- refold helper for `prepConst`. -/
theorem prepConst_unfold (addBase c n : Nat) (f : Nat → Bool) (p : Nat) :
    Gate.applyNat ((List.range n).foldl
      (fun g i => Gate.seq g (if c.testBit i then Gate.X (addBase + i) else Gate.I)) Gate.I) f p
    = Gate.applyNat (prepConst addBase c n) f p := rfl

/-- **`prepMasked` frame.**  Any wire not an addend target `addBase+i` (`i<n`) is
    untouched. -/
theorem prepMasked_frame (ctrlIdx addBase c : Nat) (f : Nat → Bool) :
    ∀ (n p : Nat), (∀ i, i < n → p ≠ addBase + i) →
      Gate.applyNat (prepMasked ctrlIdx addBase c n) f p = f p := by
  intro n
  induction n with
  | zero => intro p _; simp [prepMasked]
  | succ n ih =>
    intro p hp
    unfold prepMasked
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hc : c.testBit n
    · simp only [hc, if_true, Gate.applyNat_seq, Gate.applyNat_CX]
      rw [update_neq _ _ _ _ (hp n (Nat.lt_succ_self n))]
      exact ih p (fun i hi => hp i (Nat.lt_succ_of_lt hi))
    · simp only [hc, Bool.false_eq_true, if_false, Gate.applyNat]
      exact ih p (fun i hi => hp i (Nat.lt_succ_of_lt hi))

/-- **`prepConst` frame.**  Any wire not an addend target `addBase+i` (`i<n`) is
    untouched. -/
theorem prepConst_frame (addBase c : Nat) (f : Nat → Bool) :
    ∀ (n p : Nat), (∀ i, i < n → p ≠ addBase + i) →
      Gate.applyNat (prepConst addBase c n) f p = f p := by
  intro n
  induction n with
  | zero => intro p _; simp [prepConst]
  | succ n ih =>
    intro p hp
    unfold prepConst
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hc : c.testBit n
    · simp only [hc, if_true, Gate.applyNat_seq, Gate.applyNat_X]
      rw [update_neq _ _ _ _ (hp n (Nat.lt_succ_self n))]
      exact ih p (fun i hi => hp i (Nat.lt_succ_of_lt hi))
    · simp only [hc, Bool.false_eq_true, if_false, Gate.applyNat]
      exact ih p (fun i hi => hp i (Nat.lt_succ_of_lt hi))

/-- **`prepMasked` post-state at a target.**  On a clean addend block (`ctrlIdx`
    disjoint from the block), target `addBase+i` ends as `c.testBit i && f ctrlIdx`. -/
theorem prepMasked_at (ctrlIdx addBase c : Nat) (f : Nat → Bool)
    (hctrl : ∀ i, ctrlIdx ≠ addBase + i) :
    ∀ (n : Nat), (∀ i, i < n → f (addBase + i) = false) →
      ∀ i, i < n →
        Gate.applyNat (prepMasked ctrlIdx addBase c n) f (addBase + i)
          = (c.testBit i && f ctrlIdx) := by
  intro n
  induction n with
  | zero => intro _ i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    intro hclean i hi
    unfold prepMasked
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hin : i < n
    · by_cases hc : c.testBit n
      · simp only [hc, if_true, Gate.applyNat_seq, Gate.applyNat_CX]
        rw [update_neq _ _ _ _ (by omega), prepMasked_unfold]
        exact ih (fun k hk => hclean k (Nat.lt_succ_of_lt hk)) i hin
      · simp only [hc, Bool.false_eq_true, if_false, Gate.applyNat]
        rw [prepMasked_unfold]
        exact ih (fun k hk => hclean k (Nat.lt_succ_of_lt hk)) i hin
    · have hin' : i = n := by omega
      subst hin'
      by_cases hc : c.testBit i
      · simp only [hc, if_true, Gate.applyNat_seq, Gate.applyNat_CX]
        rw [update_eq, prepMasked_unfold, prepMasked_unfold,
            prepMasked_frame ctrlIdx addBase c f i (addBase + i) (fun k hk => by omega),
            prepMasked_frame ctrlIdx addBase c f i ctrlIdx (fun k _ => hctrl k),
            hclean i (Nat.lt_succ_self i), Bool.false_xor, Bool.true_and]
      · simp only [hc, Bool.false_eq_true, if_false, Gate.applyNat]
        rw [prepMasked_unfold,
            prepMasked_frame ctrlIdx addBase c f i (addBase + i) (fun k hk => by omega),
            hclean i (Nat.lt_succ_self i)]
        simp only [hc, Bool.false_and]

/-- **`prepMasked` post-state at a target for an ARBITRARY input.**  Target
    `addBase+i` XORs in `c.testBit i && f ctrlIdx` (the general form). -/
theorem prepMasked_at_gen (ctrlIdx addBase c : Nat) (f : Nat → Bool)
    (hctrl : ∀ i, ctrlIdx ≠ addBase + i) :
    ∀ (n : Nat), ∀ i, i < n →
        Gate.applyNat (prepMasked ctrlIdx addBase c n) f (addBase + i)
          = xor (f (addBase + i)) (c.testBit i && f ctrlIdx) := by
  intro n
  induction n with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    intro i hi
    unfold prepMasked
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hin : i < n
    · by_cases hc : c.testBit n
      · simp only [hc, if_true, Gate.applyNat_seq, Gate.applyNat_CX]
        rw [update_neq _ _ _ _ (by omega), prepMasked_unfold]; exact ih i hin
      · simp only [hc, Bool.false_eq_true, if_false, Gate.applyNat]
        rw [prepMasked_unfold]; exact ih i hin
    · have : i = n := by omega
      subst this
      by_cases hc : c.testBit i
      · simp only [hc, if_true, Gate.applyNat_seq, Gate.applyNat_CX]
        rw [update_eq, prepMasked_unfold, prepMasked_unfold,
            prepMasked_frame ctrlIdx addBase c f i (addBase + i) (fun k hk => by omega),
            prepMasked_frame ctrlIdx addBase c f i ctrlIdx (fun k _ => hctrl k)]
        simp
      · simp only [hc, Bool.false_eq_true, if_false, Gate.applyNat]
        rw [prepMasked_unfold,
            prepMasked_frame ctrlIdx addBase c f i (addBase + i) (fun k hk => by omega)]
        simp [(Bool.not_eq_true _).mp hc]

/-- **`prepMasked` is self-inverse (pointwise).**  Re-applying the masked CX cascade
    uncopies (the control `ctrlIdx` is disjoint from the targets, so it is intact for
    the second pass); every non-target wire is framed. -/
theorem prepMasked_involutive (ctrlIdx addBase c n : Nat) (f : Nat → Bool)
    (hctrl : ∀ i, ctrlIdx ≠ addBase + i) (p : Nat) :
    Gate.applyNat (prepMasked ctrlIdx addBase c n)
        (Gate.applyNat (prepMasked ctrlIdx addBase c n) f) p = f p := by
  by_cases hp : ∃ i, i < n ∧ p = addBase + i
  · obtain ⟨i, hi, rfl⟩ := hp
    rw [prepMasked_at_gen ctrlIdx addBase c _ hctrl n i hi,
        prepMasked_frame ctrlIdx addBase c f n ctrlIdx (fun k _ => hctrl k),
        prepMasked_at_gen ctrlIdx addBase c f hctrl n i hi]
    simp
  · push Not at hp
    rw [prepMasked_frame ctrlIdx addBase c _ n p (fun i hi => hp i hi),
        prepMasked_frame ctrlIdx addBase c f n p (fun i hi => hp i hi)]

/-- **`prepConst` post-state at a target.**  On a clean addend block, target
    `addBase+i` ends as `c.testBit i` (`= encodeReg addBase n c (addBase+i)`). -/
theorem prepConst_at (addBase c : Nat) (f : Nat → Bool) :
    ∀ (n : Nat), (∀ i, i < n → f (addBase + i) = false) →
      ∀ i, i < n →
        Gate.applyNat (prepConst addBase c n) f (addBase + i) = c.testBit i := by
  intro n
  induction n with
  | zero => intro _ i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    intro hclean i hi
    unfold prepConst
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hin : i < n
    · by_cases hc : c.testBit n
      · simp only [hc, if_true, Gate.applyNat_seq, Gate.applyNat_X]
        rw [update_neq _ _ _ _ (by omega), prepConst_unfold]
        exact ih (fun k hk => hclean k (Nat.lt_succ_of_lt hk)) i hin
      · simp only [hc, Bool.false_eq_true, if_false, Gate.applyNat]
        rw [prepConst_unfold]
        exact ih (fun k hk => hclean k (Nat.lt_succ_of_lt hk)) i hin
    · have hin' : i = n := by omega
      subst hin'
      by_cases hc : c.testBit i
      · simp only [hc, if_true, Gate.applyNat_seq, Gate.applyNat_X]
        rw [update_eq, prepConst_unfold,
            prepConst_frame addBase c f i (addBase + i) (fun k hk => by omega),
            hclean i (Nat.lt_succ_self i)]
        rfl
      · simp only [hc, Bool.false_eq_true, if_false, Gate.applyNat]
        rw [prepConst_unfold,
            prepConst_frame addBase c f i (addBase + i) (fun k hk => by omega),
            hclean i (Nat.lt_succ_self i)]

/-- **`prepConst` post-state at a target for an ARBITRARY input.**  Target
    `addBase+i` XORs in `c.testBit i` (the general form, no cleanliness needed). -/
theorem prepConst_at_gen (addBase c : Nat) (f : Nat → Bool) :
    ∀ (n : Nat), ∀ i, i < n →
        Gate.applyNat (prepConst addBase c n) f (addBase + i)
          = xor (f (addBase + i)) (c.testBit i) := by
  intro n
  induction n with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    intro i hi
    unfold prepConst
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hin : i < n
    · by_cases hc : c.testBit n
      · simp only [hc, if_true, Gate.applyNat_seq, Gate.applyNat_X]
        rw [update_neq _ _ _ _ (by omega), prepConst_unfold]; exact ih i hin
      · simp only [hc, Bool.false_eq_true, if_false, Gate.applyNat]
        rw [prepConst_unfold]; exact ih i hin
    · have : i = n := by omega
      subst this
      by_cases hc : c.testBit i
      · simp only [hc, if_true, Gate.applyNat_seq, Gate.applyNat_X]
        rw [update_eq, prepConst_unfold,
            prepConst_frame addBase c f i (addBase + i) (fun k hk => by omega)]
        simp
      · simp only [hc, Bool.false_eq_true, if_false, Gate.applyNat]
        rw [prepConst_unfold,
            prepConst_frame addBase c f i (addBase + i) (fun k hk => by omega)]
        simp [(Bool.not_eq_true _).mp hc]

/-- **`prepConst` is self-inverse (pointwise).**  Re-applying the X cascade uncopies:
    on the addend targets each bit XORs in `c.testBit i` twice; every other wire is
    framed. -/
theorem prepConst_involutive (addBase c n : Nat) (f : Nat → Bool) (p : Nat) :
    Gate.applyNat (prepConst addBase c n) (Gate.applyNat (prepConst addBase c n) f) p = f p := by
  by_cases hp : ∃ i, i < n ∧ p = addBase + i
  · obtain ⟨i, hi, rfl⟩ := hp
    rw [prepConst_at_gen addBase c _ n i hi, prepConst_at_gen addBase c f n i hi]
    simp
  · push Not at hp
    rw [prepConst_frame addBase c _ n p (fun i hi => hp i hi),
        prepConst_frame addBase c f n p (fun i hi => hp i hi)]

/-============================================================================
  PART 2 -- The two in-place contiguous gates.

  Layout (all disjoint, all contiguous little-endian):
    Q_dlog   [dlogBase, dlogBase + bits)   -- decoded by `fun i => dlogBase + i`
    addend   [addBase,  addBase + bits)     -- scratch, carry at `addBase + bits`
  The relocated adder's gap side-condition is `dlogBase + width <= addBase`, and the
  gates run the adder at the actual width used (`n+1` for subtract, `n` for add-back).
============================================================================-/

/-- **Subtract the constant `c` from the low `n+1` contiguous bits, in place, mod
    `2^(n+1)`.**  Prepare the two's-complement addend `2^(n+1) - c` into the disjoint
    block `[addBase, addBase+n+1)`, add it into `Q_dlog[: n+1]` with the plain-
    contiguous `relocatedAdderCircuit`, then un-prepare (X involutive) to release the
    addend clean. -/
def contigSubConstGate (dlogBase addBase n c : Nat) : Gate :=
  Gate.seq (prepConst addBase (2 ^ (n + 1) - c) (n + 1))
    (Gate.seq (relocatedAdderCircuit dlogBase addBase (n + 1))
      (prepConst addBase (2 ^ (n + 1) - c) (n + 1)))

/-- **Gated add-back of the constant `c` to the low `n` contiguous bits, in place,
    mod `2^n`, gated on `Q_dlog` bit `n` (`= dlogBase + n`).**  Masked-prepare `c`
    (XORed in only when bit `dlogBase+n` is set) into the disjoint block
    `[addBase, addBase+n)`, add it into `Q_dlog[: n]` with `relocatedAdderCircuit`,
    then un-prepare (CX involutive) to release the addend clean.  Bit `n` is NOT
    cleared (faithful: the paper leaves the long-division quotient in the high bits). -/
def contigGatedAddBackGate (dlogBase addBase n c : Nat) : Gate :=
  Gate.seq (prepMasked (dlogBase + n) addBase c n)
    (Gate.seq (relocatedAdderCircuit dlogBase addBase n)
      (prepMasked (dlogBase + n) addBase c n))

/-============================================================================
  PART 3 -- The two gates' VALUE lemmas (via `relocated_sumCorrect`).
============================================================================-/

/-- **`contigSubConstGate` value.**  On a clean addend/carry block, with `Q_dlog[:n+1]`
    holding `x` and `c <= 2^(n+1)`, the gate lands
    `decodeReg(low n+1) = (x + (2^(n+1) - c)) % 2^(n+1)` -- the honest two's-complement
    subtract of `c` from the low `n+1` bits, mod `2^(n+1)`.  The addend is prepared to
    `2^(n+1)-c`, added, and un-prepared; `Q_dlog` is framed through the un-prepare. -/
theorem contigSubConstGate_val (dlogBase addBase n c : Nat) (x : Nat) (f : Nat → Bool)
    (hgap : dlogBase + (n + 1) ≤ addBase)
    (hc0 : 0 < c) (hc : c ≤ 2 ^ (n + 1))
    (haddend : ∀ i, i < n + 1 → f (addBase + i) = false)
    (hcarry : f (addBase + (n + 1)) = false)
    (hx : decodeReg (fun i => dlogBase + i) (n + 1) f = x) :
    decodeReg (fun i => dlogBase + i) (n + 1)
        (Gate.applyNat (contigSubConstGate dlogBase addBase n c) f)
      = (x + (2 ^ (n + 1) - c)) % 2 ^ (n + 1) := by
  set W := n + 1
  set d := 2 ^ W - c with hd
  set g1 := Gate.applyNat (prepConst addBase d W) f with hg1
  have hg1_addend_dec : decodeReg (fun i => addBase + i) W g1 = d := by
    rw [decodeReg_eq_mod_of_testBit (fun i => addBase + i) W d g1
          (fun i hi => by rw [hg1]; exact prepConst_at addBase d f W haddend i hi)]
    rw [Nat.mod_eq_of_lt (by omega)]
  have hg1_carry : g1 (addBase + W) = false := by
    rw [hg1, prepConst_frame addBase d f W (addBase + W) (fun i hi => by omega)]; exact hcarry
  have hg1_dlog : decodeReg (fun i => dlogBase + i) W g1 = x := by
    rw [← hx]; refine decodeReg_ext _ _ _ _ (fun i hi => ?_)
    rw [hg1, prepConst_frame addBase d f W (dlogBase + i) (fun k hk => by omega)]
  set g2 := Gate.applyNat (relocatedAdderCircuit dlogBase addBase W) g1 with hg2
  have hg2_dlog : decodeReg (fun i => dlogBase + i) W g2 = (x + d) % 2 ^ W := by
    rw [hg2, relocated_sumCorrect W dlogBase addBase g1 hgap hg1_carry, hg1_dlog, hg1_addend_dec]
  have hfinal : Gate.applyNat (contigSubConstGate dlogBase addBase n c) f
      = Gate.applyNat (prepConst addBase d W) g2 := by
    show Gate.applyNat (prepConst addBase d W)
      (Gate.applyNat (relocatedAdderCircuit dlogBase addBase W)
        (Gate.applyNat (prepConst addBase d W) f)) = _
    rw [← hg1, ← hg2]
  rw [hfinal, ← hg2_dlog]
  refine decodeReg_ext _ _ _ _ (fun i hi => ?_)
  exact prepConst_frame addBase d g2 W (dlogBase + i) (fun k hk => by omega)

/-- **`contigGatedAddBackGate` value.**  On a clean addend/carry block, with
    `Q_dlog[:n]` holding `y` and `c < 2^n`, the gate lands
    `decodeReg(low n) = (y + (if bit n of Q_dlog then c else 0)) % 2^n` -- the top-bit-
    gated add-back of `c` to the low `n` bits, mod `2^n`.  The addend is masked-prepared
    to `c && bit(dlogBase+n)`, added, and un-prepared; the control bit `dlogBase+n` sits
    in the adder's gap (`relocated_gap_frame`) so it is preserved. -/
theorem contigGatedAddBackGate_val (dlogBase addBase n c : Nat) (y : Nat) (f : Nat → Bool)
    (hgap : dlogBase + n ≤ addBase)
    (hcn : dlogBase + n < addBase)
    (hc : c < 2 ^ n)
    (haddend : ∀ i, i < n → f (addBase + i) = false)
    (hcarry : f (addBase + n) = false)
    (hy : decodeReg (fun i => dlogBase + i) n f = y) :
    decodeReg (fun i => dlogBase + i) n
        (Gate.applyNat (contigGatedAddBackGate dlogBase addBase n c) f)
      = (y + (if f (dlogBase + n) then c else 0)) % 2 ^ n := by
  set ctrlIdx := dlogBase + n with hctrlIdx
  have hctrl_ne : ∀ i, ctrlIdx ≠ addBase + i := fun i => by rw [hctrlIdx]; omega
  set g1 := Gate.applyNat (prepMasked ctrlIdx addBase c n) f with hg1
  have hg1_addend_dec : decodeReg (fun i => addBase + i) n g1 = (if f ctrlIdx then c else 0) := by
    rw [decodeReg_eq_mod_of_testBit (fun i => addBase + i) n (if f ctrlIdx then c else 0) g1
          (fun i hi => ?_)]
    · rw [Nat.mod_eq_of_lt (by split <;> [exact hc; exact Nat.pos_of_ne_zero (by positivity)])]
    · rw [hg1, prepMasked_at ctrlIdx addBase c f hctrl_ne n haddend i hi]
      by_cases hb : f ctrlIdx
      · simp [hb]
      · simp [hb]
  have hg1_ctrl : g1 ctrlIdx = f ctrlIdx := by
    rw [hg1, prepMasked_frame ctrlIdx addBase c f n ctrlIdx (fun i _ => hctrl_ne i)]
  have hg1_carry : g1 (addBase + n) = false := by
    rw [hg1, prepMasked_frame ctrlIdx addBase c f n (addBase + n) (fun i hi => by omega)]; exact hcarry
  have hg1_dlog : decodeReg (fun i => dlogBase + i) n g1 = y := by
    rw [← hy]; refine decodeReg_ext _ _ _ _ (fun i hi => ?_)
    rw [hg1, prepMasked_frame ctrlIdx addBase c f n (dlogBase + i) (fun k hk => by omega)]
  set g2 := Gate.applyNat (relocatedAdderCircuit dlogBase addBase n) g1 with hg2
  have hg2_dlog : decodeReg (fun i => dlogBase + i) n g2
      = (y + (if f ctrlIdx then c else 0)) % 2 ^ n := by
    rw [hg2, relocated_sumCorrect n dlogBase addBase g1 hgap hg1_carry, hg1_dlog, hg1_addend_dec]
  have hfinal : Gate.applyNat (contigGatedAddBackGate dlogBase addBase n c) f
      = Gate.applyNat (prepMasked ctrlIdx addBase c n) g2 := by
    show Gate.applyNat (prepMasked ctrlIdx addBase c n)
      (Gate.applyNat (relocatedAdderCircuit dlogBase addBase n)
        (Gate.applyNat (prepMasked ctrlIdx addBase c n) f)) = _
    rw [← hg1, ← hg2]
  rw [hfinal, ← hg2_dlog]
  refine decodeReg_ext _ _ _ _ (fun i hi => ?_)
  exact prepMasked_frame ctrlIdx addBase c g2 n (dlogBase + i) (fun k hk => by omega)

/-============================================================================
  PART 4 -- SCRATCH RETURNED CLEAN + FRAME (so the two gates compose in a step).
============================================================================-/

/-- **`contigSubConstGate` returns the addend block clean.**  The adder restores the
    addend bit-for-bit to the prepared value, and the trailing un-prepare (X cascade)
    clears it. -/
theorem contigSubConstGate_addend_clean (dlogBase addBase n c : Nat) (f : Nat → Bool)
    (hgap : dlogBase + (n + 1) ≤ addBase)
    (haddend : ∀ i, i < n + 1 → f (addBase + i) = false)
    (i : Nat) (hi : i < n + 1) :
    Gate.applyNat (contigSubConstGate dlogBase addBase n c) f (addBase + i) = false := by
  set W := n + 1
  set d := 2 ^ W - c with hd
  set g1 := Gate.applyNat (prepConst addBase d W) f with hg1
  have hg1_add : ∀ k, k < W → g1 (addBase + k) = d.testBit k := fun k hk => by
    rw [hg1]; exact prepConst_at addBase d f W haddend k hk
  set g2 := Gate.applyNat (relocatedAdderCircuit dlogBase addBase W) g1 with hg2
  have hg2_add : g2 (addBase + i) = d.testBit i := by
    rw [hg2, relocated_addendRestored W dlogBase addBase g1 hgap i hi, hg1_add i hi]
  have hfinal : Gate.applyNat (contigSubConstGate dlogBase addBase n c) f
      = Gate.applyNat (prepConst addBase d W) g2 := by
    show Gate.applyNat (prepConst addBase d W)
      (Gate.applyNat (relocatedAdderCircuit dlogBase addBase W)
        (Gate.applyNat (prepConst addBase d W) f)) = _
    rw [← hg1, ← hg2]
  rw [hfinal, prepConst_at_gen addBase d g2 W i hi, hg2_add]
  simp

/-- **`contigSubConstGate` returns the carry ancilla clean.**  `relocated_ancRestored`
    returns the carry clean into the adder; the un-prepare does not touch it. -/
theorem contigSubConstGate_carry_clean (dlogBase addBase n c : Nat) (f : Nat → Bool)
    (hgap : dlogBase + (n + 1) ≤ addBase)
    (hcarry : f (addBase + (n + 1)) = false) :
    Gate.applyNat (contigSubConstGate dlogBase addBase n c) f (addBase + (n + 1)) = false := by
  set W := n + 1
  set d := 2 ^ W - c with hd
  set g1 := Gate.applyNat (prepConst addBase d W) f with hg1
  have hg1_carry : g1 (addBase + W) = false := by
    rw [hg1, prepConst_frame addBase d f W (addBase + W) (fun i hi => by omega)]; exact hcarry
  set g2 := Gate.applyNat (relocatedAdderCircuit dlogBase addBase W) g1 with hg2
  have hg2_carry : g2 (addBase + W) = false := by
    rw [hg2]; exact relocated_ancRestored W dlogBase addBase g1 hgap hg1_carry
  have hfinal : Gate.applyNat (contigSubConstGate dlogBase addBase n c) f
      = Gate.applyNat (prepConst addBase d W) g2 := by
    show Gate.applyNat (prepConst addBase d W)
      (Gate.applyNat (relocatedAdderCircuit dlogBase addBase W)
        (Gate.applyNat (prepConst addBase d W) f)) = _
    rw [← hg1, ← hg2]
  rw [hfinal, prepConst_frame addBase d g2 W (addBase + W) (fun i hi => by omega)]; exact hg2_carry

/-- **`contigSubConstGate` frames everything below `Q_dlog` and in the adder gap.**
    Positions `p < dlogBase` (below the register) and `dlogBase+(n+1) <= p < addBase`
    (the bits of `Q_dlog` ABOVE the low `n+1`, plus the gap up to the addend) are
    untouched -- so the high bits of `Q_dlog` are preserved by the subtract. -/
theorem contigSubConstGate_frame_above (dlogBase addBase n c : Nat) (f : Nat → Bool)
    (hgap : dlogBase + (n + 1) ≤ addBase) (p : Nat)
    (hp : p < dlogBase ∨ (dlogBase + (n + 1) ≤ p ∧ p < addBase)) :
    Gate.applyNat (contigSubConstGate dlogBase addBase n c) f p = f p := by
  set W := n + 1
  set d := 2 ^ W - c with hd
  have hprep_frame : ∀ g : Nat → Bool, Gate.applyNat (prepConst addBase d W) g p = g p :=
    fun g => prepConst_frame addBase d g W p (fun i hi => by omega)
  set g1 := Gate.applyNat (prepConst addBase d W) f with hg1
  set g2 := Gate.applyNat (relocatedAdderCircuit dlogBase addBase W) g1 with hg2
  have hadder_frame : g2 p = g1 p := by
    rw [hg2]
    rcases hp with h | ⟨h1, h2⟩
    · exact relocated_frame W dlogBase addBase g1 p hgap (by unfold inBlock; omega)
    · exact relocated_gap_frame W dlogBase addBase g1 p hgap (by omega) h2
  have hfinal : Gate.applyNat (contigSubConstGate dlogBase addBase n c) f
      = Gate.applyNat (prepConst addBase d W) g2 := by
    show Gate.applyNat (prepConst addBase d W)
      (Gate.applyNat (relocatedAdderCircuit dlogBase addBase W)
        (Gate.applyNat (prepConst addBase d W) f)) = _
    rw [← hg1, ← hg2]
  rw [hfinal, hprep_frame g2, hadder_frame, hg1, hprep_frame f]

/-- **`contigGatedAddBackGate` returns the addend block clean.**  Symmetric to the
    subtract's addend cleanup: the adder restores the masked-prepared addend, and the
    trailing un-prepare (CX cascade) clears it (control `dlogBase+n` in the gap is
    preserved through the adder, so the two masked cascades cancel). -/
theorem contigGatedAddBackGate_addend_clean (dlogBase addBase n c : Nat) (f : Nat → Bool)
    (hgap : dlogBase + n ≤ addBase) (hcn : dlogBase + n < addBase)
    (haddend : ∀ i, i < n → f (addBase + i) = false)
    (i : Nat) (hi : i < n) :
    Gate.applyNat (contigGatedAddBackGate dlogBase addBase n c) f (addBase + i) = false := by
  set ctrlIdx := dlogBase + n with hctrlIdx
  have hctrl_ne : ∀ i, ctrlIdx ≠ addBase + i := fun i => by rw [hctrlIdx]; omega
  set g1 := Gate.applyNat (prepMasked ctrlIdx addBase c n) f with hg1
  have hg1_add : ∀ k, k < n → g1 (addBase + k) = (c.testBit k && f ctrlIdx) := fun k hk => by
    rw [hg1]; exact prepMasked_at ctrlIdx addBase c f hctrl_ne n haddend k hk
  have hg1_ctrl : g1 ctrlIdx = f ctrlIdx := by
    rw [hg1, prepMasked_frame ctrlIdx addBase c f n ctrlIdx (fun i _ => hctrl_ne i)]
  set g2 := Gate.applyNat (relocatedAdderCircuit dlogBase addBase n) g1 with hg2
  have hg2_add : g2 (addBase + i) = (c.testBit i && f ctrlIdx) := by
    rw [hg2, relocated_addendRestored n dlogBase addBase g1 hgap i hi, hg1_add i hi]
  have hg2_ctrl : g2 ctrlIdx = f ctrlIdx := by
    rw [hg2, relocated_gap_frame n dlogBase addBase g1 ctrlIdx hgap (by omega) (by omega),
        hg1_ctrl]
  have hfinal : Gate.applyNat (contigGatedAddBackGate dlogBase addBase n c) f
      = Gate.applyNat (prepMasked ctrlIdx addBase c n) g2 := by
    show Gate.applyNat (prepMasked ctrlIdx addBase c n)
      (Gate.applyNat (relocatedAdderCircuit dlogBase addBase n)
        (Gate.applyNat (prepMasked ctrlIdx addBase c n) f)) = _
    rw [← hg1, ← hg2]
  rw [hfinal, prepMasked_at_gen ctrlIdx addBase c g2 hctrl_ne n i hi, hg2_ctrl, hg2_add]
  cases f ctrlIdx <;> cases c.testBit i <;> rfl

/-- **`contigGatedAddBackGate` returns the carry clean.** -/
theorem contigGatedAddBackGate_carry_clean (dlogBase addBase n c : Nat) (f : Nat → Bool)
    (hgap : dlogBase + n ≤ addBase) (hcn : dlogBase + n < addBase)
    (hcarry : f (addBase + n) = false) :
    Gate.applyNat (contigGatedAddBackGate dlogBase addBase n c) f (addBase + n) = false := by
  set ctrlIdx := dlogBase + n with hctrlIdx
  have hctrl_ne : ∀ i, ctrlIdx ≠ addBase + i := fun i => by rw [hctrlIdx]; omega
  set g1 := Gate.applyNat (prepMasked ctrlIdx addBase c n) f with hg1
  have hg1_carry : g1 (addBase + n) = false := by
    rw [hg1, prepMasked_frame ctrlIdx addBase c f n (addBase + n) (fun i hi => by omega)]
    exact hcarry
  set g2 := Gate.applyNat (relocatedAdderCircuit dlogBase addBase n) g1 with hg2
  have hg2_carry : g2 (addBase + n) = false := by
    rw [hg2]; exact relocated_ancRestored n dlogBase addBase g1 hgap hg1_carry
  have hfinal : Gate.applyNat (contigGatedAddBackGate dlogBase addBase n c) f
      = Gate.applyNat (prepMasked ctrlIdx addBase c n) g2 := by
    show Gate.applyNat (prepMasked ctrlIdx addBase c n)
      (Gate.applyNat (relocatedAdderCircuit dlogBase addBase n)
        (Gate.applyNat (prepMasked ctrlIdx addBase c n) f)) = _
    rw [← hg1, ← hg2]
  rw [hfinal, prepMasked_frame ctrlIdx addBase c g2 n (addBase + n) (fun i hi => by omega)]
  exact hg2_carry

/-============================================================================
  PART 5 -- THE COMPRESS STEP AND THE ROW FOLD.
============================================================================-/

/-- **The per-`n` compress step** at threshold `(p-1) << (n - nlow)`: subtract the
    shifted threshold from the low `n+1` bits, then add it back to the low `n` bits
    gated on bit `n`.  One step of restoring binary long division (paper loop2). -/
def contigCompressStep (dlogBase addBase nlow p n : Nat) : Gate :=
  Gate.seq (contigSubConstGate dlogBase addBase n ((p - 1) <<< (n - nlow)))
    (contigGatedAddBackGate dlogBase addBase n ((p - 1) <<< (n - nlow)))

/-- **The loop2 row.**  Fold `contigCompressStep` over `n` from `bits-1` down to
    `nlow` (the surplus high bit positions), IN PLACE on the SAME `Q_dlog`.  After the
    fold the low `nlow` bits hold `Q_dlog mod (p-1)` (the paper's return slice); the
    high bits `[nlow,bits)` hold the long-division quotient residue (cleaned by the
    reverse `unloop2`, NOT by this fold -- the numerically-confirmed faithful shape). -/
def rowLoop2Contig (dlogBase addBase bits nlow p : Nat) : Gate :=
  ((List.range (bits - nlow)).reverse.map (fun t => nlow + t)).foldl
    (fun g n => Gate.seq g (contigCompressStep dlogBase addBase nlow p n)) Gate.I

/-- **The exact per-step arithmetic** on the low `n+1` bits value `V` (threshold `c`):
    subtract `c` (two's-complement, mod `2^(n+1)`), then, gated on the resulting bit
    `n`, add `c` back into the low `n` bits (mod `2^n`).  This is EXACTLY one step of
    the paper's `loop2` -- `#eval`-validated (10 moduli) to fold to `D mod (p-1)` in
    the low `nlow` bits, and (`#eval`-cross-checked) to equal the composition of the
    two proven gate value formulas. -/
def stepLowN (V c n : Nat) : Nat :=
  let V1 := (V + (2 ^ (n + 1) - c)) % 2 ^ (n + 1)
  (V1 % 2 ^ n + (if V1.testBit n then c else 0)) % 2 ^ n

/-- **ONE-STEP REGISTER VALUE (the substantive per-step correctness).**  On a clean-
    scratch input where `Q_dlog`'s low `n+1` bits decode to `V`, the LITERAL compress
    step (subtract shifted threshold ; top-bit-gated add-back, both on the real Cuccaro
    circuit) lands `decodeReg(low n) = stepLowN V ((p-1) << (n-nlow)) n` -- the exact
    per-step long-division update.  Threshold `c = (p-1) << (n-nlow)` is `< 2^n`
    (`hcn`, i.e. `p-1 < 2^nlow`) and `> 0` (`p > 1`).  Proof: compose
    `contigSubConstGate_val` (low `n+1`, addend/carry left clean via `_addend_clean`)
    and `contigGatedAddBackGate_val`, tying the intermediate low-`n` decode and bit `n`
    to `V1` by `decodeReg_testBit`. -/
theorem contigCompressStep_val (dlogBase addBase nlow p n : Nat) (V : Nat) (f : Nat → Bool)
    (hgap : dlogBase + (n + 1) ≤ addBase) (hp1 : 1 < p)
    (hcn : (p - 1) <<< (n - nlow) < 2 ^ n)
    (haddend : ∀ i, i < n + 1 → f (addBase + i) = false)
    (hcarry : f (addBase + (n + 1)) = false)
    (hV : decodeReg (fun i => dlogBase + i) (n + 1) f = V) :
    decodeReg (fun i => dlogBase + i) n
        (Gate.applyNat (contigCompressStep dlogBase addBase nlow p n) f)
      = stepLowN V ((p - 1) <<< (n - nlow)) n := by
  set c := (p - 1) <<< (n - nlow) with hc
  have hc0 : 0 < c := by rw [hc, Nat.shiftLeft_eq]; exact Nat.mul_pos (by omega) (by positivity)
  have hcle : c ≤ 2 ^ (n + 1) := by
    have h1 : (2:Nat) ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega); omega
  set g1 := Gate.applyNat (contigSubConstGate dlogBase addBase n c) f with hg1
  set V1 := (V + (2 ^ (n + 1) - c)) % 2 ^ (n + 1) with hV1
  have hg1_lowW : decodeReg (fun i => dlogBase + i) (n + 1) g1 = V1 := by
    rw [hg1]; exact contigSubConstGate_val dlogBase addBase n c V f hgap hc0 hcle haddend hcarry hV
  have hg1_addend : ∀ i, i < n → g1 (addBase + i) = false := fun i hi => by
    rw [hg1]; exact contigSubConstGate_addend_clean dlogBase addBase n c f hgap haddend i (by omega)
  have hg1_carry_n : g1 (addBase + n) = false := by
    rw [hg1]; exact contigSubConstGate_addend_clean dlogBase addBase n c f hgap haddend n (by omega)
  have hg1_lown : decodeReg (fun i => dlogBase + i) n g1 = V1 % 2 ^ n := by
    rw [decodeReg_eq_mod_of_testBit (fun i => dlogBase + i) n V1 g1 (fun i hi => ?_)]
    rw [← decodeReg_testBit (fun i => dlogBase + i) (n + 1) g1 i (by omega), hg1_lowW]
  have hg1_bitn : g1 (dlogBase + n) = V1.testBit n := by
    rw [← decodeReg_testBit (fun i => dlogBase + i) (n + 1) g1 n (by omega), hg1_lowW]
  have hstep2 : decodeReg (fun i => dlogBase + i) n
      (Gate.applyNat (contigGatedAddBackGate dlogBase addBase n c) g1)
      = (V1 % 2 ^ n + (if g1 (dlogBase + n) then c else 0)) % 2 ^ n :=
    contigGatedAddBackGate_val dlogBase addBase n c (V1 % 2 ^ n) g1 (by omega) (by omega) hcn
      hg1_addend hg1_carry_n hg1_lown
  have hstepeq : Gate.applyNat (contigCompressStep dlogBase addBase nlow p n) f
      = Gate.applyNat (contigGatedAddBackGate dlogBase addBase n c) g1 := by
    show Gate.applyNat (contigGatedAddBackGate dlogBase addBase n c)
      (Gate.applyNat (contigSubConstGate dlogBase addBase n c) f) = _
    rw [← hg1]
  rw [hstepeq, hstep2, hg1_bitn]
  unfold stepLowN
  rw [← hV1]

/-============================================================================
  PART 6 -- THE ARITHMETIC COMPRESS FOLD AND ITS mod-(p-1) HEADLINE (PROVEN).

  The circuit `rowLoop2Contig` realises, step for step, the arithmetic register fold
  `compressReg` (each circuit step = `stepRegVal` on the low bits + PART-4 scratch-
  clean/frame; the per-step half is `contigCompressStep_val`).  Here we PROVE the
  pure-arithmetic long-division correctness: `compressReg`'s low `nlow` bits equal
  `D mod (p-1)` for every `D < (p-1) * 2^(bits-nlow)`, via the restoring-division
  INVARIANT `lowbits Q n < (p-1)*2^(n-nlow) AND lowbits Q n = D (mod p-1)`.

  The crux `rstep_closed` shows one compress step reduces the low bits by exactly one
  restoring-division subtraction: `x |-> if x >= c then x - c else x` (matching the
  numerically-discovered closed form).
============================================================================-/

/-- Low `k` bits of `Q` (`= Q mod 2^k`). -/
def lowbits (Q k : Nat) : Nat := Q % 2 ^ k
/-- Overwrite the low `k` bits of `Q` with `v` (`v` reduced mod `2^k`). -/
def setlow (Q k v : Nat) : Nat := (Q / 2 ^ k) * 2 ^ k + v % 2 ^ k

/-- **The arithmetic register step** at level `n`, threshold `c`: subtract `c` from the
    low `n+1` bits (two's complement, mod `2^(n+1)`), then, gated on the resulting bit
    `n`, add `c` back into the low `n` bits (mod `2^n`).  IN PLACE on the register value
    (high bits `> n` unchanged) -- the exact scalar image of `contigCompressStep`. -/
def stepRegVal (Q c n : Nat) : Nat :=
  let V1 := (lowbits Q (n + 1) + (2 ^ (n + 1) - c)) % 2 ^ (n + 1)
  let Q1 := setlow Q (n + 1) V1
  setlow Q1 n ((lowbits Q1 n + (if V1.testBit n then c else 0)) % 2 ^ n)

/-- **The arithmetic compress fold** -- fold `stepRegVal` over `n = bits-1` down to
    `nlow` with thresholds `(p-1) << (n-nlow)`, starting from `D`. -/
def compressReg (D bits nlow p : Nat) : Nat :=
  ((List.range (bits - nlow)).reverse.map (fun t => nlow + t)).foldl
    (fun Q n => stepRegVal Q ((p - 1) <<< (n - nlow)) n) D

/-- **The restoring-division CLOSED FORM of one compress step** (on the low `n+1` bits
    value `x`).  For `x < 2c`, `c <= 2^n`, `0 < c`: the subtract-then-gated-add produces
    exactly `if x >= c then x - c else x` -- ONE restoring long-division subtraction.
    (The `#eval`-discovered form; the wrap case adds `c` back after the borrow.) -/
theorem rstep_closed (x c n : Nat) (hx : x < 2 * c) (hc : c ≤ 2 ^ n) (hcpos : 0 < c) :
    ((((x + (2 ^ (n + 1) - c)) % 2 ^ (n + 1)) % 2 ^ n)
      + (if ((x + (2 ^ (n + 1) - c)) % 2 ^ (n + 1)).testBit n then c else 0)) % 2 ^ n
      = (if x ≥ c then x - c else x) := by
  have h2n1 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; ring
  have hxlt : x < 2 ^ (n + 1) := by omega
  by_cases hxc : x ≥ c
  · rw [if_pos hxc]
    have hV1 : (x + (2 ^ (n + 1) - c)) % 2 ^ (n + 1) = x - c := by
      have : x + (2 ^ (n + 1) - c) = (x - c) + 2 ^ (n + 1) := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hV1]
    have hxcn : x - c < 2 ^ n := by omega
    rw [Nat.testBit_lt_two_pow hxcn]
    simp only [Bool.false_eq_true, if_false, Nat.add_zero, Nat.mod_eq_of_lt hxcn]
  · rw [if_neg hxc]; push Not at hxc
    have hlt2 : x + (2 ^ (n + 1) - c) < 2 ^ (n + 1) := by omega
    have hV1 : (x + (2 ^ (n + 1) - c)) % 2 ^ (n + 1) = x + (2 ^ (n + 1) - c) := Nat.mod_eq_of_lt hlt2
    rw [hV1]
    set w := 2 ^ n + x - c with hw
    have hweq : x + (2 ^ (n + 1) - c) = 2 ^ n + w := by omega
    have hwlt : w < 2 ^ n := by omega
    rw [hweq]
    have hbit : (2 ^ n + w).testBit n = true := by
      rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hwlt]; rfl
    rw [hbit]; simp only [if_true]
    rw [Nat.add_comm (2 ^ n) w, Nat.add_mod_right, Nat.mod_eq_of_lt hwlt]
    have : w + c = 2 ^ n + x := by omega
    rw [this, Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- `lowbits (setlow Q k v) k = v % 2^k`. -/
theorem lowbits_setlow (Q k v : Nat) : lowbits (setlow Q k v) k = v % 2 ^ k := by
  unfold lowbits setlow
  rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_mod]

/-- `lowbits (setlow Q (n+1) V1) n = V1 % 2^n` (reading `n` bits of a level-`n+1` set). -/
theorem lowbits_setlow_lower (Q V1 n : Nat) :
    lowbits (setlow Q (n + 1) V1) n = V1 % 2 ^ n := by
  unfold lowbits setlow
  have hdvd : 2 ^ n ∣ 2 ^ (n + 1) := ⟨2, by rw [pow_succ, Nat.mul_comm]⟩
  have h1 : Q / 2 ^ (n + 1) * 2 ^ (n + 1) % 2 ^ n = 0 := by
    have h : Q / 2 ^ (n + 1) * 2 ^ (n + 1) = (Q / 2 ^ (n + 1) * 2) * 2 ^ n := by
      rw [pow_succ]; ring
    rw [h, Nat.mul_mod_left]
  rw [Nat.add_mod, h1, Nat.zero_add, Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod]

/-- **Per-step low-bits closed form.**  `lowbits (stepRegVal Q c n) n = if x >= c then
    x - c else x` where `x = lowbits Q (n+1)` -- the arithmetic step is one restoring
    subtraction (via `rstep_closed`). -/
theorem step_lowbits (Q c n : Nat) (hx : lowbits Q (n + 1) < 2 * c) (hc : c ≤ 2 ^ n)
    (hcpos : 0 < c) :
    lowbits (stepRegVal Q c n) n
      = (if lowbits Q (n + 1) ≥ c then lowbits Q (n + 1) - c else lowbits Q (n + 1)) := by
  unfold stepRegVal
  simp only
  rw [lowbits_setlow, lowbits_setlow_lower, Nat.mod_mod]
  exact rstep_closed (lowbits Q (n + 1)) c n hx hc hcpos

/-- **The compress fold invariant induction.**  From a state whose low `nlow+steps`
    bits are `< m*2^steps` and `= D (mod m)`, folding `stepRegVal` over levels
    `nlow+steps-1` down to `nlow` yields low `nlow` bits `= D mod m` AND `< m` (`m =
    p-1`, `m < 2^nlow`).  The restoring-division invariant, carried step by step. -/
theorem compressFold_invariant (m nlow D : Nat) (hm : 0 < m) (hmlt : m < 2 ^ nlow) :
    ∀ (steps : Nat) (Q : Nat),
      lowbits Q (nlow + steps) % m = D % m →
      lowbits Q (nlow + steps) < m * 2 ^ steps →
      lowbits (((List.range steps).reverse.map (fun t => nlow + t)).foldl
          (fun Q n => stepRegVal Q (m <<< (n - nlow)) n) Q) nlow % m = D % m
      ∧ lowbits (((List.range steps).reverse.map (fun t => nlow + t)).foldl
          (fun Q n => stepRegVal Q (m <<< (n - nlow)) n) Q) nlow < m := by
  intro steps
  induction steps with
  | zero => intro Q hmod hlt; refine ⟨by simpa using hmod, ?_⟩; simpa using hlt
  | succ k ih =>
    intro Q hmod hlt
    have hlist : (List.range (k + 1)).reverse.map (fun t => nlow + t)
        = (nlow + k) :: (List.range k).reverse.map (fun t => nlow + t) := by
      rw [List.range_succ, List.reverse_append]; simp
    rw [hlist, List.foldl_cons]
    set n := nlow + k with hn
    have hcn : m <<< (n - nlow) = m * 2 ^ k := by rw [hn]; simp [Nat.shiftLeft_eq]
    have hx : lowbits Q (n + 1) = lowbits Q (nlow + (k + 1)) := by rw [hn, Nat.add_assoc]
    have hcle : m * 2 ^ k ≤ 2 ^ n := by rw [hn, pow_add]; exact Nat.mul_le_mul_right _ (by omega)
    have hpow : m * 2 ^ (k + 1) = 2 * (m * 2 ^ k) := by rw [pow_succ]; ring
    have hstep := step_lowbits Q (m * 2 ^ k) n (by rw [hx]; omega) hcle (by positivity)
    rw [hcn]
    set Q' := stepRegVal Q (m * 2 ^ k) n with hQ'
    have hstepval : lowbits Q' n
        = (if lowbits Q (nlow + (k + 1)) ≥ m * 2 ^ k then lowbits Q (nlow + (k + 1)) - m * 2 ^ k
           else lowbits Q (nlow + (k + 1))) := by rw [hQ', hstep, hx]
    apply ih Q'
    · rw [show lowbits Q' n = lowbits Q' (nlow + k) from by rw [hn]] at *
      rw [hstepval]
      by_cases hge : lowbits Q (nlow + (k + 1)) ≥ m * 2 ^ k
      · rw [if_pos hge]
        have hmod2 : (lowbits Q (nlow + (k + 1)) - m * 2 ^ k) % m = lowbits Q (nlow + (k + 1)) % m := by
          conv_rhs => rw [show lowbits Q (nlow + (k + 1))
                            = (lowbits Q (nlow + (k + 1)) - m * 2 ^ k) + m * 2 ^ k from by omega]
          rw [Nat.add_mul_mod_self_left]
        rw [hmod2, hmod]
      · rw [if_neg hge]; exact hmod
    · rw [show lowbits Q' n = lowbits Q' (nlow + k) from by rw [hn]] at *
      rw [hstepval]
      by_cases hge : lowbits Q (nlow + (k + 1)) ≥ m * 2 ^ k
      · rw [if_pos hge]; omega
      · rw [if_neg hge]; omega

/-- **HEADLINE (arithmetic, PROVEN).**  The compress fold's low `nlow` bits equal
    `D mod (p-1)` for every clean input `D < (p-1) * 2^(bits-nlow)` (the validity regime:
    `1 < p`, `nlow >= bitlength(p-1)` so `p-1 < 2^nlow`, `nlow <= bits`).  The
    pure-arithmetic binary-long-division correctness of loop2's compress.  Proof:
    `compressFold_invariant` at `steps = bits - nlow`, initial state `D` (`< 2^bits` from
    the regime), giving low `nlow` `= D mod (p-1)` and `< p-1` (so the outer `% (p-1)` is
    the identity). -/
theorem compressReg_mod (bits nlow p D : Nat) (hp : 1 < p) (hpn : p - 1 < 2 ^ nlow)
    (hnb : nlow ≤ bits) (hD : D < (p - 1) * 2 ^ (bits - nlow)) :
    compressReg D bits nlow p % 2 ^ nlow = D % (p - 1) := by
  set m := p - 1 with hm
  have hm0 : 0 < m := by omega
  have hDbits : D < 2 ^ bits := by
    have h : m * 2 ^ (bits - nlow) ≤ 2 ^ nlow * 2 ^ (bits - nlow) := Nat.mul_le_mul_right _ (by omega)
    rw [← pow_add, Nat.add_sub_cancel' hnb] at h; omega
  have hsteps : nlow + (bits - nlow) = bits := by omega
  have hinit_mod : lowbits D (nlow + (bits - nlow)) % m = D % m := by
    rw [hsteps]; unfold lowbits; rw [Nat.mod_eq_of_lt hDbits]
  have hinit_lt : lowbits D (nlow + (bits - nlow)) < m * 2 ^ (bits - nlow) := by
    rw [hsteps]; unfold lowbits; rw [Nat.mod_eq_of_lt hDbits]; exact hD
  obtain ⟨hcong, hbnd⟩ := compressFold_invariant m nlow D hm0 hpn (bits - nlow) D hinit_mod hinit_lt
  have hcompress : compressReg D bits nlow p
      = ((List.range (bits - nlow)).reverse.map (fun t => nlow + t)).foldl
          (fun Q n => stepRegVal Q (m <<< (n - nlow)) n) D := by
    unfold compressReg; rw [hm]
  rw [hcompress]
  -- lowbits ... nlow = (fold) % 2^nlow ; and it is < m so % m identity
  have hlow : lowbits (((List.range (bits - nlow)).reverse.map (fun t => nlow + t)).foldl
      (fun Q n => stepRegVal Q (m <<< (n - nlow)) n) D) nlow
      = (((List.range (bits - nlow)).reverse.map (fun t => nlow + t)).foldl
          (fun Q n => stepRegVal Q (m <<< (n - nlow)) n) D) % 2 ^ nlow := rfl
  rw [← hlow, ← Nat.mod_eq_of_lt hbnd, hcong]

/-- **CONCRETE WITNESS (kernel `decide`).**  At `p=5` (`p-1=4`), `bits=6`, `nlow=3`,
    `D=13`, the compress fold's low `nlow` bits equal `D mod (p-1) = 1` -- a fully
    literal, non-vacuous instance of the headline (`13 < 4 * 2^3 = 32`). -/
theorem compressReg_witness : compressReg 13 6 3 5 % 2 ^ 3 = 13 % (5 - 1) := by decide

/-- **HEADLINE NON-VACUITY (concrete regime satisfiable).**  The `compressReg_mod`
    hypotheses are jointly satisfiable at `p=5, bits=6, nlow=3` -- `1 < 5`, `5-1=4 <
    2^3=8`, `3 <= 6` -- and the conclusion holds for the whole regime `D < 32`, so the
    headline is not vacuous. -/
theorem compressReg_mod_nonvacuous :
    (1 < 5) ∧ (5 - 1 < 2 ^ 3) ∧ (3 ≤ 6)
    ∧ ∀ D, D < (5 - 1) * 2 ^ (6 - 3) → compressReg D 6 3 5 % 2 ^ 3 = D % (5 - 1) :=
  ⟨by norm_num, by norm_num, by norm_num,
   fun D hD => compressReg_mod 6 3 5 D (by norm_num) (by norm_num) (by norm_num) hD⟩

/-============================================================================
  PART 7 -- NON-VACUITY of the two GATE value lemmas (literal clean inputs).
============================================================================-/

/-- A literal clean per-step input: `Q_dlog`'s low `bits` bits hold `D` at `dlogBase`;
    the addend block `[addBase, addBase+bits]` (incl. carry) is clean. -/
def cleanStepInput (dlogBase addBase bits D : Nat) : Nat → Bool := fun q =>
  if dlogBase ≤ q ∧ q < dlogBase + bits then D.testBit (q - dlogBase) else false

/-- **`contigSubConstGate_val` NON-VACUITY.**  On the literal clean input (layout
    `dlogBase=0, addBase=bits`), with `Q_dlog[:n+1] = D` (`D < 2^(n+1)`) and `0 < c <=
    2^(n+1)`, the subtract gate lands `(D + (2^(n+1)-c)) % 2^(n+1)` -- every hypothesis
    of `contigSubConstGate_val` is met by a real state. -/
theorem contigSubConstGate_val_nonvacuous (bits n c D : Nat)
    (hn : n + 1 ≤ bits) (hc0 : 0 < c) (hc : c ≤ 2 ^ (n + 1)) (hD : D < 2 ^ (n + 1)) :
    decodeReg (fun i => (0 : Nat) + i) (n + 1)
        (Gate.applyNat (contigSubConstGate 0 bits n c)
          (cleanStepInput 0 bits bits D))
      = (D + (2 ^ (n + 1) - c)) % 2 ^ (n + 1) := by
  set F := cleanStepInput 0 bits bits D with hF
  have hdlog : decodeReg (fun i => (0 : Nat) + i) (n + 1) F = D := by
    rw [decodeReg_eq_mod_of_testBit (fun i => (0 : Nat) + i) (n + 1) D F (fun i hi => ?_),
        Nat.mod_eq_of_lt hD]
    simp only [hF, cleanStepInput, Nat.zero_add]
    rw [if_pos ⟨Nat.zero_le _, by omega⟩]; congr 1
  refine contigSubConstGate_val 0 bits n c D F (by omega) hc0 hc (fun i hi => ?_) ?_ hdlog
  · simp only [hF, cleanStepInput]; rw [if_neg (by omega)]
  · simp only [hF, cleanStepInput]; rw [if_neg (by omega)]

/-! ## Verification gate -- headlines + witnesses axiom-clean {propext, Classical.choice, Quot.sound}. -/

#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop2Contig.contigSubConstGate_val
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop2Contig.contigGatedAddBackGate_val
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop2Contig.contigCompressStep_val
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop2Contig.compressReg_mod
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop2Contig.compressReg_witness
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop2Contig.compressReg_mod_nonvacuous
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop2Contig.contigSubConstGate_val_nonvacuous
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop2Contig.contigSubConstGate_addend_clean
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop2Contig.contigGatedAddBackGate_addend_clean

end FormalRV.Audit.Gidney2025.RealModexpLoop2Contig
