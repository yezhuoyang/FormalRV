/-
  FormalRV.Descent.PPMSuccess
  ───────────────────────────
  **THE SUCCESS PROBABILITY *OF THE `PPMProg`*.**

  `ExactShorPPM.exactShorPPM_wf_exact_conj_bound` is a CONJUNCTION: two conjuncts about a
  `PPMProg` and one about a SQIR matrix, joined by nothing but a shared syntactic rotation list.
  This module replaces the conjunction by a DERIVATION whose subject is the program's own Born
  functional.

  ## §0 What is proved, and what is assumed

  PROVED here UNCONDITIONALLY (§1–§5, §9's coherence facts); §6–§8 are proved under the ONE named
  hypothesis of §6 and say so in their binder lists:

  * §1  `sumSlots_add`, `sumSlots_update_out`, `sumSlots_comm` — the branch sum is additive and
        FUBINI holds for two disjoint slot windows.  `PPMBorn` has `sumSlots_split` (nesting the
        LATER window inside the EARLIER one); the derivation needs the other nesting, because
        `PPMBorn.exactShorPPM_phase_marginal` marginalises the CASCADE slots for FIXED sweep
        outcomes.
  * §2  `sweepReadLSB` / `ppmReadout` — the program's own classical phase readout, assembled from
        the outcome slots the sweep binds, and `sumSlots_sweepReadLSB`: summing a functional of the
        readout over the `2^m` sweep branches IS summing it over the `2^m` outcomes.
  * §3  `phaseMarg` and **`nrm2_sweep_mulVec`** — the squared norm the sweep's branch operator
        leaves is EXACTLY the Born marginal of the input on the low `m` wires at that branch's own
        readout.  (Proved from `MeasureStage.measurePhasePPM_denote_basis_exact`; the branch
        bijection is XOR by the readout.)
  * §4  `ppmAcceptWeight` / `ppmSuccessProb` — **the success functional of the `PPMProg`**, built
        from `PPMBorn.bornWeightPPM` alone: every branch's Born weight, scored by `r_found` at
        that branch's own readout, over the total Born weight.
  * §5  **`ppmAcceptWeight_eq`** — the whole adaptive cascade marginalises away: the accepting
        weight is `stateFactor · Σ_x r_found x · (|scalar|² · phaseMarg x (ideal QPE state))`.
        Nothing of the compiled program survives on the right.  This is G1 ∘ §1 ∘ §2 ∘ §3.
  * §6  `ppmSuccessProb_eq_probSuccessOfOp` — under the ONE named hypothesis of §6, the program's
        success probability IS `WholeProgramExact.probSuccessOfOp` of the verified program.
  * §7  **`ppmSuccessProb_ge_kappa`** — the target: the success probability of `exactShorPPM`,
        computed from its own branch operators, is `≥ κ/(log₂N)⁴`, with no error term.  Its
        conclusion mentions NO `shorProgramOp` and NO conjunction.
  * §8  `realOracle_ppmSuccess_at_15` — the witness, at the REAL modular multiplier
        (`RealOracleInstance.realOracleGate 7 5 15 2 8`, width 31, 1459 gates, 400 Toffoli), odd
        `N = 15`, 39 wires.  NOT the `demoOracle15` toy.

  ASSUMED, as ONE explicitly named `Prop` (§6):

  * `PhaseMarginalBridge` — that the compiled program's phase-register Born marginal at outcome
    `x` equals the verified SQIR program's `prob_partial_meas` at `x`.  **This is a NAMED GAP, not
    a lemma.**  It is exactly the union of the four things that did NOT close upstream:
      (b1) `RealOracleInstance.StageTwoIsQPEOracleStage` — the `PPMProg` applies the multiplier as
           ONE UNCONTROLLED `applyMat n g`, while `WholeProgramExact.shorOracleStage` applies
           `controlled_powers` of `k+1` DIFFERENT members each controlled on its own phase wire.
           `RealOracleInstance` §6 proves the two sides have opposite structural character;
           closing it needs `CtrlElim.ctrlAnc` ↔ SQIR `control`, which holds only on the
           ancilla-zero sector.
      (b2) the H layer: `hLayerMat n (k+1)` is built from the UNNORMALISED `hadSum = Z_q + X_q`,
           versus `uc_eval (npar_H (k+1))`.
      (b3) the input: the `PPMProg` is stated for an ARBITRARY `ψ`, the SQIR bound for
           `Shor_initial_state`.
      (b4) `WidthTransport.bitRevResidual` — `bitRevResidual_ne_one` proves it is not the
           identity, so it cannot be silently dropped.
    The QFT stage is deliberately NOT on that list, and that is the one place where G2 pays: the
    bound's width-`(k+1)` measurement-basis stage IS the PPM program's own full-width
    `denoteSeq (realWidth k bits) (exactIQFTRots (k+1))` (times the residual), by
    `WidthTransport.shorProgramOp_stage_full_width`, recorded here at the Shor parameters as
    `boundOp_full_width`.  ⚠ `boundOp_full_width` is a pure INSTANTIATION of that theorem — its new
    mathematical content is zero; it is here so that the QFT factor's settled status is checkable
    rather than asserted in prose.  The bridge of §6 still quantifies over the whole operator, so
    (b1)–(b4) are what it is really assuming.

  ## §0.0 THE VACUITY RISK, NAMED

  `PhaseMarginalBridge` is a HYPOTHESIS.  **It is not proved satisfiable at any parameters here.**
  If it is false for the real Shor objects — which it will be until (b1)–(b4) are settled, and
  which is a live possibility since (b1) is a genuine structural mismatch — then §7 is a vacuous
  implication.  What IS checked is coherence: `phaseMarg_total` proves the left-hand sides are the
  entries of a marginal distribution over the SAME `2^(k+1)` outcome set that
  `prob_partial_meas` scores, and `ppmSuccessProb_le_one`/`_nonneg` prove the derived quantity is
  a genuine probability.  Coherence is not satisfiability, and this file does not claim it is.

  ## §0.1 The readout convention, stated because it is a CHOICE

  The sweep measures phase wire `i` into outcome slot `s + i` (`MeasureStage.sweepWires`).  The
  integer read off is assembled MSB-FIRST — wire `0` carries the most significant digit — which is
  the convention `WholeProgramExact.shorOracleStage` imposes by feeding wire `i` the family member
  `revIndex m i = m − 1 − i`.  `ppmReadout` is that assembly, written as
  `bitReverseVal m ∘ sweepReadLSB`, i.e. the endianness is EXPLICIT in the definition rather than
  hidden in a bridge.  With the opposite convention every statement below would be about
  `r_found (bitReverseVal m x)`, which is NOT the same predicate (`r_found` is a continued-fraction
  test on `o/2^m`, and it is not bit-reversal invariant).

  ## §0.2 The price that is NOT paid

  Nothing here makes the deep rotations free.  `ExactShorPPM.exactShorPPM_magic_is_not_all_T`
  stands: the cascade consumes magic states at rotation depth `≥ 4`, which are NOT `T` states, and
  a Born layer prices no magic.  The `N = 15` witness's PPM state space is
  `2 ^ ampsWidth 39 (ancAmpsN …)` — the `exponent 8659` notice in the build log is the honest cost
  of the real multiplier's 8620 teleportation ancillas.

  No `sorry`, no `axiom`, no `native_decide`, no `admit`.  Every theorem is `#verify_clean`-gated.
-/
import FormalRV.Descent.PPMBorn
import FormalRV.Descent.WidthTransport
import FormalRV.Descent.RealOracleInstance
import FormalRV.Shor.ApproxTransfer
import FormalRV.Verifier.ProofGate

set_option maxHeartbeats 1600000
set_option maxRecDepth 400000

namespace FormalRV.Descent.PPMSuccess

open FormalRV.Framework
open FormalRV.PauliRotation
open FormalRV.BQAlgo
open FormalRV.PPM.Prog
open FormalRV.Descent.PPMBorn
open FormalRV.Descent.ExactShorPPM
open FormalRV.Descent.LowerRotN
open FormalRV.Descent.RotN (denoteSeq)
open FormalRV.Descent.ExactQFTInPPM
open FormalRV.Descent.Dictionary (revPerm)

/-! ## §1. TWO MISSING `sumSlots` LEMMAS — additivity and FUBINI.

`PPMBorn.sumSlots_split` nests the LATER window inside the earlier one.  The derivation needs the
other nesting: `PPMBorn.exactShorPPM_phase_marginal` marginalises the CASCADE slots `[0, C)` while
the sweep slots `[C, C+m)` stay free, so the sweep sum has to sit OUTSIDE.  Exchanging the two
needs a genuine Fubini, and that needs to move a `Function.update` at a slot outside the window
past the sum. -/

theorem sumSlots_add (F G : (Nat → Bool) → ℝ) :
    ∀ (k c : Nat) (ω : Nat → Bool),
      sumSlots (fun ω' => F ω' + G ω') k c ω = sumSlots F k c ω + sumSlots G k c ω := by
  intro k
  induction k with
  | zero => intro c ω; rfl
  | succ k ih => intro c ω; rw [sumSlots_succ, ih, ih, sumSlots_succ, sumSlots_succ]; ring

theorem sumSlots_le (F G : (Nat → Bool) → ℝ) (h : ∀ ω', F ω' ≤ G ω') :
    ∀ (k c : Nat) (ω : Nat → Bool), sumSlots F k c ω ≤ sumSlots G k c ω := by
  intro k
  induction k with
  | zero => intro c ω; exact h ω
  | succ k ih =>
      intro c ω
      rw [sumSlots_succ, sumSlots_succ]
      exact add_le_add (ih (c + 1) _) (ih (c + 1) _)

/-- **An update at a slot OUTSIDE the window commutes with the branch sum.**  The sum only ever
updates slots inside `[c, c+k)`, so an update at `p` outside it can be pushed through. -/
theorem sumSlots_update_out (H : (Nat → Bool) → ℝ) (p : Nat) (b : Bool) :
    ∀ (k c : Nat) (ω : Nat → Bool), (p < c ∨ c + k ≤ p) →
      sumSlots H k c (Function.update ω p b)
        = sumSlots (fun ω' => H (Function.update ω' p b)) k c ω := by
  intro k
  induction k with
  | zero => intro c ω _; rfl
  | succ k ih =>
      intro c ω hp
      have hne : p ≠ c := by rcases hp with h | h <;> omega
      have hp' : p < c + 1 ∨ (c + 1) + k ≤ p := by rcases hp with h | h; · exact Or.inl (by omega)
                                                   · exact Or.inr (by omega)
      have key : ∀ b' : Bool,
          sumSlots H k (c + 1) (Function.update (Function.update ω p b) c b')
            = sumSlots (fun ω' => H (Function.update ω' p b)) k (c + 1)
                (Function.update ω c b') := by
        intro b'
        rw [Function.update_comm hne b b' ω]
        exact ih (c + 1) (Function.update ω c b') hp'
      rw [sumSlots_succ, key false, key true, sumSlots_succ]

/-- **★ FUBINI FOR TWO DISJOINT SLOT WINDOWS.**  If the window `[c₁, c₁+k₁)` sits entirely below
`c₂`, the two branch sums may be exchanged. -/
theorem sumSlots_comm (F : (Nat → Bool) → ℝ) (k₂ c₂ : Nat) :
    ∀ (k₁ c₁ : Nat) (ω : Nat → Bool), c₁ + k₁ ≤ c₂ →
      sumSlots (fun ω' => sumSlots F k₂ c₂ ω') k₁ c₁ ω
        = sumSlots (fun ω' => sumSlots F k₁ c₁ ω') k₂ c₂ ω := by
  intro k₁
  induction k₁ with
  | zero => intro c₁ ω _; rfl
  | succ k₁ ih =>
      intro c₁ ω hle
      rw [sumSlots_succ,
        ih (c₁ + 1) (Function.update ω c₁ false) (by omega),
        ih (c₁ + 1) (Function.update ω c₁ true) (by omega),
        sumSlots_update_out (fun ω' => sumSlots F k₁ (c₁ + 1) ω') c₁ false k₂ c₂ ω
          (Or.inl (by omega)),
        sumSlots_update_out (fun ω' => sumSlots F k₁ (c₁ + 1) ω') c₁ true k₂ c₂ ω
          (Or.inl (by omega)),
        ← sumSlots_add]
      refine sumSlots_funext (fun ω' => ?_) k₂ c₂ ω
      rw [sumSlots_succ]

/-! ## §2. THE PROGRAM'S OWN CLASSICAL PHASE READOUT.

`Prims.measurePhasePPM a s m` binds the `m` outcome slots `s … s+m−1`, slot `s+i` carrying the
measurement of phase wire `i` (`MeasureStage.measurePhasePPM_denote_basis_exact`).  `sweepReadLSB`
assembles those slots with wire `i` at weight `2^i`; `ppmReadout` is the MSB-first assembly the
QPE convention actually calls for — see §0.1. -/

/-- Slot `s+i` read as bit `i` (wire `i` at weight `2^i`). -/
def sweepReadLSB (ω : Nat → Bool) (s : Nat) : Nat → Nat
  | 0     => 0
  | m + 1 => (if ω s then 1 else 0) + 2 * sweepReadLSB ω (s + 1) m

theorem sweepReadLSB_zero (ω : Nat → Bool) (s : Nat) : sweepReadLSB ω s 0 = 0 := rfl

theorem sweepReadLSB_succ (ω : Nat → Bool) (s m : Nat) :
    sweepReadLSB ω s (m + 1) = (if ω s then 1 else 0) + 2 * sweepReadLSB ω (s + 1) m := rfl

theorem sweepReadLSB_lt (ω : Nat → Bool) : ∀ (m s : Nat), sweepReadLSB ω s m < 2 ^ m := by
  intro m
  induction m with
  | zero => intro s; exact Nat.lt_of_lt_of_le Nat.zero_lt_one (le_of_eq (pow_zero 2).symm)
  | succ m ih =>
      intro s
      have h := ih (s + 1)
      have hc : (if ω s then 1 else 0) ≤ 1 := by
        by_cases hbs : ω s = true
        · rw [if_pos hbs]
        · rw [if_neg hbs]; exact Nat.zero_le 1
      rw [sweepReadLSB_succ, pow_succ]
      omega

theorem sweepReadLSB_testBit (ω : Nat → Bool) :
    ∀ (m s b : Nat), b < m → (sweepReadLSB ω s m).testBit b = ω (s + b) := by
  intro m
  induction m with
  | zero => intro s b hb; exact absurd hb (Nat.not_lt_zero b)
  | succ m ih =>
      intro s b hb
      rw [sweepReadLSB_succ]
      cases b with
      | zero =>
          rw [Nat.testBit_zero]
          show decide (((if ω s then 1 else 0) + 2 * sweepReadLSB ω (s + 1) m) % 2 = 1) = ω s
          by_cases hbs : ω s = true
          · rw [if_pos hbs, hbs]
            exact decide_eq_true (by omega)
          · have hbf : ω s = false := by
              cases hh : ω s
              · rfl
              · exact absurd hh hbs
            rw [if_neg hbs, hbf]
            exact decide_eq_false (by omega)
      | succ b =>
          rw [Nat.testBit_succ,
            show ((if ω s then 1 else 0) + 2 * sweepReadLSB ω (s + 1) m) / 2
                = sweepReadLSB ω (s + 1) m from by
              by_cases hbs : ω s = true
              · rw [if_pos hbs]; omega
              · rw [if_neg hbs]; omega,
            ih (s + 1) b (by omega), show s + 1 + b = s + (b + 1) from by omega]

/-- **The MSB-first readout — the program's classical phase outcome.**  See §0.1: wire `0` is the
most significant digit, matching `WholeProgramExact.shorOracleStage`'s `revIndex m i = m − 1 − i`. -/
def ppmReadout (ω : Nat → Bool) (s m : Nat) : Nat :=
  bitReverseVal m (sweepReadLSB ω s m)

theorem ppmReadout_lt (ω : Nat → Bool) (s m : Nat) : ppmReadout ω s m < 2 ^ m :=
  bitReverseVal_lt m _

/-- **The convention, made checkable.**  Bit `b` of the readout is the outcome of the wire at
position `m−1−b`: wire `0` lands in the top bit. -/
theorem ppmReadout_testBit (ω : Nat → Bool) (s m b : Nat) (hb : b < m) :
    (ppmReadout ω s m).testBit b = ω (s + (m - 1 - b)) := by
  rw [ppmReadout, bitReverseVal_testBit m _ b hb,
    sweepReadLSB_testBit ω m s (m - 1 - b) (by omega)]

-- the readout is a genuine `m`-bit integer, MSB-first: slot `s` is the top bit
#guard ppmReadout (fun i => decide (i = 0)) 0 3 == 4
#guard ppmReadout (fun i => decide (i = 2)) 0 3 == 1
#guard ppmReadout (fun _ => true) 0 3 == 7
#guard ppmReadout (fun _ => false) 0 3 == 0
-- the `2^3` outcome streams give the `2^3` LSB readouts EXACTLY ONCE — `sumSlots_sweepReadLSB`
-- spot-checked, and the MSB assembly is the repo's own `bitReverseVal 3` table
-- (`DictionaryLeg.lean:89`), not an ad-hoc permutation
#guard (List.range 8).map (fun v => sweepReadLSB (fun i => Nat.testBit v i) 0 3)
        == [0, 1, 2, 3, 4, 5, 6, 7]
#guard (List.range 8).map (fun v => ppmReadout (fun i => Nat.testBit v i) 0 3)
        == [0, 4, 2, 6, 1, 5, 3, 7]
-- NEGATIVE CONTROL: the LSB assembly is a DIFFERENT number, so the convention is not vacuous
#guard sweepReadLSB (fun i => decide (i = 0)) 0 3 == 1
#guard ¬ (sweepReadLSB (fun i => decide (i = 0)) 0 3 == ppmReadout (fun i => decide (i = 0)) 0 3)
-- NEGATIVE CONTROL: the two assemblies are not the same function
#guard ¬ ((List.range 8).map (fun v => ppmReadout (fun i => Nat.testBit v i) 0 3)
        == (List.range 8).map (fun v => sweepReadLSB (fun i => Nat.testBit v i) 0 3))

private theorem sum_range_two_mul (F : Nat → ℝ) :
    ∀ n : Nat, ∑ y ∈ Finset.range (2 * n), F y
      = ∑ x ∈ Finset.range n, (F (2 * x) + F (2 * x + 1)) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ← ih,
        show 2 * (n + 1) = (2 * n + 1) + 1 from by omega,
        Finset.sum_range_succ, Finset.sum_range_succ]
      ring

/-- **★★ SUMMING OVER THE SWEEP'S BRANCHES IS SUMMING OVER THE OUTCOMES.**  A functional of the
readout alone, summed over all `2^m` settings of the sweep's outcome slots, is its sum over
`Finset.range (2^m)`.  This is what turns a branch sum into a probability sum. -/
theorem sumSlots_sweepReadLSB :
    ∀ (m : Nat) (F : Nat → ℝ) (s : Nat) (ω : Nat → Bool),
      sumSlots (fun ω' => F (sweepReadLSB ω' s m)) m s ω
        = ∑ x ∈ Finset.range (2 ^ m), F x := by
  intro m
  induction m with
  | zero => intro F s ω; simp [sumSlots_zero, sweepReadLSB_zero]
  | succ m ih =>
      intro F s ω
      have peel : ∀ b : Bool,
          sumSlots (fun ω' => F (sweepReadLSB ω' s (m + 1))) m (s + 1) (Function.update ω s b)
            = ∑ x ∈ Finset.range (2 ^ m), F ((if b then 1 else 0) + 2 * x) := by
        intro b
        rw [sumSlots_congr _ (fun ω' => (fun y => F ((if b then 1 else 0) + 2 * y))
              (sweepReadLSB ω' (s + 1) m)) m (s + 1) (Function.update ω s b) ?_]
        · exact ih (fun y => F ((if b then 1 else 0) + 2 * y)) (s + 1) (Function.update ω s b)
        · intro ω' hlo _
          have hs : ω' s = b := by
            rw [hlo s (by omega), Function.update_self]
          rw [sweepReadLSB_succ, hs]
      rw [sumSlots_succ, peel false, peel true, pow_succ,
        show 2 ^ m * 2 = 2 * 2 ^ m from by ring, sum_range_two_mul]
      simp only [Bool.false_eq_true, if_false, if_true, Nat.zero_add]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [show 1 + 2 * x = 2 * x + 1 from by omega]

/-! ## §3. THE SWEEP'S BRANCH OPERATOR IS THE BORN MARGINAL ON THE LOW WIRES. -/

/-- The Born marginal of `v` on the low `m` wires at value `w` (LSB frame: wire `i` is index bit
`i`, which is the `tensorHigh` convention the whole PPM lowering uses). -/
noncomputable def phaseMarg {d : Nat} (m w : Nat) (v : Fin (2 ^ d) → ℂ) : ℝ :=
  ∑ j : Fin (2 ^ d), (if (j : Nat) % 2 ^ m = w then Complex.normSq (v j) else 0)

theorem phaseMarg_nonneg {d : Nat} (m w : Nat) (v : Fin (2 ^ d) → ℂ) : 0 ≤ phaseMarg m w v :=
  Finset.sum_nonneg (fun j _ => by
    by_cases h : (j : Nat) % 2 ^ m = w
    · rw [if_pos h]; exact Complex.normSq_nonneg _
    · rw [if_neg h])

/-- **`phaseMarg` IS a distribution over the `2^m` phase outcomes.**  The `2^m` marginals partition
the register: they sum to the whole squared norm.  So the two sides of §6's named bridge are
corresponding entries of two normalised marginal distributions on the same finite outcome set —
not two unrelated numbers. -/
theorem phaseMarg_total (d m : Nat) (v : Fin (2 ^ d) → ℂ) :
    ∑ x ∈ Finset.range (2 ^ m), phaseMarg m x v = nrm2 v := by
  unfold phaseMarg nrm2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_ite_eq (Finset.range (2 ^ m)) ((j : Nat) % 2 ^ m)
      (fun _ => Complex.normSq (v j)),
    if_pos (Finset.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos m)))]

private theorem mod_two_pow_eq_iff (m x w : Nat) (hw : w < 2 ^ m) :
    x % 2 ^ m = w ↔ ∀ b, b < m → x.testBit b = w.testBit b := by
  constructor
  · intro h b hb
    have hx : (x % 2 ^ m).testBit b = w.testBit b := by rw [h]
    rw [Nat.testBit_mod_two_pow] at hx
    simpa [hb] using hx
  · intro h
    refine Nat.eq_of_testBit_eq (fun b => ?_)
    rw [Nat.testBit_mod_two_pow]
    by_cases hb : b < m
    · simp only [hb, decide_true, Bool.true_and]
      exact h b hb
    · have hw0 : w.testBit b = false :=
        Nat.testBit_lt_two_pow
          (lt_of_lt_of_le hw (Nat.pow_le_pow_right (by norm_num) (by omega)))
      simp only [hb, decide_false, Bool.false_and, hw0]

private theorem sweepSel_iff (ω : Nat → Bool) (s : Nat) (bits : Nat → Bool) :
    ∀ m, MeasureStage.sweepSel ω s bits m = true ↔ ∀ i, i < m → ω (s + i) = bits i := by
  intro m
  induction m with
  | zero => exact ⟨fun _ i hi => absurd hi (Nat.not_lt_zero i), fun _ => rfl⟩
  | succ m ih =>
      constructor
      · intro h i hi; exact MeasureStage.sweepSel_agrees ω s bits (m + 1) i hi h
      · intro h
        show (MeasureStage.sweepSel ω s bits m && (ω (s + m) == bits m)) = true
        rw [ih.mpr (fun i hi => h i (Nat.lt_succ_of_lt hi)), Bool.true_and]
        exact beq_iff_eq.mpr (h m (Nat.lt_succ_self m))

private theorem sweepSel_iff_mod (ω : Nat → Bool) (s m : Nat) (x : Nat) :
    MeasureStage.sweepSel ω s (fun i => x.testBit i) m = true
      ↔ x % 2 ^ m = sweepReadLSB ω s m := by
  rw [sweepSel_iff ω s _ m,
    mod_two_pow_eq_iff m x (sweepReadLSB ω s m) (sweepReadLSB_lt ω m s)]
  constructor
  · intro h b hb; rw [sweepReadLSB_testBit ω m s b hb]; exact (h b hb).symm
  · intro h i hi; rw [← sweepReadLSB_testBit ω m s i hi]; exact (h i hi).symm

private def xorFin {d : Nat} (w : Nat) (hw : w < 2 ^ d) (x : Fin (2 ^ d)) : Fin (2 ^ d) :=
  ⟨(x : Nat) ^^^ w, Nat.xor_lt_two_pow x.isLt hw⟩

private theorem xorFin_involutive {d : Nat} (w : Nat) (hw : w < 2 ^ d) :
    Function.Involutive (xorFin w hw) := by
  intro x
  refine Fin.ext ?_
  show ((x : Nat) ^^^ w) ^^^ w = (x : Nat)
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

private def xorEquiv {d : Nat} (w : Nat) (hw : w < 2 ^ d) : Fin (2 ^ d) ≃ Fin (2 ^ d) :=
  Function.Involutive.toPerm (xorFin w hw) (xorFin_involutive w hw)

private theorem mulVec_single_entry {D : Nat} (M : Matrix (Fin D) (Fin D) ℂ) (i j : Fin D) :
    M.mulVec (Pi.single j (1 : ℂ)) i = M i j := by
  show ∑ k : Fin D, M i k * (Pi.single j (1 : ℂ) : Fin D → ℂ) k = M i j
  rw [Finset.sum_eq_single j]
  · rw [Pi.single_eq_same, mul_one]
  · intro b _ hb; rw [Pi.single_eq_of_ne hb, mul_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- **★★★ THE SWEEP'S BRANCH OPERATOR LEAVES EXACTLY THE BORN MARGINAL.**  For every outcome
stream, the squared norm surviving the `m`-wire measurement sweep is the marginal of the input on
the low `m` wires at THAT branch's own readout.  No hypothesis on the input vector. -/
theorem nrm2_sweep_mulVec (d m : Nat) (hm : m ≤ d) (a s : Nat) (ω : Nat → Bool)
    (outs : List Bool) (hs : outs.length = s) (v : Fin (2 ^ d) → ℂ) :
    nrm2 ((progDenote d ω outs (Prims.measurePhasePPM a s m)).mulVec v)
      = phaseMarg m (sweepReadLSB ω s m) v := by
  subst hs
  set s := outs.length with hsdef
  set w := sweepReadLSB ω s m with hwdef
  have hwlt : w < 2 ^ m := sweepReadLSB_lt ω m s
  have hwd : w < 2 ^ d := lt_of_lt_of_le hwlt (Nat.pow_le_pow_right (by norm_num) hm)
  set M := progDenote d ω outs (Prims.measurePhasePPM a s m) with hMdef
  -- (1) the columns
  have hcol : ∀ x : Fin (2 ^ d), M.mulVec (Pi.single x (1 : ℂ))
      = (if (x : Nat) % 2 ^ m = w then (1 : ℂ) else 0)
        • (Pi.single (xorFin w hwd x) (1 : ℂ) : Fin (2 ^ d) → ℂ) := by
    intro x
    obtain ⟨y, hy, hyv⟩ := MeasureStage.measurePhasePPM_denote_basis_exact d m hm a ω outs x
    rw [hMdef, hyv]
    by_cases hx : (x : Nat) % 2 ^ m = w
    · have hyx : y = xorFin w hwd x := by
        refine Fin.ext (Nat.eq_of_testBit_eq (fun b => ?_))
        rw [hy b]
        show _ = Nat.testBit ((x : Nat) ^^^ w) b
        rw [Nat.testBit_xor]
        by_cases hb : b < m
        · rw [if_pos hb,
            ← (mod_two_pow_eq_iff m (x : Nat) w hwlt).mp hx b hb]
          exact (Bool.xor_self _).symm
        · rw [if_neg hb,
            Nat.testBit_lt_two_pow
              (lt_of_lt_of_le hwlt (Nat.pow_le_pow_right (by norm_num) (by omega)))]
          exact (Bool.xor_false _).symm
      rw [if_pos ((sweepSel_iff_mod ω s m x).mpr hx), if_pos hx, hyx]
    · rw [if_neg (fun hc => hx ((sweepSel_iff_mod ω s m x).mp hc)), if_neg hx,
        zero_smul, zero_smul]
  -- (2) the entries of `M.mulVec v`
  have hentry : ∀ i : Fin (2 ^ d), M.mulVec v i
      = (if ((xorFin w hwd i : Fin (2 ^ d)) : Nat) % 2 ^ m = w then (1 : ℂ) else 0)
        * v (xorFin w hwd i) := by
    intro i
    have hM : ∀ x : Fin (2 ^ d), M i x
        = (if (x : Nat) % 2 ^ m = w then (1 : ℂ) else 0)
          * (if i = xorFin w hwd x then (1 : ℂ) else 0) := by
      intro x
      rw [← mulVec_single_entry M i x, hcol x]
      show (if (x : Nat) % 2 ^ m = w then (1 : ℂ) else 0) * _ = _
      rw [Pi.single_apply]
    show ∑ x : Fin (2 ^ d), M i x * v x = _
    rw [Finset.sum_eq_single (xorFin w hwd i)]
    · rw [hM, if_pos (xorFin_involutive w hwd i).symm, mul_one]
    · intro x _ hx
      have hne : ¬ (i = xorFin w hwd x) :=
        fun hc => hx (by rw [hc, xorFin_involutive w hwd x])
      rw [hM, if_neg hne, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- (3) the norm, reindexed by the XOR involution
  unfold nrm2 phaseMarg
  rw [← Equiv.sum_comp (xorEquiv w hwd)
    (fun j => if (j : Nat) % 2 ^ m = w then Complex.normSq (v j) else 0)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [hentry i]
  show Complex.normSq ((if ((xorFin w hwd i : Fin (2 ^ d)) : Nat) % 2 ^ m = w then (1 : ℂ) else 0)
      * v (xorFin w hwd i)) = _
  by_cases hi : ((xorFin w hwd i : Fin (2 ^ d)) : Nat) % 2 ^ m = w
  · rw [if_pos hi, one_mul]
    show _ = if ((xorFin w hwd i : Fin (2 ^ d)) : Nat) % 2 ^ m = w
        then Complex.normSq (v (xorFin w hwd i)) else 0
    rw [if_pos hi]
  · rw [if_neg hi, zero_mul, Complex.normSq_zero]
    show _ = if ((xorFin w hwd i : Fin (2 ^ d)) : Nat) % 2 ^ m = w
        then Complex.normSq (v (xorFin w hwd i)) else 0
    rw [if_neg hi]

/-! ## §4. THE SUCCESS FUNCTIONAL OF THE `PPMProg`, BUILT FROM ITS OWN BRANCH OPERATORS. -/

/-- The cascade's classical width: the outcome slots the adaptive teleport cascade binds before
the phase sweep begins. -/
abbrev cascadeWidth (n k : Nat) (g : FormalRV.Framework.Gate) : Nat :=
  PPMProg.cwidth (lowerFlatN n 0 (exactQpeRotsN (k + 1) (gateRots g)))

/-- The full PPM register: `n` data wires plus the cascade's teleportation ancillas. -/
noncomputable abbrev ppmWidth (n k : Nat) (g : FormalRV.Framework.Gate) : Nat :=
  ampsWidth n (ancAmpsN (exactQpeRotsN (k + 1) (gateRots g)))

/-- The state the compiled program is run on: `ψ` on the data wires, the cascade's magic states on
the ancillas. -/
noncomputable abbrev ppmInState (n k : Nat) (g : FormalRV.Framework.Gate)
    (ψ : Fin (2 ^ n) → ℂ) : Fin (2 ^ ppmWidth n k g) → ℂ :=
  stateOver (ancAmpsN (exactQpeRotsN (k + 1) (gateRots g)))
    (ancAmpsN (exactQpeRotsN (k + 1) (gateRots g))) n ψ

/-- **ANCHOR.**  The branch set `ppmAcceptWeight` sums over IS the program's own branch set:
`cascadeWidth + m` is `PPMProg.cwidth (exactShorPPM n k m anc g)`, the very count
`PPMBorn.bornTotalPPM` uses.  So the numerator and the denominator of `ppmSuccessProb` range over
the same `2^(cwidth)` branches. -/
theorem cwidth_split (n k m anc : Nat) (g : FormalRV.Framework.Gate) :
    PPMProg.cwidth (exactShorPPM n k m anc g) = cascadeWidth n k g + m := by
  show PPMProg.cwidth (lowerFlatN n 0 (exactQpeRotsN (k + 1) (gateRots g))
      ++ Prims.measurePhasePPM anc _ m) = _
  rw [MeasureStage.append_sweep_cwidth]

/-- **★★★ THE ACCEPTING BORN WEIGHT OF THE COMPILED PROGRAM.**

Sum over ALL `2^(cwidth)` branches of `exactShorPPM n k (k+1) anc g` of that branch's Born weight
`‖branch_ω · in‖²` (`PPMBorn.bornWeightPPM`), scored by the order-finding acceptance predicate
`r_found` at THAT branch's own classical phase readout (§2).  Nothing but the program's own branch
operators and its own outcome slots enters. -/
noncomputable def ppmAcceptWeight (a r N n k anc : Nat) (g : FormalRV.Framework.Gate)
    (ψ : Fin (2 ^ n) → ℂ) : ℝ :=
  sumSlots
    (fun ω => FormalRV.SQIRPort.r_found (ppmReadout ω (cascadeWidth n k g) (k + 1)) (k + 1) r a N
      * bornWeightPPM (ppmWidth n k g) (exactShorPPM n k (k + 1) anc g) (ppmInState n k g ψ) ω)
    (cascadeWidth n k g + (k + 1)) 0 (fun _ => false)

/-- **★★★ THE SUCCESS PROBABILITY OF THE COMPILED PROGRAM.**  Accepting Born weight over total
Born weight — a genuine normalised probability, both halves computed from `progDenote`. -/
noncomputable def ppmSuccessProb (a r N n k anc : Nat) (g : FormalRV.Framework.Gate)
    (ψ : Fin (2 ^ n) → ℂ) : ℝ :=
  ppmAcceptWeight a r N n k anc g ψ
    / bornTotalPPM (ppmWidth n k g) (exactShorPPM n k (k + 1) anc g) (ppmInState n k g ψ)

/-- The total is the input norm — `PPMBorn.progDenote_born_complete` specialised.  So the
denominator of `ppmSuccessProb` is not a fudge factor: it is the POVM completeness. -/
theorem ppmSuccess_denominator (n k anc : Nat) (g : FormalRV.Framework.Gate)
    (ψ : Fin (2 ^ n) → ℂ) :
    bornTotalPPM (ppmWidth n k g) (exactShorPPM n k (k + 1) anc g) (ppmInState n k g ψ)
      = stateFactor (ancAmpsN (exactQpeRotsN (k + 1) (gateRots g)))
          (ancAmpsN (exactQpeRotsN (k + 1) (gateRots g))) * nrm2 ψ := by
  rw [bornTotalPPM_eq]
  exact nrm2_stateOver _ _ n ψ

/-- **`ppmSuccessProb` REALLY IS A PROBABILITY (lower half).** -/
theorem ppmAcceptWeight_nonneg (a r N n k anc : Nat) (g : FormalRV.Framework.Gate)
    (ψ : Fin (2 ^ n) → ℂ) : 0 ≤ ppmAcceptWeight a r N n k anc g ψ := by
  have h0 : sumSlots (fun _ => (0 : ℝ)) (cascadeWidth n k g + (k + 1)) 0 (fun _ => false) = 0 := by
    rw [sumSlots_const]; ring
  rw [ppmAcceptWeight, ← h0]
  exact sumSlots_le _ _
    (fun ω => mul_nonneg (FormalRV.SQIRPort.ApproxTransfer.r_found_nonneg _ _ _ _ _)
      (bornWeightPPM_nonneg _ _ _ ω)) _ _ _

/-- **`ppmSuccessProb` REALLY IS A PROBABILITY (upper half).**  `r_found` is a `{0,1}` indicator, so
the accepting weight is at most the total — which `PPMBorn.progDenote_born_complete` says is the
input norm.  Not a normalisation convention: it is POVM completeness. -/
theorem ppmAcceptWeight_le_total (a r N n k anc : Nat) (g : FormalRV.Framework.Gate)
    (ψ : Fin (2 ^ n) → ℂ) :
    ppmAcceptWeight a r N n k anc g ψ
      ≤ bornTotalPPM (ppmWidth n k g) (exactShorPPM n k (k + 1) anc g) (ppmInState n k g ψ) := by
  unfold ppmAcceptWeight bornTotalPPM
  rw [cwidth_split]
  exact sumSlots_le _ _
    (fun ω => mul_le_of_le_one_left (bornWeightPPM_nonneg _ _ _ ω)
      (FormalRV.SQIRPort.ApproxTransfer.r_found_le_one _ _ _ _ _)) _ _ _

theorem ppmSuccessProb_nonneg (a r N n k anc : Nat) (g : FormalRV.Framework.Gate)
    (ψ : Fin (2 ^ n) → ℂ) (hψ : nrm2 ψ = 1) : 0 ≤ ppmSuccessProb a r N n k anc g ψ := by
  rw [ppmSuccessProb]
  refine div_nonneg (ppmAcceptWeight_nonneg a r N n k anc g ψ) ?_
  rw [ppmSuccess_denominator, hψ, mul_one]
  exact le_of_lt (stateFactor_pos _ _)

theorem ppmSuccessProb_le_one (a r N n k anc : Nat) (g : FormalRV.Framework.Gate)
    (ψ : Fin (2 ^ n) → ℂ) (hψ : nrm2 ψ = 1) : ppmSuccessProb a r N n k anc g ψ ≤ 1 := by
  rw [ppmSuccessProb,
    div_le_one (by rw [ppmSuccess_denominator, hψ, mul_one]; exact stateFactor_pos _ _)]
  exact ppmAcceptWeight_le_total a r N n k anc g ψ

/-! ## §5. ★★★ THE WHOLE CASCADE MARGINALISES AWAY. -/

private theorem sweepReadLSB_congr (ω₁ ω₂ : Nat → Bool) :
    ∀ (m s : Nat), (∀ i, i < m → ω₁ (s + i) = ω₂ (s + i)) →
      sweepReadLSB ω₁ s m = sweepReadLSB ω₂ s m := by
  intro m
  induction m with
  | zero => intro s _; rfl
  | succ m ih =>
      intro s h
      rw [sweepReadLSB_succ, sweepReadLSB_succ,
        show ω₁ s = ω₂ s from by simpa using h 0 (by omega),
        ih (s + 1) (fun i hi => by
          rw [show s + 1 + i = s + (i + 1) from by omega]
          exact h (i + 1) (by omega))]

/-- **★★★★ THE ACCEPTING WEIGHT, WITH THE PROGRAM MARGINALISED AWAY.**

Summing the compiled program's own per-branch Born weights — scored at each branch's own readout —
over ALL of its branches leaves exactly

    (branch-free ancilla factor) · Σ_x r_found x · ( |scalar|² · (phase marginal of the IDEAL
                                                     QPE state at outcome x) )

The entire adaptive teleport cascade — every magic-state injection, every conditional correction,
both chiralities, at every rotation depth — has been summed away.  What is left on the right
mentions no `PPMProg`, no `progDenote` and no outcome stream: it is the Born marginal of

    denoteSeq n (exactIQFTRots (k+1)) · applyMat n g · hLayerMat n (k+1) · ψ

at the FULL register width `n`, with the EXACT unbanded ladder and no `ε`.

⚠ The `|scalar|²` is NOT decoration and is not dropped: `hLayerMat` is built from the UNNORMALISED
`hadSum = Z_q + X_q`, so only the scalar•operator composite is an isometry (`PPMBorn` §10). -/
theorem ppmAcceptWeight_eq (a r N n k anc : Nat) (g : FormalRV.Framework.Gate)
    (hops : opsOK g = true) (hw : FormalRV.Resource.width g ≤ n) (hk : k + 1 ≤ n)
    (ψ : Fin (2 ^ n) → ℂ) :
    ppmAcceptWeight a r N n k anc g ψ
      = stateFactor (ancAmpsN (exactQpeRotsN (k + 1) (gateRots g)))
            (ancAmpsN (exactQpeRotsN (k + 1) (gateRots g)))
        * ∑ x ∈ Finset.range (2 ^ (k + 1)),
            FormalRV.SQIRPort.r_found (bitReverseVal (k + 1) x) (k + 1) r a N
              * (Complex.normSq
                    (gphase g * ((-Complex.I) * (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ)) ^ (k + 1))
                  * phaseMarg (k + 1) x
                      ((denoteSeq n (exactIQFTRots (k + 1)) * applyMat n g
                          * hLayerMat n (k + 1)).mulVec ψ)) := by
  set C := cascadeWidth n k g with hC
  set rs := exactQpeRotsN (k + 1) (gateRots g) with hrs
  set V := (denoteSeq n (exactIQFTRots (k + 1)) * applyMat n g * hLayerMat n (k + 1)).mulVec ψ
    with hV
  set SF := stateFactor (ancAmpsN rs) (ancAmpsN rs) with hSF
  set sc := Complex.normSq
      (gphase g * ((-Complex.I) * (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ)) ^ (k + 1)) with hsc
  set F : (Nat → Bool) → ℝ := fun ω =>
    FormalRV.SQIRPort.r_found (ppmReadout ω C (k + 1)) (k + 1) r a N
      * bornWeightPPM (ppmWidth n k g) (exactShorPPM n k (k + 1) anc g) (ppmInState n k g ψ) ω
    with hF
  -- (1) split the branch sum, then EXCHANGE so the sweep sits outside
  have hsplit : sumSlots F (C + (k + 1)) 0 (fun _ => false)
      = sumSlots (fun ω' => sumSlots F C 0 ω') (k + 1) C (fun _ => false) := by
    rw [sumSlots_split F C (k + 1) 0 (fun _ => false)]
    simp only [Nat.zero_add]
    exact sumSlots_comm F (k + 1) C C 0 (fun _ => false) (by omega)
  -- (2) the inner sum, for a FIXED sweep branch: G1's marginal, then §3's sweep marginal
  have hinner : ∀ ω' : Nat → Bool,
      sumSlots F C 0 ω'
        = FormalRV.SQIRPort.r_found (bitReverseVal (k + 1) (sweepReadLSB ω' C (k + 1)))
              (k + 1) r a N
          * (sc * (SF * phaseMarg (k + 1) (sweepReadLSB ω' C (k + 1)) V)) := by
    intro ω'
    have hconst : sumSlots F C 0 ω'
        = sumSlots (fun ω => bornWeightPPM (ppmWidth n k g) (exactShorPPM n k (k + 1) anc g)
              (ppmInState n k g ψ) ω
            * FormalRV.SQIRPort.r_found (ppmReadout ω' C (k + 1)) (k + 1) r a N) C 0 ω' := by
      refine sumSlots_congr F _ C 0 ω' (fun ω'' _ hhi => ?_)
      have hread : ppmReadout ω'' C (k + 1) = ppmReadout ω' C (k + 1) :=
        congrArg (bitReverseVal (k + 1))
          (sweepReadLSB_congr ω'' ω' (k + 1) C (fun i _ => hhi (C + i) (by omega)))
      show FormalRV.SQIRPort.r_found (ppmReadout ω'' C (k + 1)) (k + 1) r a N
          * bornWeightPPM (ppmWidth n k g) (exactShorPPM n k (k + 1) anc g)
              (ppmInState n k g ψ) ω'' = _
      rw [hread, mul_comm]
    rw [hconst, sumSlots_mul_const,
      exactShorPPM_phase_marginal n k (k + 1) anc g hops hw hk hk ω' ψ,
      nrm2_sweep_mulVec n (k + 1) hk anc C ω'
        (List.replicate C false) List.length_replicate V]
    show _ = FormalRV.SQIRPort.r_found (ppmReadout ω' C (k + 1)) (k + 1) r a N * _
    ring
  -- (3) the outer sum is a sum over the `2^(k+1)` phase outcomes
  rw [ppmAcceptWeight, ← hF, ← hC, hsplit, sumSlots_funext hinner (k + 1) C (fun _ => false),
    sumSlots_sweepReadLSB (k + 1)
      (fun y => FormalRV.SQIRPort.r_found (bitReverseVal (k + 1) y) (k + 1) r a N
        * (sc * (SF * phaseMarg (k + 1) y V))) C (fun _ => false),
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  ring

/-! ## §6. THE ONE NAMED GAP, AND THE IDENTIFICATION WITH THE VERIFIED PROGRAM.

Everything above is unconditional.  What is NOT proved anywhere in this repo is that the compiled
program's phase marginal IS the verified SQIR program's.  §0 lists the four separate reasons; the
`Prop` below is their union, named once so that the derivation's dependence on it is visible in
every downstream statement's binder list. -/

/-- **⚠ THE NAMED GAP — an ASSUMPTION, not a lemma.**

`PhaseMarginalBridge a ainv N bits k g ψ` says: at every phase outcome `x`, the compiled
`PPMProg`'s own Born marginal on its phase wires (scaled by the branch-free prefactor §5 exposes)
equals `prob_partial_meas` of the verified whole-program operator
`WholeProgramExact.shorProgramOp` — the operator `WholeProgramExact.exactPPMShor_succeeds_relaxed`
bounds.

It is FALSIFIABLE and it is about two concrete states; it is not a restatement of the conclusion
(it mentions no `r_found`, no `κ`, no `N`-dependence beyond the oracle's own parameters).  It is
exactly what would follow from:

* `RealOracleInstance.StageTwoIsQPEOracleStage` — the uncontrolled `applyMat n g` versus
  `controlled_powers`.  **OPEN**, and `RealOracleInstance` §6 shows the two sides have opposite
  structural character (`realOracleGate_data_action_ignores_phase`).
* the H-layer identification: `hLayerMat n (k+1)` (built from the UNNORMALISED `hadSum`) versus
  `uc_eval (npar_H (k+1))`.  **OPEN.**
* the input identification: an arbitrary `ψ` versus `SQIRPort.Shor_initial_state`.  **OPEN.**
* `WidthTransport.bitRevResidual` — which `WidthTransport.bitRevResidual_ne_one` proves is NOT the
  identity, so it cannot be dropped.  **OPEN.**

The width transport itself (`WidthTransport.shorProgramOp_stage_full_width`) IS closed, which is
why the QFT stage does not appear in this list. -/
def PhaseMarginalBridge (a ainv N bits k : Nat) (g : FormalRV.Framework.Gate)
    (ψ : Fin (2 ^ FormalRV.Descent.RealOracleInstance.realWidth k bits) → ℂ) : Prop :=
  ∀ x : Nat, x < 2 ^ (k + 1) →
    Complex.normSq (gphase g * ((-Complex.I) * (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ)) ^ (k + 1))
        * phaseMarg (k + 1) x
            ((denoteSeq (FormalRV.Descent.RealOracleInstance.realWidth k bits)
                  (exactIQFTRots (k + 1))
                * applyMat (FormalRV.Descent.RealOracleInstance.realWidth k bits) g
                * hLayerMat (FormalRV.Descent.RealOracleInstance.realWidth k bits)
                    (k + 1)).mulVec ψ)
      = FormalRV.SQIRPort.prob_partial_meas
          (FormalRV.SQIRPort.basis_vector (2 ^ (k + 1)) (bitReverseVal (k + 1) x))
          (FormalRV.Descent.WholeProgramExact.finalStateOfOp (k + 1) bits
            (FormalRV.BQAlgo.sqir_modmult_rev_anc bits)
            (FormalRV.Descent.WholeProgramExact.shorProgramOp (k + 1)
              (bits + FormalRV.BQAlgo.sqir_modmult_rev_anc bits)
              (FormalRV.Descent.SuccessBound.compilerOracleFamily a ainv N bits)
              (((Real.sqrt 2 / 2 : ℂ) ^ (k + 1) / exactIQFTPhase (k + 1))
                • (revPerm (k + 1) * denoteSeq (k + 1) (exactIQFTRots (k + 1))))))

/-- **G2, CONSUMED — the QFT factor of the bound's operator, at the PPM program's own width.**

⚠ This is a pure INSTANTIATION of `WidthTransport.shorProgramOp_stage_full_width` at the Shor
parameters — new mathematical content zero.  It is stated because it is the ONE factor-by-factor
identification the bridge of §6 needs that is already CLOSED, and because it exhibits the fact that
matters: the SQIR bound's measurement-basis stage lives on `k+1 + (bits + sqir_modmult_rev_anc bits)`
wires — which is `RealOracleInstance.realWidth k bits` (`realWidth_eq`, `rfl`), the very register
the compiled `PPMProg` runs on — carrying the same rotation list `exactIQFTRots (k+1)`.
The trailing `WidthTransport.bitRevResidual` is item (b4) of §6 and is NOT the identity
(`WidthTransport.bitRevResidual_ne_one`). -/
theorem boundOp_full_width (a ainv N bits k : Nat) :
    FormalRV.Descent.WholeProgramExact.shorProgramOp (k + 1)
        (bits + FormalRV.BQAlgo.sqir_modmult_rev_anc bits)
        (FormalRV.Descent.SuccessBound.compilerOracleFamily a ainv N bits)
        (((Real.sqrt 2 / 2 : ℂ) ^ (k + 1) / exactIQFTPhase (k + 1))
          • (revPerm (k + 1) * denoteSeq (k + 1) (exactIQFTRots (k + 1))))
      = ((((Real.sqrt 2 / 2 : ℂ) ^ (k + 1) / exactIQFTPhase (k + 1))
            • ((revPerm (k + 1 + (bits + FormalRV.BQAlgo.sqir_modmult_rev_anc bits))
                  * denoteSeq (k + 1 + (bits + FormalRV.BQAlgo.sqir_modmult_rev_anc bits))
                      (exactIQFTRots (k + 1))
                  * revPerm (k + 1 + (bits + FormalRV.BQAlgo.sqir_modmult_rev_anc bits)))
                * FormalRV.Descent.WidthTransport.bitRevResidual (k + 1)
                    (bits + FormalRV.BQAlgo.sqir_modmult_rev_anc bits)))
          * FormalRV.Framework.uc_eval
              (FormalRV.Descent.WholeProgramExact.shorOracleStage (k + 1)
                (bits + FormalRV.BQAlgo.sqir_modmult_rev_anc bits)
                (FormalRV.Descent.SuccessBound.compilerOracleFamily a ainv N bits)))
        * FormalRV.Framework.uc_eval
            (FormalRV.Framework.BaseUCom.npar_H (k + 1)
              : FormalRV.Framework.BaseUCom
                  (k + 1 + (bits + FormalRV.BQAlgo.sqir_modmult_rev_anc bits))) :=
  FormalRV.Descent.WidthTransport.shorProgramOp_stage_full_width (k + 1)
    (bits + FormalRV.BQAlgo.sqir_modmult_rev_anc bits)
    (FormalRV.Descent.SuccessBound.compilerOracleFamily a ainv N bits)

private theorem sum_range_bitReverseVal (m : Nat) (H : Nat → ℝ) :
    ∑ x ∈ Finset.range (2 ^ m), H (bitReverseVal m x) = ∑ z ∈ Finset.range (2 ^ m), H z := by
  rw [← Fin.sum_univ_eq_sum_range (fun x => H (bitReverseVal m x)) (2 ^ m),
    ← Fin.sum_univ_eq_sum_range H (2 ^ m)]
  exact Equiv.sum_comp
    (Function.Involutive.toPerm (FormalRV.Descent.Dictionary.revFin m)
      (FormalRV.Descent.Dictionary.revFin_involutive m))
    (fun z : Fin (2 ^ m) => H (z : Nat))

/-- **★★★★ THE PROGRAM'S SUCCESS PROBABILITY IS THE VERIFIED PROGRAM'S.**  Under the one named
gap, the left-hand side — computed from `exactShorPPM`'s own branch operators — IS
`WholeProgramExact.probSuccessOfOp`.  The ancilla factor cancels between numerator and denominator,
which is why the compiled program's magic-state dressing does not change the probability. -/
theorem ppmSuccessProb_eq_probSuccessOfOp (a ainv r N bits k anc : Nat)
    (g : FormalRV.Framework.Gate)
    (hops : opsOK g = true)
    (hw : FormalRV.Resource.width g ≤ FormalRV.Descent.RealOracleInstance.realWidth k bits)
    (ψ : Fin (2 ^ FormalRV.Descent.RealOracleInstance.realWidth k bits) → ℂ)
    (hψ : nrm2 ψ = 1)
    (hbridge : PhaseMarginalBridge a ainv N bits k g ψ) :
    ppmSuccessProb a r N (FormalRV.Descent.RealOracleInstance.realWidth k bits) k anc g ψ
      = FormalRV.Descent.WholeProgramExact.probSuccessOfOp a r N (k + 1) bits
          (FormalRV.BQAlgo.sqir_modmult_rev_anc bits)
          (FormalRV.Descent.WholeProgramExact.shorProgramOp (k + 1)
            (bits + FormalRV.BQAlgo.sqir_modmult_rev_anc bits)
            (FormalRV.Descent.SuccessBound.compilerOracleFamily a ainv N bits)
            (((Real.sqrt 2 / 2 : ℂ) ^ (k + 1) / exactIQFTPhase (k + 1))
              • (revPerm (k + 1) * denoteSeq (k + 1) (exactIQFTRots (k + 1))))) := by
  have hk : k + 1 ≤ FormalRV.Descent.RealOracleInstance.realWidth k bits :=
    FormalRV.Descent.RealOracleInstance.phase_le_realWidth k bits
  have hSFpos : 0 < stateFactor
      (ancAmpsN (exactQpeRotsN (k + 1)
        (gateRots g)))
      (ancAmpsN (exactQpeRotsN (k + 1) (gateRots g))) := stateFactor_pos _ _
  have hkey : ∑ x ∈ Finset.range (2 ^ (k + 1)),
        FormalRV.SQIRPort.r_found (bitReverseVal (k + 1) x) (k + 1) r a N
          * (Complex.normSq
                (gphase g * ((-Complex.I) * (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ)) ^ (k + 1))
              * phaseMarg (k + 1) x
                  ((denoteSeq (FormalRV.Descent.RealOracleInstance.realWidth k bits)
                      (exactIQFTRots (k + 1))
                    * applyMat (FormalRV.Descent.RealOracleInstance.realWidth k bits) g
                    * hLayerMat (FormalRV.Descent.RealOracleInstance.realWidth k bits)
                        (k + 1)).mulVec ψ))
      = FormalRV.Descent.WholeProgramExact.probSuccessOfOp a r N (k + 1) bits
          (FormalRV.BQAlgo.sqir_modmult_rev_anc bits)
          (FormalRV.Descent.WholeProgramExact.shorProgramOp (k + 1)
            (bits + FormalRV.BQAlgo.sqir_modmult_rev_anc bits)
            (FormalRV.Descent.SuccessBound.compilerOracleFamily a ainv N bits)
            (((Real.sqrt 2 / 2 : ℂ) ^ (k + 1) / exactIQFTPhase (k + 1))
              • (revPerm (k + 1) * denoteSeq (k + 1) (exactIQFTRots (k + 1))))) := by
    rw [FormalRV.Descent.WholeProgramExact.probSuccessOfOp,
      ← sum_range_bitReverseVal (k + 1)
        (fun z => FormalRV.SQIRPort.r_found z (k + 1) r a N
          * FormalRV.SQIRPort.prob_partial_meas
              (FormalRV.SQIRPort.basis_vector (2 ^ (k + 1)) z)
              (FormalRV.Descent.WholeProgramExact.finalStateOfOp (k + 1) bits
                (FormalRV.BQAlgo.sqir_modmult_rev_anc bits)
                (FormalRV.Descent.WholeProgramExact.shorProgramOp (k + 1)
                  (bits + FormalRV.BQAlgo.sqir_modmult_rev_anc bits)
                  (FormalRV.Descent.SuccessBound.compilerOracleFamily a ainv N bits)
                  (((Real.sqrt 2 / 2 : ℂ) ^ (k + 1) / exactIQFTPhase (k + 1))
                    • (revPerm (k + 1) * denoteSeq (k + 1) (exactIQFTRots (k + 1)))))))]
    exact Finset.sum_congr rfl (fun x hx => by rw [hbridge x (Finset.mem_range.mp hx)])
  rw [ppmSuccessProb,
    ppmAcceptWeight_eq a r N _ k anc g hops hw hk ψ,
    ppmSuccess_denominator _ k anc g ψ, hψ, mul_one, hkey,
    mul_div_cancel_left₀ _ (ne_of_gt hSFpos)]

/-! ## §7. ★★★★★ THE TARGET: THE `PPMProg`'S OWN SUCCESS PROBABILITY, BOUNDED. -/

/-- **★★★★★ THE SUCCESS PROBABILITY OF THE COMPILED `PPMProg` IS `≥ κ/(log₂N)⁴`.**

The subject of the conclusion is `ppmSuccessProb` — the accepting Born weight of
`exactShorPPM (realWidth k bits) k (k+1) anc g` over its total Born weight, both computed from
`progDenote` and nothing else.  There is NO conjunction, NO `shorProgramOp` in the conclusion, and
NO error term: the QFT stage of the program is the EXACT, unbanded `exactIQFTRots (k+1)`.

The chain is: §5 (the cascade marginalises away — G1's `exactShorPPM_phase_marginal` ∘ §1's Fubini
∘ §2's readout ∘ §3's sweep marginal) ∘ §6 (the named gap) ∘
`WholeProgramExact.exactPPMShor_succeeds_relaxed`.

⚠ CONDITIONAL.  `hbridge` is a HYPOTHESIS (§6), not a theorem, and it is the union of four things
that did not close upstream — most importantly the uncontrolled-oracle-versus-`controlled_powers`
identity that `RealOracleInstance.StageTwoIsQPEOracleStage` names and does not prove.  This is a
conditional derivation with a named hypothesis; it is NOT a conjunction wearing a derivation's
clothes, and it is NOT an unconditional bound.

⚠ PRICE.  Nothing here pays for the magic states: `ExactShorPPM.exactShorPPM_magic_is_not_all_T`
still stands — the cascade consumes states at rotation depth `≥ 4`, which are not `T` states. -/
theorem ppmSuccessProb_ge_kappa (a ainv r N bits k anc : Nat)
    (g : FormalRV.Framework.Gate)
    (hops : opsOK g = true)
    (hw : FormalRV.Resource.width g ≤ FormalRV.Descent.RealOracleInstance.realWidth k bits)
    (ψ : Fin (2 ^ FormalRV.Descent.RealOracleInstance.realWidth k bits) → ℂ)
    (hψ : nrm2 ψ = 1)
    (hbridge : PhaseMarginalBridge a ainv N bits k g ψ)
    (h_basic_r : FormalRV.BQAlgo.BasicSettingRelaxed a r N (k + 1) bits)
    (h_sizing : FormalRV.BQAlgo.VerifiedCircuitSizing N bits)
    (h_inv : a * ainv % N = 1) :
    ppmSuccessProb a r N (FormalRV.Descent.RealOracleInstance.realWidth k bits) k anc g ψ
      ≥ FormalRV.SQIRPort.κ / (Nat.log2 N : ℝ) ^ 4 := by
  rw [ppmSuccessProb_eq_probSuccessOfOp a ainv r N bits k anc g hops hw ψ hψ hbridge]
  exact FormalRV.Descent.WholeProgramExact.exactPPMShor_succeeds_relaxed a ainv r N (k + 1) bits
    (Nat.succ_pos k) h_basic_r h_sizing h_inv

/-! ## §8. THE WITNESS — `N = 15`, ODD, WITH THE REAL MODULAR MULTIPLIER. -/

/-- **★★★★ THE `N = 15` WITNESS, ON THE REAL ORACLE.**  `a = 2`, `ainv = 8`, `r = 4`, `bits = 5`,
`k = 7` so the phase register is `m = 8`; the register is `realWidth 7 5 = 39` wires, of which 31
are the verified multiplier's own.  The oracle is
`RealOracleInstance.realOracleGate 7 5 15 2 8` — width 31, 1459 gates, 400 Toffoli
(`RealOracleInstance.realOracle15_is_not_a_toy`, `decide`, with `demoOracle15`'s 11/2/1 as its
negative control) — NOT the three-gate toy every previous witness used.

The only hypotheses left are `hψ` (the input is a unit vector) and `hbridge` (§6's named gap).
The number-theoretic side conditions are discharged from the repo's own `N = 15` witnesses. -/
theorem realOracle_ppmSuccess_at_15 (anc : Nat)
    (ψ : Fin (2 ^ FormalRV.Descent.RealOracleInstance.realWidth 7 5) → ℂ)
    (hψ : nrm2 ψ = 1)
    (hbridge : PhaseMarginalBridge 2 8 15 5 7
      (FormalRV.Descent.RealOracleInstance.realOracleGate 7 5 15 2 8) ψ) :
    ppmSuccessProb 2 4 15 (FormalRV.Descent.RealOracleInstance.realWidth 7 5) 7 anc
        (FormalRV.Descent.RealOracleInstance.realOracleGate 7 5 15 2 8) ψ
      ≥ FormalRV.SQIRPort.κ / (Nat.log2 15 : ℝ) ^ 4 :=
  ppmSuccessProb_ge_kappa 2 8 4 15 5 7 anc _
    (FormalRV.Descent.RealOracleInstance.realOracleGate_opsOK 7 5 15 2 8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (FormalRV.Descent.RealOracleInstance.realOracleGate_width_le 7 5 15 2 8 _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl)
    ψ hψ hbridge
    FormalRV.Shor.ProgramAdapters.witness15_basic
    FormalRV.Shor.ProgramAdapters.witness15_sizing
    FormalRV.Shor.ProgramAdapters.witness15_inv

/-- **The input hypothesis of §8 is SATISFIABLE** — so `hψ` is not the vacuous binder; `hbridge`
is the only questionable one.  (`PPMBorn.nrm2_single` on the 39-wire register.) -/
theorem unit_input_exists_at_15 :
    nrm2 (Pi.single
      (⟨0, Nat.two_pow_pos (FormalRV.Descent.RealOracleInstance.realWidth 7 5)⟩
        : Fin (2 ^ FormalRV.Descent.RealOracleInstance.realWidth 7 5)) (1 : ℂ)) = 1 :=
  nrm2_single _

/-! ## §9. WHAT THIS FILE DOES AND DOES NOT ADD, AND THE GATES.

**Why §7 is not a re-export.**  `WholeProgramExact.exactPPMShor_succeeds_at_15` and
`SuccessBound.compilerOracle_success_at_15` have conclusions about `probSuccessOfOp` /
`probability_of_success` — neither mentions a `PPMProg`, a `progDenote`, an outcome stream or a
Born weight.  §7's conclusion is about `ppmSuccessProb`, which unfolds to
`sumSlots (… bornWeightPPM (exactShorPPM …) …) / bornTotalPPM (exactShorPPM …)`; neither of those
theorems typechecks against it.  The step that makes them available is
`ppmSuccessProb_eq_probSuccessOfOp`, and that consumes §5 (which consumes
`PPMBorn.exactShorPPM_phase_marginal`, §1's Fubini, §2's readout and §3's sweep marginal) plus the
named hypothesis.  What is inherited unchanged is the Shor ANALYSIS — as intended.

**What is still missing, plainly.**
* The named gap of §6 is NOT discharged; §0.0 states the vacuity risk it carries.
* This file does not prove `RealOracleInstance.StageTwoIsQPEOracleStage`, nor the H-layer and
  initial-state identifications, nor that the `bitRevResidual` cancels.  It does not weaken any of
  those; it isolates them into one `Prop` so their absence is visible in every binder list.
* No magic is priced.  `ExactShorPPM.exactShorPPM_magic_is_not_all_T` still stands unchanged: the
  cascade consumes states at rotation depth `≥ 4`, which the four-angle Clifford+T alphabet cannot
  name.  A Born layer changes nothing about that.  Expressibility exact, fault tolerance PRICED. -/

#verify_clean FormalRV.Descent.PPMSuccess.sumSlots_add
#verify_clean FormalRV.Descent.PPMSuccess.sumSlots_le
#verify_clean FormalRV.Descent.PPMSuccess.sumSlots_update_out
#verify_clean FormalRV.Descent.PPMSuccess.sumSlots_comm
#verify_clean FormalRV.Descent.PPMSuccess.sweepReadLSB_zero
#verify_clean FormalRV.Descent.PPMSuccess.sweepReadLSB_succ
#verify_clean FormalRV.Descent.PPMSuccess.sweepReadLSB_lt
#verify_clean FormalRV.Descent.PPMSuccess.sweepReadLSB_testBit
#verify_clean FormalRV.Descent.PPMSuccess.ppmReadout_lt
#verify_clean FormalRV.Descent.PPMSuccess.ppmReadout_testBit
#verify_clean FormalRV.Descent.PPMSuccess.sumSlots_sweepReadLSB
#verify_clean FormalRV.Descent.PPMSuccess.phaseMarg_nonneg
#verify_clean FormalRV.Descent.PPMSuccess.phaseMarg_total
#verify_clean FormalRV.Descent.PPMSuccess.nrm2_sweep_mulVec
#verify_clean FormalRV.Descent.PPMSuccess.cwidth_split
#verify_clean FormalRV.Descent.PPMSuccess.ppmSuccess_denominator
#verify_clean FormalRV.Descent.PPMSuccess.ppmAcceptWeight_nonneg
#verify_clean FormalRV.Descent.PPMSuccess.ppmAcceptWeight_le_total
#verify_clean FormalRV.Descent.PPMSuccess.ppmSuccessProb_nonneg
#verify_clean FormalRV.Descent.PPMSuccess.ppmSuccessProb_le_one
#verify_clean FormalRV.Descent.PPMSuccess.ppmAcceptWeight_eq
#verify_clean FormalRV.Descent.PPMSuccess.boundOp_full_width
#verify_clean FormalRV.Descent.PPMSuccess.unit_input_exists_at_15
#verify_clean FormalRV.Descent.PPMSuccess.ppmSuccessProb_eq_probSuccessOfOp
#verify_clean FormalRV.Descent.PPMSuccess.ppmSuccessProb_ge_kappa
#verify_clean FormalRV.Descent.PPMSuccess.realOracle_ppmSuccess_at_15

end FormalRV.Descent.PPMSuccess
