/-
  FormalRV.Audit.Gidney2025.RealModexpHstepInitBlock
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- ARROW A0(b) of the hstep discharge: connect
  ONE global from-|0..0> init to each CRT prime `j`'s per-prime CLEAN loop2 base
  `canonCleanBase` on that prime's DISJOINT block.

  ## Where this sits (the hstep discharge chain)

  A0(a) (`modNStepInvAt_of_canonCleanBase`, RealModexpHstepCleanBase.lean:117)
  proves `ModNStepInvAt w bits N numWin y q_start yBase flagPos 0
  (canonCleanBase w yBase numWin y)` from the honest fixed-layout config alone,
  generic over the per-prime layout.  What A0(a) does NOT do: tie that per-prime
  `canonCleanBase` to ONE global from-|0..0> init at each prime's own disjoint
  register block.  That is A0(b), delivered here -- a BOUNDED LAYOUT grind, no new
  math (the clean-base predicate is a closed lemma).

  ## The per-prime layout (surveyed, exact)

  `ModNStepInvAt w bits N numWin y q_start yBase flagPos s g` (RealModexpLoop2Measured.lean:295)
  READS exactly these footprint wires of `g`:
    * `ulookup_ctrl_idx = 0`                          -- the SHARED lookup control wire;
    * `ulookup_address_idx i = 1 + 2*i`   (i < w)     -- shared unary address scratch;
    * `ulookup_and_idx i    = 1 + 2*i+1`  (i < w)     -- shared unary AND ancilla;
    * `yBase + j'*w + i`     (j' < numWin, i < w)     -- the prime's y-register (exponent);
    * `addendIdx q_start k = q_start + 2*k+2` (k<bits)-- the prime's cuccaro addend;
    * `q_start + 2*i + 1`   (i < bits)               -- the prime's accumulator (= s);
    * `q_start`                                      -- the prime's carry-in;
    * `flagPos`                                      -- the prime's mod-N flag.

  The per-prime object `concreteObj D .. j = loop2_loop3_obj_at_fixed (D j) ..`
  (RealModexpHstepSeamConnect.lean) is placed at per-prime bases `B2 j / yBase2 j /
  flagPos2 j` (with q_start := B2 j).  So prime `j`'s `hbase` is
      `ModNStepInvAt w bits (pj j - 1) numWin e (B2 j) (yBase2 j) (flagPos2 j) 0 f`.

  ## What this delivers (A0(b), ADDITIVE, generic + reusable)

    * `canonCleanBase_agree_of_footprint` (generic congruence): if `g` AGREES with
      `canonCleanBase w yBase numWin y` on every footprint wire that `ModNStepInvAt`
      inspects, then `ModNStepInvAt w bits N numWin y q_start yBase flagPos 0 g`
      holds -- reuse A0(a) (`modNStepInvAt_of_canonCleanBase`) + a `ModNStepInvAt`
      field-by-field agreement rewrite.  Generic over the layout, so ANY global
      state matching `canonCleanBase` on the footprint discharges the per-prime base.

    * `globalCleanInit` (the ONE global from-|0..0> init): |0..0> with the SHARED
      lookup control wire `0` flipped ON, plus the exponent `e` loaded into EACH
      prime's y-register `[yBase2 j, yBase2 j + numWin*w)` (an `encodeReg` per prime,
      OR'd -- disjoint blocks).  This is literally `fun p => (p = 0) || decide(p in
      some prime's y-block carrying e)`.

    * `globalCleanInit_restrict_eq_canonCleanBase` (★ THE A0(b) IDENTITY): for prime
      `j`, on prime j's footprint wires, `globalCleanInit` EQUALS `canonCleanBase w
      (yBase2 j) numWin e`.  Reduces to base-offset omega + `encodeReg` locality:
      wire 0 -> ctrl (both true); the low shared scratch (`< yBase2 j`) -> both false
      (no y-block hits below its own base, y-blocks disjoint); the y-block of prime j
      -> both `encodeReg (yBase2 j) ..`; other primes' y-blocks are DISJOINT from
      prime j's footprint (layout).  PURE omega/`encodeReg` layout, NO new math.

    * `modNStepInvAt_of_globalCleanInit` (★ THE A0(b) HEADLINE): from ONE global init
      `globalCleanInit`, EVERY CRT prime `j` gets its per-prime CLEAN loop2 base
      `ModNStepInvAt w bits N numWin e (B2 j) (yBase2 j) (flagPos2 j) 0 globalCleanInit`
      -- exactly the `hbase` the seam / `perPrimeStep_advance` consume.  From the
      honest fixed-layout config (per-prime block ordering + y-block disjointness) alone.

  ## Verdict on the advance side-conds (surveyed)

  The residual layout hyps of `perPrimeStep_advance` (RealModexpPerPrimeReduced.lean:347)
  -- `h_anc_pos / h_anc_addr / h_anc_blk / h_addr_blk / hqbase / hsep / hflag_out /
  hbase_ctrl / hbase_anc / hbase_carry / hbase_addend / hbase_ladder` -- are the SAME
  class of bounded layout facts: ancilla/address/flag/runway wire disjointness +
  base-offset arithmetic + post-step clean-base residuals (off-footprint reflexive).
  They introduce NO new math; each is `omega`/`decide` on the honest fixed layout OR a
  reuse of the loop4 frame lemmas named in `perPrimeStepReduced_clean_base`'s docstring
  (`loop4BodyWiredRT_preserves`, `gatedReduceRT_returns_clean`).  See the report /
  ASSEMBLY_MAP.md A0(b) section for the precise verdict.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only.
-/
import FormalRV.Audit.Gidney2025.Modexp.Hstep.RealModexpHstepCleanBase
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.Gidney2025.RealModexpHstepInitBlock

open FormalRV.Framework
open FormalRV.Framework.Gate
open FormalRV.BQAlgo
open FormalRV.Shor
open FormalRV.Shor.WindowedCircuit
open FormalRV.Audit.Gidney2025.RealModexpLoop2Measured
open FormalRV.Audit.Gidney2025.RealModexpHstepCleanBase

noncomputable section

/-- **★ GENERIC A0(b) CONGRUENCE.**  If a global state `g` AGREES with the canonical
    clean base `canonCleanBase w yBase numWin y` on every footprint wire that
    `ModNStepInvAt` inspects (ctrl `0`, address `1+2i`, AND `1+2i+1`, y-register
    `yBase+j*w+i`, addend `q_start+2k+2`, accumulator `q_start+2i+1`, carry-in
    `q_start`, flag `flagPos`), then `ModNStepInvAt w bits N numWin y q_start yBase
    flagPos 0 g` holds.  Reuses A0(a) (`modNStepInvAt_of_canonCleanBase`) by rewriting
    each `ModNStepInvAt` field through the pointwise agreement.  Generic over the layout
    -- ANY global init matching `canonCleanBase` on the footprint discharges the base. -/
theorem modNStepInvAt_of_agree_canonCleanBase
    (w bits N numWin y q_start yBase flagPos : Nat)
    (hw : 0 < w) (hq : 2 * w < q_start)
    (hyBase : q_start + (2 * bits + 1) ≤ yBase)
    (hflag_y : yBase + numWin * w ≤ flagPos)
    (g : Nat → Bool)
    (hctrl : g ulookup_ctrl_idx = canonCleanBase w yBase numWin y ulookup_ctrl_idx)
    (haddr : ∀ i, i < w → g (ulookup_address_idx i)
                = canonCleanBase w yBase numWin y (ulookup_address_idx i))
    (hand : ∀ i, i < w → g (ulookup_and_idx i)
                = canonCleanBase w yBase numWin y (ulookup_and_idx i))
    (hyenc : ∀ j i, j < numWin → i < w → g (yBase + j * w + i)
                = canonCleanBase w yBase numWin y (yBase + j * w + i))
    (haddend : ∀ k, k < bits → g (addendIdx q_start k)
                = canonCleanBase w yBase numWin y (addendIdx q_start k))
    (hacc : ∀ i, i < bits → g (q_start + 2 * i + 1)
                = canonCleanBase w yBase numWin y (q_start + 2 * i + 1))
    (hcin : g q_start = canonCleanBase w yBase numWin y q_start)
    (hflag : g flagPos = canonCleanBase w yBase numWin y flagPos) :
    ModNStepInvAt w bits N numWin y q_start yBase flagPos 0 g := by
  -- A0(a) gives the base on canonCleanBase; rewrite each field via the agreement.
  have hbase := modNStepInvAt_of_canonCleanBase w bits N numWin y q_start yBase flagPos
    hw hq hyBase hflag_y
  obtain ⟨bctrl, baddr, band, byenc, baddend, bacc, bcin, bflag⟩ := hbase
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hctrl]; exact bctrl
  · intro i hi; rw [haddr i hi]; exact baddr i hi
  · intro i hi; rw [hand i hi]; exact band i hi
  · intro j i hj hi; rw [hyenc j i hj hi]; exact byenc j i hj hi
  · intro k hk; rw [haddend k hk]; exact baddend k hk
  · intro i hi; rw [hacc i hi]; exact bacc i hi
  · rw [hcin]; exact bcin
  · rw [hflag]; exact bflag

/-- **The ONE global from-|0..0> init.**  |0..0> with (i) the SHARED lookup control
    wire `ulookup_ctrl_idx = 0` flipped ON, and (ii) the exponent `y` loaded into
    EACH CRT prime's y-register `[yBase2 j, yBase2 j + numWin*w)` (a per-prime
    `encodeReg` X-ladder, OR'd over the `numPrimes` disjoint blocks).  Every other
    wire is `0`.  This is the single init the whole per-prime fold starts from --
    the per-prime `canonCleanBase` blocks assembled under ONE state. -/
def globalCleanInit (w numWin y numPrimes : Nat) (yBase2 : Nat → Nat) : Nat → Bool :=
  fun p => decide (p = ulookup_ctrl_idx) ||
    decide (∃ j, j < numPrimes ∧ encodeReg (yBase2 j) (numWin * w) y p = true)

/-- `globalCleanInit` sets the shared control wire `0` to `true`. -/
theorem globalCleanInit_ctrl (w numWin y numPrimes : Nat) (yBase2 : Nat → Nat) :
    globalCleanInit w numWin y numPrimes yBase2 ulookup_ctrl_idx = true := by
  unfold globalCleanInit; simp

/-- On prime `j`'s OWN y-register (`yBase2 j <= p < yBase2 j + numWin*w`, and above
    the shared control wire `0 < yBase2 j`), the global init carries `encodeReg
    (yBase2 j) .. y` -- prime j's exponent load, since its own block hits. -/
theorem globalCleanInit_onY (w numWin y numPrimes : Nat) (yBase2 : Nat → Nat)
    (j p : Nat) (hj : j < numPrimes) (h0y : 0 < yBase2 j)
    (hlo : yBase2 j ≤ p) (hhi : p < yBase2 j + numWin * w)
    -- p lies ONLY in prime j's y-block (blocks disjoint): no OTHER prime's block hits p.
    (honly : ∀ j', j' < numPrimes → yBase2 j' ≤ p → p < yBase2 j' + numWin * w → j' = j) :
    globalCleanInit w numWin y numPrimes yBase2 p
      = encodeReg (yBase2 j) (numWin * w) y p := by
  have hne : ¬ (p = ulookup_ctrl_idx) := by unfold ulookup_ctrl_idx; omega
  have hin : yBase2 j ≤ p ∧ p < yBase2 j + numWin * w := ⟨hlo, hhi⟩
  -- RHS encodeReg reduces to y.testBit (p - yBase2 j) (the block hits).
  have hrhs : encodeReg (yBase2 j) (numWin * w) y p = y.testBit (p - yBase2 j) := by
    unfold encodeReg; simp [hin]
  -- LHS: ctrl disjunct false (p != 0); the exists disjunct = the SAME encodeReg bit
  -- (only prime j's block hits p), so both equal y.testBit (p - yBase2 j).
  unfold globalCleanInit
  rw [hrhs]
  have hctrl0 : decide (p = ulookup_ctrl_idx) = false := by simp [hne]
  rw [hctrl0, Bool.false_or]
  -- the exists-disjunct decides to y.testBit (p - yBase2 j): iff SOME block's bit is true,
  -- but only j's block hits p, so iff j's bit is true.
  by_cases hbit : y.testBit (p - yBase2 j) = true
  · rw [hbit]
    apply decide_eq_true
    exact ⟨j, hj, by rw [encodeReg]; simp [hin, hbit]⟩
  · simp only [Bool.not_eq_true] at hbit
    rw [hbit]
    apply decide_eq_false
    rintro ⟨j', hj', hej'⟩
    rw [encodeReg] at hej'
    by_cases hin' : yBase2 j' ≤ p ∧ p < yBase2 j' + numWin * w
    · have : j' = j := honly j' hj' hin'.1 hin'.2
      subst this
      rw [if_pos hin'] at hej'
      rw [hbit] at hej'
      exact Bool.false_ne_true hej'
    · rw [if_neg hin'] at hej'
      exact Bool.false_ne_true hej'

/-- Below EVERY prime's y-register (`p < yBase2 j'` for all `j' < numPrimes`) and above
    the control wire (`p != 0`), the global init is `false` -- no y-block hits. -/
theorem globalCleanInit_clean_below (w numWin y numPrimes : Nat) (yBase2 : Nat → Nat)
    (p : Nat) (hp0 : p ≠ ulookup_ctrl_idx)
    (hbelow : ∀ j, j < numPrimes → p < yBase2 j) :
    globalCleanInit w numWin y numPrimes yBase2 p = false := by
  unfold globalCleanInit
  have hctrl0 : decide (p = ulookup_ctrl_idx) = false := by simp [hp0]
  have hex : decide (∃ j, j < numPrimes ∧ encodeReg (yBase2 j) (numWin * w) y p = true) = false := by
    rw [decide_eq_false_iff_not]
    rintro ⟨j, hj, hej⟩
    rw [encodeReg] at hej
    have hlt : p < yBase2 j := hbelow j hj
    rw [if_neg (by omega)] at hej
    exact Bool.false_ne_true hej
  rw [hctrl0, hex, Bool.or_self]

/-- Above prime `j`'s y-register (`yBase2 j + numWin*w <= p`) with `p` NOT in any OTHER
    prime's y-block, the global init is `false` (used for the flag wire above the block). -/
theorem globalCleanInit_clean_above (w numWin y numPrimes : Nat) (yBase2 : Nat → Nat)
    (p : Nat) (hp0 : p ≠ ulookup_ctrl_idx)
    (hnone : ∀ j', j' < numPrimes → ¬ (yBase2 j' ≤ p ∧ p < yBase2 j' + numWin * w)) :
    globalCleanInit w numWin y numPrimes yBase2 p = false := by
  unfold globalCleanInit
  have hctrl0 : decide (p = ulookup_ctrl_idx) = false := by simp [hp0]
  have hex : decide (∃ j, j < numPrimes ∧ encodeReg (yBase2 j) (numWin * w) y p = true) = false := by
    rw [decide_eq_false_iff_not]
    rintro ⟨j, hj, hej⟩
    rw [encodeReg] at hej
    rw [if_neg (hnone j hj)] at hej
    exact Bool.false_ne_true hej
  rw [hctrl0, hex, Bool.or_self]

/-- **★ THE A0(b) IDENTITY: global init RESTRICTED to prime `j`'s footprint =
    `canonCleanBase`.**  On EVERY footprint wire that `ModNStepInvAt` inspects for prime
    `j` at bases `(q_start := B2 j, yBase := yBase2 j, flagPos := flagPos2 j)`, the ONE
    global init `globalCleanInit` EQUALS `canonCleanBase w (yBase2 j) numWin e` -- the
    per-prime clean base.  Pure base-offset omega + `encodeReg` locality + y-block
    disjointness (`hdisj`).  NO new math.  This is the disjoint-block-from-one-init weld.

    Delivered as the eight per-field agreements (exactly the hyps of
    `modNStepInvAt_of_agree_canonCleanBase`), so composing the two gives the per-prime
    `hbase` from the global init. -/
theorem globalCleanInit_agree_canonCleanBase
    (w bits numWin e numPrimes : Nat)
    (B2 yBase2 flagPos2 : Nat → Nat) (j : Nat) (hj : j < numPrimes)
    (hw : 0 < w)
    -- honest per-prime layout config (block ordering):
    (hq : 2 * w < B2 j) (hyBase : B2 j + (2 * bits + 1) ≤ yBase2 j)
    (hflag_y : yBase2 j + numWin * w ≤ flagPos2 j)
    -- y-block DISJOINTNESS (honest per-wire-class, NOT a blanket `[0,yBase2 j)`): prime j's
    -- SPECIFIC below-footprint wires -- the shared address `1+2i` / AND `1+2i+1` (i<w) and the
    -- prime's cuccaro adder wires `B2 j` (cin), `B2 j+2i+1` (acc, i<bits), `B2 j+2k+2` (addend,
    -- k<bits) -- and its flag `flagPos2 j` (above its own block) hit NO prime's y-block.  Lower
    -- primes' y-blocks may sit BETWEEN these wires; the honest fact is only that these SPECIFIC
    -- scratch/adder/flag positions are outside every exponent register (disjoint stacked layout).
    (hdisj_addr : ∀ j' i, j' < numPrimes → i < w →
        ¬ (yBase2 j' ≤ ulookup_address_idx i ∧ ulookup_address_idx i < yBase2 j' + numWin * w))
    (hdisj_and : ∀ j' i, j' < numPrimes → i < w →
        ¬ (yBase2 j' ≤ ulookup_and_idx i ∧ ulookup_and_idx i < yBase2 j' + numWin * w))
    (hdisj_addend : ∀ j' k, j' < numPrimes → k < bits →
        ¬ (yBase2 j' ≤ addendIdx (B2 j) k ∧ addendIdx (B2 j) k < yBase2 j' + numWin * w))
    (hdisj_acc : ∀ j' i, j' < numPrimes → i < bits →
        ¬ (yBase2 j' ≤ B2 j + 2 * i + 1 ∧ B2 j + 2 * i + 1 < yBase2 j' + numWin * w))
    (hdisj_cin : ∀ j', j' < numPrimes →
        ¬ (yBase2 j' ≤ B2 j ∧ B2 j < yBase2 j' + numWin * w))
    (hdisj_flag : ∀ j', j' < numPrimes →
        ¬ (yBase2 j' ≤ flagPos2 j ∧ flagPos2 j < yBase2 j' + numWin * w))
    -- y-block SELF-DISJOINTNESS: prime j's y-register point lies ONLY in prime j's block
    -- (the blocks are pairwise disjoint), so the global init's OR-over-primes selects j's bit.
    (hdisj_yblock : ∀ j' p, j' < numPrimes → yBase2 j ≤ p → p < yBase2 j + numWin * w →
        yBase2 j' ≤ p → p < yBase2 j' + numWin * w → j' = j) :
    -- ctrl
    (globalCleanInit w numWin e numPrimes yBase2 ulookup_ctrl_idx
        = canonCleanBase w (yBase2 j) numWin e ulookup_ctrl_idx)
    -- address (i < w)
    ∧ (∀ i, i < w → globalCleanInit w numWin e numPrimes yBase2 (ulookup_address_idx i)
        = canonCleanBase w (yBase2 j) numWin e (ulookup_address_idx i))
    -- AND (i < w)
    ∧ (∀ i, i < w → globalCleanInit w numWin e numPrimes yBase2 (ulookup_and_idx i)
        = canonCleanBase w (yBase2 j) numWin e (ulookup_and_idx i))
    -- y-register (jj < numWin, i < w)
    ∧ (∀ jj i, jj < numWin → i < w →
        globalCleanInit w numWin e numPrimes yBase2 (yBase2 j + jj * w + i)
        = canonCleanBase w (yBase2 j) numWin e (yBase2 j + jj * w + i))
    -- addend (k < bits)
    ∧ (∀ k, k < bits → globalCleanInit w numWin e numPrimes yBase2 (addendIdx (B2 j) k)
        = canonCleanBase w (yBase2 j) numWin e (addendIdx (B2 j) k))
    -- accumulator (i < bits)
    ∧ (∀ i, i < bits → globalCleanInit w numWin e numPrimes yBase2 (B2 j + 2 * i + 1)
        = canonCleanBase w (yBase2 j) numWin e (B2 j + 2 * i + 1))
    -- carry-in
    ∧ (globalCleanInit w numWin e numPrimes yBase2 (B2 j)
        = canonCleanBase w (yBase2 j) numWin e (B2 j))
    -- flag
    ∧ (globalCleanInit w numWin e numPrimes yBase2 (flagPos2 j)
        = canonCleanBase w (yBase2 j) numWin e (flagPos2 j)) := by
  have h0y : 0 < yBase2 j := by omega
  -- a reusable "clean at a point below yBase2 j, != 0, avoiding all y-blocks" fact:
  -- both sides are false.
  have clean_below : ∀ p, p ≠ ulookup_ctrl_idx → p < yBase2 j →
      (∀ j', j' < numPrimes → ¬ (yBase2 j' ≤ p ∧ p < yBase2 j' + numWin * w)) →
      globalCleanInit w numWin e numPrimes yBase2 p
        = canonCleanBase w (yBase2 j) numWin e p := by
    intro p hp0 hplt hnone
    have hg : globalCleanInit w numWin e numPrimes yBase2 p = false :=
      globalCleanInit_clean_above w numWin e numPrimes yBase2 p hp0 hnone
    have hc : canonCleanBase w (yBase2 j) numWin e p = false := by
      rw [canonCleanBase_below w (yBase2 j) numWin e p hplt]
      simp [show ¬ (p = ulookup_ctrl_idx) from hp0]
    rw [hg, hc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- ctrl: both true
    rw [globalCleanInit_ctrl, canonCleanBase_ctrl]
  · -- address 1+2i (< yBase2 j, != 0, avoids y-blocks)
    intro i hi
    exact clean_below _ (by unfold ulookup_address_idx ulookup_ctrl_idx; omega)
      (by unfold ulookup_address_idx; omega)
      (fun j' hj' => hdisj_addr j' i hj' hi)
  · -- AND 1+2i+1 (< yBase2 j, != 0, avoids y-blocks)
    intro i hi
    exact clean_below _ (by unfold ulookup_and_idx ulookup_ctrl_idx; omega)
      (by unfold ulookup_and_idx; omega)
      (fun j' hj' => hdisj_and j' i hj' hi)
  · -- y-register: both encodeReg (yBase2 j) ..
    intro jj i hjj hi
    have hjw_le : jj * w + w ≤ numWin * w := by
      have h1 : (jj + 1) * w ≤ numWin * w := Nat.mul_le_mul_right w (by omega)
      have h2 : (jj + 1) * w = jj * w + w := by ring
      omega
    rw [globalCleanInit_onY w numWin e numPrimes yBase2 j _ hj h0y (by omega) (by omega)
          (fun j' hj' hlo' hhi' => hdisj_yblock j' _ hj' (by omega) (by omega) hlo' hhi'),
        canonCleanBase_onY w (yBase2 j) numWin e _ (by unfold ulookup_ctrl_idx; omega) (by omega)]
  · -- addend q_start+2k+2 (< yBase2 j, != 0, avoids y-blocks)
    intro k hk
    exact clean_below _ (by unfold addendIdx ulookup_ctrl_idx; omega)
      (by unfold addendIdx; omega)
      (fun j' hj' => hdisj_addend j' k hj' hk)
  · -- accumulator q_start+2i+1 (< yBase2 j, != 0, avoids y-blocks)
    intro i hi
    exact clean_below _ (by unfold ulookup_ctrl_idx; omega)
      (by omega)
      (fun j' hj' => hdisj_acc j' i hj' hi)
  · -- carry-in q_start (< yBase2 j, > 0, avoids y-blocks)
    exact clean_below _ (by unfold ulookup_ctrl_idx; omega) (by omega)
      (fun j' hj' => hdisj_cin j' hj')
  · -- flag: above the block, not in any y-block, != 0
    have hg : globalCleanInit w numWin e numPrimes yBase2 (flagPos2 j) = false :=
      globalCleanInit_clean_above w numWin e numPrimes yBase2 (flagPos2 j)
        (by unfold ulookup_ctrl_idx; omega) hdisj_flag
    have hc : canonCleanBase w (yBase2 j) numWin e (flagPos2 j) = false := by
      unfold canonCleanBase encodeReg
      have hnc : ¬ (flagPos2 j = ulookup_ctrl_idx) := by unfold ulookup_ctrl_idx; omega
      have hny : ¬ (yBase2 j ≤ flagPos2 j ∧ flagPos2 j < yBase2 j + numWin * w) := by omega
      simp [hnc, hny]
    rw [hg, hc]

/-- **★★★ THE A0(b) HEADLINE: per-prime CLEAN loop2 base from ONE global init ★★★.**
    From the SINGLE global from-|0..0> init `globalCleanInit` (shared ctrl-X + the
    exponent `e` loaded into each prime's disjoint y-block), EVERY CRT prime `j` gets
    its per-prime clean loop2 base

        ModNStepInvAt w bits N numWin e (B2 j) (yBase2 j) (flagPos2 j) 0
          (globalCleanInit w numWin e numPrimes yBase2)

    -- exactly the `hbase` the seam (`seam_provides_perPrimeStep_hout`) and
    `perPrimeStep_advance` consume, but now on ONE global init RESTRICTED to prime j's
    disjoint block.  Composes the A0(b) identity (`globalCleanInit_agree_canonCleanBase`)
    with the generic congruence (`modNStepInvAt_of_agree_canonCleanBase`, which reuses
    A0(a)).  From the honest fixed-layout config (per-prime block ordering + y-block
    disjointness) ALONE -- NO carried clean-base hypothesis, NO new math.  Generic over
    `w/bits/N/numWin/e/numPrimes/B2/yBase2/flagPos2`; reusable for every CRT prime. -/
theorem modNStepInvAt_of_globalCleanInit
    (w bits N numWin e numPrimes : Nat)
    (B2 yBase2 flagPos2 : Nat → Nat) (j : Nat) (hj : j < numPrimes)
    (hw : 0 < w)
    (hq : 2 * w < B2 j) (hyBase : B2 j + (2 * bits + 1) ≤ yBase2 j)
    (hflag_y : yBase2 j + numWin * w ≤ flagPos2 j)
    (hdisj_addr : ∀ j' i, j' < numPrimes → i < w →
        ¬ (yBase2 j' ≤ ulookup_address_idx i ∧ ulookup_address_idx i < yBase2 j' + numWin * w))
    (hdisj_and : ∀ j' i, j' < numPrimes → i < w →
        ¬ (yBase2 j' ≤ ulookup_and_idx i ∧ ulookup_and_idx i < yBase2 j' + numWin * w))
    (hdisj_addend : ∀ j' k, j' < numPrimes → k < bits →
        ¬ (yBase2 j' ≤ addendIdx (B2 j) k ∧ addendIdx (B2 j) k < yBase2 j' + numWin * w))
    (hdisj_acc : ∀ j' i, j' < numPrimes → i < bits →
        ¬ (yBase2 j' ≤ B2 j + 2 * i + 1 ∧ B2 j + 2 * i + 1 < yBase2 j' + numWin * w))
    (hdisj_cin : ∀ j', j' < numPrimes →
        ¬ (yBase2 j' ≤ B2 j ∧ B2 j < yBase2 j' + numWin * w))
    (hdisj_flag : ∀ j', j' < numPrimes →
        ¬ (yBase2 j' ≤ flagPos2 j ∧ flagPos2 j < yBase2 j' + numWin * w))
    (hdisj_yblock : ∀ j' p, j' < numPrimes → yBase2 j ≤ p → p < yBase2 j + numWin * w →
        yBase2 j' ≤ p → p < yBase2 j' + numWin * w → j' = j) :
    ModNStepInvAt w bits N numWin e (B2 j) (yBase2 j) (flagPos2 j) 0
      (globalCleanInit w numWin e numPrimes yBase2) := by
  obtain ⟨hctrl, haddr, hand, hyenc, haddend, hacc, hcin, hflag⟩ :=
    globalCleanInit_agree_canonCleanBase w bits numWin e numPrimes B2 yBase2 flagPos2 j hj
      hw hq hyBase hflag_y hdisj_addr hdisj_and hdisj_addend hdisj_acc hdisj_cin hdisj_flag
      hdisj_yblock
  exact modNStepInvAt_of_agree_canonCleanBase w bits N numWin e (B2 j) (yBase2 j) (flagPos2 j)
    hw hq hyBase hflag_y (globalCleanInit w numWin e numPrimes yBase2)
    hctrl haddr hand hyenc haddend hacc hcin hflag

#verify_clean FormalRV.Audit.Gidney2025.RealModexpHstepInitBlock.modNStepInvAt_of_agree_canonCleanBase
#verify_clean FormalRV.Audit.Gidney2025.RealModexpHstepInitBlock.globalCleanInit_agree_canonCleanBase
#verify_clean FormalRV.Audit.Gidney2025.RealModexpHstepInitBlock.modNStepInvAt_of_globalCleanInit

/-- **Non-vacuity of the A0(b) headline** (mandatory, NON-DEGENERATE, exponent-loaded).
    A concrete NON-TRIVIAL per-prime layout with `numPrimes = 2` DISJOINT y-blocks,
    a NONZERO exponent `e = 5` (`0b101`), and honest block ordering:
      * prime 0: `B2 0 = 13` (loop2 canonical base), `yBase2 0 = 20`, `flagPos2 0 = 24`;
      * prime 1: `B2 1 = 40`, `yBase2 1 = 47`, `flagPos2 1 = 51` (a SECOND disjoint block).
    Both primes' y-blocks `[20,24)` and `[47,51)` are DISJOINT, above the shared control
    wire `0`, below each other's flags.  The ONE `globalCleanInit 2 2 5 2 yBase2`
    (ctrl-X at 0 + `e=5` loaded into BOTH blocks) discharges the clean base for prime 1
    (a NON-first prime -- proves the disjoint-block restriction genuinely selects prime
    1's own block, not prime 0's).  NOT the trivial all-false state: the global init has
    wire 0 = true and `5` loaded in both y-blocks. -/
theorem modNStepInvAt_of_globalCleanInit_witness :
    ModNStepInvAt 2 3 4 2 5 40 47 51 0
      (globalCleanInit 2 2 5 2 (fun j => if j = 0 then 20 else 47)) :=
  modNStepInvAt_of_globalCleanInit 2 3 4 2 5 2
    (fun j => if j = 0 then 13 else 40)
    (fun j => if j = 0 then 20 else 47)
    (fun j => if j = 0 then 24 else 51)
    1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    -- hdisj_addr: address {1,3} not in [20,24) nor [47,51)
    (by intro j' i hj' hi; unfold ulookup_address_idx
        interval_cases j' <;> interval_cases i <;> simp <;> omega)
    -- hdisj_and: AND {2,4} not in blocks
    (by intro j' i hj' hi; unfold ulookup_and_idx
        interval_cases j' <;> interval_cases i <;> simp <;> omega)
    -- hdisj_addend: addend 40+2k+2 = {42,44,46} not in blocks
    (by intro j' k hj' hk; unfold addendIdx
        interval_cases j' <;> interval_cases k <;> simp <;> omega)
    -- hdisj_acc: acc 40+2i+1 = {41,43,45} not in blocks
    (by intro j' i hj' hi
        interval_cases j' <;> interval_cases i <;> simp <;> omega)
    -- hdisj_cin: cin = 40 not in blocks
    (by intro j' hj'; interval_cases j' <;> simp <;> omega)
    -- hdisj_flag: flag = 51 not in [20,24) nor [47,51)
    (by intro j' hj'; interval_cases j' <;> simp <;> omega)
    -- hdisj_yblock: p in [47,51) is only in prime 1's block (prime 0's [20,24) disjoint)
    (by intro j' p hj' hlo hhi hlo' hhi'
        interval_cases j'
        · exfalso; norm_num at hlo hhi hlo' hhi'; omega
        · rfl)
