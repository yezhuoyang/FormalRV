/-
  FormalRV.Audit.Gidney2025.RealModexpLoop12Compose
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- (A) CLOSE the loop2 circuit-fold seam, and
  (B) prove the loop1 -> loop2 IN-PLACE composition (the first real in-place
  register thread of the paper-exact modexp re-architecture).

  ## Numerical confidence FIRST (already established, upstream)

  The classical model was `#eval`-validated 64/64 against the paper simulator:
  loop1 accumulates the windowed dlog sum into the CONTIGUOUS `Q_dlog`, and loop2
  compresses that accumulator to `D mod (p-1)` in the low `nlow` bits.  Upstream
  this file: `RealModexpLoop2Contig.compressReg_mod` (the ARITHMETIC compress is
  binary long division to `D mod (p-1)`, PROVEN), `contigCompressStep_val` (ONE
  circuit step = the arithmetic `stepLowN` on the low bits, PROVEN), and
  `RealModexpLoop1ContigFold.rowLoop1Contig_dlog_val` (loop1's windowed fold, on
  the reused contiguous `Q_dlog`, PROVEN).  So THIS file is a REUSE + INDUCTION
  assembly -- no new numerical risk.

  ## PART A -- close the loop2 fold seam

  `rowLoop2Contig_compress_val`: on a clean input (Q_dlog contiguous-decodes to
  `D`, addend/carry scratch clean, regime hyps), the SYNTACTIC compress circuit
  `rowLoop2Contig` lands `decodeReg (fun i => dlogBase+i) nlow (applyNat ...) =
  D % (p-1)` -- the syntactic circuit realizes the proven arithmetic `compressReg`,
  so its low `nlow` bits hold `D mod (p-1)`.  Proof: a generic `Gate.seq`-fold
  bridge threads the FULL-register value + scratch-clean invariant step by step
  (each circuit step = one arithmetic `stepRegVal`, via `contigCompressStep_regval`
  built here from the two proven sub-gate value+frame lemmas), reproducing the
  arithmetic fold `compressReg`, then `compressReg_mod` finishes.  The output also
  carries the scratch clean (for reuse + `unloop2`).

  ## PART B -- loop1 -> loop2 in-place composition (the milestone)

  loop1 and loop2 are placed on the SAME reused layout (SAME `dlogBase`, SAME
  addend/carry scratch, SAME `Q_exponent`), so loop1's OUTPUT (Q_dlog = the dlog
  sum, scratch restored clean) is exactly loop2's CLEAN INPUT.  The load-bearing
  bridge `contigWindowInv_implies_loop2_clean` shows loop1's restored
  `ContigWindowInv` IMPLIES loop2's clean-input precondition (scratch clean +
  Q_dlog = the sum, contiguous).  `rowLoop12_compose_val` then lands

    decodeReg (fun i => dlogBase+i) nlow (applyNat (loop1 ; loop2) f)
      = ((dlog0 + Sum_j Tfam j [window w e j]) % 2^bits) % (p-1)

  = the REDUCED windowed dlog sum in Q_dlog's low `nlow` bits (loop3's exponent S).

  ## Faithfulness / honesty

  The guarantee is on the LOW `nlow` bits ONLY (the paper leaves the long-division
  quotient in the high bits, cleaned by `unloop2`), and the validity regime
  `D < (p-1) * 2^(bits-nlow)` is carried as a hypothesis (the paper's
  dlog-fits-the-accumulator condition).  This file demonstrates the in-place
  threading genuinely composes: loop1 and loop2 act on the SAME reused `Q_dlog`.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter. ASCII-only.
  NOT wired into any aggregate root.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.Loop2.RealModexpLoop2Contig
import FormalRV.Audit.Gidney2025.Modexp.Loop1.RealModexpLoop1ContigFold

namespace FormalRV.Audit.Gidney2025.RealModexpLoop12Compose

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.MeasUncompute
open FormalRV.Audit.Gidney2025.RealModexpLoop2Contig
open FormalRV.Audit.Gidney2025.RealModexpLoop1Contig
open FormalRV.Audit.Gidney2025.RealModexpLoop1ContigFold

/-============================================================================
  PART 0 -- DECODE-SPLIT + arithmetic helpers.

  A contiguous register value splits at any interior width `k`:
    decodeReg (low N) g = decodeReg (low k) g + 2^k * decodeReg (high N-k) g.
  This lets us lift the two sub-gates' LOW-BITS value formulas to the FULL
  `Q_dlog` register (the high bits `[k, N)` are framed by both gates).
============================================================================-/

/-- **Contiguous decode split at width `k`.**  For `k <= N`, the value of the
    contiguous block `[b, b+N)` splits into its low `k` bits and its high `N-k`
    bits (re-based at `b+k`), weighted by `2^k`. -/
theorem decodeReg_split (b : Nat) : ∀ (N k : Nat), k ≤ N →
    ∀ (g : Nat → Bool),
    decodeReg (fun i => b + i) N g
      = decodeReg (fun i => b + i) k g
        + 2 ^ k * decodeReg (fun i => b + k + i) (N - k) g := by
  intro N
  induction N with
  | zero => intro k hk g; interval_cases k; simp [decodeReg]
  | succ N ih =>
    intro k hk g
    by_cases hkN : k = N + 1
    · subst hkN
      simp only [Nat.sub_self, decodeReg, List.range_zero, List.foldl_nil, Nat.mul_zero,
        Nat.add_zero]
    · have hk' : k ≤ N := by omega
      -- peel the top bit of the width-(N+1) decode
      have hdec : decodeReg (fun i => b + i) (N + 1) g
          = decodeReg (fun i => b + i) N g + (if g (b + N) then 2 ^ N else 0) := by
        unfold decodeReg
        rw [List.range_succ, List.foldl_append]; simp
      have hdechi : decodeReg (fun i => b + k + i) (N + 1 - k) g
          = decodeReg (fun i => b + k + i) (N - k) g
            + (if g (b + k + (N - k)) then 2 ^ (N - k) else 0) := by
        have hNk : N + 1 - k = (N - k) + 1 := by omega
        rw [hNk]; unfold decodeReg
        rw [List.range_succ, List.foldl_append]; simp
      rw [hdec, ih k hk' g, hdechi]
      have hidx : b + k + (N - k) = b + N := by omega
      rw [hidx]
      have hpow : 2 ^ k * 2 ^ (N - k) = 2 ^ N := by rw [← pow_add]; congr 1; omega
      by_cases hb : g (b + N) = true
      · rw [if_pos hb, if_pos hb, Nat.mul_add, hpow]; ring
      · rw [if_neg hb, if_neg hb, Nat.add_zero, Nat.mul_add, Nat.mul_zero, Nat.add_zero]

/-- **Arithmetic split of `stepRegVal`.**  `stepRegVal Q c n` equals its low `n`
    part (`stepLowN (lowbits Q (n+1)) c n`), plus the surviving bit `n`
    (`V1.testBit n`, `V1` the subtract result), plus the untouched high block
    `2^(n+1) * (Q / 2^(n+1))`.  Pure `setlow`/`lowbits` arithmetic (`stepRegVal`
    only modifies the low `n+1` bits).  This is the closed form the circuit's
    decode-split lands on. -/
theorem stepRegVal_split (Q c n : Nat) :
    stepRegVal Q c n
      = (((lowbits Q (n + 1) + (2 ^ (n + 1) - c)) % 2 ^ (n + 1)) % 2 ^ n
          + (if ((lowbits Q (n + 1) + (2 ^ (n + 1) - c)) % 2 ^ (n + 1)).testBit n then c else 0))
            % 2 ^ n
        + (if ((lowbits Q (n + 1) + (2 ^ (n + 1) - c)) % 2 ^ (n + 1)).testBit n then 2 ^ n else 0)
        + 2 ^ (n + 1) * (Q / 2 ^ (n + 1)) := by
  set V1 := (lowbits Q (n + 1) + (2 ^ (n + 1) - c)) % 2 ^ (n + 1) with hV1def
  have hV1lt : V1 < 2 ^ (n + 1) := Nat.mod_lt _ (by positivity)
  unfold stepRegVal
  simp only [← hV1def]
  rw [lowbits_setlow_lower Q V1 n]
  unfold setlow
  rw [Nat.mod_eq_of_lt hV1lt]
  set W := (V1 % 2 ^ n + (if V1.testBit n then c else 0)) % 2 ^ n with hW
  have h2 : (2:Nat) ^ (n + 1) = 2 ^ n * 2 := by rw [pow_succ]
  have hV1div : V1 / 2 ^ n = if V1.testBit n then 1 else 0 := by
    have hlt2 : V1 / 2 ^ n < 2 := by
      apply Nat.div_lt_of_lt_mul
      have : V1 < 2 ^ n * 2 := by rw [← h2]; exact hV1lt
      omega
    have hbit : V1.testBit n = decide (V1 / 2 ^ n % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
    rw [Nat.mod_eq_of_lt hlt2] at hbit
    by_cases hb : V1.testBit n
    · rw [if_pos hb]; rw [hb] at hbit; exact of_decide_eq_true hbit.symm
    · rw [if_neg hb]
      have hbf : V1.testBit n = false := (Bool.not_eq_true _).mp hb
      rw [hbf] at hbit
      have : ¬ (V1 / 2 ^ n = 1) := of_decide_eq_false hbit.symm
      revert this hlt2; generalize V1 / 2 ^ n = z; omega
  have hdivsum : ((Q / 2 ^ (n + 1)) * 2 ^ (n + 1) + V1) / 2 ^ n
      = (Q / 2 ^ (n + 1)) * 2 + V1 / 2 ^ n := by
    rw [Nat.add_comm ((Q / 2 ^ (n + 1)) * 2 ^ (n + 1)) V1,
        show (Q / 2 ^ (n + 1)) * 2 ^ (n + 1) = ((Q / 2 ^ (n + 1)) * 2) * 2 ^ n from by rw [h2]; ring,
        Nat.add_mul_div_right _ _ (pow_pos (by norm_num : (0:Nat) < 2) n), Nat.add_comm]
  have hWmod : W % 2 ^ n = W := by rw [hW]; exact Nat.mod_mod _ _
  rw [hdivsum, hV1div, h2, hWmod]
  by_cases hb : V1.testBit n = true
  · rw [hb, if_pos rfl, if_pos rfl]; ring
  · rw [if_neg hb, if_neg hb]; ring

/-============================================================================
  PART 1 -- `contigGatedAddBackGate` frames the register bits AT/ABOVE `n`.

  `contigSubConstGate` already has `contigSubConstGate_frame_above` (frames
  `dlogBase+(n+1) <= p < addBase`).  We need the analogous frame for the gated
  add-back: it frames the control bit `dlogBase+n` and everything up to `addBase`
  (the add-back adder acts only on `[dlogBase, dlogBase+n)`).
============================================================================-/

/-- **`contigGatedAddBackGate` frames `Q_dlog` bit `n` and above (up to `addBase`).**
    The add-back adder runs on `[dlogBase, dlogBase+n)`; the control bit
    `dlogBase+n` and the gap `[dlogBase+n, addBase)` sit in the adder gap
    (`relocated_gap_frame`) and are untouched by the masked prepare/unprepare too. -/
theorem contigGatedAddBackGate_frame_above (dlogBase addBase n c : Nat) (f : Nat → Bool)
    (hgap : dlogBase + n ≤ addBase) (p : Nat)
    (hp : p < dlogBase ∨ (dlogBase + n ≤ p ∧ p < addBase)) :
    Gate.applyNat (contigGatedAddBackGate dlogBase addBase n c) f p = f p := by
  set ctrlIdx := dlogBase + n with hctrlIdx
  have hprep_frame : ∀ g : Nat → Bool, Gate.applyNat (prepMasked ctrlIdx addBase c n) g p = g p :=
    fun g => prepMasked_frame ctrlIdx addBase c g n p (fun i hi => by omega)
  set g1 := Gate.applyNat (prepMasked ctrlIdx addBase c n) f with hg1
  set g2 := Gate.applyNat (relocatedAdderCircuit dlogBase addBase n) g1 with hg2
  have hadder_frame : g2 p = g1 p := by
    rw [hg2]
    rcases hp with h | ⟨h1, h2⟩
    · exact relocated_frame n dlogBase addBase g1 p hgap (by unfold inBlock; omega)
    · exact relocated_gap_frame n dlogBase addBase g1 p hgap (by omega) h2
  have hfinal : Gate.applyNat (contigGatedAddBackGate dlogBase addBase n c) f
      = Gate.applyNat (prepMasked ctrlIdx addBase c n) g2 := by
    show Gate.applyNat (prepMasked ctrlIdx addBase c n)
      (Gate.applyNat (relocatedAdderCircuit dlogBase addBase n)
        (Gate.applyNat (prepMasked ctrlIdx addBase c n) f)) = _
    rw [← hg1, ← hg2]
  rw [hfinal, hprep_frame g2, hadder_frame, hg1, hprep_frame f]

/-============================================================================
  PART 2 -- THE FULL-REGISTER COMPRESS STEP VALUE (= arithmetic `stepRegVal`).

  `contigCompressStep_val` gives the LOW `n` bits.  Here we lift to the FULL
  `Q_dlog` register: the circuit step's whole-register decode = `stepRegVal` on
  the whole-register value, because bits `[n+1, bits)` are framed by both gates.
============================================================================-/

/-- **`contigCompressStep` frames `Q_dlog` bit `n+1` and above (up to `addBase`).**
    The subtract acts on `[dlogBase, dlogBase+n+1)`; the add-back on
    `[dlogBase, dlogBase+n)`.  So positions `dlogBase+(n+1) <= p < addBase` (bits of
    `Q_dlog` strictly above `n`, plus the gap) are untouched by BOTH gates. -/
theorem contigCompressStep_frame_above (dlogBase addBase nlow p n : Nat) (f : Nat → Bool)
    (hgap : dlogBase + (n + 1) ≤ addBase) (q : Nat)
    (hq : q < dlogBase ∨ (dlogBase + (n + 1) ≤ q ∧ q < addBase)) :
    Gate.applyNat (contigCompressStep dlogBase addBase nlow p n) f q = f q := by
  set c := (p - 1) <<< (n - nlow) with hc
  have hstepeq : Gate.applyNat (contigCompressStep dlogBase addBase nlow p n) f
      = Gate.applyNat (contigGatedAddBackGate dlogBase addBase n c)
          (Gate.applyNat (contigSubConstGate dlogBase addBase n c) f) := rfl
  rw [hstepeq]
  rw [contigGatedAddBackGate_frame_above dlogBase addBase n c _ (by omega) q (by omega)]
  rw [contigSubConstGate_frame_above dlogBase addBase n c f hgap q hq]

/-- **`contigCompressStep` frames SCRATCH wires strictly above the level-`n` block**
    (`q >= addBase + (n+2)`).  Both sub-gates only touch the addend `[addBase, addBase+n+1)`
    and carry `addBase+(n+1)`; any wire at `addBase+(n+2)` or above is framed by
    `prepConst_frame` / `prepMasked_frame` (prepare/unprepare) and `relocated_frame`
    (both adders run at width `<= n+1`, block top `addBase+(n+1)`). -/
theorem contigCompressStep_frame_scratch_hi (dlogBase addBase nlow p n : Nat) (f : Nat → Bool)
    (hgap : dlogBase + (n + 1) ≤ addBase) (q : Nat) (hq : addBase + (n + 2) ≤ q) :
    Gate.applyNat (contigCompressStep dlogBase addBase nlow p n) f q = f q := by
  set c := (p - 1) <<< (n - nlow) with hc
  set g1 := Gate.applyNat (contigSubConstGate dlogBase addBase n c) f with hg1
  -- subtract frames q: prepConst (width n+1) frames it, adder (width n+1, top addBase+n+1) frames it
  have hg1_q : g1 q = f q := by
    rw [hg1]
    set d := 2 ^ (n + 1) - c with hd
    have hpf : ∀ g : Nat → Bool, Gate.applyNat (prepConst addBase d (n + 1)) g q = g q :=
      fun g => prepConst_frame addBase d g (n + 1) q (fun i hi => by omega)
    set p1 := Gate.applyNat (prepConst addBase d (n + 1)) f with hp1def
    set p2 := Gate.applyNat (relocatedAdderCircuit dlogBase addBase (n + 1)) p1 with hp2def
    have hp2_q : p2 q = f q := by
      rw [hp2def, relocated_frame (n + 1) dlogBase addBase p1 q hgap (by unfold inBlock; omega),
          hp1def, hpf f]
    show Gate.applyNat (prepConst addBase d (n + 1))
      (Gate.applyNat (relocatedAdderCircuit dlogBase addBase (n + 1))
        (Gate.applyNat (prepConst addBase d (n + 1)) f)) q = f q
    rw [← hp1def, ← hp2def, hpf p2, hp2_q]
  -- add-back frames q: prepMasked (width n) frames it, adder (width n, top addBase+n) frames it
  have hstepeq : Gate.applyNat (contigCompressStep dlogBase addBase nlow p n) f q
      = Gate.applyNat (contigGatedAddBackGate dlogBase addBase n c) g1 q := rfl
  rw [hstepeq]
  set ctrlIdx := dlogBase + n with hctrlIdx
  have hpf : ∀ g : Nat → Bool, Gate.applyNat (prepMasked ctrlIdx addBase c n) g q = g q :=
    fun g => prepMasked_frame ctrlIdx addBase c g n q (fun i hi => by omega)
  set h1 := Gate.applyNat (prepMasked ctrlIdx addBase c n) g1 with hh1
  set h2 := Gate.applyNat (relocatedAdderCircuit dlogBase addBase n) h1 with hh2
  have hh2_q : h2 q = f q := by
    rw [hh2, relocated_frame n dlogBase addBase h1 q (by omega) (by unfold inBlock; omega),
        hh1, hpf g1, hg1_q]
  show Gate.applyNat (prepMasked ctrlIdx addBase c n)
    (Gate.applyNat (relocatedAdderCircuit dlogBase addBase n)
      (Gate.applyNat (prepMasked ctrlIdx addBase c n) g1)) q = f q
  rw [← hh1, ← hh2, hpf h2, hh2_q]

/-- **`contigCompressStep` returns the low addend block clean** (the level-`n` and
    level-`n+1` addend positions used by the two sub-gates are all restored). -/
theorem contigCompressStep_addend_clean (dlogBase addBase nlow p n : Nat) (f : Nat → Bool)
    (hgap : dlogBase + (n + 1) ≤ addBase) (hcn : dlogBase + n < addBase)
    (haddend : ∀ i, i < n + 1 → f (addBase + i) = false)
    (hcarry : f (addBase + (n + 1)) = false)
    (i : Nat) (hi : i < n + 1) :
    Gate.applyNat (contigCompressStep dlogBase addBase nlow p n) f (addBase + i) = false := by
  set c := (p - 1) <<< (n - nlow) with hc
  set g1 := Gate.applyNat (contigSubConstGate dlogBase addBase n c) f with hg1
  -- after the subtract: low n+1 addend + carry restored clean
  have hg1_add : ∀ k, k < n + 1 → g1 (addBase + k) = false := fun k hk => by
    rw [hg1]; exact contigSubConstGate_addend_clean dlogBase addBase n c f hgap haddend k hk
  have hg1_carry : g1 (addBase + (n + 1)) = false := by
    rw [hg1]; exact contigSubConstGate_carry_clean dlogBase addBase n c f hgap hcarry
  have hstepeq : Gate.applyNat (contigCompressStep dlogBase addBase nlow p n) f
      = Gate.applyNat (contigGatedAddBackGate dlogBase addBase n c) g1 := rfl
  rw [hstepeq]
  by_cases hin : i < n
  · exact contigGatedAddBackGate_addend_clean dlogBase addBase n c g1 (by omega) hcn
      (fun k hk => hg1_add k (by omega)) i hin
  · have hieq : i = n := by omega
    rw [hieq]
    -- position addBase+n is the add-back gate's CARRY position: returned clean
    exact contigGatedAddBackGate_carry_clean dlogBase addBase n c g1 (by omega) hcn
      (hg1_add n (by omega))

/-- **`contigCompressStep` returns its carry ancilla (`addBase+(n+1)`) clean.**
    The subtract restores it; the add-back (running at width `n`, carry at
    `addBase+n < addBase+(n+1)`) frames it. -/
theorem contigCompressStep_carry_clean (dlogBase addBase nlow p n : Nat) (f : Nat → Bool)
    (hgap : dlogBase + (n + 1) ≤ addBase) (hcn : dlogBase + n < addBase)
    (haddend : ∀ i, i < n + 1 → f (addBase + i) = false)
    (hcarry : f (addBase + (n + 1)) = false) :
    Gate.applyNat (contigCompressStep dlogBase addBase nlow p n) f (addBase + (n + 1)) = false := by
  set c := (p - 1) <<< (n - nlow) with hc
  set g1 := Gate.applyNat (contigSubConstGate dlogBase addBase n c) f with hg1
  have hg1_carry : g1 (addBase + (n + 1)) = false := by
    rw [hg1]; exact contigSubConstGate_carry_clean dlogBase addBase n c f hgap hcarry
  have hstepeq : Gate.applyNat (contigCompressStep dlogBase addBase nlow p n) f
      = Gate.applyNat (contigGatedAddBackGate dlogBase addBase n c) g1 := rfl
  rw [hstepeq]
  -- add-back gate frames addBase+(n+1): its wires are all < addBase+n+1, so we reuse
  -- the masked-prepare/adder frames directly.
  set ctrlIdx := dlogBase + n with hctrlIdx
  have hpf : ∀ g : Nat → Bool,
      Gate.applyNat (prepMasked ctrlIdx addBase c n) g (addBase + (n + 1)) = g (addBase + (n + 1)) :=
    fun g => prepMasked_frame ctrlIdx addBase c g n (addBase + (n + 1)) (fun i hi => by omega)
  set h1 := Gate.applyNat (prepMasked ctrlIdx addBase c n) g1 with hh1
  set h2 := Gate.applyNat (relocatedAdderCircuit dlogBase addBase n) h1 with hh2
  have hh2_carry : h2 (addBase + (n + 1)) = false := by
    rw [hh2, relocated_frame n dlogBase addBase h1 (addBase + (n + 1)) (by omega)
          (by unfold inBlock; omega), hh1, hpf g1]
    exact hg1_carry
  have hfinal : Gate.applyNat (contigGatedAddBackGate dlogBase addBase n c) g1
      = Gate.applyNat (prepMasked ctrlIdx addBase c n) h2 := by
    show Gate.applyNat (prepMasked ctrlIdx addBase c n)
      (Gate.applyNat (relocatedAdderCircuit dlogBase addBase n)
        (Gate.applyNat (prepMasked ctrlIdx addBase c n) g1)) = _
    rw [← hh1, ← hh2]
  rw [hfinal, hpf h2]; exact hh2_carry

/-- **★ FULL-REGISTER COMPRESS STEP VALUE.**  On a clean-scratch input where
    `Q_dlog`'s low `bits` bits decode to `Q` (with `n + 1 <= bits`), the LITERAL
    compress step maps the WHOLE `Q_dlog` register value to `stepRegVal Q c n`
    (`c = (p-1) << (n-nlow)`) -- the exact per-step arithmetic long-division update
    on the full register.  Proof: split the decode at `n+1`; the low `n+1` bits =
    the sub/add-back result (via `contigCompressStep_val` for the low `n`, and the
    subtract's bit `n` for bit `n`), the high bits `[n+1, bits)` are framed. -/
theorem contigCompressStep_regval (dlogBase addBase nlow p n : Nat) (bits : Nat)
    (Q : Nat) (f : Nat → Bool)
    (hgap : dlogBase + bits ≤ addBase) (hnb : n + 1 ≤ bits) (hp1 : 1 < p)
    (hcn : (p - 1) <<< (n - nlow) < 2 ^ n)
    (haddend : ∀ i, i < n + 1 → f (addBase + i) = false)
    (hcarry : f (addBase + (n + 1)) = false)
    (hQ : decodeReg (fun i => dlogBase + i) bits f = Q) :
    decodeReg (fun i => dlogBase + i) bits
        (Gate.applyNat (contigCompressStep dlogBase addBase nlow p n) f)
      = stepRegVal Q ((p - 1) <<< (n - nlow)) n := by
  -- Q_dlog high bits [dlogBase+(n+1), dlogBase+bits) all sit below addBase, so both
  -- sub-gates (running at width n+1) frame them.  The sub-gates themselves only need
  -- the weaker gap dlogBase+(n+1) <= addBase.
  have hgapn : dlogBase + (n + 1) ≤ addBase := by omega
  set c := (p - 1) <<< (n - nlow) with hc
  set g' := Gate.applyNat (contigCompressStep dlogBase addBase nlow p n) f with hg'
  set V := decodeReg (fun i => dlogBase + i) (n + 1) f with hVdef
  -- The low n+1 decode of `f` is `lowbits Q (n+1)`.
  have hVlow : V = lowbits Q (n + 1) := by
    rw [hVdef]
    unfold lowbits
    rw [decodeReg_eq_mod_of_testBit (fun i => dlogBase + i) (n + 1) Q f (fun i hi => ?_)]
    rw [← hQ, decodeReg_testBit (fun i => dlogBase + i) bits f i (by omega)]
  -- STEP value on the low `n` bits (from the proven per-step lemma).
  have hlown : decodeReg (fun i => dlogBase + i) n g'
      = stepLowN V c n := by
    rw [hg']
    exact contigCompressStep_val dlogBase addBase nlow p n V f hgapn hp1 hcn haddend hcarry hVdef
  -- The value of intermediate `V1` (the subtract result mod 2^(n+1)).
  set V1 := (V + (2 ^ (n + 1) - c)) % 2 ^ (n + 1) with hV1def
  -- bit `n` of `g'`: the add-back frames the control `dlogBase+n`, so it equals the
  -- subtract's bit `n`, which is `V1.testBit n`.
  have hg'_bitn : g' (dlogBase + n) = V1.testBit n := by
    -- decompose the step
    set g1 := Gate.applyNat (contigSubConstGate dlogBase addBase n c) f with hg1
    have hstepeq : g' = Gate.applyNat (contigGatedAddBackGate dlogBase addBase n c) g1 := by
      rw [hg']; rfl
    have hg1_bitn : g1 (dlogBase + n) = V1.testBit n := by
      rw [← decodeReg_testBit (fun i => dlogBase + i) (n + 1) g1 n (by omega)]
      rw [hg1]
      have := contigSubConstGate_val dlogBase addBase n c V f hgapn
        (by rw [hc, Nat.shiftLeft_eq]; exact Nat.mul_pos (by omega) (by positivity))
        (by have h1 : (2:Nat) ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega); omega)
        haddend hcarry hVdef
      rw [this, ← hV1def]
    rw [hstepeq]
    rw [contigGatedAddBackGate_frame_above dlogBase addBase n c g1 (by omega) (dlogBase + n)
          (by omega)]
    exact hg1_bitn
  -- The high bits [n+1, bits) are framed.
  have hhigh : decodeReg (fun i => dlogBase + (n + 1) + i) (bits - (n + 1)) g'
      = decodeReg (fun i => dlogBase + (n + 1) + i) (bits - (n + 1)) f := by
    refine decodeReg_ext _ _ _ _ (fun i hi => ?_)
    rw [hg']
    exact contigCompressStep_frame_above dlogBase addBase nlow p n f hgapn
      (dlogBase + (n + 1) + i) (by omega)
  -- Assemble: split both sides at n+1.
  rw [decodeReg_split dlogBase bits (n + 1) hnb g', hhigh]
  -- LHS low n+1 = (low n) + bit n * 2^n = stepLowN V c n + (if V1.testBit n then 2^n else 0)
  have hg'_lown1 : decodeReg (fun i => dlogBase + i) (n + 1) g'
      = decodeReg (fun i => dlogBase + i) n g' + (if g' (dlogBase + n) then 2 ^ n else 0) := by
    rw [decodeReg_split dlogBase (n + 1) n (by omega) g']
    simp only [Nat.add_sub_cancel_left]
    congr 1
    -- decodeReg (fun i => dlogBase+n+i) 1 g' = if g'(dlogBase+n) then 1 else 0
    have hone : decodeReg (fun i => dlogBase + n + i) 1 g'
        = (if g' (dlogBase + n) then 1 else 0) := by
      unfold decodeReg
      simp only [List.range_one, List.foldl_cons, List.foldl_nil, Nat.zero_add, Nat.add_zero,
        pow_zero]
    rw [hone]
    by_cases hb : g' (dlogBase + n)
    · rw [if_pos hb, if_pos hb, Nat.mul_one]
    · rw [if_neg hb, if_neg hb, Nat.mul_zero]
  rw [hg'_lown1, hlown, hg'_bitn]
  -- Convert the high decode of `f` to `Q / 2^(n+1)`.
  have hfhigh : decodeReg (fun i => dlogBase + (n + 1) + i) (bits - (n + 1)) f
      = Q / 2 ^ (n + 1) := by
    have hsplit := decodeReg_split dlogBase bits (n + 1) hnb f
    rw [hQ] at hsplit
    have hlow : decodeReg (fun i => dlogBase + i) (n + 1) f = Q % 2 ^ (n + 1) := by
      rw [decodeReg_eq_mod_of_testBit (fun i => dlogBase + i) (n + 1) Q f (fun i hi => ?_)]
      rw [← hQ, decodeReg_testBit (fun i => dlogBase + i) bits f i (by omega)]
    rw [hlow] at hsplit
    have hdm : Q = 2 ^ (n + 1) * (Q / 2 ^ (n + 1)) + Q % 2 ^ (n + 1) :=
      (Nat.div_add_mod Q (2 ^ (n + 1))).symm
    have hpos : 0 < 2 ^ (n + 1) := by positivity
    have : 2 ^ (n + 1) * decodeReg (fun i => dlogBase + (n + 1) + i) (bits - (n + 1)) f
        = 2 ^ (n + 1) * (Q / 2 ^ (n + 1)) := by omega
    exact Nat.eq_of_mul_eq_mul_left hpos this
  rw [hfhigh]
  -- The LHS is now the exact low/bit/high assembly of `stepRegVal_split`; align both.
  -- Rewrite `V = lowbits Q (n+1)` and `V1` in terms of `lowbits Q (n+1)`.
  have hstepLowNeq : stepLowN V c n
      = (V1 % 2 ^ n + (if V1.testBit n then c else 0)) % 2 ^ n := by
    rw [hV1def]; rfl
  have hV1eqbit : V1 = (lowbits Q (n + 1) + (2 ^ (n + 1) - c)) % 2 ^ (n + 1) := by
    rw [hV1def, hVlow]
  rw [hstepLowNeq, stepRegVal_split Q c n, ← hV1eqbit]

/-============================================================================
  PART 3 -- THE LOOP2 INVARIANT + A GENERIC `Gate.seq`-FOLD BRIDGE.

  `rowLoop2Contig` folds `contigCompressStep` via `Gate.seq g (step n)` over the
  list `(List.range (bits-nlow)).reverse.map (fun t => nlow+t)` -- the SAME list
  that the arithmetic `compressReg` folds `stepRegVal` over.  We thread a
  full-register-value + scratch-clean invariant step by step (each circuit step =
  one arithmetic `stepRegVal`), reproducing `compressReg`.
============================================================================-/

/-- **The loop2 clean invariant** at register value `Q`: `Q_dlog`'s low `bits` bits
    decode to `Q`, and the addend block `[addBase, addBase+bits)` plus its carry
    `addBase+bits` are clean.  (These are the only scratch wires the two sub-gates
    touch, at every level `n < bits`; the level-`n` gate uses addend `[..n+1)`
    and carry at `..n+1 <= bits`.) -/
def Loop2Inv (dlogBase addBase bits : Nat) (Q : Nat) (f : Nat → Bool) : Prop :=
  decodeReg (fun i => dlogBase + i) bits f = Q
  ∧ (∀ i, i < bits → f (addBase + i) = false)
  ∧ f (addBase + bits) = false

/-- **★ ONE COMPRESS STEP re-establishes `Loop2Inv`, `Q -> stepRegVal Q c n`.**
    From `Loop2Inv` at value `Q` (all addend/carry scratch clean), for any level
    `n` with `nlow <= n < bits` and the regime `c = (p-1)<<(n-nlow) < 2^n`, ONE
    `contigCompressStep` at level `n`:
    * advances the full register to `stepRegVal Q c n`, and
    * re-establishes `Loop2Inv` (addend/carry restored clean for the next level).
    PROOF: `contigCompressStep_regval` (value) + `_addend_clean` / `_carry_clean`
    (scratch restored). -/
theorem contigCompressStep_returns_clean
    (dlogBase addBase bits nlow p : Nat)
    (hgap : dlogBase + bits ≤ addBase) (hp1 : 1 < p)
    (n : Nat) (hn_lo : nlow ≤ n) (hn_hi : n < bits)
    (hcn : (p - 1) <<< (n - nlow) < 2 ^ n)
    (Q : Nat) (f : Nat → Bool)
    (hInv : Loop2Inv dlogBase addBase bits Q f) :
    Loop2Inv dlogBase addBase bits (stepRegVal Q ((p - 1) <<< (n - nlow)) n)
      (Gate.applyNat (contigCompressStep dlogBase addBase nlow p n) f) := by
  obtain ⟨hQ, haddend, hcarry⟩ := hInv
  have hgapn : dlogBase + (n + 1) ≤ addBase := by omega
  have hcnlt : dlogBase + n < addBase := by omega
  -- the level-n addend uses positions [addBase, addBase+n+1) and carry addBase+(n+1).
  -- Note n+1 <= bits (from n < bits), so the carry addBase+(n+1) is either an addend
  -- wire (n+1 < bits) or the Loop2Inv carry field (n+1 = bits) -- both clean.
  have haddend_n : ∀ i, i < n + 1 → f (addBase + i) = false := fun i hi => haddend i (by omega)
  have hcarry_n : f (addBase + (n + 1)) = false := by
    by_cases hnb1 : n + 1 < bits
    · exact haddend (n + 1) hnb1
    · have : n + 1 = bits := by omega
      rw [this]; exact hcarry
  refine ⟨?_, ?_, ?_⟩
  · -- value
    exact contigCompressStep_regval dlogBase addBase nlow p n bits Q f hgap (by omega) hp1 hcn
      haddend_n hcarry_n hQ
  · -- addend block clean
    intro i hi
    by_cases hile : i < n + 1
    · exact contigCompressStep_addend_clean dlogBase addBase nlow p n f hgapn hcnlt
        haddend_n hcarry_n i hile
    · -- i >= n+1 (and i < bits).  Three cases at position addBase+i:
      by_cases hi1 : i = n + 1
      · -- carry position of the level-n gate: returned clean
        rw [hi1]; exact contigCompressStep_carry_clean dlogBase addBase nlow p n f hgapn hcnlt
          haddend_n hcarry_n
      · -- i > n+1: addBase+i >= addBase+(n+2) is a scratch wire above the level-n block, framed
        rw [contigCompressStep_frame_scratch_hi dlogBase addBase nlow p n f hgapn (addBase + i)
              (by omega)]
        exact haddend i hi
  · -- carry at addBase+bits clean
    by_cases hbn1 : bits = n + 1
    · -- addBase+bits is the level-n carry position: returned clean
      rw [hbn1]; exact contigCompressStep_carry_clean dlogBase addBase nlow p n f hgapn hcnlt
        haddend_n hcarry_n
    · -- bits > n+1: addBase+bits >= addBase+(n+2) is a scratch wire above the block, framed
      rw [contigCompressStep_frame_scratch_hi dlogBase addBase nlow p n f hgapn (addBase + bits)
            (by omega)]
      exact hcarry

/-- **★ GENERIC `Gate.seq`-FOLD BRIDGE (over an arbitrary level list).**  If a
    state predicate `Inv` at value `Q` is preserved by each level-`n` step,
    advancing `Q -> stepFn Q n`, then folding `Gate.seq g (step n)` over a list
    `ns` transforms `Inv Q0 f` into `Inv (ns.foldl stepFn Q0) (applyNat (fold) f)`.
    This is the arithmetic fold `foldl stepFn` mirrored on the circuit side. -/
theorem gate_seq_fold_bridge
    (Inv : Nat → (Nat → Bool) → Prop) (step : Nat → Gate) (stepFn : Nat → Nat → Nat)
    (hstep : ∀ n Q f, Inv Q f → Inv (stepFn Q n) (Gate.applyNat (step n) f)) :
    ∀ (ns : List Nat) (Q0 : Nat) (f : Nat → Bool), Inv Q0 f →
      Inv (ns.foldl (fun Q n => stepFn Q n) Q0)
          (Gate.applyNat (ns.foldl (fun g n => Gate.seq g (step n)) Gate.I) f) := by
  intro ns
  induction ns using List.reverseRecOn with
  | nil => intro Q0 f hf; simpa [Gate.applyNat] using hf
  | append_singleton ns n ih =>
    intro Q0 f hf
    rw [List.foldl_append, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [Gate.applyNat_seq]
    exact hstep n _ _ (ih Q0 f hf)

/-============================================================================
  PART A -- THE LOOP2 FOLD SEAM (rowLoop2Contig realizes compressReg).
============================================================================-/

/-- **★ PART A HEADLINE -- `rowLoop2Contig` realizes the compress to `D mod (p-1)`.**
    On a clean input (`Q_dlog` contiguous-decodes to `D`, addend/carry scratch
    clean), with the validity regime (`1 < p`, `p-1 < 2^nlow`, `nlow <= bits`,
    `D < (p-1)*2^(bits-nlow)`) and the gap `dlogBase+bits <= addBase`, the SYNTACTIC
    compress circuit `rowLoop2Contig` lands

      decodeReg (fun i => dlogBase+i) nlow (applyNat rowLoop2Contig f) = D % (p-1)

    -- its low `nlow` bits hold `D mod (p-1)`.  AND it returns the addend/carry
    scratch clean (`Loop2Inv` re-established, for reuse + `unloop2`).

    PROOF: the generic `Gate.seq`-fold bridge threads `Loop2Inv` + the full register
    value through each level (each step = one `stepRegVal`, via
    `contigCompressStep_returns_clean`), reproducing the arithmetic fold
    `compressReg`; then `compressReg_mod` gives the low `nlow` bits = `D % (p-1)`. -/
theorem rowLoop2Contig_compress_val (dlogBase addBase bits nlow p D : Nat)
    (hgap : dlogBase + bits ≤ addBase) (hp : 1 < p) (hpn : p - 1 < 2 ^ nlow)
    (hnb : nlow ≤ bits) (hD : D < (p - 1) * 2 ^ (bits - nlow))
    (f : Nat → Bool)
    (hInv : Loop2Inv dlogBase addBase bits D f) :
    decodeReg (fun i => dlogBase + i) nlow
        (Gate.applyNat (rowLoop2Contig dlogBase addBase bits nlow p) f)
      = D % (p - 1)
    ∧ Loop2Inv dlogBase addBase bits (compressReg D bits nlow p)
        (Gate.applyNat (rowLoop2Contig dlogBase addBase bits nlow p) f) := by
  -- the level list
  set ns := (List.range (bits - nlow)).reverse.map (fun t => nlow + t) with hns
  -- every level `n` in `ns` satisfies nlow <= n < bits and the threshold bound
  have hlevels : ∀ n, n ∈ ns → nlow ≤ n ∧ n < bits := by
    intro n hn
    rw [hns] at hn
    simp only [List.mem_map, List.mem_reverse, List.mem_range] at hn
    obtain ⟨t, ht, rfl⟩ := hn
    exact ⟨by omega, by omega⟩
  have hthresh : ∀ n, nlow ≤ n → (p - 1) <<< (n - nlow) < 2 ^ n := by
    intro n hn
    rw [Nat.shiftLeft_eq]
    have hpos : 0 < 2 ^ (n - nlow) := pow_pos (by norm_num) _
    calc (p - 1) * 2 ^ (n - nlow) < 2 ^ nlow * 2 ^ (n - nlow) :=
          Nat.mul_lt_mul_of_lt_of_le hpn (le_refl _) hpos
      _ = 2 ^ n := by rw [← pow_add]; congr 1; omega
  -- The generic bridge shape, specialised to `Loop2Inv` and threading the FULL register
  -- value: each valid level's circuit step = one arithmetic `stepRegVal`
  -- (`contigCompressStep_returns_clean`), so the whole fold reproduces `compressReg`.  We
  -- run it over `ns` by the same reverse-list induction as `gate_seq_fold_bridge`, carrying
  -- the level-validity side-condition (every level in `ns` satisfies `nlow <= n < bits`).
  have hbridge : ∀ (ms : List Nat), (∀ n, n ∈ ms → nlow ≤ n ∧ n < bits) →
      ∀ (Q0 : Nat) (g : Nat → Bool), Loop2Inv dlogBase addBase bits Q0 g →
        Loop2Inv dlogBase addBase bits
            (ms.foldl (fun Q n => stepRegVal Q ((p - 1) <<< (n - nlow)) n) Q0)
            (Gate.applyNat (ms.foldl (fun gg n =>
              Gate.seq gg (contigCompressStep dlogBase addBase nlow p n)) Gate.I) g) := by
    intro ms
    induction ms using List.reverseRecOn with
    | nil => intro _ Q0 g hg; simpa [Gate.applyNat] using hg
    | append_singleton ms n ih =>
      intro hvalid Q0 g hg
      rw [List.foldl_append, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [Gate.applyNat_seq]
      have hvalid' : ∀ k, k ∈ ms → nlow ≤ k ∧ k < bits :=
        fun k hk => hvalid k (List.mem_append_left _ hk)
      have hn : nlow ≤ n ∧ n < bits := hvalid n (by simp)
      have hstep := ih hvalid' Q0 g hg
      exact contigCompressStep_returns_clean dlogBase addBase bits nlow p hgap hp n hn.1 hn.2
        (hthresh n hn.1) _ _ hstep
  -- run on ns
  have hout := hbridge ns hlevels D f hInv
  -- the fold value is exactly compressReg (same list, same stepFn)
  have hfoldeq : ns.foldl (fun Q n => stepRegVal Q ((p - 1) <<< (n - nlow)) n) D
      = compressReg D bits nlow p := by
    rw [hns]; rfl
  rw [hfoldeq] at hout
  -- the circuit fold is exactly rowLoop2Contig applyNat (same list, same step)
  have hcircuit : Gate.applyNat (ns.foldl (fun gg n =>
        Gate.seq gg (contigCompressStep dlogBase addBase nlow p n)) Gate.I) f
      = Gate.applyNat (rowLoop2Contig dlogBase addBase bits nlow p) f := by
    rw [hns]; rfl
  rw [hcircuit] at hout
  refine ⟨?_, hout⟩
  -- read off the low nlow bits from Loop2Inv's value field = compressReg, then compressReg_mod
  obtain ⟨hval, _, _⟩ := hout
  have hlow : decodeReg (fun i => dlogBase + i) nlow
      (Gate.applyNat (rowLoop2Contig dlogBase addBase bits nlow p) f)
      = compressReg D bits nlow p % 2 ^ nlow := by
    rw [decodeReg_eq_mod_of_testBit (fun i => dlogBase + i) nlow (compressReg D bits nlow p) _
          (fun i hi => ?_)]
    rw [← hval, decodeReg_testBit (fun i => dlogBase + i) bits _ i (by omega)]
  rw [hlow, compressReg_mod bits nlow p D hp hpn hnb hD]

/-============================================================================
  PART B -- LOOP1 -> LOOP2 IN-PLACE COMPOSITION (the milestone).

  loop1 and loop2 share the layout.  loop1's restored `ContigWindowInv` at value
  `D` IMPLIES loop2's `Loop2Inv` at value `D` (scratch clean + Q_dlog = D
  contiguous).  So `EGate.seq loop1 loop2` compresses the windowed dlog sum to
  `D mod (p-1)` in `Q_dlog`'s low `nlow` bits.
============================================================================-/

/-- **★ THE LOAD-BEARING BRIDGE -- loop1's restored invariant IS loop2's clean input.**
    `ContigWindowInv ... s f` (loop1's clean-state) gives, on the SAME layout, exactly
    `Loop2Inv dlogBase addBase bits s f`: the addend block `[addBase, addBase+bits)`
    and its carry `addBase+bits` are clean (loop1's `haddend`/`hcarry` fields), and
    `Q_dlog` contiguous-decodes to `s` (loop1's `hdlog` field).  This is where the
    IN-PLACE THREADING is genuine: the two loops share `dlogBase`/`addBase`. -/
theorem contigWindowInv_implies_loop2_clean
    (w bits dlogBase addBase ancBase addrBase yBase e s : Nat) (f : Nat → Bool)
    (hInv : ContigWindowInv w bits dlogBase addBase ancBase addrBase yBase e s f) :
    Loop2Inv dlogBase addBase bits s f := by
  obtain ⟨_, _, haddend, hcarry, _, hdlog, _, _⟩ := hInv
  exact ⟨hdlog, haddend, hcarry⟩

/-- **★ PART B HEADLINE -- loop1 ; loop2 compresses the windowed dlog sum in place.**
    Placed on the SAME reused layout, from a clean `ContigWindowInv` input with
    `Q_dlog = dlog0` (dlog0 = 0 in the paper for a fresh prime; general here), the
    composed circuit `EGate.seq (rowLoop1Contig ...) (EGate.base (rowLoop2Contig ...))`
    lands

      decodeReg (fun i => dlogBase+i) nlow (applyNat (loop1 ; loop2) f)
        = ((dlog0 + Sum_j Tfam j [window w e j]) % 2^bits) % (p-1)

    = the REDUCED windowed dlog sum in `Q_dlog`'s low `nlow` bits (loop3's exponent
    S).  The regime `D < (p-1)*2^(bits-nlow)` (the dlog-fits-the-accumulator
    condition, `D = (dlog0 + Sum) % 2^bits`) is carried as a hypothesis.

    PROOF: `rowLoop1Contig_dlog_val` (loop1 output `D`, `ContigWindowInv` restored) ->
    `contigWindowInv_implies_loop2_clean` (that state is loop2's clean input) ->
    `rowLoop2Contig_compress_val` (loop2 compresses `D` to `D % (p-1)`).  The
    in-place threading is genuine: loop1 WRITES `Q_dlog` and restores the shared
    addend/carry scratch clean; loop2 READS that SAME `Q_dlog` and reuses that SAME
    scratch. -/
theorem rowLoop12_compose_val
    (w bits dlogBase addBase ancBase addrBase yBase e numWin nlow p : Nat)
    (Tfam : Nat → Nat → Nat) (dlog0 : Nat)
    (hw : 0 < w)
    (hL : ∀ j, ContigLayout w bits dlogBase addBase ancBase addrBase yBase j)
    (hTb : ∀ j, Tfam j (window w e j) < 2 ^ bits)
    (hgap : dlogBase + bits ≤ addBase)
    (hp : 1 < p) (hpn : p - 1 < 2 ^ nlow) (hnb : nlow ≤ bits)
    (hDreg : ((dlog0 + (Finset.range numWin).sum (fun j => Tfam j (window w e j))) % 2 ^ bits)
              < (p - 1) * 2 ^ (bits - nlow))
    (f : Nat → Bool)
    (hf : ContigWindowInv w bits dlogBase addBase ancBase addrBase yBase e dlog0 f) :
    decodeReg (fun i => dlogBase + i) nlow
        (EGate.applyNat
          (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
            (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p))) f)
      = ((dlog0 + (Finset.range numWin).sum (fun j => Tfam j (window w e j))) % 2 ^ bits)
          % (p - 1) := by
  -- name the loop1 output value D
  set D := (dlog0 + (Finset.range numWin).sum (fun j => Tfam j (window w e j))) % 2 ^ bits with hDdef
  -- STEP 1: loop1 lands Q_dlog = D and re-establishes ContigWindowInv (scratch clean)
  obtain ⟨_, hInvOut⟩ := rowLoop1Contig_dlog_val w bits dlogBase addBase ancBase addrBase yBase
    e numWin Tfam hw hL hTb dlog0 f hf
  -- STEP 2: loop1's restored ContigWindowInv IS loop2's clean input Loop2Inv at D
  set f1 := EGate.applyNat (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase
    Tfam numWin) f with hf1
  have hLoop2In : Loop2Inv dlogBase addBase bits D f1 :=
    contigWindowInv_implies_loop2_clean w bits dlogBase addBase ancBase addrBase yBase e D f1
      hInvOut
  -- STEP 3: loop2 compresses D to D % (p-1) in the low nlow bits, ON THE SAME Q_dlog
  have hcompose : EGate.applyNat
      (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
        (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p))) f
      = Gate.applyNat (rowLoop2Contig dlogBase addBase bits nlow p) f1 := by
    show Gate.applyNat (rowLoop2Contig dlogBase addBase bits nlow p)
      (EGate.applyNat (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin) f)
      = _
    rw [← hf1]
  rw [hcompose]
  have h := (rowLoop2Contig_compress_val dlogBase addBase bits nlow p D hgap hp hpn hnb
    hDreg f1 hLoop2In).1
  rw [h]

/-============================================================================
  PART 5 -- NON-VACUITY (concrete instances tying to the validated model).
============================================================================-/

/-- A literal clean loop2 input: `Q_dlog`'s low `bits` bits hold `D` at `dlogBase`;
    the addend block `[addBase, addBase+bits]` (incl. carry) is clean; everything
    else `false`. -/
def loop2CleanInput (dlogBase addBase bits D : Nat) : Nat → Bool := fun q =>
  if dlogBase ≤ q ∧ q < dlogBase + bits then D.testBit (q - dlogBase) else false

/-- **The literal clean loop2 input satisfies `Loop2Inv` at `D`** (given `D < 2^bits`,
    and `addBase` disjoint above `Q_dlog`). -/
theorem loop2CleanInput_inv (dlogBase addBase bits D : Nat)
    (hgap : dlogBase + bits ≤ addBase) (hD : D < 2 ^ bits) :
    Loop2Inv dlogBase addBase bits D (loop2CleanInput dlogBase addBase bits D) := by
  set F := loop2CleanInput dlogBase addBase bits D with hF
  refine ⟨?_, ?_, ?_⟩
  · rw [decodeReg_eq_mod_of_testBit (fun i => dlogBase + i) bits D F (fun i hi => ?_),
        Nat.mod_eq_of_lt hD]
    simp only [hF, loop2CleanInput]
    rw [if_pos ⟨by omega, by omega⟩]; congr 1; omega
  · intro i hi
    simp only [hF, loop2CleanInput]; rw [if_neg (by omega)]
  · simp only [hF, loop2CleanInput]; rw [if_neg (by omega)]

/-- **★ PART A NON-VACUITY.**  At `p=5` (`p-1=4`), `bits=6`, `nlow=3`, `D=13`,
    `dlogBase=0`, `addBase=6` (so the gap holds), on the literal clean input the
    loop2 circuit's low `nlow` bits = `13 mod 4 = 1` -- a fully literal instance of
    PART A tied to the validated arithmetic model (`compressReg_witness`). -/
theorem rowLoop2Contig_compress_val_witness :
    decodeReg (fun i => (0 : Nat) + i) 3
        (Gate.applyNat (rowLoop2Contig 0 6 6 3 5) (loop2CleanInput 0 6 6 13))
      = 13 % (5 - 1) := by
  have hInv : Loop2Inv 0 6 6 13 (loop2CleanInput 0 6 6 13) :=
    loop2CleanInput_inv 0 6 6 13 (by norm_num) (by norm_num)
  have h := (rowLoop2Contig_compress_val 0 6 6 3 5 13 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (loop2CleanInput 0 6 6 13) hInv).1
  exact h

/-- **★ PART B NON-VACUITY (loop1 ; loop2 on the LITERAL two-window circuit).**  On
    the loop1 fold's literal clean two-window input (`w=2`, `bits=6`, `e=13`,
    `dlog0=5`, `Tfam j v = 2v + j%3`, `numWin=2`, reusing `contigFoldInput` from the
    loop1 fold), composed with loop2 at `p=5` (`p-1=4`), `nlow=3`, the composed
    circuit's low `nlow` bits equal `((5 + 2 + 7) % 2^6) % (5-1) = 14 % 4 = 2` -- the
    REDUCED windowed dlog sum, on the SAME reused `Q_dlog`, tied to the validated
    simulator (loop1 sum 14, loop2 reduces mod p-1).  Regime: `14 < 4*2^3 = 32`. -/
theorem rowLoop12_compose_val_witness :
    decodeReg (fun i => 1 + i) 3
        (EGate.applyNat
          (EGate.seq
            (rowLoop1Contig 2 6 1 (1 + 6) (1 + 2 * 6 + 1 + 2) (1 + 2 * 6 + 1)
              (1 + 2 * 6 + 1 + 2 * 2) (fun j v => 2 * v + j % 3) 2)
            (EGate.base (rowLoop2Contig 1 (1 + 6) 6 3 5)))
          (contigFoldInput 2 6 5 13))
      = ((5 + (Finset.range 2).sum (fun j => (fun j (v : Nat) => 2 * v + j % 3) j (window 2 13 j)))
          % 2 ^ 6) % (5 - 1)
    ∧ ((5 + (Finset.range 2).sum (fun j => (fun j (v : Nat) => 2 * v + j % 3) j (window 2 13 j)))
          % 2 ^ 6) % (5 - 1) = 2 := by
  have hL : ∀ j, ContigLayout 2 6 1 (1 + 6) (1 + 2 * 6 + 1 + 2) (1 + 2 * 6 + 1)
      (1 + 2 * 6 + 1 + 2 * 2) j :=
    fun j =>
      { dlog_lt_add := by omega
        add_lt_addr := by omega
        addr_lt_anc := by omega
        anc_lt_y := by omega
        ctrl_lt_dlog := by omega }
  have hTb : ∀ j, (fun j (v : Nat) => 2 * v + j % 3) j (window 2 13 j) < 2 ^ 6 := by
    intro j
    simp only
    have hwlt : window 2 13 j < 2 ^ 2 := window_lt 2 13 j (by norm_num)
    have hmod : j % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have : (2 : Nat) ^ 2 = 4 := by norm_num
    omega
  have hInv : ContigWindowInv 2 6 1 (1 + 6) (1 + 2 * 6 + 1 + 2) (1 + 2 * 6 + 1)
      (1 + 2 * 6 + 1 + 2 * 2) 13 5 (contigFoldInput 2 6 5 13) :=
    contigFoldInput_inv 2 6 5 13 (by norm_num) (by norm_num) (by norm_num)
  -- the loop1 sum value is 14 (from the loop1 crosscheck arithmetic), so regime 14 < 32 holds
  have hsum : (5 + (Finset.range 2).sum (fun j => (fun j (v : Nat) => 2 * v + j % 3) j
      (window 2 13 j))) % 2 ^ 6 = 14 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    decide
  have hDreg : ((5 + (Finset.range 2).sum (fun j => (fun j (v : Nat) => 2 * v + j % 3) j
      (window 2 13 j))) % 2 ^ 6) < (5 - 1) * 2 ^ (6 - 3) := by rw [hsum]; norm_num
  have h := rowLoop12_compose_val 2 6 1 (1 + 6) (1 + 2 * 6 + 1 + 2) (1 + 2 * 6 + 1)
    (1 + 2 * 6 + 1 + 2 * 2) 13 2 3 5 (fun j v => 2 * v + j % 3) 5 (by norm_num) hL hTb
    (by omega) (by norm_num) (by norm_num) (by norm_num) hDreg (contigFoldInput 2 6 5 13) hInv
  refine ⟨h, ?_⟩
  rw [hsum]

/-! ## Verification gate -- headlines + witnesses axiom-clean {propext, Classical.choice, Quot.sound}. -/

#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop12Compose.contigCompressStep_regval
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop12Compose.contigCompressStep_returns_clean
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop12Compose.gate_seq_fold_bridge
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop12Compose.rowLoop2Contig_compress_val
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop12Compose.contigWindowInv_implies_loop2_clean
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop12Compose.rowLoop12_compose_val
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop12Compose.loop2CleanInput_inv
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop12Compose.rowLoop2Contig_compress_val_witness
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop12Compose.rowLoop12_compose_val_witness

end FormalRV.Audit.Gidney2025.RealModexpLoop12Compose
