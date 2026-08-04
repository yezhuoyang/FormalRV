/-
  FormalRV.Descent.WidthTransport
  ───────────────────────────────
  **G2 — THE WIDTH TRANSPORT.**  The bound of `WholeProgramExact` carries the inverse-QFT stage as
  a width-`m` matrix inside `kronSq Q (1 : Square r)`; the PPM program of `ExactShorPPM` denotes
  the SAME rotation list `exactIQFTRots m` at the FULL register width `m + r`.  Nothing related
  the two.  This module does.

  ## §0 What is proved

  * `denoteSeq_apply_pad` — a rotation sequence supported on wires `< m` is BLOCK-DIAGONAL at any
    wider width: `denoteSeq (m+r) rs i j = 0` unless `i / 2^m = j / 2^m`, and on the diagonal
    blocks its entry is the width-`m` entry.  This is `ExactShorPPM.denoteSeq_tensorHigh`
    (one extra HIGH wire, at the VECTOR level) promoted to `r` extra wires at the MATRIX level.
  * `denoteSeq_width_transport` — **the joint statement**, cast-free:

        revPerm (m+r) * denoteSeq (m+r) rs * revPerm (m+r)
          = kronSq (revPerm m * denoteSeq m rs * revPerm m) (1 : Square r)

    The MSB/LSB frame flip and the padding are two independent facts and they land on OPPOSITE
    sides of `kronSq`: `denoteSeq` acts on the LOW `m` index bits, `kronSq _ 1` acts on the HIGH
    `m` index bits, and `revPerm` conjugation is exactly what exchanges them.
  * `exactIQFT_stage_transport` — the same at the EXACT ladder, hypothesis-free, with the
    bit-reversal residual named; and `denoteSeq_exactIQFT_of_bound_stage`, the inverse direction,
    which writes the PPM program's OWN factor `denoteSeq (m+r) (exactIQFTRots m)` in terms of the
    width-`m` operator the bound carries.
  * `uc_eval_QFTinv_eq_full_width` — the SQIR inverse QFT elaborated at the FULL Shor register
    width `m + r` written with the FULL-WIDTH rotation denotation `denoteSeq (m+r) (exactIQFTRots m)`.
    No width-`m` denotation survives.
  * `shorProgramOp_stage_full_width` — the same substitution inside the bound's own
    `WholeProgramExact.shorProgramOp`, i.e. AT the object conjunct 3 of
    `ExactShorPPM.exactShorPPM_wf_exact_conj_bound` is about.

  ## §0.1 ⚠ THE RESIDUAL IS LOAD-BEARING — read before citing anything here

  The bound's stage is `revPerm m * D_m` with **ONE** `revPerm`, not the conjugation
  `revPerm m * D_m * revPerm m`: `ExactQFTInPPM.uc_eval_QFTinv_eq_exactIQFT` absorbed the
  circuit's own `bit_reversal_swaps m` into that single factor.  So the transport is exact only
  with a trailing

        bitRevResidual m r = kronSq (revPerm m) (1 : Square r)

  and `bitRevResidual_ne_one` PROVES that factor is not the identity for `2 ≤ m`, so it cannot be
  dropped.  Physically it is the swap cascade that `exactIQFTRots` deliberately omits
  (`WholeProgramExact` §C); it acts as a bit-reversal RELABELLING of the phase-register index.

  ⚠ `SQIRPort.r_found o m r a N = if OF_post a N o m = r then 1 else 0`
  (`ContinuedFractionBridgeAndOrderFinding.lean:162`) is a continued-fraction post-processing test
  on the outcome `o`; it is not bit-reversal invariant in general.  **Whether that residual is
  cancelled upstream — e.g. against `QPE_var_lsb`'s own `revIndex m j = m-1-j` reordering of the
  controlled powers — is NOT settled here and is NOT claimed here.**  Closing G2 therefore does
  not by itself hand a Born layer (G1) the success functional; the residual has to be discharged
  or carried explicitly by whoever owns that step.

  ## §0.2 ⚠ HONEST SCOPE

  * This module proves an OPERATOR IDENTITY.  It does not sum anything over branches, does not
    produce a probability, and does not touch the oracle (G1 and G3 are other people's files).
  * `naive_pad_high_is_false` records, as a THEOREM, that the naive form
    `denoteSeq (m+r) rs = kronSq (denoteSeq m rs) 1` is FALSE — the `revPerm` conjugation is not
    cosmetic, it is what makes the two sides live on the same bits.
  * Nothing here is `decide`d at the Shor parameters; every theorem is parametric in `m`, `r` and
    the rotation list.  FALLBACK LEVEL ACHIEVED: **R1 (general `n`, `k`)**.
  * No pre-existing module is edited.  `denoteSeq_tensorHigh` is CONSUMED, not modified; the
    matrix-level generalisation lives here.
  * This module is a LEAF and is deliberately NOT added to `FormalRV.lean` (same convention as
    `Descent/RotN.lean`): the author was scoped to one file and must not edit the build root.
-/
import FormalRV.Descent.ExactShorPPM
import FormalRV.Verifier.ProofGate

namespace FormalRV.Descent.WidthTransport

open FormalRV.PauliRotation
open FormalRV.PPM.Prog
open FormalRV.Descent.RotN (denote denoteSeq)
open FormalRV.Descent.Dictionary (revPerm revFin)
open FormalRV.Descent.ExactQFTInPPM (exactIQFTRots exactIQFTPhase)
open FormalRV.Shor.ShiftBaseCom (kronSq)
open FormalRV.Framework (Square bitReverseVal bitReverseVal_lt bitReverseVal_testBit
  bitReverseVal_involutive kron_vec_high kron_vec_low kron_vec_combine BaseUCom uc_eval)
open Matrix

/-! ## §1. NUMERIC VALIDATION FIRST — the index algebra, decidably, with negative controls.

The entire content of the transport is an index identity: bit-reversal at width `m + r` carries
the `(m, r)` split (`i / 2^r`, `i % 2^r`) onto the `(r, m)` split (`· / 2^m`, `· % 2^m`) with the
two halves EXCHANGED.  That is decidable, so it is checked before anything is proved. -/

-- ★ The two halves of the split, at four different `(m, r)`.
#guard (List.range 8).all (fun i => bitReverseVal 3 i % 4 == bitReverseVal 2 (i / 2))
#guard (List.range 8).all (fun i => bitReverseVal 3 i / 4 == bitReverseVal 1 (i % 2))
#guard (List.range 8).all (fun i => bitReverseVal 3 i % 2 == bitReverseVal 1 (i / 4))
#guard (List.range 8).all (fun i => bitReverseVal 3 i / 2 == bitReverseVal 2 (i % 4))
#guard (List.range 16).all (fun i => bitReverseVal 4 i % 4 == bitReverseVal 2 (i / 4))
#guard (List.range 16).all (fun i => bitReverseVal 4 i / 4 == bitReverseVal 2 (i % 4))
#guard (List.range 32).all (fun i => bitReverseVal 5 i % 8 == bitReverseVal 3 (i / 4))
#guard (List.range 32).all (fun i => bitReverseVal 5 i / 8 == bitReverseVal 2 (i % 4))

-- NEGATIVE CONTROLS: the two halves are NOT interchangeable — reversing without exchanging
-- `/` and `%` is wrong, which is exactly the mistake the naive `kronSq (denoteSeq m rs) 1` makes.
#guard !((List.range 8).all (fun i => bitReverseVal 3 i % 4 == bitReverseVal 2 (i % 4)))
#guard !((List.range 8).all (fun i => bitReverseVal 3 i / 4 == bitReverseVal 1 (i / 4)))
#guard !((List.range 16).all (fun i => bitReverseVal 4 i % 4 == bitReverseVal 2 (i % 4)))

-- ★ The frame flip ON AN OPERATOR SUPPORT: conjugating "flip wire 0" at width 3 by the
-- bit reversal gives "flip wire 2" — i.e. an operator on the LOW wires becomes one on the HIGH
-- index bits, which is the `kronSq _ 1` slot.
#guard (List.range 8).all (fun i => bitReverseVal 3 ((bitReverseVal 3 i) ^^^ 1) == i ^^^ 4)
#guard (List.range 8).all (fun i => bitReverseVal 3 ((bitReverseVal 3 i) ^^^ 2) == i ^^^ 2)
#guard (List.range 16).all (fun i => bitReverseVal 4 ((bitReverseVal 4 i) ^^^ 3) == i ^^^ 12)
-- NEGATIVE CONTROL on the flip: it is NOT the identity on supports.
#guard !((List.range 8).all (fun i => bitReverseVal 3 ((bitReverseVal 3 i) ^^^ 1) == i ^^^ 1))

-- ★ Block-diagonality: an axis supported on wires `< m` moves indices only inside a `2^m` block,
-- so it never changes `i / 2^m`.  NEGATIVE CONTROL: a wire `≥ m` does change it.
#guard (List.range 16).all (fun i => (i ^^^ 3) / 4 == i / 4)
#guard !((List.range 16).all (fun i => (i ^^^ 4) / 4 == i / 4))

-- ★ The residual `revPerm m` is not the identity — the reason the transport keeps a trailing
-- factor rather than closing on the nose.
#guard bitReverseVal 2 1 == 2
#guard !(bitReverseVal 2 1 == 1)
#guard bitReverseVal 8 1 == 128

-- ★ NON-DEGENERACY OF THE TRANSPORTED OBJECT: `exactIQFTRots m` is not the empty list, so §7 is
-- not a statement about `1 = 1`; and it really is the DEEP (non-Clifford+T) ladder — the honesty
-- point `ExactShorPPM.exactShorPPM_magic_is_not_all_T` enforces, visible here too.
#guard (exactIQFTRots 2).length == 9
#guard (exactIQFTRots 3).length == 18
#guard !((exactIQFTRots 3).isEmpty)
#guard (exactIQFTRots 3).countP (fun r => decide (4 ≤ r.angle.exp)) == 3
#guard (exactIQFTRots 4).countP (fun r => decide (4 ≤ r.angle.exp)) == 9

/-! ## §2. Arithmetic helpers. -/

private theorem nat_eq_of_div_mod {P x y : Nat}
    (hd : x / P = y / P) (hm : x % P = y % P) : x = y := by
  conv_lhs => rw [← Nat.div_add_mod x P]
  rw [hd, hm, Nat.div_add_mod]

private theorem div_of_lt_two_mul {P x : Nat} (hx : x < 2 * P) :
    x / P = if P ≤ x then 1 else 0 := by
  by_cases h : P ≤ x
  · rw [if_pos h]
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  · rw [if_neg h]
    exact Nat.div_eq_of_lt (by omega)

/-- The low-`m` block index of a width-`(m+r)` index. -/
def loFin (m r : Nat) (i : Fin (2 ^ (m + r))) : Fin (2 ^ m) :=
  ⟨(i : Nat) % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩

@[simp] theorem loFin_val (m r : Nat) (i : Fin (2 ^ (m + r))) :
    ((loFin m r i : Fin (2 ^ m)) : Nat) = (i : Nat) % 2 ^ m := rfl

/-! ## §3. THE BIT-REVERSAL SPLIT — the MSB/LSB bridge, in index form.

`revFin (m+r)` carries the `(m, r)` split of an index onto the `(r, m)` split of its reverse,
with the two halves EXCHANGED and each internally reversed.  These are the two facts §1 checked
decidably at four widths. -/

/-- **The LOW `m` bits of the reversed index are the reverse of the HIGH `m` bits.** -/
theorem bitReverseVal_mod_pow (m r I : Nat) :
    bitReverseVal (m + r) I % 2 ^ m = bitReverseVal m (I / 2 ^ r) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_mod_two_pow]
  by_cases ht : t < m
  · rw [bitReverseVal_testBit (m + r) I t (by omega),
        bitReverseVal_testBit m _ t ht, Nat.testBit_div_two_pow]
    simp only [ht, decide_true, Bool.true_and]
    congr 1
    omega
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitReverseVal_lt m _)
        (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp [ht]

/-- **The HIGH `r` bits of the reversed index are the reverse of the LOW `r` bits.** -/
theorem bitReverseVal_div_pow (m r I : Nat) :
    bitReverseVal (m + r) I / 2 ^ m = bitReverseVal r (I % 2 ^ r) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_div_two_pow]
  by_cases ht : t < r
  · rw [bitReverseVal_testBit (m + r) I (t + m) (by omega),
        bitReverseVal_testBit r _ t ht, Nat.testBit_mod_two_pow,
        show m + r - 1 - (t + m) = r - 1 - t from by omega]
    simp [show r - 1 - t < r from by omega]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitReverseVal_lt (m + r) _)
          (Nat.pow_le_pow_right (by norm_num) (by omega))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitReverseVal_lt r _)
          (Nat.pow_le_pow_right (by norm_num) (by omega)))]

/-! ## §4. `denoteSeq` AT A WIDER WIDTH IS BLOCK-DIAGONAL.

`ExactShorPPM.denoteSeq_tensorHigh` is the one-extra-HIGH-wire statement, at the VECTOR level,
on product-form vectors only.  §4 promotes it to `r` extra wires at the MATRIX (entry) level by
feeding it the basis columns — `Pi.single` factors through `tensorHigh` exactly. -/

private theorem mulVec_single_entry {d : Nat} (M : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    (a b : Fin (2 ^ d)) : (M.mulVec (Pi.single b 1)) a = M a b :=
  dotProduct_single_one (fun j => M a j) b

/-- A basis column at width `W+1` IS a `tensorHigh` of a basis column at width `W`. -/
private theorem single_eq_tensorHigh (W : Nat) (j : Fin (2 ^ (W + 1))) :
    (Pi.single j (1 : ℂ) : Fin (2 ^ (W + 1)) → ℂ)
      = tensorHigh W (if (j : Nat).testBit W then 0 else 1)
                     (if (j : Nat).testBit W then 1 else 0)
                     (Pi.single (lowBits W j) 1) := by
  funext I
  show (Pi.single j (1 : ℂ) : Fin (2 ^ (W + 1)) → ℂ) I
      = (if (I : Nat).testBit W then (if (j : Nat).testBit W then (1 : ℂ) else 0)
          else (if (j : Nat).testBit W then (0 : ℂ) else 1))
        * (Pi.single (lowBits W j) (1 : ℂ) : Fin (2 ^ W) → ℂ) (lowBits W I)
  rw [Pi.single_apply, Pi.single_apply]
  by_cases hI : I = j
  · subst hI
    rw [if_pos rfl, if_pos rfl, mul_one]
    by_cases hb : (I : Nat).testBit W <;> simp [hb]
  · rw [if_neg hI]
    by_cases hlow : lowBits W I = lowBits W j
    · have hbne : (I : Nat).testBit W ≠ (j : Nat).testBit W := by
        intro hc
        refine hI (Fin.ext ?_)
        have hv : ((lowBits W I : Fin (2 ^ W)) : Nat) = ((lowBits W j : Fin (2 ^ W)) : Nat) :=
          congrArg Fin.val hlow
        have h1 := joint_index_eq W I
        have h2 := joint_index_eq W j
        rw [hc] at h1
        omega
      rw [if_pos hlow, mul_one]
      cases hb : (I : Nat).testBit W <;> cases hbj : (j : Nat).testBit W <;> simp_all
    · rw [if_neg hlow, mul_zero]

/-- **★ THE PADDING LEMMA, ENTRYWISE.**  A rotation sequence whose axes live on wires `< m` is
BLOCK-DIAGONAL at width `m + r`: its `(i, j)` entry vanishes unless `i` and `j` agree in their
HIGH `r` bits, and inside a block it is the width-`m` entry.  Hypothesis-for-hypothesis the same
side condition `denoteSeq_tensorHigh` carries. -/
theorem denoteSeq_apply_pad (m : Nat) (rs : List FormalRV.Descent.AngleDepth.RotN)
    (hrs : ∀ s ∈ rs, sortedStrict s.axis = true ∧ PauliProduct.width s.axis ≤ m) :
    ∀ (r : Nat) (i j : Fin (2 ^ (m + r))),
      denoteSeq (m + r) rs i j
        = if (i : Nat) / 2 ^ m = (j : Nat) / 2 ^ m
          then denoteSeq m rs (loFin m r i) (loFin m r j) else 0
  | 0, i, j => by
      have hi : (i : Nat) < 2 ^ m := i.isLt
      have hj : (j : Nat) < 2 ^ m := j.isLt
      rw [Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hj, if_pos rfl]
      congr 1
      · exact Fin.ext (Nat.mod_eq_of_lt hi).symm
      · exact Fin.ext (Nat.mod_eq_of_lt hj).symm
  | r + 1, i, j => by
      have hW : ∀ s ∈ rs, sortedStrict s.axis = true ∧ PauliProduct.width s.axis ≤ m + r :=
        fun s hs => ⟨(hrs s hs).1, le_trans (hrs s hs).2 (Nat.le_add_right m r)⟩
      have hstep := FormalRV.Descent.ExactShorPPM.denoteSeq_tensorHigh (m + r) rs hW
        (if (j : Nat).testBit (m + r) then 0 else 1)
        (if (j : Nat).testBit (m + r) then 1 else 0)
        (Pi.single (lowBits (m + r) j) 1)
      have hentry : denoteSeq (m + (r + 1)) rs i j
          = (if (i : Nat).testBit (m + r)
              then (if (j : Nat).testBit (m + r) then (1 : ℂ) else 0)
              else (if (j : Nat).testBit (m + r) then (0 : ℂ) else 1))
            * denoteSeq (m + r) rs (lowBits (m + r) i) (lowBits (m + r) j) := by
        rw [← mulVec_single_entry (denoteSeq (m + (r + 1)) rs) i j,
            single_eq_tensorHigh (m + r) j]
        show (Matrix.mulVec (denoteSeq (m + r + 1) rs) _) i = _
        rw [hstep]
        show (if (i : Nat).testBit (m + r) then _ else _)
            * (Matrix.mulVec (denoteSeq (m + r) rs) (Pi.single (lowBits (m + r) j) 1)) _ = _
        rw [mulVec_single_entry]
      rw [hentry, denoteSeq_apply_pad m rs hrs r (lowBits (m + r) i) (lowBits (m + r) j)]
      -- from here on it is pure index arithmetic
      have hdvd : (2 : Nat) ^ m ∣ 2 ^ (m + r) := pow_dvd_pow 2 (Nat.le_add_right m r)
      have hlo : loFin m r (lowBits (m + r) i) = loFin m (r + 1) i :=
        Fin.ext (by show (i : Nat) % 2 ^ (m + r) % 2 ^ m = (i : Nat) % 2 ^ m
                    exact Nat.mod_mod_of_dvd _ hdvd)
      have hlo' : loFin m r (lowBits (m + r) j) = loFin m (r + 1) j :=
        Fin.ext (by show (j : Nat) % 2 ^ (m + r) % 2 ^ m = (j : Nat) % 2 ^ m
                    exact Nat.mod_mod_of_dvd _ hdvd)
      rw [hlo, hlo']
      -- the block conditions
      have hsplit : ∀ x : Nat, x % 2 ^ (m + r) / 2 ^ m = x / 2 ^ m % 2 ^ r := by
        intro x
        rw [pow_add]
        exact Nat.mod_mul_right_div_self x (2 ^ m) (2 ^ r)
      have hlowval : ∀ x : Fin (2 ^ (m + (r + 1))),
          ((lowBits (m + r) x : Fin (2 ^ (m + r))) : Nat) = (x : Nat) % 2 ^ (m + r) :=
        fun _ => rfl
      have hpow : (2 : Nat) ^ (m + (r + 1)) = 2 ^ m * (2 * 2 ^ r) := by
        rw [pow_add, pow_succ]; ring
      have hlt : ∀ x : Fin (2 ^ (m + (r + 1))), (x : Nat) / 2 ^ m < 2 * 2 ^ r := by
        intro x
        exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq x.isLt hpow)
      have hbit : ∀ x : Fin (2 ^ (m + (r + 1))),
          (x : Nat).testBit (m + r) = decide (2 ^ r ≤ (x : Nat) / 2 ^ m) := by
        intro x
        have hiff : ((2 : Nat) ^ r ≤ (x : Nat) / 2 ^ m) ↔ ((x : Nat) ≥ 2 ^ (m + r)) := by
          rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos m), ← pow_add, Nat.add_comm r m]
        rw [testBit_high_of_lt (m + r) x]
        exact decide_eq_decide.mpr hiff.symm
      rw [hbit i, hbit j, hlowval i, hlowval j, hsplit, hsplit]
      simp only [decide_eq_true_eq]
      set u := (i : Nat) / 2 ^ m with hu
      set v := (j : Nat) / 2 ^ m with hv
      have hu2 : u < 2 * 2 ^ r := hlt i
      have hv2 : v < 2 * 2 ^ r := hlt j
      have hdu : u / 2 ^ r = if 2 ^ r ≤ u then 1 else 0 :=
        div_of_lt_two_mul hu2
      have hdv : v / 2 ^ r = if 2 ^ r ≤ v then 1 else 0 :=
        div_of_lt_two_mul hv2
      by_cases hbu : (2 : Nat) ^ r ≤ u <;> by_cases hbv : (2 : Nat) ^ r ≤ v <;>
        by_cases hmm : u % 2 ^ r = v % 2 ^ r
      · have huv : u = v := nat_eq_of_div_mod (by rw [hdu, hdv, if_pos hbu, if_pos hbv]) hmm
        rw [if_pos hbu, if_pos hbv, if_pos hmm, if_pos huv, one_mul]
      · rw [if_pos hbu, if_pos hbv, if_neg hmm, if_neg (fun h : u = v => hmm (by rw [h])),
            mul_zero]
      · rw [if_pos hbu, if_neg hbv, if_pos hmm,
            if_neg (fun h : u = v => hbv (by rw [← h]; exact hbu)), zero_mul]
      · rw [if_pos hbu, if_neg hbv, if_neg hmm,
            if_neg (fun h : u = v => hbv (by rw [← h]; exact hbu)), zero_mul]
      · rw [if_neg hbu, if_pos hbv, if_pos hmm,
            if_neg (fun h : u = v => hbu (by rw [h]; exact hbv)), zero_mul]
      · rw [if_neg hbu, if_pos hbv, if_neg hmm,
            if_neg (fun h : u = v => hbu (by rw [h]; exact hbv)), zero_mul]
      · have huv : u = v := nat_eq_of_div_mod (by rw [hdu, hdv, if_neg hbu, if_neg hbv]) hmm
        rw [if_neg hbu, if_neg hbv, if_pos hmm, if_pos huv, one_mul]
      · rw [if_neg hbu, if_neg hbv, if_neg hmm, if_neg (fun h : u = v => hmm (by rw [h])),
            mul_zero]

/-! ## §5. ★★ THE JOINT TRANSPORT — padding AND the frame flip, in one cast-free statement.

The two facts are independent and they land on OPPOSITE sides of `kronSq`.  `denoteSeq` acts on
the LOW `m` index bits (`opsMat`'s qubit-0-is-innermost convention, `Semantics/Core.lean:140`);
`kronSq A (1 : Square r)` acts on the HIGH `m` index bits (`ShiftBaseCom.lean:41`, "the first `a`
wires are the HIGH bits").  Conjugation by `revPerm` is exactly the map that exchanges them, and
that is why the statement below type-checks with NO cast: `revPerm (m+r) * · * revPerm (m+r)`
moves the width-`(m+r)` LSB object onto the HIGH block, which is `kronSq`'s FIRST slot. -/

/-- **★★ THE WIDTH TRANSPORT.**  A rotation sequence supported on wires `< m`, denoted at the
FULL width `m + r` and conjugated into the MSB frame, IS its own width-`m` MSB-frame denotation
tensored with the identity on the remaining `r` wires. -/
theorem denoteSeq_width_transport (m r : Nat) (rs : List FormalRV.Descent.AngleDepth.RotN)
    (hrs : ∀ s ∈ rs, sortedStrict s.axis = true ∧ PauliProduct.width s.axis ≤ m) :
    revPerm (m + r) * denoteSeq (m + r) rs * revPerm (m + r)
      = kronSq (revPerm m * denoteSeq m rs * revPerm m) (1 : Square r) := by
  rw [FormalRV.Descent.Dictionary.revPerm_conj, FormalRV.Descent.Dictionary.revPerm_conj]
  ext i j
  rw [Matrix.submatrix_apply, FormalRV.Shor.ShiftBaseCom.kronSq_apply, Matrix.submatrix_apply,
      denoteSeq_apply_pad m rs hrs r (revFin (m + r) i) (revFin (m + r) j)]
  have hhi : ∀ x : Fin (2 ^ (m + r)),
      ((revFin (m + r) x : Fin (2 ^ (m + r))) : Nat) / 2 ^ m = bitReverseVal r ((x : Nat) % 2 ^ r) :=
    fun x => bitReverseVal_div_pow m r x
  have hlo : ∀ x : Fin (2 ^ (m + r)),
      loFin m r (revFin (m + r) x) = revFin m (kron_vec_high x) :=
    fun x => Fin.ext (bitReverseVal_mod_pow m r x)
  rw [hhi i, hhi j, hlo i, hlo j, Matrix.one_apply]
  by_cases hc : (i : Nat) % 2 ^ r = (j : Nat) % 2 ^ r
  · rw [if_pos (by rw [hc]),
        if_pos (show (kron_vec_low i : Fin (2 ^ r)) = kron_vec_low j from Fin.ext hc), mul_one]
  · have hne : bitReverseVal r ((i : Nat) % 2 ^ r) ≠ bitReverseVal r ((j : Nat) % 2 ^ r) := by
      intro h
      refine hc ?_
      have h1 := bitReverseVal_involutive r ((i : Nat) % 2 ^ r)
        (Nat.mod_lt _ (Nat.two_pow_pos r))
      have h2 := bitReverseVal_involutive r ((j : Nat) % 2 ^ r)
        (Nat.mod_lt _ (Nat.two_pow_pos r))
      rw [← h1, ← h2, h]
    rw [if_neg hne,
        if_neg (fun h : (kron_vec_low i : Fin (2 ^ r)) = kron_vec_low j => hc (congrArg Fin.val h)),
        mul_zero]

/-- The transport, read in the direction the PPM program needs: the full-width LSB denotation is
the MSB stage conjugated back. -/
theorem denoteSeq_of_transport (m r : Nat) (rs : List FormalRV.Descent.AngleDepth.RotN)
    (hrs : ∀ s ∈ rs, sortedStrict s.axis = true ∧ PauliProduct.width s.axis ≤ m) :
    denoteSeq (m + r) rs
      = revPerm (m + r) * kronSq (revPerm m * denoteSeq m rs * revPerm m) (1 : Square r)
          * revPerm (m + r) := by
  rw [← denoteSeq_width_transport m r rs hrs, FormalRV.Descent.Dictionary.revPerm_conj_conj]

/-! ## §6. `kronSq` LINEARITY, AND THE BIT-REVERSAL RESIDUAL.

`ShiftBaseCom` has `kronSq_mul`, `kronSq_add_right`, `kronSq_one` — but no scalar rule, and no
lemma pairing `kronSq` with `revPerm` (a grep over all of `FormalRV/` returns zero).  Both are
supplied here. -/

theorem kronSq_smul_left {a b : Nat} (c : ℂ) (A : Square a) (B : Square b) :
    kronSq (c • A) B = c • kronSq A B := by
  ext i j
  rw [FormalRV.Shor.ShiftBaseCom.kronSq_apply, Matrix.smul_apply, Matrix.smul_apply,
      FormalRV.Shor.ShiftBaseCom.kronSq_apply, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- **The bit-reversal residual.**  `ExactQFTInPPM.uc_eval_QFTinv_eq_exactIQFT` absorbs the
circuit's own `bit_reversal_swaps m` into a SINGLE leading `revPerm m` — the bound's stage is
`revPerm m * D_m`, not the conjugation `revPerm m * D_m * revPerm m`.  The difference is this
factor, and §6.1 proves it is not the identity. -/
noncomputable def bitRevResidual (m r : Nat) : Square (m + r) :=
  kronSq (revPerm m) (1 : Square r)

private theorem revPerm_diag_one (m : Nat) (hm : 2 ≤ m) (h1 : (1 : Nat) < 2 ^ m) :
    revPerm m ⟨1, h1⟩ ⟨1, h1⟩ = 0 := by
  rw [FormalRV.Descent.Dictionary.revPerm_apply, if_neg]
  intro hc
  have hb := FormalRV.Descent.Dictionary.revFin_testBit m ⟨1, h1⟩ 0 (by omega)
  rw [← hc] at hb
  have hzero : Nat.testBit 1 (m - 1 - 0) = false :=
    Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num)
      (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ m - 1 - 0)))
  rw [show ((⟨1, h1⟩ : Fin (2 ^ m)) : Nat) = 1 from rfl, hzero] at hb
  exact absurd hb (by decide)

/-- **★ THE RESIDUAL IS LOAD-BEARING.**  For `2 ≤ m` the trailing `kronSq (revPerm m) 1` is NOT
the identity, so it cannot be dropped from the transport below.  (`m` is the phase-register
width; the running Shor program has `m = k + 1 ≥ 2` at every non-degenerate parameter.) -/
theorem bitRevResidual_ne_one (m r : Nat) (hm : 2 ≤ m) :
    bitRevResidual m r ≠ (1 : Square (m + r)) := by
  have h1 : (1 : Nat) < 2 ^ m :=
    lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hm)
  have h0 : (0 : Nat) < 2 ^ r := Nat.two_pow_pos r
  intro hcon
  have hentry := congrFun (congrFun hcon
    (kron_vec_combine (⟨1, h1⟩ : Fin (2 ^ m)) (⟨0, h0⟩ : Fin (2 ^ r))))
    (kron_vec_combine (⟨1, h1⟩ : Fin (2 ^ m)) (⟨0, h0⟩ : Fin (2 ^ r)))
  rw [bitRevResidual, FormalRV.Shor.ShiftBaseCom.kronSq_apply,
      FormalRV.Framework.kron_vec_high_combine, FormalRV.Framework.kron_vec_low_combine,
      revPerm_diag_one m hm h1, zero_mul, Matrix.one_apply_eq] at hentry
  exact zero_ne_one hentry

/-! ## §7. ★★★ THE STAGE OF THE RUNNING SHOR PROGRAM, AT THE FULL REGISTER WIDTH. -/

private theorem exactIQFTRots_hyp (m : Nat) :
    ∀ s ∈ exactIQFTRots m, sortedStrict s.axis = true ∧ PauliProduct.width s.axis ≤ m :=
  fun s hs =>
    ⟨(FormalRV.Descent.ExactShorPPM.exactIQFTRots_axisOK m m le_rfl s hs).1,
     (FormalRV.Descent.ExactShorPPM.exactIQFTRots_axisOK m m le_rfl s hs).2.1⟩

/-- **★★ THE TRANSPORT AT THE EXACT LADDER.**  The width-`m` object the bound carries inside
`kronSq _ 1` equals the FULL-WIDTH denotation of the SAME list, conjugated into the MSB frame,
times the bit-reversal residual.  Both sides are `Square (m + r)`; nothing is cast. -/
theorem exactIQFT_stage_transport (m r : Nat) :
    kronSq (revPerm m * denoteSeq m (exactIQFTRots m)) (1 : Square r)
      = (revPerm (m + r) * denoteSeq (m + r) (exactIQFTRots m) * revPerm (m + r))
        * bitRevResidual m r := by
  rw [denoteSeq_width_transport m r (exactIQFTRots m) (exactIQFTRots_hyp m), bitRevResidual,
      FormalRV.Shor.ShiftBaseCom.kronSq_mul, Matrix.mul_one,
      Matrix.mul_assoc (revPerm m * denoteSeq m (exactIQFTRots m)),
      FormalRV.Descent.Dictionary.revPerm_mul_self, Matrix.mul_one]

/-- The residual is an involution — it is a permutation matrix and `revPerm` is self-inverse. -/
theorem bitRevResidual_mul_self (m r : Nat) :
    bitRevResidual m r * bitRevResidual m r = 1 := by
  rw [bitRevResidual, FormalRV.Shor.ShiftBaseCom.kronSq_mul,
      FormalRV.Descent.Dictionary.revPerm_mul_self, Matrix.mul_one,
      FormalRV.Shor.ShiftBaseCom.kronSq_one]

/-- **★★★ THE OTHER DIRECTION — the PPM program's own factor, from the bound's stage.**
`denoteSeq (m+r) (exactIQFTRots m)` is LITERALLY the QFT factor occurring in
`ExactShorPPM.exactShorProgram_compiles_and_realizes_exactly` (there `m = k+1` and `m + r = n`).
This writes it in terms of the width-`m` operator that
`ExactShorPPM.exactShorPPM_wf_exact_conj_bound`'s third conjunct carries inside `kronSq _ 1` —
i.e. it is the transport read in the direction a Born layer over the PPM branches would consume.
The `bitRevResidual` factor is the honest price; it does not cancel. -/
theorem denoteSeq_exactIQFT_of_bound_stage (m r : Nat) :
    denoteSeq (m + r) (exactIQFTRots m)
      = revPerm (m + r)
          * (kronSq (revPerm m * denoteSeq m (exactIQFTRots m)) (1 : Square r)
              * bitRevResidual m r)
          * revPerm (m + r) := by
  rw [exactIQFT_stage_transport,
      Matrix.mul_assoc (revPerm (m + r) * denoteSeq (m + r) (exactIQFTRots m) * revPerm (m + r))
        (bitRevResidual m r) (bitRevResidual m r),
      bitRevResidual_mul_self, Matrix.mul_one,
      FormalRV.Descent.Dictionary.revPerm_conj_conj]

/-- **★★ THE SQIR INVERSE QFT AT THE FULL SHOR REGISTER WIDTH, WITH NO WIDTH-`m` DENOTATION LEFT.**
Chains `WholeProgramExact.uc_eval_QFTinv_eq_exactIQFTStage` (which is `uc_eval_QFTinv_kronSq`
followed by `ExactQFTInPPM.uc_eval_QFTinv_eq_exactIQFT`) through §7's transport. -/
theorem uc_eval_QFTinv_eq_full_width (m r : Nat) (hm : 0 < m) :
    (FormalRV.Framework.uc_eval
        (FormalRV.Framework.BaseUCom.QFTinv m : FormalRV.Framework.BaseUCom (m + r))
      : Square (m + r))
      = (((Real.sqrt 2 / 2 : ℂ) ^ m / exactIQFTPhase m))
        • ((revPerm (m + r) * denoteSeq (m + r) (exactIQFTRots m) * revPerm (m + r))
            * bitRevResidual m r) := by
  rw [FormalRV.Descent.WholeProgramExact.uc_eval_QFTinv_eq_exactIQFTStage m r hm,
      FormalRV.Descent.WholeProgramExact.exactIQFTStage, kronSq_smul_left,
      exactIQFT_stage_transport]

/-- **★★★ THE BOUND'S OWN OBJECT, WITH THE FULL-WIDTH ROTATION DENOTATION.**
`WholeProgramExact.shorProgramOp` is the operator conjunct 3 of
`ExactShorPPM.exactShorPPM_wf_exact_conj_bound` scores.  Fed the stage the bound carries, it is
the FULL-WIDTH `denoteSeq (m + anc) (exactIQFTRots m)` — the PPM program's own QFT factor — times
the bit-reversal residual, times the oracle and prep stages. -/
theorem shorProgramOp_stage_full_width (m anc : Nat)
    (f : Nat → FormalRV.Framework.BaseUCom anc) :
    FormalRV.Descent.WholeProgramExact.shorProgramOp m anc f
        (((Real.sqrt 2 / 2 : ℂ) ^ m / exactIQFTPhase m)
          • (revPerm m * denoteSeq m (exactIQFTRots m)))
      = ((((Real.sqrt 2 / 2 : ℂ) ^ m / exactIQFTPhase m)
            • ((revPerm (m + anc) * denoteSeq (m + anc) (exactIQFTRots m) * revPerm (m + anc))
                * bitRevResidual m anc))
          * FormalRV.Framework.uc_eval
              (FormalRV.Descent.WholeProgramExact.shorOracleStage m anc f))
        * FormalRV.Framework.uc_eval
            (FormalRV.Framework.BaseUCom.npar_H m : FormalRV.Framework.BaseUCom (m + anc)) := by
  rw [FormalRV.Descent.WholeProgramExact.shorProgramOp, kronSq_smul_left,
      exactIQFT_stage_transport]

/-! ## §8. ★ NEGATIVE CONTROLS — the naive form is FALSE, as a THEOREM.

The form `denoteSeq (m+r) rs = kronSq (denoteSeq m rs) 1` (no `revPerm`) is the one a reader
would guess.  It is wrong, and not by a phase: it puts the stage on the HIGH index bits while
`denoteSeq` puts it on the LOW ones.  A one-rotation witness settles it. -/

private def demoRot : Rot := ⟨false, RAngle.piHalf, [(⟨0, PKind.x⟩ : PFactor)]⟩

private def demoRots : List FormalRV.Descent.AngleDepth.RotN :=
  [FormalRV.Descent.AngleDepth.ofRot demoRot]

-- the witness list is admissible for every theorem above: canonical axis, width 1.
#guard sortedStrict demoRot.axis = true
#guard PauliProduct.width demoRot.axis == 1

private theorem denoteSeq_demo (n : Nat) :
    denoteSeq n demoRots = rotOf (Real.pi / 2) (axisMat n [(⟨0, PKind.x⟩ : PFactor)]) := by
  show FormalRV.Descent.RotN.denoteSeq n [] * denote n (FormalRV.Descent.AngleDepth.ofRot demoRot)
      = _
  rw [FormalRV.Descent.RotN.denoteSeq_nil, Matrix.one_mul,
      FormalRV.Descent.RotN.denote_ofRot]
  rfl

/-- **★ THE NAIVE PAD IS FALSE.**  `kronSq (denoteSeq m rs) 1 ≠ denoteSeq (m+r) rs` — witnessed at
`m = r = 1` on a single `π/2` `X`-rotation, where the two sides differ at the entry `(0, 1)`
(`-i` versus `0`).  So the `revPerm` conjugation in §5 is not cosmetic: it is what puts the two
sides on the same index bits. -/
theorem naive_pad_high_is_false :
    kronSq (denoteSeq 1 demoRots) (1 : Square 1) ≠ denoteSeq (1 + 1) demoRots := by
  intro hcon
  have hentry := congrFun (congrFun hcon (⟨0, by norm_num⟩ : Fin (2 ^ (1 + 1))))
    (⟨1, by norm_num⟩ : Fin (2 ^ (1 + 1)))
  rw [FormalRV.Shor.ShiftBaseCom.kronSq_apply, denoteSeq_demo, denoteSeq_demo] at hentry
  rw [show ((kron_vec_low (⟨0, by norm_num⟩ : Fin (2 ^ (1 + 1)))) : Fin (2 ^ 1)) = ⟨0, by norm_num⟩
        from rfl,
      show ((kron_vec_low (⟨1, by norm_num⟩ : Fin (2 ^ (1 + 1)))) : Fin (2 ^ 1)) = ⟨1, by norm_num⟩
        from rfl,
      Matrix.one_apply_ne (Fin.ne_of_val_ne Nat.zero_ne_one :
        (⟨0, by norm_num⟩ : Fin (2 ^ 1)) ≠ ⟨1, by norm_num⟩),
      mul_zero] at hentry
  rw [rotOf, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
      Matrix.one_apply_ne (Fin.ne_of_val_ne Nat.zero_ne_one :
        (⟨0, by norm_num⟩ : Fin (2 ^ (1 + 1))) ≠ ⟨1, by norm_num⟩),
      axisMat_single_x_apply 2 0 (by norm_num), if_pos (by decide),
      Real.sin_pi_div_two] at hentry
  simp only [smul_eq_mul, mul_zero, mul_one, zero_sub, Complex.ofReal_one, one_mul] at hentry
  exact Complex.I_ne_zero (neg_eq_zero.mp hentry.symm)

/-! ## §9. Gates. -/

#verify_clean FormalRV.Descent.WidthTransport.bitReverseVal_mod_pow
#verify_clean FormalRV.Descent.WidthTransport.bitReverseVal_div_pow
#verify_clean FormalRV.Descent.WidthTransport.denoteSeq_apply_pad
#verify_clean FormalRV.Descent.WidthTransport.denoteSeq_width_transport
#verify_clean FormalRV.Descent.WidthTransport.denoteSeq_of_transport
#verify_clean FormalRV.Descent.WidthTransport.kronSq_smul_left
#verify_clean FormalRV.Descent.WidthTransport.bitRevResidual_ne_one
#verify_clean FormalRV.Descent.WidthTransport.exactIQFT_stage_transport
#verify_clean FormalRV.Descent.WidthTransport.bitRevResidual_mul_self
#verify_clean FormalRV.Descent.WidthTransport.denoteSeq_exactIQFT_of_bound_stage
#verify_clean FormalRV.Descent.WidthTransport.uc_eval_QFTinv_eq_full_width
#verify_clean FormalRV.Descent.WidthTransport.shorProgramOp_stage_full_width
#verify_clean FormalRV.Descent.WidthTransport.naive_pad_high_is_false

end FormalRV.Descent.WidthTransport
