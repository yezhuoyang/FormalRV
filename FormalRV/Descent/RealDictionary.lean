/-
  FormalRV.Descent.RealDictionary — the dictionary leg, redone against the REPO'S REAL
  inverse-QFT objects.

  `Descent/DictionaryLeg.lean` proved a block-level headline about a FILE-LOCAL `bandedIQFT`
  it defined itself.  This file discharges the same programme for

      FormalRV.SQIRPort.bit_reversal_swaps
      FormalRV.SQIRPort.inverse_qft_phase_ladder
      FormalRV.SQIRPort.real_QFTinv_layer            (and its `.countdown`)

  — the actual definitions in `FormalRV/QFT/IQFTDefinitions.lean`.  Nothing here defines a
  circuit; the only new definitions are two PLAIN MATRIX EXPRESSIONS (`ladderFoldLSB`,
  `countdownLSB`) used as the LSB-convention right-hand sides, built out of the repo's real
  `FormalRV.PauliRotation.hadSum` and `Descent.Dictionary.cphaseLSB`.

  ## The measured facts (§1) — all `by decide` / `#guard`, at n = 1..5

  1. `bit_reversal_swaps n` and `revPerm n` induce THE SAME index permutation for n = 0..5.
     A SWAP cascade reverses the ORDER OF WIRES; `revPerm` reverses the BIT ORDER OF THE INDEX.
     They DO coincide, and the reason is measured, not assumed: `uc_eval` reads wire `q` as
     bit `n-1-q` (MSB-first), so reversing wires is reversing bits.
  2. The gates the real ladder emits are exactly `(control j, target t, exponent j-t)` for
     `t < j < n` — measured as an explicit triple list at n = 3, 4.
  3. At every one of those real `(j,t)` pairs, `bitReverseVal n` carries the MSB support
     `{v : v.testBit (n-1-j) ∧ v.testBit (n-1-t)}` ONTO the LSB support
     `{w : w.testBit j ∧ w.testBit t}` — i.e. the per-gate dictionary entry is the right shape
     at the REAL angles, not just at the `−π/2` of the banded circuit.
  4. The Hadamard entry's two index facts (bit-flip intertwining and the Z-sign) hold at the
     real ladder's target wires for n = 1, 2, 3.
  5. `bitReverseVal n 1 = 2^(n−1) ≠ 1` at n = 2..5 — the input to the non-triviality proof
     `revPerm_ne_one` (§5.1).

  ## What closes (all `#verify_clean`)

  * §2  `bit_reversal_swaps_eq_revPerm` — **`uc_eval (bit_reversal_swaps n) = revPerm n`, on the
    nose, no conjugation and no scalar.**  This is the load-bearing new fact: the repo's real
    SWAP cascade IS the bit-reversal permutation matrix that `DictionaryLeg`'s whole dictionary
    conjugates by.
  * §3  `ladder_gate_dictionary` — the per-gate entry at the REAL angles `−π/2^(j−t)`.
  * §4  `inverse_qft_phase_ladder_dictionary` — the REAL ladder, via
    `ControlledRzCommute.inverse_qft_phase_ladder_uc_eval_fold`, as one bit-reversal conjugate
    with ONE explicit scalar `√2/2` (the single Hadamard).
  * §5  `countdown_dictionary` and **`real_QFTinv_layer_dictionary`**:
        `uc_eval (real_QFTinv_layer n) = (√2/2)^n • (revPerm n * countdownLSB n n)`
    — the trailing `revPerm` of the conjugation is CANCELLED by the circuit's own
    `bit_reversal_swaps`, leaving a single left `revPerm`.  That cancellation is a consequence
    of §2 and is the structurally interesting output of this file.
  * §5.1 `revPerm_ne_one` — for `n ≥ 2` the surviving `revPerm n` is NOT the identity, so the
    headline is not "the layer equals its LSB twin up to a scalar".

  ## What does NOT close (named)

  * `countdownLSB` is a matrix-level recursion, NOT a rotation-IR circuit.  Identifying it with
    `FormalRV.PauliRotation.iqftMat` / `aqft2Rots` is NOT done here: `iqftMat` is the BANDED
    (cut-off) ladder while `inverse_qft_phase_ladder` is the EXACT (uncut) one, so the two
    differ by the dropped rotations — an approximation obligation (`Descent/LadderProd.lean`'s
    `compileLadder_drop_error_le` is the tool), not an equality.
  * Nothing here claims `uc_eval (real_QFTinv_layer n) = IQFT_matrix n`.  This file is a
    CONVENTION bridge, not a correctness proof of the inverse QFT.

  No `sorry`, no `native_decide`, no new axioms.
-/
import FormalRV.Descent.DictionaryLeg
import FormalRV.Descent.LadderProd
import FormalRV.QFT.ControlledRzCommute
import FormalRV.QFT.IQFTRecursiveArbitrary
import FormalRV.Verifier.ProofGate

namespace FormalRV.Descent.RealDictionary

open FormalRV.Descent
open FormalRV.Framework
open FormalRV.Descent.Dictionary (revPerm cphaseLSB revFin revPerm_mul_self revPerm_conj_mul
  revPerm_mul_basis controlled_Rz_dictionary hadamard_dictionary uc_eval_SKIP_eq_one)

set_option maxHeartbeats 1000000

/-! ## §1. THE NUMERIC MEASUREMENTS.

`uc_eval` is `noncomputable`, so the matrices cannot be `#eval`ed.  What determines every
statement below is the INDEX arithmetic, and that is fully computable — so it is measured here
first, kernel-checked, before any proof is attempted. -/

/-! ### §1.1 The SWAP pairs the real guard `i + i + 1 < n` actually emits. -/

/-- The SWAP pairs `bit_reversal_swaps n` emits, read straight off its guard. -/
def swapPairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).filterMap (fun i => if i + i + 1 < n then some (i, n - 1 - i) else none)

/-- **MEASUREMENT 1a.**  `n = 1` emits NOTHING (the cascade is `SKIP`); `n = 2,3` emit one pair;
`n = 4,5` two; `n = 6` three.  In particular the guard stops at `⌊n/2⌋` pairs and never emits a
self-swap `SWAP i i`. -/
example : swapPairs 0 = [] := by decide
example : swapPairs 1 = [] := by decide
example : swapPairs 2 = [(0, 1)] := by decide
example : swapPairs 3 = [(0, 2)] := by decide
example : swapPairs 4 = [(0, 3), (1, 2)] := by decide
example : swapPairs 5 = [(0, 4), (1, 3)] := by decide
example : swapPairs 6 = [(0, 5), (1, 4), (2, 3)] := by decide

/-! ### §1.2 The cascade permutation vs the bit-reversal permutation.

`applySwapsFrom n 0` is the repo's own proven Boolean-function model of the cascade
(`bit_reversal_swaps_acts_on_f_to_vec`).  Composing it with the MSB encoder gives the cascade's
action on NUMERIC basis indices; `bitReverseVal n` is `revPerm`'s. -/

/-- The index permutation the real SWAP cascade induces (through the MSB encoder), stated on the
REAL `applySwapsFrom`.  `applySwapsFrom` is well-founded-recursive, so this form is only
`#guard`-checkable (evaluator), not `decide`-checkable (kernel). -/
def cascadePermReal (n : Nat) : List Nat :=
  (List.range (2 ^ n)).map
    (fun v => funbool_to_nat n (FormalRV.SQIRPort.applySwapsFrom n 0 (nat_to_funbool n v)))

/-- The same permutation via the repo's own PROVEN closed form for the cascade,
`SQIRPort.applySwapsFrom_apply : applySwapsFrom n 0 f i = f (n-1-i)` (for `i < n`).  This form
IS kernel-reducible, so the `n = 0..4` checks below are `by decide`. -/
def cascadePerm (n : Nat) : List Nat :=
  (List.range (2 ^ n)).map (fun v => funbool_to_nat n (fun i => nat_to_funbool n v (n - 1 - i)))

/-- The index permutation `revPerm n` induces. -/
def revPermPerm (n : Nat) : List Nat := (List.range (2 ^ n)).map (bitReverseVal n)

/-- **★ MEASUREMENT 1b — THE HEADLINE MEASUREMENT (kernel-checked).**  The wire-reversing SWAP
cascade and the bit-reversing index permutation are THE SAME PERMUTATION, at every `n = 0..4`.
(A priori they need not have been: one reverses wires, the other reverses bits of the numeric
index.  They coincide precisely because `uc_eval` reads wire `q` as bit `n-1-q`.) -/
example : cascadePerm 0 = revPermPerm 0 := by decide
example : cascadePerm 1 = revPermPerm 1 := by decide
example : cascadePerm 2 = revPermPerm 2 := by decide
example : cascadePerm 3 = revPermPerm 3 := by decide
example : cascadePerm 4 = revPermPerm 4 := by decide

/-! **MEASUREMENT 1b′ — the same, on the LITERAL `applySwapsFrom` object** (evaluator, `n = 0..5`),
so the `decide`-friendly reformulation above is not taken on faith. -/
#guard cascadePermReal 0 == revPermPerm 0
#guard cascadePermReal 1 == revPermPerm 1
#guard cascadePermReal 2 == revPermPerm 2
#guard cascadePermReal 3 == revPermPerm 3
#guard cascadePermReal 4 == revPermPerm 4
#guard cascadePermReal 5 == revPermPerm 5

/-- The explicit permutations, spelled out (so the numbers are on the record, not just the
equality).  `n = 3`: `[0,4,2,6,1,5,3,7]`.  `n = 4`: the standard bit-reverse order. -/
example : cascadePerm 3 = [0, 4, 2, 6, 1, 5, 3, 7] := by decide
example : cascadePerm 4 = [0, 8, 4, 12, 2, 10, 6, 14, 1, 9, 5, 13, 3, 11, 7, 15] := by decide
#guard cascadePermReal 5 ==
  [0, 16, 8, 24, 4, 20, 12, 28, 2, 18, 10, 26, 6, 22, 14, 30,
   1, 17, 9, 25, 5, 21, 13, 29, 3, 19, 11, 27, 7, 23, 15, 31]

/-! ### §1.3 The gates the real ladder emits, and their exponents. -/

/-- `(control j, target t, angle exponent j−t)` for the real `inverse_qft_phase_ladder n t`. -/
def ladderTriples (n t : Nat) : List (Nat × Nat × Nat) :=
  (List.range' (t + 1) (n - (t + 1))).map (fun j => (j, t, j - t))

/-- **MEASUREMENT 1c.**  The ladder for target `t` uses controls `t+1 … n−1` with exponents
`1 … n−1−t`; the top target `t = n−1` emits NO rotation at all (just its `H`). -/
example : ladderTriples 3 0 = [(1, 0, 1), (2, 0, 2)] := by decide
example : ladderTriples 3 1 = [(2, 1, 1)] := by decide
example : ladderTriples 3 2 = [] := by decide
example : ladderTriples 4 0 = [(1, 0, 1), (2, 0, 2), (3, 0, 3)] := by decide
example : ladderTriples 4 1 = [(2, 1, 1), (3, 1, 2)] := by decide

/-! ### §1.4 The per-gate dictionary's support transport, at the REAL `(j,t)` pairs. -/

/-- MSB-convention support of `controlled_Rz j t λ` at width `n`: wire `q` is bit `n−1−q`. -/
def msbSupport (n j t : Nat) : List Nat :=
  (List.range (2 ^ n)).filter (fun v => v.testBit (n - 1 - j) && v.testBit (n - 1 - t))

/-- LSB-convention (rotation-IR) support on the SAME wire labels: wire `q` is bit `q`. -/
def lsbSupport (n j t : Nat) : List Nat :=
  (List.range (2 ^ n)).filter (fun w => w.testBit j && w.testBit t)

/-- **★ MEASUREMENT 1d.**  For EVERY `(j,t)` the real ladder uses at `n = 3` and `n = 4`,
`bitReverseVal n` maps the MSB support onto the LSB support as a SET.  (Sorted, because the
`filter`/`map` orders differ.) -/
def supportTransported (n j t : Nat) : Bool :=
  ((msbSupport n j t).map (bitReverseVal n)).all (fun x => (lsbSupport n j t).contains x)
    && (msbSupport n j t).length == (lsbSupport n j t).length

#guard supportTransported 3 1 0
#guard supportTransported 3 2 0
#guard supportTransported 3 2 1
#guard supportTransported 4 1 0
#guard supportTransported 4 2 0
#guard supportTransported 4 3 0
#guard supportTransported 4 2 1
#guard supportTransported 4 3 1
#guard supportTransported 4 3 2

/-- The supports are genuinely DIFFERENT sets — so the conjugation is doing work at the real
angles too, not only at the banded circuit's `−π/2`. -/
example : msbSupport 3 1 0 = [6, 7] := by decide
example : lsbSupport 3 1 0 = [3, 7] := by decide

/-! ### §1.5 The Hadamard entry's two index facts, at the real ladder's targets. -/

/-- Bit-flip intertwining: flipping MSB-side bit `n−1−q` then reversing = reversing then
flipping LSB-side bit `q`.  (This is the content of `Dictionary.bitReverseVal_xor`.) -/
def hadFlipOK (n q : Nat) : Bool :=
  (List.range (2 ^ n)).all
    (fun v => bitReverseVal n (v ^^^ 2 ^ (n - 1 - q)) == bitReverseVal n v ^^^ 2 ^ q)

/-- Z-sign agreement: MSB-side bit `n−1−q` of `v` = LSB-side bit `q` of `bitReverseVal n v`. -/
def hadSignOK (n q : Nat) : Bool :=
  (List.range (2 ^ n)).all (fun v => v.testBit (n - 1 - q) == (bitReverseVal n v).testBit q)

/-! **MEASUREMENT 1e.**  Both hold at every wire of `n = 1, 2, 3`. -/
#guard hadFlipOK 1 0
#guard hadSignOK 1 0
#guard hadFlipOK 2 0
#guard hadFlipOK 2 1
#guard hadSignOK 2 0
#guard hadSignOK 2 1
#guard hadFlipOK 3 0
#guard hadFlipOK 3 1
#guard hadFlipOK 3 2
#guard hadSignOK 3 0
#guard hadSignOK 3 1
#guard hadSignOK 3 2

/-! ## §2. TARGET 1 — THE REAL BIT-REVERSAL CASCADE **IS** `revPerm`.

The measurement (§1.2) said the two permutations coincide.  Here it is proved, for the REAL
`FormalRV.SQIRPort.bit_reversal_swaps n`, using the repo's own proven basis action
`bit_reversal_swaps_acts_on_f_to_vec` and its closed form `applySwapsFrom_apply`. -/

/-- The MSB encoding of the wire-reversed Boolean function IS the bit reversal of the encoding.
This is the whole content of "a SWAP cascade reverses wires, `revPerm` reverses index bits, and
they agree". -/
theorem funbool_to_nat_applySwapsFrom (n : Nat) (f : Nat → Bool) :
    funbool_to_nat n (FormalRV.SQIRPort.applySwapsFrom n 0 f)
      = bitReverseVal n (funbool_to_nat n f) := by
  show _ = funbool_to_nat n (fun j => (funbool_to_nat n f).testBit j)
  refine funbool_to_nat_congr n _ _ (fun i hi => ?_)
  rw [FormalRV.SQIRPort.applySwapsFrom_apply n f i hi, funbool_to_nat_testBit n f i hi]

/-- **★★★ TARGET 1, CLOSED.**  `uc_eval` of the REAL bit-reversal SWAP cascade is EXACTLY the
bit-reversal permutation matrix `revPerm n` that `Descent/DictionaryLeg.lean`'s entire dictionary
conjugates by — no conjugation, no scalar, no phase.

Consequence (used in §5): the `bit_reversal_swaps` sitting at the front of `real_QFTinv_layer`
CANCELS one side of the dictionary's conjugation. -/
theorem bit_reversal_swaps_eq_revPerm (n : Nat) (hn : 0 < n) :
    (uc_eval (FormalRV.SQIRPort.bit_reversal_swaps n : BaseUCom n) : Square n) = revPerm n := by
  refine FormalRV.SQIRPort.matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  rw [FormalRV.SQIRPort.bit_reversal_swaps_acts_on_f_to_vec n hn f]
  show basis_vector (2 ^ n) (funbool_to_nat n (FormalRV.SQIRPort.applySwapsFrom n 0 f))
      = revPerm n * basis_vector (2 ^ n) (funbool_to_nat n f)
  rw [revPerm_mul_basis n _ (funbool_to_nat_lt n f), funbool_to_nat_applySwapsFrom]

/-! ## §3. TARGET 2 — THE PER-GATE DICTIONARY AT THE REAL LADDER'S ANGLES.

`DictionaryLeg.controlled_Rz_dictionary` is stated for an arbitrary real `lam`.  Instantiating it
at the angle the REAL ladder uses, `lam = −(π / 2^(j−t))`, is the per-gate dictionary entry for
`inverse_qft_phase_ladder`. -/

/-- **★ TARGET 2, CLOSED.**  The per-gate dictionary entry AT THE REAL LADDER'S GATES: control
`j`, target `t`, angle `−π/2^(j−t)`.  Same wire labels on both sides, same bit-reversal
conjugation, no extra phase. -/
theorem ladder_gate_dictionary (n j t : Nat) (ht : t < n) (hj : j < n) (hjt : t < j) :
    (uc_eval (FormalRV.SQIRPort.controlled_Rz j t (-(Real.pi / (2 ^ (j - t) : ℝ)))
        : BaseUCom n) : Square n)
      = revPerm n * cphaseLSB n j t (-(Real.pi / (2 ^ (j - t) : ℝ))) * revPerm n := by
  show (uc_eval (BaseUCom.controlled_Rz j t (-(Real.pi / (2 ^ (j - t) : ℝ)))
      : BaseUCom n) : Square n) = _
  exact controlled_Rz_dictionary n j t hj ht (by omega) _

/-! ## §4. TARGET 3 — THE REAL LADDER.

`ControlledRzCommute.inverse_qft_phase_ladder_uc_eval_fold` (the repo's own, already gated)
unfolds the REAL ladder to `uc_eval (H t)` times an identity-seeded left-multiplying `foldl` of
its `controlled_Rz` gates.  Conjugation by `revPerm` is multiplicative
(`DictionaryLeg.revPerm_conj_mul`), so it passes through that fold. -/

/-- The LSB-convention (rotation-IR) twin of the real ladder's rotation fold, as a PLAIN MATRIX
EXPRESSION (not a circuit): the same `List.range'`, the same order, the same left-multiplying
`foldl`, with `Dictionary.cphaseLSB` in place of `uc_eval ∘ controlled_Rz`. -/
noncomputable def ladderFoldLSB (n t : Nat) : Square n :=
  (List.range' (t + 1) (n - (t + 1))).foldl
    (fun (M : Square n) k => cphaseLSB n k t (-(Real.pi / (2 ^ (k - t) : ℝ))) * M) 1

/-- Conjugation passes through the whole rotation fold, one gate at a time. -/
theorem foldl_gate_dictionary (n t : Nat) (ht : t < n) :
    ∀ (l : List Nat), (∀ k ∈ l, k < n ∧ k ≠ t) → ∀ A : Square n,
      l.foldl (fun (M : Square n) k =>
          (uc_eval (FormalRV.SQIRPort.controlled_Rz k t (-(Real.pi / (2 ^ (k - t) : ℝ)))
            : BaseUCom n) : Square n) * M) (revPerm n * A * revPerm n)
        = revPerm n * (l.foldl (fun (M : Square n) k =>
            cphaseLSB n k t (-(Real.pi / (2 ^ (k - t) : ℝ))) * M) A) * revPerm n := by
  intro l
  induction l with
  | nil => intro _ A; simp only [List.foldl_nil]
  | cons x xs ih =>
      intro hmem A
      obtain ⟨hx, hxt⟩ := hmem x List.mem_cons_self
      simp only [List.foldl_cons]
      rw [show (uc_eval (FormalRV.SQIRPort.controlled_Rz x t
              (-(Real.pi / (2 ^ (x - t) : ℝ))) : BaseUCom n) : Square n)
            = revPerm n * cphaseLSB n x t (-(Real.pi / (2 ^ (x - t) : ℝ))) * revPerm n from
          controlled_Rz_dictionary n x t hx ht hxt _,
        revPerm_conj_mul]
      exact ih (fun k hk => hmem k (List.mem_cons_of_mem _ hk)) _

/-- Every control the real ladder uses lies in `(t, n)`. -/
theorem mem_ladder_range (n t : Nat) (ht : t < n) :
    ∀ k ∈ List.range' (t + 1) (n - (t + 1)), k < n ∧ k ≠ t := by
  intro k hk
  rw [List.mem_range'_1] at hk
  omega

/-- **★★★ TARGET 3, CLOSED — THE REAL LADDER.**  `uc_eval` of the REAL
`FormalRV.SQIRPort.inverse_qft_phase_ladder n t` is the bit-reversal conjugate of its
LSB-convention twin, with ONE explicit real scalar `√2/2` (the ladder's single Hadamard; the
rotation IR carries that factor in its global phase instead).  Wire labels are unchanged on both
sides and there is no extra phase. -/
theorem inverse_qft_phase_ladder_dictionary (n t : Nat) (ht : t < n) :
    (uc_eval (FormalRV.SQIRPort.inverse_qft_phase_ladder n t : BaseUCom n) : Square n)
      = (Real.sqrt 2 / 2 : ℂ)
          • (revPerm n * (FormalRV.PauliRotation.hadSum n t * ladderFoldLSB n t) * revPerm n) := by
  have hfold : ((List.range' (t + 1) (n - (t + 1))).foldl
        (fun (M : Square n) k =>
          (uc_eval (FormalRV.SQIRPort.controlled_Rz k t (-(Real.pi / (2 ^ (k - t) : ℝ)))
            : BaseUCom n) : Square n) * M) 1)
      = revPerm n * ladderFoldLSB n t * revPerm n := by
    have h := foldl_gate_dictionary n t ht (List.range' (t + 1) (n - (t + 1)))
      (mem_ladder_range n t ht) 1
    rw [Matrix.mul_one, revPerm_mul_self] at h
    rw [ladderFoldLSB]
    exact h
  rw [FormalRV.QFT.ControlledRzCommute.inverse_qft_phase_ladder_uc_eval_fold n t, hfold,
      hadamard_dictionary n t ht, Matrix.smul_mul, revPerm_conj_mul]

/-! ## §5. TARGET 4 — `real_QFTinv_layer`, AND THE CANCELLATION.

`real_QFTinv_layer n = bit_reversal_swaps n ; countdown n n`.  §4 transports every ladder in the
countdown; §2 says the leading SWAP cascade IS `revPerm n`, so the conjugation's RIGHT `revPerm`
is annihilated by it.  The layer therefore has a SINGLE `revPerm` on the left. -/

/-- The LSB-convention twin of the countdown, as a PLAIN MATRIX EXPRESSION (not a circuit):
ladders for targets `k−1 … 0`, each `hadSum` times its rotation fold, in the order
`uc_eval` composes them. -/
noncomputable def countdownLSB (n : Nat) : Nat → Square n
  | 0 => 1
  | k + 1 => countdownLSB n k * (FormalRV.PauliRotation.hadSum n k * ladderFoldLSB n k)

/-- **★★ The countdown transports**, with one `√2/2` per ladder (i.e. per Hadamard). -/
theorem countdown_dictionary (n : Nat) (hn : 0 < n) :
    ∀ k, k ≤ n →
      (uc_eval (FormalRV.SQIRPort.real_QFTinv_layer.countdown n k : BaseUCom n) : Square n)
        = (Real.sqrt 2 / 2 : ℂ) ^ k • (revPerm n * countdownLSB n k * revPerm n) := by
  intro k
  induction k with
  | zero =>
      intro _
      rw [FormalRV.SQIRPort.countdown_zero, uc_eval_SKIP_eq_one n hn, pow_zero, countdownLSB,
          Matrix.mul_one, revPerm_mul_self, one_smul]
  | succ k ih =>
      intro hk
      rw [FormalRV.SQIRPort.countdown_succ, LadderProd.uc_eval_seq, ih (by omega),
          inverse_qft_phase_ladder_dictionary n k (by omega), countdownLSB]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [revPerm_conj_mul, pow_succ]
      congr 1
      ring

/-- **★★★ TARGET 4, CLOSED — THE REAL `real_QFTinv_layer`.**

    uc_eval (real_QFTinv_layer n) = (√2/2)^n • (revPerm n * countdownLSB n n)

Note the ASYMMETRY: a single `revPerm` on the LEFT, none on the right.  That is not a
simplification — it is the circuit's own `bit_reversal_swaps` cancelling the conjugation's right
factor, which is exactly what §2 makes available.  The scalar is one `√2/2` per Hadamard, i.e.
one per target, i.e. `n` of them. -/
theorem real_QFTinv_layer_dictionary (n : Nat) (hn : 0 < n) :
    (uc_eval (FormalRV.SQIRPort.real_QFTinv_layer n : BaseUCom n) : Square n)
      = (Real.sqrt 2 / 2 : ℂ) ^ n • (revPerm n * countdownLSB n n) := by
  rw [FormalRV.SQIRPort.real_QFTinv_layer_decomp, LadderProd.uc_eval_seq,
      countdown_dictionary n hn n le_rfl, bit_reversal_swaps_eq_revPerm n hn,
      Matrix.smul_mul, Matrix.mul_assoc, revPerm_mul_self, Matrix.mul_one]

/-! ## §5.1 THE HEADLINE IS NOT SECRETLY TRIVIAL.

`real_QFTinv_layer_dictionary` would be vacuous content if `revPerm n` were the identity (it
would then just say "the layer equals its LSB twin up to a scalar").  It is not: measured first,
then proved. -/

/-- **MEASUREMENT 1f.**  `bitReverseVal n 1 = 2^(n−1) ≠ 1` for `n ≥ 2`, so `revPerm n ≠ 1`. -/
example : bitReverseVal 2 1 = 2 := by decide
example : bitReverseVal 3 1 = 4 := by decide
example : bitReverseVal 4 1 = 8 := by decide
example : bitReverseVal 5 1 = 16 := by decide

/-- **★ NON-TRIVIALITY.**  For `n ≥ 2` the bit-reversal permutation is NOT the identity matrix, so
the single leading `revPerm n` in `real_QFTinv_layer_dictionary` is genuine content: the real
inverse-QFT layer is NOT its LSB-convention twin up to a scalar. -/
theorem revPerm_ne_one (n : Nat) (hn : 2 ≤ n) : revPerm n ≠ (1 : Square n) := by
  have h1 : (1 : Nat) < 2 ^ n :=
    lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hn)
  intro h
  have hentry := congrFun (congrFun h ⟨1, h1⟩) ⟨1, h1⟩
  rw [Dictionary.revPerm_apply, Matrix.one_apply_eq] at hentry
  have hne : (⟨1, h1⟩ : Fin (2 ^ n)) ≠ revFin n ⟨1, h1⟩ := by
    intro hc
    have hb := Dictionary.revFin_testBit n ⟨1, h1⟩ 0 (by omega)
    rw [← hc] at hb
    have hzero : Nat.testBit 1 (n - 1 - 0) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num)
        (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ n - 1 - 0)))
    rw [show ((⟨1, h1⟩ : Fin (2 ^ n)) : Nat) = 1 from rfl, hzero] at hb
    exact absurd hb (by decide)
  rw [if_neg hne] at hentry
  exact zero_ne_one hentry

/-! ## §6. Gates. -/

#verify_clean FormalRV.Descent.RealDictionary.funbool_to_nat_applySwapsFrom
#verify_clean FormalRV.Descent.RealDictionary.bit_reversal_swaps_eq_revPerm
#verify_clean FormalRV.Descent.RealDictionary.ladder_gate_dictionary
#verify_clean FormalRV.Descent.RealDictionary.foldl_gate_dictionary
#verify_clean FormalRV.Descent.RealDictionary.mem_ladder_range
#verify_clean FormalRV.Descent.RealDictionary.inverse_qft_phase_ladder_dictionary
#verify_clean FormalRV.Descent.RealDictionary.countdown_dictionary
#verify_clean FormalRV.Descent.RealDictionary.revPerm_ne_one
#verify_clean FormalRV.Descent.RealDictionary.real_QFTinv_layer_dictionary

end FormalRV.Descent.RealDictionary
