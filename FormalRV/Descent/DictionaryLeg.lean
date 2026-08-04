/-
  FormalRV.Descent.DictionaryLeg — **CLAIM D, the dictionary leg**: the rotation IR's banded-IQFT
  operators and the `BaseUCom` IR's `uc_eval` objects, related PRECISELY.

  ## The measured fact (§1 numeric experiments, §4 proofs)

  The two IRs do NOT denote equal matrices, and the discrepancy is EXACTLY a conjugation by the
  bit-reversal permutation on the BASIS INDEX — with the WIRE LABELS UNCHANGED:

      uc_eval (BaseUCom.controlled_Rz q t lam) = revPerm n * cphaseLSB n q t lam * revPerm n

  * `uc_eval` encodes a basis state by `funbool_to_nat`, which is MSB-first
    (`Core/QuantumLib.lean:27` — "`f 0` is the most-significant bit"), so BaseUCom wire `q` is
    bit `n-1-q` of the numeric index.
  * the rotation IR's `applyMat`/`axisMat` index by `Nat.testBit`, LSB-first, so rotation-IR
    wire `q` is bit `q` of the numeric index.

  Composing the two: BaseUCom wire `q` and rotation-IR wire `q` are the SAME PHYSICAL WIRE; only
  the numeric encoding of the basis index differs, by `bitReverseVal`.  This is the single most
  useful fact in this file and it was NOT obvious a priori (one might have expected the wire
  labels to be reversed as well — they are not).

  §5 PROVES that plain equality is FALSE (`dictionary_needs_conjugation`), so the conjugation is
  not an artefact of a weak statement.

  ## What closes here

  * `revPerm n` — a symmetric, self-inverse (hence unitary) permutation matrix; conjugation by it
    is exactly `Matrix.submatrix revFin revFin`, is MULTIPLICATIVE (`revPerm_conj_mul`) and is
    involutive on operators (`revPerm_conj_conj`) (§2-3).
  * `uc_eval (controlled_Rz q t lam)` in explicit MSB-DIAGONAL form (§4) — this is also exactly
    the object `Descent/ApproxError.lean`'s gap (C3) asked for.
  * **all three gate types of the banded inverse QFT**, each as a proved per-gate dictionary
    entry with the SAME conjugation and the SAME wire labels:
      - controlled phase / `csDagMat` (§4, `controlled_Rz_dictionary`, `csDag_dictionary`);
      - Hadamard / `hadSum` (§7, `hadamard_dictionary`) — with the single real scalar `√2/2`;
      - CNOT / `applyMat (.CX c t)` and SWAP (§8, `cnot_dictionary`, `swap_dictionary`).
  * the **ladder-level** entry for the compiled phase ladder `AQFTCompile.compileLadder` (§6).
  * the **block-level** entry (§9): `bandedIQFT_dictionary` relates the rotation IR's
    `iqftMat n k` to `uc_eval (bandedIQFT n k)`, and `aqft2Rots_uc_eval_bridge` chains it through
    the rotation IR's own `aqft2_denote` to give
        `seqDenote n (aqft2Rots (k+1)) = c • (revPerm n * uc_eval (bandedIQFT n k) * revPerm n)`
    with ONE explicit scalar `c = iqftPhase k / (√2/2)^(k+1)`.

  ## What does NOT close (named, not hidden)

  * `bandedIQFT n k` is DEFINED HERE as the literal `BaseUCom` mirror of `aqft2Rots (k+1)` (same
    gates, same wires, same order).  It is NOT yet identified with `SQIRPort.QFTinv` /
    `IQFT_matrix` / `bit_reversal_swaps`: `bit_reversal_swaps` recurses on the guard
    `i + i + 1 < n` while `bitRevRots` iterates `List.range (n/2)`, and `QFTinv` is the EXACT
    (uncut) ladder, so identifying them is an index-bookkeeping + banding-truncation obligation
    that is NOT discharged here.  This is the one remaining hypothesis of claim D.
  * `compileLadder` (§6) is a ladder of `PhaseRot`s supplied by the caller; that the SPECIFIC list
    the banded IQFT uses agrees with `aqftLadderLow`'s kept `m = 1` gates is a separate (easy but
    unwritten) list-level obligation.

  No `sorry`, no `native_decide`, no new axioms.
-/
import FormalRV.Arithmetic.BitReverseVal
import FormalRV.QPE.ControlledGates
import FormalRV.QFT.AQFTCompile
import FormalRV.PauliRotation.Correctness.QFTRows
import FormalRV.PauliRotation.Correctness.ShorEndToEnd
import FormalRV.Verifier.ProofGate

namespace FormalRV.Descent.Dictionary

open FormalRV.Framework
open FormalRV.Framework.AQFTCompile
open scoped Matrix

set_option maxHeartbeats 1000000

/-! ## §1. THE NUMERIC EXPERIMENT.

`uc_eval` is a `ℂ`-matrix and `ℂ` is noncomputable, so the matrices themselves cannot be
`#eval`ed.  What CAN be evaluated — and what actually determines the bridge — is the INDEX
arithmetic: both IRs' gate objects are diagonal, so the question "equality or conjugation?" is
the question "do the two diagonals have the same SUPPORT SET?".

For the controlled-phase on wires `(0,1)` at `n = 3`:
  * BaseUCom (MSB): support `{i : i.testBit (3-1-0) ∧ i.testBit (3-1-1)}` = `{i : bits 2,1}`;
  * rotation IR (LSB): support `{j : j.testBit 0 ∧ j.testBit 1}`.
They are DIFFERENT sets, and `bitReverseVal 3` carries one exactly onto the other. -/

/-- `bitReverseVal` at `n = 1, 2, 3` — the permutation the bridge is a conjugation by. -/
example : (List.range 2).map (bitReverseVal 1) = [0, 1] := by decide
example : (List.range 4).map (bitReverseVal 2) = [0, 2, 1, 3] := by decide
example : (List.range 8).map (bitReverseVal 3) = [0, 4, 2, 6, 1, 5, 3, 7] := by decide

/-- **THE MEASUREMENT.**  At `n = 3`, wires `(0,1)`: the MSB support is `{6,7}`, the LSB support
is `{3,7}` — NOT equal, so the two IRs' objects are NOT equal.  And `bitReverseVal 3` maps the
MSB support onto the LSB support exactly, with the WIRE LABELS `(0,1)` UNCHANGED on both sides. -/
example : (List.range 8).filter (fun i => i.testBit 2 && i.testBit 1) = [6, 7] := by decide
example : (List.range 8).filter (fun j => j.testBit 0 && j.testBit 1) = [3, 7] := by decide
example : ((List.range 8).filter (fun i => i.testBit 2 && i.testBit 1)).map (bitReverseVal 3)
    = [3, 7] := by decide

/-- Same measurement at `n = 3` on wires `(1,2)`, to rule out a coincidence at `(0,1)`. -/
example : (List.range 8).filter (fun i => i.testBit 1 && i.testBit 0) = [3, 7] := by decide
example : (List.range 8).filter (fun j => j.testBit 1 && j.testBit 2) = [6, 7] := by decide
example : ((List.range 8).filter (fun i => i.testBit 1 && i.testBit 0)).map (bitReverseVal 3)
    = [6, 7] := by decide

/-- …and at `n = 4`, wires `(0,2)`: MSB bits `3,1`; LSB bits `0,2`. -/
example : (List.range 16).filter (fun i => i.testBit 3 && i.testBit 1) = [10, 11, 14, 15] := by
  decide
example : (List.range 16).filter (fun j => j.testBit 0 && j.testBit 2) = [5, 7, 13, 15] := by
  decide
example : ((List.range 16).filter (fun i => i.testBit 3 && i.testBit 1)).map (bitReverseVal 4)
    = [5, 13, 7, 15] := by decide

/-! ## §2. The bit-reversal permutation, as a `Fin` map and as a matrix. -/

/-- The bit-reversal index map on `Fin (2^n)` — `bitReverseVal` packaged with its bound. -/
def revFin (n : Nat) (i : Fin (2 ^ n)) : Fin (2 ^ n) :=
  ⟨bitReverseVal n (i : Nat), bitReverseVal_lt n _⟩

@[simp] theorem revFin_val (n : Nat) (i : Fin (2 ^ n)) :
    ((revFin n i : Fin (2 ^ n)) : Nat) = bitReverseVal n (i : Nat) := rfl

/-- **`revFin` is an involution** — the `Fin` repackaging of `bitReverseVal_involutive`. -/
theorem revFin_involutive (n : Nat) (i : Fin (2 ^ n)) : revFin n (revFin n i) = i :=
  Fin.ext (bitReverseVal_involutive n _ i.isLt)

theorem revFin_injective (n : Nat) {i j : Fin (2 ^ n)} (h : revFin n i = revFin n j) : i = j := by
  have := congrArg (revFin n) h
  rwa [revFin_involutive, revFin_involutive] at this

/-- **Bit `a` of the reversed index is bit `n-1-a` of the original.** -/
theorem revFin_testBit (n : Nat) (i : Fin (2 ^ n)) (a : Nat) (ha : a < n) :
    ((revFin n i : Fin (2 ^ n)) : Nat).testBit a = (i : Nat).testBit (n - 1 - a) :=
  bitReverseVal_testBit n _ a ha

/-- **The bit-reversal permutation matrix.** -/
noncomputable def revPerm (n : Nat) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  fun i j => if i = revFin n j then 1 else 0

theorem revPerm_apply (n : Nat) (i j : Fin (2 ^ n)) :
    revPerm n i j = if i = revFin n j then 1 else 0 := rfl

/-- `revPerm` is SYMMETRIC (its transpose is itself) — because `revFin` is an involution. -/
theorem revPerm_transpose (n : Nat) : (revPerm n)ᵀ = revPerm n := by
  ext i j
  rw [Matrix.transpose_apply, revPerm_apply, revPerm_apply]
  by_cases h : j = revFin n i
  · rw [if_pos h, if_pos (by rw [h, revFin_involutive])]
  · rw [if_neg h, if_neg (fun hc => h (by rw [hc, revFin_involutive]))]

/-- `revPerm` has real entries, so its conjugate transpose is its transpose — hence itself. -/
theorem revPerm_conjTranspose (n : Nat) : (revPerm n)ᴴ = revPerm n := by
  ext i j
  rw [Matrix.conjTranspose_apply, revPerm_apply, revPerm_apply]
  by_cases h : j = revFin n i
  · rw [if_pos h, if_pos (by rw [h, revFin_involutive])]; simp
  · rw [if_neg h, if_neg (fun hc => h (by rw [hc, revFin_involutive]))]; simp

/-! ## §3. Conjugation by `revPerm` IS index reversal. -/

/-- Left multiplication by `revPerm` reverses the ROW index. -/
theorem revPerm_mul (n : Nat) (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    revPerm n * A = A.submatrix (revFin n) id := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (revFin n i)]
  · rw [revPerm_apply, if_pos (revFin_involutive n i).symm, one_mul]
    rfl
  · intro k _ hk
    rw [revPerm_apply, if_neg (fun hc => hk (by rw [hc, revFin_involutive])), zero_mul]
  · intro hc; exact absurd (Finset.mem_univ _) hc

/-- Right multiplication by `revPerm` reverses the COLUMN index. -/
theorem mul_revPerm (n : Nat) (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    A * revPerm n = A.submatrix id (revFin n) := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (revFin n j)]
  · rw [revPerm_apply, if_pos rfl, mul_one]
    rfl
  · intro k _ hk
    rw [revPerm_apply, if_neg hk, mul_zero]
  · intro hc; exact absurd (Finset.mem_univ _) hc

/-- **Conjugation by `revPerm` = reversing BOTH indices.** -/
theorem revPerm_conj (n : Nat) (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    revPerm n * A * revPerm n = A.submatrix (revFin n) (revFin n) := by
  rw [revPerm_mul, mul_revPerm]
  rfl

/-- **`revPerm` is self-inverse** (hence, with `revPerm_conjTranspose`, unitary). -/
theorem revPerm_mul_self (n : Nat) : revPerm n * revPerm n = 1 := by
  rw [revPerm_mul]
  ext i j
  rw [Matrix.submatrix_apply, id, revPerm_apply, Matrix.one_apply]
  by_cases h : i = j
  · rw [if_pos h, if_pos (by rw [h])]
  · rw [if_neg h, if_neg (fun hc => h (revFin_injective n hc))]

/-- `revPerm` is unitary. -/
theorem revPerm_unitary (n : Nat) : (revPerm n)ᴴ * revPerm n = 1 := by
  rw [revPerm_conjTranspose, revPerm_mul_self]

/-- **Conjugation is MULTIPLICATIVE** — the step that makes the ladder telescope. -/
theorem revPerm_conj_mul (n : Nat) (A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    (revPerm n * A * revPerm n) * (revPerm n * B * revPerm n)
      = revPerm n * (A * B) * revPerm n := by
  simp only [Matrix.mul_assoc]
  rw [show revPerm n * (revPerm n * (B * revPerm n)) = B * revPerm n from by
        rw [← Matrix.mul_assoc, revPerm_mul_self, Matrix.one_mul]]

/-- **Conjugation is an INVOLUTION on operators** — conjugating back recovers the original. -/
theorem revPerm_conj_conj (n : Nat) (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    revPerm n * (revPerm n * A * revPerm n) * revPerm n = A := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, revPerm_mul_self, Matrix.one_mul,
      Matrix.mul_assoc, revPerm_mul_self, Matrix.mul_one]

/-- Conjugation of a DIAGONAL matrix is the diagonal at the reversed index. -/
theorem revPerm_conj_diagonal (n : Nat) (d : Fin (2 ^ n) → ℂ) :
    revPerm n * Matrix.diagonal d * revPerm n
      = Matrix.diagonal (fun i => d (revFin n i)) := by
  rw [revPerm_conj]
  ext i j
  rw [Matrix.submatrix_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases h : i = j
  · rw [if_pos h, if_pos (by rw [h])]
  · rw [if_neg h, if_neg (fun hc => h (revFin_injective n hc))]

/-! ## §4. THE PER-GATE DICTIONARY ENTRY: the controlled phase.

The one gate the banded inverse QFT keeps (besides Hadamards and SWAPs) is the adjacent
controlled-`S†`.  Both IRs give it as a DIAGONAL matrix; this section computes each explicitly
and matches them. -/

/-- **The controlled phase, in the rotation IR's LSB index convention** — wire `a` is bit `a`. -/
noncomputable def cphaseLSB (n a b : Nat) (lam : ℝ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.diagonal (fun i : Fin (2 ^ n) =>
    if (i : Nat).testBit a && (i : Nat).testBit b
    then Complex.exp ((lam : ℂ) * Complex.I) else 1)

/-- A diagonal matrix acting on `f_to_vec` scales it by the diagonal entry at the encoded index. -/
theorem diagonal_mul_f_to_vec (n : Nat) (d : Fin (2 ^ n) → ℂ) (f : Nat → Bool) :
    Matrix.diagonal d * f_to_vec n f
      = d ⟨funbool_to_nat n f, funbool_to_nat_lt n f⟩ • f_to_vec n f := by
  ext i j
  rw [Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  by_cases h : (i : Nat) = funbool_to_nat n f
  · rw [show i = (⟨funbool_to_nat n f, funbool_to_nat_lt n f⟩ : Fin (2 ^ n)) from Fin.ext h]
  · have hz : f_to_vec n f i j = 0 := by
      show (if (i : Nat) = funbool_to_nat n f then (1 : ℂ) else 0) = 0
      rw [if_neg h]
    rw [hz, mul_zero, mul_zero]

/-- `uc_eval SKIP = 1` (for a nonempty register). -/
theorem uc_eval_SKIP_eq_one (n : Nat) (hn : 0 < n) :
    uc_eval (BaseUCom.SKIP : BaseUCom n) = 1 := by
  refine FormalRV.SQIRPort.matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  rw [f_to_vec_SKIP_uc_eval hn f, Matrix.one_mul]

/-- **★ `uc_eval (controlled_Rz q t lam)` IN EXPLICIT DIAGONAL FORM** at dimension `2^n`, in the
MSB-first index convention `uc_eval` actually uses: wire `q` is bit `n-1-q`.

(This is also exactly the object `Descent/ApproxError.lean`'s gap (C3) needed.) -/
theorem uc_eval_controlled_Rz_diagonal (n q t : Nat) (hq : q < n) (ht : t < n) (hqt : q ≠ t)
    (lam : ℝ) :
    uc_eval (BaseUCom.controlled_Rz q t lam : BaseUCom n)
      = Matrix.diagonal (fun i : Fin (2 ^ n) =>
          if (i : Nat).testBit (n - 1 - q) && (i : Nat).testBit (n - 1 - t)
          then Complex.exp ((lam : ℂ) * Complex.I) else 1) := by
  refine FormalRV.SQIRPort.matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  rw [show (BaseUCom.controlled_Rz q t lam : BaseUCom n)
        = FormalRV.SQIRPort.controlled_Rz q t lam from rfl,
      FormalRV.SQIRPort.controlled_Rz_acts_on_basis_correct n q t hq ht hqt lam f,
      diagonal_mul_f_to_vec]
  congr 1
  have h1 : (funbool_to_nat n f).testBit (n - 1 - q) = f q := by
    rw [funbool_to_nat_testBit n f (n - 1 - q) (by omega)]
    congr 1
    omega
  have h2 : (funbool_to_nat n f).testBit (n - 1 - t) = f t := by
    rw [funbool_to_nat_testBit n f (n - 1 - t) (by omega)]
    congr 1
    omega
  rcases hfq : f q with _ | _ <;> rcases hft : f t with _ | _ <;>
    simp [h1, h2, hfq, hft]

/-- **★★ THE PER-GATE DICTIONARY ENTRY.**  The `BaseUCom` controlled phase on wires `(q,t)` and
the rotation-IR controlled phase on the SAME wires `(q,t)` differ by conjugation with the
bit-reversal permutation — and by nothing else (no phase, no wire relabelling). -/
theorem controlled_Rz_dictionary (n q t : Nat) (hq : q < n) (ht : t < n) (hqt : q ≠ t) (lam : ℝ) :
    uc_eval (BaseUCom.controlled_Rz q t lam : BaseUCom n)
      = revPerm n * cphaseLSB n q t lam * revPerm n := by
  rw [cphaseLSB, revPerm_conj_diagonal,
      uc_eval_controlled_Rz_diagonal n q t hq ht hqt lam]
  congr 1
  funext i
  rw [revFin_testBit n i q hq, revFin_testBit n i t ht]

/-! ### The banded IQFT's one kept ladder gate: `csDagMat`. -/

theorem exp_neg_pi_div_two_I : Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I)
    = -Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp

/-- The rotation IR's `csDagMat` IS the LSB controlled phase at angle `−π/2`. -/
theorem csDagMat_eq_cphaseLSB (n t : Nat) :
    FormalRV.PauliRotation.csDagMat n t = cphaseLSB n t (t + 1) (-(Real.pi / 2)) := by
  rw [FormalRV.PauliRotation.csDagMat, cphaseLSB, exp_neg_pi_div_two_I]

/-- **★★★ THE DICTIONARY ENTRY FOR THE BANDED IQFT'S KEPT GATE.**  The rotation IR's proven
`csDagMat n t` (from `PauliRotation/Correctness/QFTRows.lean`, where
`seqDenote n (csDagRots t) = e^{iπ/8} • csDagMat n t`) is exactly the `BaseUCom` gate
`controlled_Rz t (t+1) (−π/2)`, conjugated by bit reversal. -/
theorem csDag_dictionary (n t : Nat) (ht : t + 1 < n) :
    uc_eval (BaseUCom.controlled_Rz t (t + 1) (-(Real.pi / 2)) : BaseUCom n)
      = revPerm n * FormalRV.PauliRotation.csDagMat n t * revPerm n := by
  rw [csDagMat_eq_cphaseLSB,
      controlled_Rz_dictionary n t (t + 1) (by omega) ht (by omega)]

/-! ## §5. PLAIN EQUALITY IS FALSE — the conjugation is not an artefact. -/

/-- **★ THE FALSIFICATION.**  At `n = 3` the `BaseUCom` object and the rotation-IR object for the
SAME gate on the SAME wires are DIFFERENT matrices: they disagree at the diagonal entry `(3,3)`
(`1` on the BaseUCom side, `−i` on the rotation-IR side).  So `revPerm`-conjugation in
`csDag_dictionary` is genuinely needed; no `≡` and no global phase can absorb it. -/
theorem dictionary_needs_conjugation :
    uc_eval (BaseUCom.controlled_Rz 0 1 (-(Real.pi / 2)) : BaseUCom 3)
      ≠ FormalRV.PauliRotation.csDagMat 3 0 := by
  intro h
  rw [uc_eval_controlled_Rz_diagonal 3 0 1 (by norm_num) (by norm_num) (by decide),
      FormalRV.PauliRotation.csDagMat] at h
  have h33 := congrFun (congrFun h ⟨3, by norm_num⟩) ⟨3, by norm_num⟩
  rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq] at h33
  norm_num [show Nat.testBit 3 2 = false from by decide,
    show Nat.testBit 3 1 = true from by decide,
    show Nat.testBit 3 0 = true from by decide] at h33
  have hre := congrArg Complex.re h33
  simp at hre

/-! ## §6. THE LADDER-LEVEL ENTRY: the whole compiled phase ladder.

Every gate `compileRot` emits is either a controlled phase (diagonal) or `SKIP`, so the per-gate
conjugations telescope through `revPerm * revPerm = 1`. -/

/-- The rotation-IR-side (LSB) image of the compiled ladder, with `uc_eval`'s right-to-left
product order (`uc_eval (seq c₁ c₂) = uc_eval c₂ * uc_eval c₁`). -/
noncomputable def ladderLSB (n c : Nat) :
    List PhaseRot → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
  | [] => 1
  | r :: rs =>
      ladderLSB n c rs *
        (if r.m < c then cphaseLSB n r.q r.t (-(Real.pi / 2 ^ r.m)) else 1)

/-- **★★★ THE LADDER-LEVEL DICTIONARY ENTRY.**  The ENTIRE compiled cutoff-`c` phase ladder
`AQFTCompile.compileLadder` — the actual compiler output whose Clifford+T-ness and error budget
are already proved — is the bit-reversal conjugate of its LSB (rotation-IR-convention) twin.

The proof is the telescoping of §4's per-gate entry through `revPerm_mul_self`. -/
theorem compileLadder_dictionary (n c : Nat) (hn : 0 < n) :
    ∀ rs : List PhaseRot,
      (∀ r ∈ rs, r.q < n ∧ r.t < n ∧ r.q ≠ r.t) →
      uc_eval (compileLadder c rs : BaseUCom n)
        = revPerm n * ladderLSB n c rs * revPerm n := by
  intro rs
  induction rs with
  | nil =>
      intro _
      show uc_eval (BaseUCom.SKIP : BaseUCom n) = _
      rw [uc_eval_SKIP_eq_one n hn, ladderLSB, Matrix.mul_one, revPerm_mul_self]
  | cons r rs ih =>
      intro hwt
      obtain ⟨hq, ht, hqt⟩ := hwt r List.mem_cons_self
      have ihr := ih (fun s hs => hwt s (List.mem_cons_of_mem _ hs))
      show uc_eval (UCom.seq (compileRot c r) (compileLadder c rs) : BaseUCom n) = _
      show uc_eval (compileLadder c rs : BaseUCom n) * uc_eval (compileRot c r : BaseUCom n) = _
      rw [ihr, ladderLSB]
      have hrot : uc_eval (compileRot c r : BaseUCom n)
          = revPerm n * (if r.m < c then cphaseLSB n r.q r.t (-(Real.pi / 2 ^ r.m)) else 1)
              * revPerm n := by
        unfold compileRot
        split
        · rw [controlled_Rz_dictionary n r.q r.t hq ht hqt]
        · rw [uc_eval_SKIP_eq_one n hn, Matrix.mul_one, revPerm_mul_self]
      rw [hrot, revPerm_conj_mul]

/-! ## §7. THE NON-DIAGONAL ENTRY: the Hadamard.

The controlled phases of §4 were diagonal, so the whole bridge was index bookkeeping on a
`Matrix.diagonal`.  The Hadamard is NOT diagonal, so it needs the permutation action of
bit-reversal on basis vectors, plus the fact that bit-reversal INTERTWINES the bit-`q` flip with
the bit-`(n−1−q)` flip.  Those two facts are §7.1; the entry itself is §7.2. -/

/-! ### §7.1 Bit reversal as a permutation of basis vectors. -/

/-- **Bit reversal intertwines the two bit-flips.**  Flipping bit `n−1−q` before reversing is
flipping bit `q` after.  This is the one arithmetic fact the non-diagonal entries need. -/
theorem bitReverseVal_xor (n q e : Nat) (hq : q < n) (he : e < 2 ^ n) :
    bitReverseVal n (e ^^^ 2 ^ (n - 1 - q)) = bitReverseVal n e ^^^ 2 ^ q := by
  have hxor : e ^^^ 2 ^ (n - 1 - q) < 2 ^ n :=
    Nat.xor_lt_two_pow he (Nat.pow_lt_pow_right (by norm_num) (by omega))
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · rw [bitReverseVal_testBit n _ i hi, Nat.testBit_xor, Nat.testBit_xor,
        bitReverseVal_testBit n e i hi, Nat.testBit_two_pow, Nat.testBit_two_pow]
    congr 1
    rw [decide_eq_decide]
    omega
  · rw [Nat.testBit_lt_two_pow
          (lt_of_lt_of_le (bitReverseVal_lt n _) (Nat.pow_le_pow_right (by norm_num) (by omega))),
        Nat.testBit_lt_two_pow
          (lt_of_lt_of_le
            (Nat.xor_lt_two_pow (bitReverseVal_lt n e)
              (Nat.pow_lt_pow_right (by norm_num) hq))
            (Nat.pow_le_pow_right (by norm_num) (by omega)))]

/-- **`revPerm` permutes basis vectors by `bitReverseVal`.** -/
theorem revPerm_mul_basis (n v : Nat) (hv : v < 2 ^ n) :
    revPerm n * basis_vector (2 ^ n) v = basis_vector (2 ^ n) (bitReverseVal n v) := by
  ext i j
  rw [show j = (0 : Fin 1) from Subsingleton.elim _ _, mul_basis_vector_apply _ v hv i,
      revPerm_apply]
  show (if i = revFin n ⟨v, hv⟩ then (1 : ℂ) else 0)
      = if (i : Nat) = bitReverseVal n v then 1 else 0
  by_cases h : (i : Nat) = bitReverseVal n v
  · rw [if_pos h, if_pos (Fin.ext h)]
  · rw [if_neg h, if_neg (fun hc => h (congrArg Fin.val hc))]

/-- A diagonal matrix acting on a basis vector. -/
theorem diagonal_mul_basis_vector (n v : Nat) (hv : v < 2 ^ n) (d : Fin (2 ^ n) → ℂ) :
    Matrix.diagonal d * basis_vector (2 ^ n) v = d ⟨v, hv⟩ • basis_vector (2 ^ n) v := by
  ext i j
  rw [show j = (0 : Fin 1) from Subsingleton.elim _ _, mul_basis_vector_apply _ v hv i,
      Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
  show (if i = (⟨v, hv⟩ : Fin (2 ^ n)) then d i else 0)
      = d ⟨v, hv⟩ * (if (i : Nat) = v then 1 else 0)
  by_cases h : (i : Nat) = v
  · have hie : i = (⟨v, hv⟩ : Fin (2 ^ n)) := Fin.ext h
    rw [if_pos hie, if_pos h, mul_one, hie]
  · rw [if_neg (fun hc => h (congrArg Fin.val hc)), if_neg h, mul_zero]

/-- `Z_q` acting on a basis vector: the bit-parity sign. -/
theorem axisMat_z_mul_basis (n q v : Nat) (hq : q < n) (hv : v < 2 ^ n) :
    FormalRV.PauliRotation.axisMat n [(⟨q, .z⟩ : FormalRV.PPM.Prog.PFactor)]
        * basis_vector (2 ^ n) v
      = (if v.testBit q then (-1 : ℂ) else 1) • basis_vector (2 ^ n) v := by
  rw [FormalRV.PauliRotation.axisMat_single_z_diag n q hq, diagonal_mul_basis_vector n v hv]

/-- `X_q` acting on a basis vector: the bit-flip permutation. -/
theorem axisMat_x_mul_basis (n q v : Nat) (hq : q < n) (hv : v < 2 ^ n) :
    FormalRV.PauliRotation.axisMat n [(⟨q, .x⟩ : FormalRV.PPM.Prog.PFactor)]
        * basis_vector (2 ^ n) v
      = basis_vector (2 ^ n) (v ^^^ 2 ^ q) := by
  ext i j
  rw [show j = (0 : Fin 1) from Subsingleton.elim _ _, mul_basis_vector_apply _ v hv i,
      FormalRV.PauliRotation.axisMat_single_x_apply n q hq]
  rfl

/-! ### §7.2 The Hadamard dictionary entry. -/

/-- The LSB encoding of `f` on `n` bits is the bit reversal of its MSB encoding. -/
theorem bitReverseVal_funbool (n : Nat) (f : Nat → Bool) (i : Nat) (hi : i < n) :
    (bitReverseVal n (funbool_to_nat n f)).testBit i = f i := by
  rw [bitReverseVal_testBit n _ i hi, funbool_to_nat_testBit n f (n - 1 - i) (by omega)]
  congr 1
  omega

/-- **The bit-flipped reversal is the MSB encoding of the updated function** — the `f_to_vec`-side
partner of `bitReverseVal_xor`, and the last piece the Hadamard entry needs. -/
theorem revPerm_flip_funbool (n q : Nat) (_hq : q < n) (f : Nat → Bool) (b : Bool)
    (hb : b = !(f q)) :
    bitReverseVal n (bitReverseVal n (funbool_to_nat n f) ^^^ 2 ^ q)
      = funbool_to_nat n (update f q b) := by
  subst hb
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · rw [bitReverseVal_testBit n _ i hi, Nat.testBit_xor,
        bitReverseVal_funbool n f (n - 1 - i) (by omega), Nat.testBit_two_pow,
        funbool_to_nat_testBit n _ i hi, update_apply]
    by_cases h : n - 1 - i = q
    · rw [if_pos h, decide_eq_true h.symm, h]
      rcases hfq : f q <;> rfl
    · rw [if_neg h, decide_eq_false (fun hc => h hc.symm)]
      rcases hf : f (n - 1 - i) <;> rfl
  · rw [Nat.testBit_lt_two_pow
          (lt_of_lt_of_le (bitReverseVal_lt n _) (Nat.pow_le_pow_right (by norm_num) (by omega))),
        Nat.testBit_lt_two_pow
          (lt_of_lt_of_le (funbool_to_nat_lt n _)
            (Nat.pow_le_pow_right (by norm_num) (by omega)))]

/-- The conjugated `hadSum` acting on a basis state — the LSB-side Hadamard action, transported. -/
theorem revPerm_hadSum_revPerm_mul_f_to_vec (n q : Nat) (hq : q < n) (f : Nat → Bool) :
    (revPerm n * FormalRV.PauliRotation.hadSum n q * revPerm n) * f_to_vec n f
      = (if f q then (-1 : ℂ) else 1) • f_to_vec n f
        + f_to_vec n (update f q (!(f q))) := by
  have hV : funbool_to_nat n f < 2 ^ n := funbool_to_nat_lt n f
  have hW : bitReverseVal n (funbool_to_nat n f) < 2 ^ n := bitReverseVal_lt n _
  have hWx : bitReverseVal n (funbool_to_nat n f) ^^^ 2 ^ q < 2 ^ n :=
    Nat.xor_lt_two_pow hW (Nat.pow_lt_pow_right (by norm_num) hq)
  show (revPerm n * FormalRV.PauliRotation.hadSum n q * revPerm n)
      * basis_vector (2 ^ n) (funbool_to_nat n f) = _
  rw [Matrix.mul_assoc, Matrix.mul_assoc, revPerm_mul_basis n _ hV,
      FormalRV.PauliRotation.hadSum, Matrix.add_mul,
      axisMat_z_mul_basis n q _ hq hW, axisMat_x_mul_basis n q _ hq hW,
      Matrix.mul_add, Matrix.mul_smul, revPerm_mul_basis n _ hW,
      revPerm_mul_basis n _ hWx, bitReverseVal_involutive n _ hV,
      revPerm_flip_funbool n q hq f (!(f q)) rfl,
      bitReverseVal_funbool n f q hq]
  rfl

/-- **★★ THE HADAMARD DICTIONARY ENTRY** — the one NON-DIAGONAL gate of the banded inverse QFT.

`hadSum n q = Z_q + X_q` is the rotation IR's UNNORMALIZED Hadamard (the `√2/2` is carried in the
rotation IR's explicit global phase); `uc_eval (H q)` is the `BaseUCom` Hadamard.  They agree
after the SAME bit-reversal conjugation as the controlled phases, with the SAME wire label `q`,
and with the single real scalar `√2/2` — no extra phase. -/
theorem hadamard_dictionary (n q : Nat) (hq : q < n) :
    uc_eval (BaseUCom.H q : BaseUCom n)
      = (Real.sqrt 2 / 2 : ℂ)
          • (revPerm n * FormalRV.PauliRotation.hadSum n q * revPerm n) := by
  refine FormalRV.SQIRPort.matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  rw [f_to_vec_H_uc_eval n q hq f, Matrix.smul_mul,
      revPerm_hadSum_revPerm_mul_f_to_vec n q hq f, smul_add, smul_smul]
  rcases hfq : f q with _ | _
  · have h1 : update f q false = f := by
      funext k
      rw [update_apply]
      by_cases h : k = q
      · rw [if_pos h, h, hfq]
      · rw [if_neg h]
    rw [h1]
    simp
  · have h1 : update f q true = f := by
      funext k
      rw [update_apply]
      by_cases h : k = q
      · rw [if_pos h, h, hfq]
      · rw [if_neg h]
    rw [h1]
    simp [add_comm]

/-! ## §8. THE PERMUTATION ENTRY: CNOT, and the SWAPs of the bit-reversal cascade. -/

theorem update_self (f : Nat → Bool) (t : Nat) : update f t (f t) = f := by
  funext k
  rw [update_apply]
  by_cases h : k = t
  · rw [if_pos h, h]
  · rw [if_neg h]

/-- `CX c t` acting on a basis vector: flip bit `t` iff bit `c` is set. -/
theorem applyMat_CX_mul_basis (n c t v : Nat) (hct : c ≠ t) (ht : t < n) (hv : v < 2 ^ n) :
    FormalRV.PauliRotation.applyMat n (.CX c t) * basis_vector (2 ^ n) v
      = basis_vector (2 ^ n) (if v.testBit c then v ^^^ 2 ^ t else v) := by
  ext i j
  rw [show j = (0 : Fin 1) from Subsingleton.elim _ _, mul_basis_vector_apply _ v hv i,
      FormalRV.PauliRotation.applyMat_CX n c t hct ht]
  rfl

/-- **★★ THE CNOT DICTIONARY ENTRY.**  `applyMat n (.CX c t)` is the rotation IR's Boolean-gate
permutation matrix; `uc_eval (CNOT c t)` is the `BaseUCom` CNOT.  Same bit-reversal conjugation,
same wire labels, no phase. -/
theorem cnot_dictionary (n c t : Nat) (hc : c < n) (ht : t < n) (hct : c ≠ t) :
    uc_eval (BaseUCom.CNOT c t : BaseUCom n)
      = revPerm n * FormalRV.PauliRotation.applyMat n (.CX c t) * revPerm n := by
  refine FormalRV.SQIRPort.matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  have hV : funbool_to_nat n f < 2 ^ n := funbool_to_nat_lt n f
  have hW : bitReverseVal n (funbool_to_nat n f) < 2 ^ n := bitReverseVal_lt n _
  have hWx : bitReverseVal n (funbool_to_nat n f) ^^^ 2 ^ t < 2 ^ n :=
    Nat.xor_lt_two_pow hW (Nat.pow_lt_pow_right (by norm_num) ht)
  rw [f_to_vec_CNOT_proved n c t f hc ht hct, Matrix.mul_assoc, Matrix.mul_assoc]
  show _ = revPerm n * (FormalRV.PauliRotation.applyMat n (.CX c t)
      * (revPerm n * basis_vector (2 ^ n) (funbool_to_nat n f)))
  rw [revPerm_mul_basis n _ hV, applyMat_CX_mul_basis n c t _ hct ht hW,
      bitReverseVal_funbool n f c hc]
  rcases hfc : f c with _ | _
  · rw [if_neg (by simp), revPerm_mul_basis n _ hW, bitReverseVal_involutive n _ hV,
        Bool.xor_false, update_self]
    rfl
  · rw [if_pos (by simp), revPerm_mul_basis n _ hWx,
        revPerm_flip_funbool n t ht f (!(f t)) rfl, Bool.xor_true]
    rfl

/-- **★ THE SWAP DICTIONARY ENTRY** — the third and last gate type of the banded inverse QFT.
`BaseUCom.SWAP` is three CNOTs in exactly the order `swapRots_denote` produces. -/
theorem swap_dictionary (n a b : Nat) (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    uc_eval (BaseUCom.SWAP a b : BaseUCom n)
      = revPerm n
          * (FormalRV.PauliRotation.applyMat n (.CX a b)
              * FormalRV.PauliRotation.applyMat n (.CX b a)
              * FormalRV.PauliRotation.applyMat n (.CX a b))
          * revPerm n := by
  show uc_eval (BaseUCom.CNOT a b : BaseUCom n) * uc_eval (BaseUCom.CNOT b a : BaseUCom n)
      * uc_eval (BaseUCom.CNOT a b : BaseUCom n) = _
  rw [cnot_dictionary n a b ha hb hab, cnot_dictionary n b a hb ha (fun h => hab h.symm),
      revPerm_conj_mul, revPerm_conj_mul]

/-! ## §9. THE BANDED INVERSE QFT, ASSEMBLED.

All three gate types of `aqft2Rots` now have proven dictionary entries, and conjugation is
multiplicative (`revPerm_conj_mul`), so the whole block transports.  The `BaseUCom` circuits below
are the LITERAL mirrors of the rotation IR's `bitRevRots ++ (hGate k ++ aqftLadderLow k)`:
same gates, same wires, same order.  Only the `√2/2` per Hadamard is explicit here, because the
rotation IR carries it in `iqftPhase` instead. -/

/-- Mirror of `bitRevRots`: the first `m` bit-reversal SWAPs of a width-`k` register. -/
noncomputable def swapCascade (n k : Nat) : Nat → BaseUCom n
  | 0 => BaseUCom.SKIP
  | i + 1 => UCom.seq (swapCascade n k i) (BaseUCom.SWAP i (k - 1 - i))

/-- Mirror of `aqftLadderLow`: for targets `t−1 … 0`, the kept adjacent controlled-`S†` then `H`. -/
noncomputable def bandedLadder (n : Nat) : Nat → BaseUCom n
  | 0 => BaseUCom.SKIP
  | t + 1 =>
      UCom.seq (BaseUCom.controlled_Rz t (t + 1) (-(Real.pi / 2)))
        (UCom.seq (BaseUCom.H t) (bandedLadder n t))

/-- Mirror of `aqft2Rots (k+1)`: bit-reversal cascade, then `H k`, then the kept ladder. -/
noncomputable def bandedIQFT (n k : Nat) : BaseUCom n :=
  UCom.seq (swapCascade n (k + 1) ((k + 1) / 2))
    (UCom.seq (BaseUCom.H k) (bandedLadder n k))

/-- The bit-reversal cascade transports. -/
theorem swapCascade_dictionary (n k : Nat) (hn : 0 < n) :
    ∀ m, (∀ i, i < m → i < n ∧ k - 1 - i < n ∧ i ≠ k - 1 - i) →
      uc_eval (swapCascade n k m)
        = revPerm n * FormalRV.PauliRotation.bitRevMat n k m * revPerm n := by
  intro m
  induction m with
  | zero =>
      intro _
      show uc_eval (BaseUCom.SKIP : BaseUCom n) = _
      rw [uc_eval_SKIP_eq_one n hn]
      show (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
          = revPerm n * (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) * revPerm n
      rw [Matrix.mul_one, revPerm_mul_self]
  | succ m ih =>
      intro hwt
      obtain ⟨hm, hkm, hne⟩ := hwt m (Nat.lt_succ_self m)
      show uc_eval (BaseUCom.SWAP m (k - 1 - m) : BaseUCom n) * uc_eval (swapCascade n k m) = _
      rw [swap_dictionary n m (k - 1 - m) hm hkm hne,
          ih (fun i hi => hwt i (by omega)), revPerm_conj_mul]
      rfl

/-- The kept ladder transports, with one explicit `√2/2` per Hadamard. -/
theorem bandedLadder_dictionary (n : Nat) (hn : 0 < n) :
    ∀ t, t < n →
      uc_eval (bandedLadder n t)
        = (Real.sqrt 2 / 2 : ℂ) ^ t • (revPerm n * FormalRV.PauliRotation.ladderMat n t
            * revPerm n) := by
  intro t
  induction t with
  | zero =>
      intro _
      show uc_eval (BaseUCom.SKIP : BaseUCom n) = _
      rw [uc_eval_SKIP_eq_one n hn, pow_zero]
      show (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
          = (1 : ℂ) • (revPerm n * (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) * revPerm n)
      rw [Matrix.mul_one, revPerm_mul_self, one_smul]
  | succ t ih =>
      intro ht
      rw [bandedLadder]
      show uc_eval (bandedLadder n t) * uc_eval (BaseUCom.H t : BaseUCom n)
            * uc_eval (BaseUCom.controlled_Rz t (t + 1) (-(Real.pi / 2)) : BaseUCom n) = _
      rw [ih (by omega), hadamard_dictionary n t (by omega), csDag_dictionary n t ht]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [revPerm_conj_mul, revPerm_conj_mul]
      show _ = (Real.sqrt 2 / 2 : ℂ) ^ (t + 1)
        • (revPerm n * (FormalRV.PauliRotation.ladderMat n t
            * FormalRV.PauliRotation.hadSum n t
            * FormalRV.PauliRotation.csDagMat n t) * revPerm n)
      rw [pow_succ]
      congr 1
      ring

/-- **★★★ THE BANDED INVERSE QFT — CLAIM D FOR THE WHOLE BLOCK.**

`FormalRV.PauliRotation.iqftMat n k` is the rotation IR's proven closed form for the banded
inverse QFT (`aqft2_denote : seqDenote n (aqft2Rots (k+1)) = iqftPhase k • iqftMat n k`).
`bandedIQFT n k` is the literal `BaseUCom` mirror of the same circuit.  They are the SAME
OPERATOR up to (i) the bit-reversal conjugation and (ii) the `(√2/2)^(k+1)` the rotation IR
keeps in its global phase — and nothing else. -/
theorem bandedIQFT_dictionary (n k : Nat) (hk : k + 1 ≤ n) :
    uc_eval (bandedIQFT n k)
      = (Real.sqrt 2 / 2 : ℂ) ^ (k + 1)
          • (revPerm n * FormalRV.PauliRotation.iqftMat n k * revPerm n) := by
  have hn : 0 < n := by omega
  rw [bandedIQFT]
  show uc_eval (bandedLadder n k) * uc_eval (BaseUCom.H k : BaseUCom n)
        * uc_eval (swapCascade n (k + 1) ((k + 1) / 2)) = _
  rw [bandedLadder_dictionary n hn k (by omega), hadamard_dictionary n k (by omega),
      swapCascade_dictionary n (k + 1) hn ((k + 1) / 2)
        (fun i hi => ⟨by omega, by omega, by omega⟩)]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [revPerm_conj_mul, revPerm_conj_mul]
  show _ = (Real.sqrt 2 / 2 : ℂ) ^ (k + 1)
    • (revPerm n * (FormalRV.PauliRotation.ladderMat n k
        * FormalRV.PauliRotation.hadSum n k
        * FormalRV.PauliRotation.bitRevMat n (k + 1) ((k + 1) / 2)) * revPerm n)
  rw [pow_succ]
  congr 1
  ring

/-- **★ CLAIM D, IN THE FORM THE ROTATION-IR CAPSTONE NEEDS.**  Chained with `aqft2_denote`:
the compiled Pauli-rotation sequence for the banded inverse QFT denotes exactly the `BaseUCom`
circuit's `uc_eval`, bit-reversal-conjugated, with ONE explicit scalar. -/
theorem aqft2Rots_uc_eval_bridge (n k : Nat) (hk : k + 1 ≤ n) :
    FormalRV.PauliRotation.seqDenote n (FormalRV.PauliRotation.aqft2Rots (k + 1))
      = (FormalRV.PauliRotation.iqftPhase k / (Real.sqrt 2 / 2 : ℂ) ^ (k + 1))
          • (revPerm n * uc_eval (bandedIQFT n k) * revPerm n) := by
  have hs : ((Real.sqrt 2 / 2 : ℂ)) ^ (k + 1) ≠ 0 := by
    refine pow_ne_zero _ ?_
    have h2 : Real.sqrt 2 ≠ 0 := by
      have := Real.sq_sqrt (by norm_num : (2 : ℝ) ≥ 0)
      intro h
      rw [h] at this
      norm_num at this
    simp [h2]
  rw [FormalRV.PauliRotation.aqft2_denote n k hk, bandedIQFT_dictionary n k hk]
  rw [show revPerm n * ((Real.sqrt 2 / 2 : ℂ) ^ (k + 1)
        • (revPerm n * FormalRV.PauliRotation.iqftMat n k * revPerm n)) * revPerm n
      = (Real.sqrt 2 / 2 : ℂ) ^ (k + 1) • FormalRV.PauliRotation.iqftMat n k from by
    simp only [Matrix.smul_mul, Matrix.mul_smul]
    congr 1
    exact revPerm_conj_conj n _]
  rw [smul_smul, div_mul_cancel₀ _ hs]

/-! ## §10. Gates. -/

#verify_clean FormalRV.Descent.Dictionary.revFin_involutive
#verify_clean FormalRV.Descent.Dictionary.revFin_injective
#verify_clean FormalRV.Descent.Dictionary.revFin_testBit
#verify_clean FormalRV.Descent.Dictionary.revPerm_transpose
#verify_clean FormalRV.Descent.Dictionary.revPerm_conjTranspose
#verify_clean FormalRV.Descent.Dictionary.revPerm_mul
#verify_clean FormalRV.Descent.Dictionary.mul_revPerm
#verify_clean FormalRV.Descent.Dictionary.revPerm_conj
#verify_clean FormalRV.Descent.Dictionary.revPerm_mul_self
#verify_clean FormalRV.Descent.Dictionary.revPerm_unitary
#verify_clean FormalRV.Descent.Dictionary.revPerm_conj_mul
#verify_clean FormalRV.Descent.Dictionary.revPerm_conj_diagonal
#verify_clean FormalRV.Descent.Dictionary.diagonal_mul_f_to_vec
#verify_clean FormalRV.Descent.Dictionary.uc_eval_SKIP_eq_one
#verify_clean FormalRV.Descent.Dictionary.uc_eval_controlled_Rz_diagonal
#verify_clean FormalRV.Descent.Dictionary.controlled_Rz_dictionary
#verify_clean FormalRV.Descent.Dictionary.exp_neg_pi_div_two_I
#verify_clean FormalRV.Descent.Dictionary.csDagMat_eq_cphaseLSB
#verify_clean FormalRV.Descent.Dictionary.csDag_dictionary
#verify_clean FormalRV.Descent.Dictionary.dictionary_needs_conjugation
#verify_clean FormalRV.Descent.Dictionary.compileLadder_dictionary
#verify_clean FormalRV.Descent.Dictionary.revPerm_conj_conj
#verify_clean FormalRV.Descent.Dictionary.revPerm_apply
#verify_clean FormalRV.Descent.Dictionary.bitReverseVal_xor
#verify_clean FormalRV.Descent.Dictionary.revPerm_mul_basis
#verify_clean FormalRV.Descent.Dictionary.diagonal_mul_basis_vector
#verify_clean FormalRV.Descent.Dictionary.axisMat_z_mul_basis
#verify_clean FormalRV.Descent.Dictionary.axisMat_x_mul_basis
#verify_clean FormalRV.Descent.Dictionary.bitReverseVal_funbool
#verify_clean FormalRV.Descent.Dictionary.revPerm_flip_funbool
#verify_clean FormalRV.Descent.Dictionary.revPerm_hadSum_revPerm_mul_f_to_vec
#verify_clean FormalRV.Descent.Dictionary.hadamard_dictionary
#verify_clean FormalRV.Descent.Dictionary.update_self
#verify_clean FormalRV.Descent.Dictionary.applyMat_CX_mul_basis
#verify_clean FormalRV.Descent.Dictionary.cnot_dictionary
#verify_clean FormalRV.Descent.Dictionary.swap_dictionary
#verify_clean FormalRV.Descent.Dictionary.swapCascade_dictionary
#verify_clean FormalRV.Descent.Dictionary.bandedLadder_dictionary
#verify_clean FormalRV.Descent.Dictionary.bandedIQFT_dictionary
#verify_clean FormalRV.Descent.Dictionary.aqft2Rots_uc_eval_bridge

end FormalRV.Descent.Dictionary
