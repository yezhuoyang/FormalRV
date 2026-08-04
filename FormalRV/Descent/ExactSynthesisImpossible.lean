import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import FormalRV.QFT.IQFTCorrectness
import FormalRV.Core.CliffordTRotations
import FormalRV.Verifier.ProofGate

/-!
# `FormalRV.Descent.ExactSynthesisImpossible` — the exact inverse QFT does not live in Clifford+T

## What this file proves

For every `m ≥ 4` there is **no** exactly-Clifford+T circuit whose unitary semantics equals that
of the `m`-qubit inverse QFT `(BaseUCom.QFTinv m : BaseUCom m)`.  This turns the standing caveat
("the QFT's small-angle rotations have to be *approximated*") into a **theorem**: the
approximation is not an artefact of the compiler we happen to use, it is forced.
Read HONEST SCOPE item 6 before quoting this at a different dimension.

The argument is the classical Kliuchnikov–Maslov–Mosca / Giles–Selinger ring obstruction,
formalised here from scratch:

* **(b) ring closure.**  Every generator of the repo's `IsCliffordT` predicate
  (`{H, S, T, S†, T†, I}` on one qubit, plus `CNOT`) has all matrix entries in the cyclotomic
  field `ℚ(ζ₈)`, and every operation `uc_eval` performs (Kronecker product with identities,
  index reindexing, matrix product, matrix sum) stays inside that field.  Hence
  `IsCliffordT Q → ∀ i j, uc_eval Q i j ∈ ℚ(ζ₈)`  (`entries_mem_cyclo8_of_isCliffordT`).
* **(c) degree.**  `[ℚ(ζ₈) : ℚ] = φ(8) = 4`, whereas a primitive `2^m`-th root of unity has
  degree `φ(2^m) = 2^(m-1) ≥ 8` over `ℚ` for `m ≥ 4`.  Since `8 > 4`, no such root lies in
  `ℚ(ζ₈)`  (`primitiveRoot_notMem_cyclo8`).
* **assembly.**  `uc_eval (QFTinv m) = IQFT_matrix m` (the repo's own
  `SQIRPort.QFTinv_correct`), and the RATIO of the `(1,1)` and `(0,1)` entries of `IQFT_matrix m`
  is exactly `exp(-2πi/2^m)`, a primitive `2^m`-th root of unity.

## Which fallback rung (see the task's ladder): **R1** — the full theorem.

## HONEST SCOPE — what is and is not claimed

1. **The gate set is the repo's `FormalRV.Framework.CliffordTRotations.IsCliffordT`**
   (`Core/CliffordTRotations.lean:110`): sequential composition, `app1` with the *syntactic*
   `BaseUnitary 1` value equal to one of `U_H, U_S, U_T, U_SDAG, U_TDAG, U_I`, and `app2 CNOT`.
   That predicate has **no `app3` constructor**, so the induction here is complete; but it also
   means this file says nothing about a *different* gate set (e.g. one containing a bare
   `U_Rz (π/8)`).  That is the right reading: the point of "Clifford+T" is that the gate set is
   the one above.
2. **Ancillas ARE covered.**  `IsCliffordT` is `dim`-indexed, so a naive reading would only rule
   out ancilla-free synthesis.  The theorem `no_cliffordT_ancilla_realization` therefore quantifies
   over an arbitrary ambient dimension `d` and an arbitrary index embedding
   `e : Fin (2^dim) → Fin (2^d)`, i.e. over an arbitrary computational-basis **block** of the
   ancilla circuit's unitary.  Every reasonable notion of "the ancillas start and end in `|0…0⟩`
   and the circuit realises `M` on the data" is of that shape.
3. **Global phase IS covered.**  The obstruction is stated on a RATIO of two entries, so it is
   invariant under multiplying the whole target by any nonzero scalar `c`.  (Had it been stated
   on a single entry it would NOT have been: at `m = 4`, multiplying `IQFT_matrix 4` by `ζ₁₆`
   moves its `(1,1)` entry to `1/4`, which IS in `ℚ(ζ₈)`.)
4. **`m ≥ 4` is where this argument fires, and the boundary is not an accident.**  At `m ≤ 3`
   the degree hypothesis genuinely fails — `φ(2³) = φ(8) = 4` is not `> 4` — so the criterion
   proved here simply does not apply, and the file makes **no claim whatsoever** about whether
   `QFTinv m` for `m ≤ 3` is or is not exactly Clifford+T (it is not proved either way here).
   The negative control `totient_eight_not_gt_four` records that the criterion does not fire
   there — i.e. this file does **not** prove too much.
5. **What is NOT proved here.**  (i) The converse (Kliuchnikov–Maslov–Mosca: entries in
   `ℤ[1/√2, i]` ⟹ exactly synthesisable) is not formalised; we only need the forward direction.
   (ii) Nothing about `ε > 0` *approximate* synthesis is proved here — that is the complementary
   half of the story and is not this file's subject.  (iii) The ring is modelled as the FIELD `ℚ(ζ₈)`, not
   as the ring `ℤ[1/√2, i]`; the field is strictly larger, which only makes the impossibility
   claim STRONGER (excluding membership in a larger set is a stronger exclusion).
   (iv) No claim is made that the SPECIFIC five-gate `controlled_Rz` decompositions used inside
   `real_QFTinv_layer` are or are not Clifford+T gate-by-gate; the statement is about the whole
   circuit's unitary, which is the only thing that matters for "does it live in the T-only IR".
6. **DIMENSION PINNING — read this before wiring the result upward.**  The headline is about
   `(BaseUCom.QFTinv m : BaseUCom m)`, i.e. the `{dim}`-polymorphic circuit instantiated at
   `dim = m`.  That is forced: the only matrix theorem the repo has for it,
   `SQIRPort.QFTinv_correct`, is itself pinned at `dim = m`.  The descent layer's QPE stage uses
   the SAME constant at `dim = m + anc`; nothing here transfers to that instance, because no
   `uc_eval (QFTinv m : BaseUCom (m + anc)) = …` theorem exists in the repo.  Do not paraphrase
   this file as "the QFT inside `QPE_var_lsb` is not Clifford+T" without first supplying that
   missing theorem.

## Reuse

* `FormalRV.Framework.CliffordTRotations.IsCliffordT` — `Core/CliffordTRotations.lean:110`.
* `FormalRV.SQIRPort.QFTinv_correct` — `QFT/IQFTCorrectness.lean:49`
  (`uc_eval (BaseUCom.QFTinv m : BaseUCom m) = IQFT_matrix m` for `0 < m`).
* `FormalRV.SQIRPort.IQFT_matrix` — `QFT/IQFTDefinitions.lean:17`.
* `FormalRV.Framework.pad_u` / `pad_ctrl` / `ueval_r` / `ueval_cnot` / `rotation` / `Iₙ` —
  `Core/UnitarySem/GateMatricesAndPadding.lean:253,325`, `Core/UnitarySem/UnitarySemantics.lean:394,399`,
  `Core/UnitarySem/MatrixFoundations.lean:134,26`.
* Mathlib: `Complex.isPrimitiveRoot_exp`, `Polynomial.cyclotomic_eq_minpoly_rat`,
  `Polynomial.natDegree_cyclotomic`, `IntermediateField.adjoin.finrank`, `minpoly.natDegree_le`,
  `minpoly.algebraMap_eq`, `Nat.totient_prime_pow`.
-/

namespace FormalRV.Descent.ExactSynthesisImpossible

open FormalRV.Framework
open FormalRV.Framework.CliffordTRotations
open scoped Kronecker

/-! ## §1. The cyclotomic field `ℚ(ζ₈)` and its degree. -/

/-- `ζ₈ = exp(2πi/8)`, a primitive 8th root of unity.  Every Clifford+T matrix entry lives in
`ℚ(ζ₈) = ℚ(√2, i)`. -/
noncomputable def zeta8 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 8)

/-- The field `ℚ(ζ₈)`, as an intermediate field of `ℂ / ℚ`. -/
noncomputable def cyclo8 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {zeta8}

theorem zeta8_isPrimitiveRoot : IsPrimitiveRoot zeta8 8 := by
  have h := Complex.isPrimitiveRoot_exp 8 (by norm_num)
  simpa [zeta8] using h

theorem zeta8_isIntegral : IsIntegral ℚ zeta8 :=
  (zeta8_isPrimitiveRoot.isIntegral (by norm_num)).tower_top

theorem zeta8_mem_cyclo8 : zeta8 ∈ cyclo8 :=
  IntermediateField.mem_adjoin_simple_self ℚ zeta8

instance : FiniteDimensional ℚ cyclo8 :=
  IntermediateField.adjoin.finiteDimensional zeta8_isIntegral

/-- `[ℚ(ζ₈) : ℚ] = φ(8) = 4`. -/
theorem finrank_cyclo8 : Module.finrank ℚ cyclo8 = 4 := by
  show Module.finrank ℚ (IntermediateField.adjoin ℚ {zeta8}) = 4
  rw [IntermediateField.adjoin.finrank zeta8_isIntegral,
    ← Polynomial.cyclotomic_eq_minpoly_rat zeta8_isPrimitiveRoot (by norm_num),
    Polynomial.natDegree_cyclotomic]
  decide

/-- **The degree obstruction.**  A primitive `N`-th root of unity with `φ(N) > 4` cannot lie in
`ℚ(ζ₈)`, because its minimal polynomial over `ℚ` is `Φ_N`, of degree `φ(N)`, while every element
of the degree-4 field `ℚ(ζ₈)` has minimal polynomial of degree at most 4. -/
theorem primitiveRoot_notMem_cyclo8 {w : ℂ} {N : ℕ} (hN : 0 < N)
    (hw : IsPrimitiveRoot w N) (h4 : 4 < N.totient) : w ∉ cyclo8 := by
  intro hmem
  have hinj : Function.Injective (algebraMap cyclo8 ℂ) := (algebraMap cyclo8 ℂ).injective
  have hmp : minpoly ℚ (⟨w, hmem⟩ : cyclo8) = minpoly ℚ w :=
    (minpoly.algebraMap_eq hinj (⟨w, hmem⟩ : cyclo8)).symm
  have h1 : (minpoly ℚ (⟨w, hmem⟩ : cyclo8)).natDegree ≤ Module.finrank ℚ cyclo8 :=
    minpoly.natDegree_le _
  rw [hmp, ← Polynomial.cyclotomic_eq_minpoly_rat hw hN, Polynomial.natDegree_cyclotomic,
    finrank_cyclo8] at h1
  omega

/-- **NEGATIVE CONTROL.**  The criterion above does NOT fire at `N = 8`: `φ(8) = 4`, not `> 4`.
So nothing here excludes `T = R_z(π/4)` — as it must not, `T` being a Clifford+T gate. -/
theorem totient_eight_not_gt_four : ¬ (4 < Nat.totient 8) := by decide

/-! ## §2. The concrete elements of `ℚ(ζ₈)` that the Clifford+T generators need. -/

theorem exp_pi_div_four : Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) = zeta8 := by
  unfold zeta8; congr 1; push_cast; ring

theorem exp_neg_pi_div_four :
    Complex.exp (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I) = zeta8⁻¹ := by
  rw [show (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I)
        = -(((Real.pi / 4 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_neg, exp_pi_div_four]

theorem exp_pi_div_two : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = zeta8 ^ 2 := by
  rw [pow_two, zeta8, ← Complex.exp_add]
  congr 1; push_cast; ring

theorem exp_neg_pi_div_two :
    Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) = (zeta8 ^ 2)⁻¹ := by
  rw [show (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I)
        = -(((Real.pi / 2 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_neg, exp_pi_div_two]

/-- The five phases the Clifford+T generator set needs, packaged as memberships. -/
theorem exp_pi_div_four_mem_cyclo8 :
    Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) ∈ cyclo8 := by
  rw [exp_pi_div_four]; exact zeta8_mem_cyclo8

theorem exp_neg_pi_div_four_mem_cyclo8 :
    Complex.exp (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I) ∈ cyclo8 := by
  rw [exp_neg_pi_div_four]; exact inv_mem zeta8_mem_cyclo8

theorem exp_pi_div_two_mem_cyclo8 :
    Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) ∈ cyclo8 := by
  rw [exp_pi_div_two]; exact pow_mem zeta8_mem_cyclo8 2

theorem exp_neg_pi_div_two_mem_cyclo8 :
    Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) ∈ cyclo8 := by
  rw [exp_neg_pi_div_two]; exact inv_mem (pow_mem zeta8_mem_cyclo8 2)

theorem exp_pi_mem_cyclo8 : Complex.exp (((Real.pi : ℝ) : ℂ) * Complex.I) ∈ cyclo8 := by
  rw [Complex.exp_pi_mul_I]; exact neg_mem (one_mem cyclo8)

theorem exp_zero_mem_cyclo8 : Complex.exp ((((0 : ℝ)) : ℂ) * Complex.I) ∈ cyclo8 := by
  rw [show Complex.exp ((((0 : ℝ)) : ℂ) * Complex.I) = 1 by norm_num]
  exact one_mem cyclo8

/-- `√2 = ζ₈ + ζ₈⁻¹` (the real part doubling of `cos(π/4)`). -/
theorem ofReal_sqrt_two_eq : ((Real.sqrt 2 : ℝ) : ℂ) = zeta8 + zeta8⁻¹ := by
  rw [← exp_pi_div_four, ← Complex.exp_neg]
  rw [Complex.exp_mul_I,
    show (-(((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) = ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast
  ring

theorem sqrt_two_mem_cyclo8 : ((Real.sqrt 2 : ℝ) : ℂ) ∈ cyclo8 := by
  rw [ofReal_sqrt_two_eq]
  exact add_mem zeta8_mem_cyclo8 (inv_mem zeta8_mem_cyclo8)

theorem cos_pi_div_four_mem_cyclo8 : ((Real.cos (Real.pi / 4) : ℝ) : ℂ) ∈ cyclo8 := by
  rw [Real.cos_pi_div_four]
  push_cast
  exact div_mem sqrt_two_mem_cyclo8 (by norm_num)

theorem sin_pi_div_four_mem_cyclo8 : ((Real.sin (Real.pi / 4) : ℝ) : ℂ) ∈ cyclo8 := by
  rw [Real.sin_pi_div_four]
  push_cast
  exact div_mem sqrt_two_mem_cyclo8 (by norm_num)

/-- `ℚ(ζ₈)` viewed as a subRING of `ℂ` — the closure lemmas of §3 need only ring structure,
so they are stated for an arbitrary `Subring ℂ` and instantiated here. -/
noncomputable def cyclo8Ring : Subring ℂ := cyclo8.toSubalgebra.toSubring

@[simp] theorem mem_cyclo8Ring {x : ℂ} : x ∈ cyclo8Ring ↔ x ∈ cyclo8 := Iff.rfl

/-! ## §3. "All entries lie in `S`" is preserved by everything `uc_eval` does.

These lemmas are stated for an arbitrary `Subring ℂ`, so they are reusable for any other
entry-ring obstruction (e.g. a `ℤ[i]`-only or a `ℤ[1/2]`-only argument). -/

/-- Every entry of the matrix `M` lies in the subring `S`. -/
def EntriesIn (S : Subring ℂ) {p q : Type*} (M : Matrix p q ℂ) : Prop := ∀ i j, M i j ∈ S

variable {S : Subring ℂ}

theorem entriesIn_zero {p q : Type*} : EntriesIn S (0 : Matrix p q ℂ) := by
  intro i j
  rw [Matrix.zero_apply]
  exact S.zero_mem

theorem entriesIn_add {p q : Type*} {A B : Matrix p q ℂ}
    (hA : EntriesIn S A) (hB : EntriesIn S B) : EntriesIn S (A + B) := by
  intro i j; simpa [Matrix.add_apply] using S.add_mem (hA i j) (hB i j)

theorem entriesIn_mul {p q r : Type*} [Fintype q] [DecidableEq q] {A : Matrix p q ℂ}
    {B : Matrix q r ℂ} (hA : EntriesIn S A) (hB : EntriesIn S B) : EntriesIn S (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  exact Subring.sum_mem _ (fun k _ => S.mul_mem (hA i k) (hB k j))

theorem entriesIn_submatrix {p q p' q' : Type*} {A : Matrix p q ℂ}
    (hA : EntriesIn S A) (r : p' → p) (c : q' → q) : EntriesIn S (A.submatrix r c) := by
  intro i j; simpa [Matrix.submatrix_apply] using hA (r i) (c j)

theorem entriesIn_kron {p q p' q' : Type*} {A : Matrix p q ℂ} {B : Matrix p' q' ℂ}
    (hA : EntriesIn S A) (hB : EntriesIn S B) : EntriesIn S (A ⊗ₖ B) := by
  intro i j
  rw [Matrix.kroneckerMap_apply]
  exact S.mul_mem (hA i.1 j.1) (hB i.2 j.2)

theorem entriesIn_Iₙ (n : ℕ) : EntriesIn S (Iₙ n) := by
  intro i j
  by_cases h : i = j
  · subst h
    rw [show (Iₙ n) i i = 1 from Matrix.one_apply_eq i]
    exact S.one_mem
  · rw [show (Iₙ n) i j = 0 from Matrix.one_apply_ne h]
    exact S.zero_mem

/-- `pad_u` — tensoring a 2×2 block with identities and reindexing — preserves the entry ring. -/
theorem entriesIn_pad_u (dim n : ℕ) {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : EntriesIn S M) :
    EntriesIn S (pad_u dim n M) := by
  unfold pad_u
  split
  · exact entriesIn_submatrix
      (entriesIn_kron (entriesIn_kron (entriesIn_Iₙ _) hM) (entriesIn_Iₙ _)) _ _
  · exact entriesIn_zero

/-- `pad_ctrl` = `proj0`-block + `proj1`-block ∘ `M`-block; all three stay in the entry ring. -/
theorem entriesIn_pad_ctrl (dim m n : ℕ) {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : EntriesIn S M) :
    EntriesIn S (pad_ctrl dim m n M) := by
  have hp0 : EntriesIn S proj0 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [proj0]
  have hp1 : EntriesIn S proj1 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [proj1]
  unfold pad_ctrl
  exact entriesIn_add (entriesIn_pad_u _ _ hp0)
    (entriesIn_mul (entriesIn_pad_u _ _ hp1) (entriesIn_pad_u _ _ hM))

/-! ## §4. The seven Clifford+T generators have entries in `ℚ(ζ₈)`. -/

theorem entriesIn_of_two_by_two {a b c d : ℂ} (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (hd : d ∈ S) : EntriesIn S !![a, b; c, d] := by
  intro i j
  fin_cases i <;> fin_cases j <;> simpa using ‹_›

/-- The generic `R(θ, ϕ, λ)` matrix stays in `S` as soon as its five scalar ingredients do. -/
theorem entriesIn_rotation (θ ϕ lam : ℝ)
    (hcos : ((Real.cos (θ / 2) : ℝ) : ℂ) ∈ S)
    (hsin : ((Real.sin (θ / 2) : ℝ) : ℂ) ∈ S)
    (hl : Complex.exp ((lam : ℂ) * Complex.I) ∈ S)
    (hp : Complex.exp ((ϕ : ℂ) * Complex.I) ∈ S)
    (hpl : Complex.exp (((ϕ : ℂ) + (lam : ℂ)) * Complex.I) ∈ S) :
    EntriesIn S (FormalRV.Framework.rotation θ ϕ lam) := by
  unfold FormalRV.Framework.rotation
  exact entriesIn_of_two_by_two hcos (S.mul_mem (S.neg_mem hl) hsin) (S.mul_mem hp hsin)
    (S.mul_mem hpl hcos)

/-- `R(0, 0, λ) = diag(1, e^{iλ})`: only the phase has to be in `S`.  Covers
`U_I, U_S, U_T, U_SDAG, U_TDAG`. -/
theorem entriesIn_rotation_diag (lam : ℝ) (h : Complex.exp ((lam : ℂ) * Complex.I) ∈ S) :
    EntriesIn S (FormalRV.Framework.rotation 0 0 lam) := by
  refine entriesIn_rotation 0 0 lam ?_ ?_ h ?_ ?_
  · rw [show ((Real.cos ((0 : ℝ) / 2) : ℝ) : ℂ) = 1 by norm_num]; exact S.one_mem
  · rw [show ((Real.sin ((0 : ℝ) / 2) : ℝ) : ℂ) = 0 by norm_num]; exact S.zero_mem
  · rw [show Complex.exp ((((0 : ℝ)) : ℂ) * Complex.I) = 1 by norm_num]; exact S.one_mem
  · rw [show ((((0 : ℝ)) : ℂ) + (lam : ℂ)) = (lam : ℂ) by norm_num]; exact h

/-- `H = R(π/2, 0, π)`: needs `cos(π/4) = sin(π/4) = √2/2` and `e^{iπ} = -1`. -/
theorem entriesIn_rotation_H
    (hc : ((Real.cos (Real.pi / 4) : ℝ) : ℂ) ∈ S)
    (hs : ((Real.sin (Real.pi / 4) : ℝ) : ℂ) ∈ S)
    (hpi : Complex.exp (((Real.pi : ℝ) : ℂ) * Complex.I) ∈ S) :
    EntriesIn S (FormalRV.Framework.rotation (Real.pi / 2) 0 Real.pi) := by
  refine entriesIn_rotation _ _ _ ?_ ?_ hpi ?_ ?_
  · rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring]; exact hc
  · rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring]; exact hs
  · rw [show Complex.exp ((((0 : ℝ)) : ℂ) * Complex.I) = 1 by norm_num]; exact S.one_mem
  · rw [show ((((0 : ℝ)) : ℂ) + ((Real.pi : ℝ) : ℂ)) = ((Real.pi : ℝ) : ℂ) by norm_num]
    exact hpi

/-! ## §5. **(b)** — the ring-closure half of the obstruction. -/

/-- **★ THE RING-CLOSURE HALF.**  Every entry of the unitary semantics of an exactly-Clifford+T
circuit lies in the cyclotomic field `ℚ(ζ₈)`.

This is the formal content of the Kliuchnikov–Maslov–Mosca / Giles–Selinger "ring of exactly
synthesisable operators" observation, for the repo's own gate set and its own `uc_eval`.  It holds
at EVERY dimension, so it applies verbatim to ancilla-carrying circuits. -/
theorem entries_mem_cyclo8_of_isCliffordT {dim : ℕ} {c : BaseUCom dim} (h : IsCliffordT c) :
    ∀ i j, uc_eval c i j ∈ cyclo8 := by
  have key : EntriesIn cyclo8Ring (uc_eval c) := by
    induction h with
    | seq _ _ ih₁ ih₂ => exact entriesIn_mul ih₂ ih₁
    | @gate1 u n hu =>
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
        · exact entriesIn_pad_u dim n (entriesIn_rotation_H
            (mem_cyclo8Ring.mpr cos_pi_div_four_mem_cyclo8)
            (mem_cyclo8Ring.mpr sin_pi_div_four_mem_cyclo8)
            (mem_cyclo8Ring.mpr exp_pi_mem_cyclo8))
        · exact entriesIn_pad_u dim n (entriesIn_rotation_diag _
            (mem_cyclo8Ring.mpr exp_pi_div_two_mem_cyclo8))
        · exact entriesIn_pad_u dim n (entriesIn_rotation_diag _
            (mem_cyclo8Ring.mpr exp_pi_div_four_mem_cyclo8))
        · exact entriesIn_pad_u dim n (entriesIn_rotation_diag _
            (mem_cyclo8Ring.mpr exp_neg_pi_div_two_mem_cyclo8))
        · exact entriesIn_pad_u dim n (entriesIn_rotation_diag _
            (mem_cyclo8Ring.mpr exp_neg_pi_div_four_mem_cyclo8))
        · exact entriesIn_pad_u dim n (entriesIn_rotation_diag _
            (mem_cyclo8Ring.mpr exp_zero_mem_cyclo8))
    | @cnot p q => exact entriesIn_pad_ctrl dim p q (by
        intro i j; fin_cases i <;> fin_cases j <;> simp [σx])
  exact key

/-! ## §6. The obstruction, in its most usable (ancilla- and phase-tolerant) form. -/

/-- **★★ THE OBSTRUCTION.**  Suppose the target matrix `M` has two entries whose RATIO is not in
`ℚ(ζ₈)` (the denominator entry being nonzero).  Then there is no Clifford+T circuit — at ANY
ambient dimension `d`, with ancillas addressed through ANY index embedding `e`, and only up to an
arbitrary nonzero scalar `c` (in particular up to a global phase) — whose unitary restricted to
the `e`-block is `c · M`.

Working with a ratio is what buys global-phase invariance; working with an arbitrary `e` is what
buys ancilla tolerance (a computational-basis block of the ancilla circuit's unitary is exactly a
submatrix). -/
theorem no_cliffordT_ancilla_realization {d dim : ℕ} {M : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ}
    {i j i' j' : Fin (2 ^ dim)} (hden : M i' j' ≠ 0) (hratio : M i j / M i' j' ∉ cyclo8) :
    ¬ ∃ (Q : BaseUCom d) (e : Fin (2 ^ dim) → Fin (2 ^ d)) (c : ℂ),
        c ≠ 0 ∧ IsCliffordT Q ∧ ∀ x y, uc_eval Q (e x) (e y) = c * M x y := by
  rintro ⟨Q, e, c, hc, hQ, hreal⟩
  have hmem := entries_mem_cyclo8_of_isCliffordT hQ
  have h1 : c * M i j ∈ cyclo8 := by rw [← hreal i j]; exact hmem _ _
  have h2 : c * M i' j' ∈ cyclo8 := by rw [← hreal i' j']; exact hmem _ _
  have hne : c * M i' j' ≠ 0 := mul_ne_zero hc hden
  have : (c * M i j) / (c * M i' j') = M i j / M i' j' := by
    field_simp
  exact hratio (this ▸ div_mem h1 h2)

/-- The ancilla-free, phase-free special case: no Clifford+T circuit on the same `dim` qubits has
`uc_eval` equal to `M`, once one entry of `M` is outside `ℚ(ζ₈)`. -/
theorem no_cliffordT_exact_realization {dim : ℕ} {M : Square dim} {i j : Fin (2 ^ dim)}
    (h : M i j ∉ cyclo8) : ¬ ∃ Q : BaseUCom dim, IsCliffordT Q ∧ uc_eval Q = M := by
  rintro ⟨Q, hQ, hEq⟩
  exact h (hEq ▸ entries_mem_cyclo8_of_isCliffordT hQ i j)

/-! ## §7. **(c)** — the inverse-QFT entry ratio is a primitive `2^m`-th root of unity. -/

/-- `exp(-2πi/2^m) ∉ ℚ(ζ₈)` for `m ≥ 4`: it is a primitive `2^m`-th root of unity, of degree
`φ(2^m) = 2^(m-1) ≥ 8 > 4 = [ℚ(ζ₈) : ℚ]`. -/
theorem iqftRoot_notMem_cyclo8 (m : ℕ) (hm : 4 ≤ m) :
    Complex.exp (-(2 * Real.pi * Complex.I) / (2 ^ m : ℂ)) ∉ cyclo8 := by
  have hprim : IsPrimitiveRoot
      (Complex.exp (2 * Real.pi * Complex.I / ((2 ^ m : ℕ) : ℂ))) (2 ^ m) :=
    Complex.isPrimitiveRoot_exp (2 ^ m) (by positivity)
  have heq : Complex.exp (-(2 * Real.pi * Complex.I) / (2 ^ m : ℂ))
      = (Complex.exp (2 * Real.pi * Complex.I / ((2 ^ m : ℕ) : ℂ)))⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; push_cast; ring
  rw [heq]
  refine primitiveRoot_notMem_cyclo8 (by positivity) hprim.inv ?_
  rw [Nat.totient_prime_pow Nat.prime_two (by omega)]
  have h8 : (8 : ℕ) ≤ 2 ^ (m - 1) :=
    calc (8 : ℕ) = 2 ^ 3 := by norm_num
    _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- **The concrete number-theoretic fact, on its own.**  `ζ₁₆ = exp(2πi/16)` — the phase a
`π/8` z-rotation would introduce, i.e. exactly the `d = 3` rung of the inverse-QFT ladder — is
NOT in `ℚ(ζ₈)`: its degree over `ℚ` is `φ(16) = 8 > 4`.  (Contrast `totient_eight_not_gt_four`:
`ζ₈` itself, the `T` phase, is fine.) -/
theorem zeta16_notMem_cyclo8 : Complex.exp (2 * Real.pi * Complex.I / 16) ∉ cyclo8 := by
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / ((16 : ℕ) : ℂ))) 16 :=
    Complex.isPrimitiveRoot_exp 16 (by norm_num)
  rw [show (((16 : ℕ)) : ℂ) = 16 by norm_num] at hprim
  exact primitiveRoot_notMem_cyclo8 (by norm_num) hprim (by decide)

/-- The row-1/row-0 entry ratio (at column 1) of the ideal inverse-QFT matrix is exactly
`exp(-2πi/2^m)`.  The `1/√(2^m)` normalisation cancels, which is why the obstruction below needs
no fact about `√(2^m)` at all. -/
theorem IQFT_matrix_entry_ratio (m : ℕ) (h0 : 0 < 2 ^ m) (h1 : 1 < 2 ^ m) :
    FormalRV.SQIRPort.IQFT_matrix m ⟨1, h1⟩ ⟨1, h1⟩
        / FormalRV.SQIRPort.IQFT_matrix m ⟨0, h0⟩ ⟨1, h1⟩
      = Complex.exp (-(2 * Real.pi * Complex.I) / (2 ^ m : ℂ)) := by
  have hs : ((Real.sqrt ((2 : ℝ) ^ m) : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ m) := Real.sqrt_pos.mpr (by positivity)
    exact_mod_cast ne_of_gt this
  unfold FormalRV.SQIRPort.IQFT_matrix
  simp only [Nat.cast_one, Nat.cast_zero, mul_one, mul_zero, zero_div, Complex.exp_zero]
  rw [mul_comm, mul_div_assoc, div_self (one_div_ne_zero hs), mul_one]

/-- The two entries used above: the denominator is nonzero. -/
theorem IQFT_matrix_denom_ne_zero (m : ℕ) (h0 : 0 < 2 ^ m) (h1 : 1 < 2 ^ m) :
    FormalRV.SQIRPort.IQFT_matrix m ⟨0, h0⟩ ⟨1, h1⟩ ≠ 0 := by
  have hs : ((Real.sqrt ((2 : ℝ) ^ m) : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ m) := Real.sqrt_pos.mpr (by positivity)
    exact_mod_cast ne_of_gt this
  unfold FormalRV.SQIRPort.IQFT_matrix
  simp only [Nat.cast_one, Nat.cast_zero, mul_one, mul_zero, zero_div, Complex.exp_zero, mul_one]
  exact one_div_ne_zero hs

/-! ## §8. **THE HEADLINE.** -/

/-- **★★★ THE EXACT INVERSE QFT IS NOT CLIFFORD+T.**

For every `m ≥ 4` there is no exactly-Clifford+T circuit on `m` qubits whose unitary semantics
equals that of the repo's inverse QFT `(BaseUCom.QFTinv m : BaseUCom m)`.

`Core/CliffordTRotations.lean` has carried, as a *prose* comment, the claim "the QFT rotations
`R_k` for `k ≥ 4` are irrational-angle and provably NOT exactly Clifford+T".  No theorem in the
repo asserted it: the only nearby result, `BandVacuity.certifying_band_not_cliffordT`, is about
the AQFT *band parameter* `c ≤ 2` and never mentions the `IsCliffordT` predicate at all.  This is
the first statement in the repo whose conclusion is a negation of `IsCliffordT`.

Note the difference in shape from the prose: the prose is about individual rotations; this theorem
is about the WHOLE `m`-qubit inverse-QFT unitary — which is the thing that actually matters for
"does the stage live in the T-only IR".  So the `ε > 0` detour taken by every compiler in the
descent layer is FORCED, not a shortcoming of any particular compiler. -/
theorem QFTinv_not_exactly_cliffordT (m : ℕ) (hm : 4 ≤ m) :
    ¬ ∃ Q : BaseUCom m, IsCliffordT Q
        ∧ uc_eval Q = uc_eval (BaseUCom.QFTinv m : BaseUCom m) := by
  have h0 : 0 < 2 ^ m := by positivity
  have h1 : 1 < 2 ^ m := by
    calc (1 : ℕ) < 2 ^ 4 := by norm_num
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  rintro ⟨Q, hQ, hEq⟩
  refine no_cliffordT_ancilla_realization
    (d := m) (dim := m) (M := uc_eval (BaseUCom.QFTinv m : BaseUCom m))
    (i := ⟨1, h1⟩) (j := ⟨1, h1⟩) (i' := ⟨0, h0⟩) (j' := ⟨1, h1⟩) ?_ ?_ ⟨Q, id, 1, one_ne_zero,
      hQ, ?_⟩
  · rw [FormalRV.SQIRPort.QFTinv_correct m (by omega)]
    exact IQFT_matrix_denom_ne_zero m h0 h1
  · rw [FormalRV.SQIRPort.QFTinv_correct m (by omega), IQFT_matrix_entry_ratio m h0 h1]
    exact iqftRoot_notMem_cyclo8 m hm
  · intro x y; rw [hEq, one_mul]; rfl

/-- **Consumer-facing shape.**  `Descent/WholeProgram.lean`'s TODO asks for exactly this form:
any circuit whose unitary equals the `m`-qubit inverse QFT's fails to be Clifford+T.  It is the
currying of `QFTinv_not_exactly_cliffordT`; it exists because that is the shape the QPE /
whole-program layer consumes (it plugs straight into a `¬ IsCliffordT Q` obligation). -/
theorem qftinv_not_cliffordT (m : ℕ) (hm : 4 ≤ m) (Q : BaseUCom m)
    (hQ : uc_eval Q = uc_eval (BaseUCom.QFTinv m : BaseUCom m)) : ¬ IsCliffordT Q :=
  fun hc => QFTinv_not_exactly_cliffordT m hm ⟨Q, hc, hQ⟩

/-- **★★★ …AND NOT EVEN WITH ANCILLAS, AND NOT EVEN UP TO A GLOBAL PHASE.**

The strongest form: for `m ≥ 4`, no Clifford+T circuit `Q` at ANY ambient dimension `d`, viewed
through ANY computational-basis index embedding `e : Fin (2^m) → Fin (2^d)`, reproduces `c ·
(the inverse-QFT unitary)` on that block, for ANY nonzero scalar `c`. -/
theorem QFTinv_not_cliffordT_with_ancillas (m : ℕ) (hm : 4 ≤ m) (d : ℕ) :
    ¬ ∃ (Q : BaseUCom d) (e : Fin (2 ^ m) → Fin (2 ^ d)) (c : ℂ),
        c ≠ 0 ∧ IsCliffordT Q
        ∧ ∀ x y, uc_eval Q (e x) (e y) = c * uc_eval (BaseUCom.QFTinv m : BaseUCom m) x y := by
  have h0 : 0 < 2 ^ m := by positivity
  have h1 : 1 < 2 ^ m := by
    calc (1 : ℕ) < 2 ^ 4 := by norm_num
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  refine no_cliffordT_ancilla_realization
    (i := ⟨1, h1⟩) (j := ⟨1, h1⟩) (i' := ⟨0, h0⟩) (j' := ⟨1, h1⟩) ?_ ?_
  · rw [FormalRV.SQIRPort.QFTinv_correct m (by omega)]
    exact IQFT_matrix_denom_ne_zero m h0 h1
  · rw [FormalRV.SQIRPort.QFTinv_correct m (by omega), IQFT_matrix_entry_ratio m h0 h1]
    exact iqftRoot_notMem_cyclo8 m hm

/-- **NON-VACUITY, side 1.**  The smallest instance of the headline is a real statement about a
real object: at `m = 4` the inverse QFT is a concrete 4-qubit circuit and it is excluded. -/
theorem QFTinv_four_not_exactly_cliffordT :
    ¬ ∃ Q : BaseUCom 4, IsCliffordT Q
        ∧ uc_eval Q = uc_eval (BaseUCom.QFTinv 4 : BaseUCom 4) :=
  QFTinv_not_exactly_cliffordT 4 (le_refl 4)

/-- **NON-VACUITY, side 2.**  `IsCliffordT` is inhabited at every dimension — the theorem above is
not excluding an empty class.  (`T` at qubit `n`.) -/
theorem isCliffordT_T (dim n : ℕ) :
    IsCliffordT (UCom.app1 BaseUCom.U_T n : BaseUCom dim) :=
  IsCliffordT.gate1 (Or.inr (Or.inr (Or.inl rfl)))

/-- **NON-VACUITY, side 3.**  §5 is not secretly proving "no entry is ever in `ℚ(ζ₈)`": applied
to the `T` gate it says every entry of `uc_eval (T at n)` IS in `ℚ(ζ₈)` — as it must be, `T` being
a Clifford+T gate.  The obstruction of §6 is therefore genuinely selective. -/
theorem T_gate_entries_mem_cyclo8 (dim n : ℕ) :
    ∀ i j, uc_eval (UCom.app1 BaseUCom.U_T n : BaseUCom dim) i j ∈ cyclo8 :=
  entries_mem_cyclo8_of_isCliffordT (isCliffordT_T dim n)

/-! ## §9. FALSIFICATION / NEGATIVE CONTROLS.

Each positive claim above is paired with a check that the machinery does NOT fire where it
must not.  Without these, "the criterion excludes the QFT" would be indistinguishable from
"the criterion excludes everything". -/

/-- NC-1.  The degree hypothesis is genuinely *false* one step below the theorem's range:
`φ(2³) = φ(8) = 4`, so `iqftRoot_notMem_cyclo8` cannot be invoked at `m = 3`. -/
example : Nat.totient (2 ^ 3) = 4 := by decide

/-- NC-1'.  …and genuinely *true* at the first step inside the range: `φ(2⁴) = 8 > 4`. -/
example : 4 < Nat.totient (2 ^ 4) := by decide

/-- NC-2.  `cyclo8` is neither empty nor all of `ℂ`: `ζ₈` is in it, `ζ₁₆` is not.  So no
membership claim above is trivially true, and no non-membership claim is either. -/
example : zeta8 ∈ cyclo8 ∧ Complex.exp (2 * Real.pi * Complex.I / 16) ∉ cyclo8 :=
  ⟨zeta8_mem_cyclo8, zeta16_notMem_cyclo8⟩

/-- NC-3.  The obstruction is SELECTIVE: on the `T` gate — a genuine Clifford+T circuit — §5
returns "all entries in `ℚ(ζ₈)`", so `no_cliffordT_exact_realization` is inapplicable there. -/
example (dim n : ℕ) (i j : Fin (2 ^ dim)) :
    uc_eval (UCom.app1 BaseUCom.U_T n : BaseUCom dim) i j ∈ cyclo8 :=
  T_gate_entries_mem_cyclo8 dim n i j

/-- NC-4.  The headline's hypothesis is satisfiable and the conclusion is about a real object:
here it is, fully instantiated at `m = 4`. -/
example : ¬ ∃ Q : BaseUCom 4, IsCliffordT Q
    ∧ uc_eval Q = uc_eval (BaseUCom.QFTinv 4 : BaseUCom 4) :=
  QFTinv_not_exactly_cliffordT 4 (by norm_num)

#verify_clean FormalRV.Descent.ExactSynthesisImpossible.zeta8_isPrimitiveRoot
#verify_clean FormalRV.Descent.ExactSynthesisImpossible.zeta8_isIntegral
#verify_clean FormalRV.Descent.ExactSynthesisImpossible.zeta8_mem_cyclo8
#verify_clean FormalRV.Descent.ExactSynthesisImpossible.finrank_cyclo8
#verify_clean FormalRV.Descent.ExactSynthesisImpossible.primitiveRoot_notMem_cyclo8
#verify_clean FormalRV.Descent.ExactSynthesisImpossible.totient_eight_not_gt_four
#verify_clean FormalRV.Descent.ExactSynthesisImpossible.exp_pi_div_four
#verify_clean FormalRV.Descent.ExactSynthesisImpossible.exp_neg_pi_div_four
#verify_clean FormalRV.Descent.ExactSynthesisImpossible.exp_pi_div_two
#verify_clean FormalRV.Descent.ExactSynthesisImpossible.exp_neg_pi_div_two
#verify_clean FormalRV.Descent.ExactSynthesisImpossible.exp_pi_div_four_mem_cyclo8
#verify_clean FormalRV.Descent.ExactSynthesisImpossible.exp_neg_pi_div_four_mem_cyclo8
#verify_clean FormalRV.Descent.ExactSynthesisImpossible.exp_pi_div_two_mem_cyclo8
#verify_clean FormalRV.Descent.ExactSynthesisImpossible.exp_neg_pi_div_two_mem_cyclo8
#verify_clean FormalRV.Descent.ExactSynthesisImpossible.exp_pi_mem_cyclo8
#verify_clean FormalRV.Descent.ExactSynthesisImpossible.exp_zero_mem_cyclo8
#verify_clean FormalRV.Descent.ExactSynthesisImpossible.ofReal_sqrt_two_eq
#verify_clean FormalRV.Descent.ExactSynthesisImpossible.sqrt_two_mem_cyclo8
#verify_clean FormalRV.Descent.ExactSynthesisImpossible.cos_pi_div_four_mem_cyclo8
#verify_clean FormalRV.Descent.ExactSynthesisImpossible.sin_pi_div_four_mem_cyclo8
#verify_clean FormalRV.Descent.ExactSynthesisImpossible.mem_cyclo8Ring
#verify_clean FormalRV.Descent.ExactSynthesisImpossible.entriesIn_zero
#verify_clean FormalRV.Descent.ExactSynthesisImpossible.entriesIn_add
#verify_clean FormalRV.Descent.ExactSynthesisImpossible.entriesIn_mul
#verify_clean FormalRV.Descent.ExactSynthesisImpossible.entriesIn_submatrix
#verify_clean FormalRV.Descent.ExactSynthesisImpossible.entriesIn_kron
#verify_clean FormalRV.Descent.ExactSynthesisImpossible.entriesIn_Iₙ
#verify_clean FormalRV.Descent.ExactSynthesisImpossible.entriesIn_pad_u
#verify_clean FormalRV.Descent.ExactSynthesisImpossible.entriesIn_pad_ctrl
#verify_clean FormalRV.Descent.ExactSynthesisImpossible.entriesIn_of_two_by_two
#verify_clean FormalRV.Descent.ExactSynthesisImpossible.entriesIn_rotation
#verify_clean FormalRV.Descent.ExactSynthesisImpossible.entriesIn_rotation_diag
#verify_clean FormalRV.Descent.ExactSynthesisImpossible.entriesIn_rotation_H
#verify_clean FormalRV.Descent.ExactSynthesisImpossible.entries_mem_cyclo8_of_isCliffordT
#verify_clean FormalRV.Descent.ExactSynthesisImpossible.no_cliffordT_ancilla_realization
#verify_clean FormalRV.Descent.ExactSynthesisImpossible.no_cliffordT_exact_realization
#verify_clean FormalRV.Descent.ExactSynthesisImpossible.iqftRoot_notMem_cyclo8
#verify_clean FormalRV.Descent.ExactSynthesisImpossible.zeta16_notMem_cyclo8
#verify_clean FormalRV.Descent.ExactSynthesisImpossible.IQFT_matrix_entry_ratio
#verify_clean FormalRV.Descent.ExactSynthesisImpossible.IQFT_matrix_denom_ne_zero
#verify_clean FormalRV.Descent.ExactSynthesisImpossible.QFTinv_not_exactly_cliffordT
#verify_clean FormalRV.Descent.ExactSynthesisImpossible.qftinv_not_cliffordT
#verify_clean FormalRV.Descent.ExactSynthesisImpossible.QFTinv_not_cliffordT_with_ancillas
#verify_clean FormalRV.Descent.ExactSynthesisImpossible.QFTinv_four_not_exactly_cliffordT
#verify_clean FormalRV.Descent.ExactSynthesisImpossible.isCliffordT_T
#verify_clean FormalRV.Descent.ExactSynthesisImpossible.T_gate_entries_mem_cyclo8

end FormalRV.Descent.ExactSynthesisImpossible
