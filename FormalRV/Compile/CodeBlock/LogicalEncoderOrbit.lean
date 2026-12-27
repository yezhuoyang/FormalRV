import FormalRV.Compile.CodeBlock.LogicalEncoderCandidate

/-!
# Exact finite logical-X orbits

This module defines exact finite logical-X orbits (`run`, over the Gaussian integers `GI`) and proves their
norm and eigenvalue laws (`run_inner`, `run_eigen`, `selected_sign`), with the exact logical operators
`xExact` and `zExact` (`x_unitary`, `z_hermitian`, `zx_sign`). The executable sparse column construction is
identified with the same orbit (`sparse_fold`, `column_run`, `column_inner`); signs are Gaussian integers.
-/

namespace FormalRV.Compile.LogicalEncoderOrbit

open FormalRV.QParamQEC.Syntax CodeInterpretation SignedPauliMatrix ExactCodeEncoder
open FastEncodingCompleteness LogicalEncoderSearch DeclaredLogicalMatrices
open scoped Matrix BigOperators

abbrev GI := GaussianInt

def run {P I : Type*} [Fintype P] (x : I → Matrix P P GI) (chosen : I → Bool) :
    List I → (P → GI) → (P → GI)
  | [], v => v
  | i :: is, v => run x chosen is (if chosen i then x i *ᵥ v else v)

def inner {P : Type*} [Fintype P] (u v : P → GI) : GI := star u ⬝ᵥ v

theorem inner_action {P : Type*} [Fintype P] [DecidableEq P]
    (A : Matrix P P GI) (ha : A.conjTranspose * A = 1) (u v : P → GI) :
    inner (A *ᵥ u) (A *ᵥ v) = inner u v := by
  rw [inner, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    ha, Matrix.vecMul_one]
  rfl

theorem run_inner {P I : Type*} [Fintype P] [DecidableEq P]
    (x : I → Matrix P P GI) (chosen : I → Bool)
    (hx : ∀ i, (x i).conjTranspose * x i = 1) (is : List I) (u v : P → GI) :
    inner (run x chosen is u) (run x chosen is v) = inner u v := by
  induction is generalizing u v with
  | nil => rfl
  | cons i is ih =>
      simp only [run, ih]
      split
      · exact inner_action (x i) (hx i) u v
      · rfl

theorem run_eigen {P I : Type*} [Fintype P]
    (A : Matrix P P GI) (x : I → Matrix P P GI) (chosen : I → Bool) (sign : I → GI)
    (hc : ∀ i, A * x i = sign i • (x i * A))
    (is : List I) (v : P → GI) (s : GI) (hv : A *ᵥ v = s • v) :
    A *ᵥ run x chosen is v =
      ((is.map (fun i ↦ if chosen i then sign i else 1)).prod * s) • run x chosen is v := by
  induction is generalizing v s with
  | nil => simpa [run] using! hv
  | cons i is ih =>
      simp only [run, List.map_cons, List.prod_cons]
      by_cases hb : chosen i = true
      · simp only [hb, ite_true]
        have hh : A *ᵥ (x i *ᵥ v) = (sign i * s) • (x i *ᵥ v) := by
          rw [Matrix.mulVec_mulVec, hc, Matrix.smul_mulVec,
            ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, smul_smul]
        rw [ih _ _ hh]
        congr 1
        ring
      · simpa [hb] using! ih v s hv

theorem selected_sign {I : Type*} [DecidableEq I] (i : I) (c : GI)
    (is : List I) (hn : is.Nodup) :
    (is.map (fun j ↦ if i = j then c else 1)).prod = if i ∈ is then c else 1 := by
  induction is with
  | nil => simp
  | cons j is ih =>
      by_cases hij : i = j
      · subst j
        simp [(List.nodup_cons.mp hn).1, ih (List.nodup_cons.mp hn).2]
      · simp [hij, ih (List.nodup_cons.mp hn).2]

def xExact (code : CodeBlock) (hc : checkCode code = true) (i : Fin code.k) :=
  exactSigned code.n (xWord code hc i)

def zExact (code : CodeBlock) (hc : checkCode code = true) (i : Fin code.k) :=
  exactSigned code.n (zWord code hc i)

theorem x_unitary (code : CodeBlock) (hc : checkCode code = true) (i : Fin code.k) :
    (xExact code hc i).conjTranspose * xExact code hc i = 1 := by
  apply Matrix.map_injective GaussianInt.toComplex_injective
  dsimp only
  rw [Matrix.map_mul, ExecutionEncoding.map_adjoint, xExact, exactSigned_correct]
  rw [signedMatrix_hermitian code.n (xWord code hc i) (denseOper_real _ _)]
  change X code hc i * X code hc i = _
  rw [x_involution code hc i]
  simp

theorem z_hermitian (code : CodeBlock) (hc : checkCode code = true) (i : Fin code.k) :
    (zExact code hc i).conjTranspose = zExact code hc i := by
  apply Matrix.map_injective GaussianInt.toComplex_injective
  dsimp only
  rw [ExecutionEncoding.map_adjoint, zExact, exactSigned_correct]
  exact signedMatrix_hermitian _ _ (denseOper_real _ _)

theorem zx_sign (code : CodeBlock) (hc : checkCode code = true) (i j : Fin code.k) :
    zExact code hc i * xExact code hc j =
      (if i = j then (-1 : GI) else 1) • (xExact code hc j * zExact code hc i) := by
  apply Matrix.map_injective GaussianInt.toComplex_injective
  dsimp only
  by_cases hij : i = j
  · subst j
    have hneg (A : Matrix (Fin (2 ^ code.n)) (Fin (2 ^ code.n)) GI) :
        (-A).map GaussianInt.toComplex = -(A.map GaussianInt.toComplex) := by
      ext a b
      simp
    simp only [ite_true, neg_one_smul, hneg, Matrix.map_mul, zExact, xExact,
      exactSigned_correct]
    change Z code hc i * X code hc i = -(X code hc i * Z code hc i)
    rw [xz_same]
    ext a b
    simp
  · simp only [ite_eq_right hij, one_smul, Matrix.map_mul, zExact, xExact, exactSigned_correct]
    exact (xz_distinct code hc j i (Ne.symm hij)).symm

private theorem sparse_fold (n : Nat) (xs : List (CodeOper × Nat)) (bits : Nat)
    (v : Sparse (Fin (2 ^ n))) :
    values (xs.foldl (fun previous e ↦
      if bits.testBit e.2 then action n (denseOper n e.1) previous else previous) v) =
      run (fun e ↦ exactSigned n (denseOper n e.1)) (fun e ↦ bits.testBit e.2) xs (values v) := by
  induction xs generalizing v with
  | nil => rfl
  | cons e xs ih =>
      simp only [List.foldl_cons, run]
      by_cases hb : bits.testBit e.2 = true
      · simp only [hb, ite_true, ih, values_action]
      · simp [hb, ih]

private theorem run_map {P I J : Type*} [Fintype P] (f : I → J)
    (x : J → Matrix P P GI) (b : J → Bool) (is : List I) (v : P → GI) :
    run x b (is.map f) v = run (x ∘ f) (b ∘ f) is v := by
  induction is generalizing v with
  | nil => rfl
  | cons i is ih => simpa only [List.map_cons, run] using! ih _

theorem column_run (code : CodeBlock) (hc : checkCode code = true)
    (seed : Fin (2 ^ code.n)) (j : Fin (2 ^ code.k)) :
    values (column code seed j) =
      run (xExact code hc) (fun i ↦ j.val.testBit i.val) (List.finRange code.k)
        (values (zeroColumn code seed)) := by
  let row := fun i : Fin code.k ↦
    (getElem code.logX i.val (by have := (checkCode_basis code hc).1; omega), i.val)
  have he : code.logX.zipIdx = (List.finRange code.k).map row := by
    apply List.ext_getElem
    · simpa using! (checkCode_basis code hc).1
    · intro i hi hj
      simp [row]
  rw [column, sparse_fold, he, run_map]
  rfl

theorem column_inner (code : CodeBlock) (hc : checkCode code = true)
    (seed : Fin (2 ^ code.n)) (j : Fin (2 ^ code.k)) :
    inner (values (column code seed j)) (values (column code seed j)) =
      inner (values (zeroColumn code seed)) (values (zeroColumn code seed)) := by
  rw [column_run code hc, run_inner _ _ (x_unitary code hc)]

#verify_clean inner_action
#verify_clean run_inner
#verify_clean run_eigen
#verify_clean selected_sign
#verify_clean x_unitary
#verify_clean z_hermitian
#verify_clean zx_sign
#verify_clean column_run
#verify_clean column_inner

end FormalRV.Compile.LogicalEncoderOrbit
