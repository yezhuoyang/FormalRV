import FormalRV.QParamSpec.Basis.Rail

/-!
# An ascending loop as a product of its cells

This module states, over an arbitrary cell, the recursion of the left-nested fold that every
`for 0 ≤ i < n` lowers to (`ascCom`, `ascMat`). `c_eval_ascCom` shows that the fold of conjugations
conjugates by the product of the matrices, and `ascMat_on_basis` that when every cell is diagonal on a
basis assignment the fold multiplies it by the product of the scalars. It also gives the lowering
(`toBaseCom_unrollAsc_asc`) and `c_eval_hRepeat`, by which `n` Hadamards on one wire act as `I` or `H`
according to the parity of `n`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.BasisAsc

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail
open FormalRV.Framework.BaseCom (c_eval c_eval_embedU)

/-! ## §1 The fold, as a recursion -/

/-- `cell 0 ; cell 1 ; … ; cell (m-1)`, left-nested exactly as `toBaseCom` builds it. -/
noncomputable def ascCom (dim : Nat) (cell : Nat → BaseCom dim) : Nat → BaseCom dim
  | 0     => Com.cskip
  | k + 1 => Com.useq (ascCom dim cell k) (cell k)

/-- …and the matrix it conjugates by.  The NEW factor is on the LEFT: `useq a b` runs `a` first,
    so `b`'s matrix multiplies last. -/
noncomputable def ascMat (dim : Nat) (M : Nat → Square dim) : Nat → Square dim
  | 0     => 1
  | k + 1 => M k * ascMat dim M k

theorem ascCom_zero (dim : Nat) (cell : Nat → BaseCom dim) : ascCom dim cell 0 = Com.cskip := rfl

theorem ascCom_succ (dim : Nat) (cell : Nat → BaseCom dim) (k : Nat) :
    ascCom dim cell (k + 1) = Com.useq (ascCom dim cell k) (cell k) := rfl

theorem ascMat_zero (dim : Nat) (M : Nat → Square dim) : ascMat dim M 0 = 1 := rfl

theorem ascMat_succ (dim : Nat) (M : Nat → Square dim) (k : Nat) :
    ascMat dim M (k + 1) = M k * ascMat dim M k := rfl

/-! ## §2 The channel identity -/

/-- **A FOLD OF CONJUGATIONS CONJUGATES BY THE FOLD.** -/
theorem c_eval_ascCom (dim : Nat) (cell : Nat → BaseCom dim) (M : Nat → Square dim)
    (hcell : ∀ (k : Nat) (ρ : DensityMat dim), c_eval (cell k) ρ = M k * ρ * (M k).conjTranspose) :
    ∀ (m : Nat) (ρ : DensityMat dim),
      c_eval (ascCom dim cell m) ρ = ascMat dim M m * ρ * (ascMat dim M m).conjTranspose := by
  intro m
  induction m with
  | zero =>
      intro ρ
      show ρ = (1 : Square dim) * ρ * (1 : Square dim).conjTranspose
      rw [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul]
  | succ k ih =>
      intro ρ
      show c_eval (cell k) (c_eval (ascCom dim cell k) ρ) = _
      rw [hcell k, ih ρ, ascMat_succ, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]

/-! ## §3 The basis action -/

/-- **A DIAGONAL FOLD IS THE PRODUCT OF ITS SCALARS.**

The hypothesis is BOUNDED (`k < m`) for the reason every loop rule in this tree is: a cell family
is only constrained where the loop actually runs it, and an unbounded version is unmeetable by a
`.prog` whose wire-fit `requires` is itself bounded. -/
theorem ascMat_on_basis (dim : Nat) (M : Nat → Square dim) (φ : Nat → ℂ) (f : BasisFn) :
    ∀ m : Nat, (∀ k, k < m → M k * f_to_vec dim f = φ k • f_to_vec dim f) →
      ascMat dim M m * f_to_vec dim f
        = (∏ k ∈ Finset.range m, φ k) • f_to_vec dim f := by
  intro m
  induction m with
  | zero =>
      intro _
      rw [ascMat_zero, Matrix.one_mul, Finset.prod_range_zero, one_smul]
  | succ k ih =>
      intro hM
      rw [ascMat_succ, Matrix.mul_assoc, ih (fun i hi => hM i (by omega)), Matrix.mul_smul,
        hM k (by omega), smul_smul, Finset.prod_range_succ, mul_comm]

/-! ## §4 The lowering -/

theorem ascCom_eq_foldl (dim : Nat) (cell : Nat → BaseCom dim) :
    ∀ m, ascCom dim cell m
      = (List.range m).foldl (fun acc k => Com.useq acc (cell k)) Com.cskip := by
  intro m
  induction m with
  | zero => rfl
  | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih]
      rfl

/-- **AN ASCENDING `Circ` LOOP LOWERS TO `ascCom`** — the cell's own lowering is the only
thing that names what the loop does. -/
theorem toBaseCom_unrollAsc_asc {dim : Nat} (aenv : ArrEnv) (venv : List (String × Nat))
    (off : Nat) (g : Nat → Circ) (cell : Nat → BaseCom dim)
    (hg : ∀ k, (g k).toBaseCom aenv dim venv off = some (cell k)) :
    ∀ n, (FormalRV.QParam.unrollAsc g n).toBaseCom aenv dim venv off
        = some (ascCom dim cell n) := by
  intro n
  rw [toBaseCom_unrollAsc aenv dim venv off g cell hg n, ascCom_eq_foldl]

/-! ## §4b An involution repeated — `H^n` is `I` or `H`

`primer`'s `hLayerCollapsed` applies `H` to ONE wire `n` times, and its `ensures` is a Σ whose
coefficients (`hIter`) are exactly that parity case split. The content is `H² = I` and nothing
else, so it is stated over an arbitrary involution and the `H` instance is a corollary. -/

/-- **A CONSTANT PRODUCT OF AN INVOLUTION COLLAPSES BY PARITY.** -/
theorem ascMat_const_involutive (dim : Nat) (M : Square dim) (hM : M * M = 1) :
    ∀ n, ascMat dim (fun _ => M) n = if n % 2 = 0 then 1 else M := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [ascMat_succ, ih]
      by_cases hk : k % 2 = 0
      · rw [ite_eq_left hk, Matrix.mul_one, ite_eq_right (by omega)]
      · rw [ite_eq_right hk, hM, ite_eq_left (by omega)]

/-- **`n` `H`s ON ONE WIRE, AS A CONJUGATION.**  The form `specTriple_of_conjugation`
    consumes: `I` at even `n`, `H` at odd `n`. -/
theorem c_eval_hRepeat (dim q : Nat) (hq : q < dim) (n : Nat) (ρ : DensityMat dim) :
    c_eval ((List.range n).foldl
        (fun acc _ => Com.useq acc (Com.embedU (BaseUCom.H q))) Com.cskip) ρ
      = (if n % 2 = 0 then 1 else uc_eval (BaseUCom.H q : BaseUCom dim)) * ρ
        * (if n % 2 = 0 then 1 else uc_eval (BaseUCom.H q : BaseUCom dim)).conjTranspose := by
  have hfold := ascCom_eq_foldl dim (fun _ => Com.embedU (BaseUCom.H q : BaseUCom dim)) n
  rw [← hfold, c_eval_ascCom dim _ (fun _ => uc_eval (BaseUCom.H q : BaseUCom dim))
      (fun _ _ => rfl) n ρ, ascMat_const_involutive dim _ (uc_eval_H_involutive dim q hq) n]

/-! ## §5 Anti-vacuity -/

/-- §3 IS NOT VACUOUS, AND NOT AT A TRIVIAL SCALAR: two `Z`s on wire `0` over `|1⟩` multiply to
`(-1)*(-1) = 1`, and the rule computes that product rather than assuming it. -/
theorem ascMat_on_basis_is_satisfiable (dim : Nat) (hd : 0 < dim) :
    ascMat dim (fun _ => uc_eval (BaseUCom.Z 0 : BaseUCom dim)) 2
        * f_to_vec dim (fun w => decide (w = 0))
      = (1 : ℂ) • f_to_vec dim (fun w => decide (w = 0)) := by
  have hz : ∀ k : Nat, k < 2 →
      uc_eval (BaseUCom.Z 0 : BaseUCom dim) * f_to_vec dim (fun w => decide (w = 0))
        = (-1 : ℂ) • f_to_vec dim (fun w => decide (w = 0)) := by
    intro _ _
    rw [f_to_vec_Z_uc_eval dim 0 hd _]
    simp
  rw [ascMat_on_basis dim _ (fun _ => (-1 : ℂ)) _ 2 hz]
  norm_num

end FormalRV.QParamSpec.BasisAsc
