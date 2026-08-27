/-
  FormalRV.QParamSpec.Corpus.AscProductBasis — ★★★★★ **AN ASCENDING `for` LOOP IS A PRODUCT, AND
  THE PRODUCT IS THE ONLY THING A ROW SHOULD HAVE TO NAME.**

  Every `for 0 ≤ i < n:` in the corpus lowers to the same left-nested `Com.useq` fold
  (`Rail.toBaseCom_unrollAsc`).  `PhaseBandBasis.rzCom` re-derives the channel identity and the
  basis action for ONE cell shape (`Rz`); `CZBasis`'s masked grid needs them for another, and a
  grid needs them TWICE — the outer loop's cell is itself a whole inner loop.

  ★ So the recursion is stated once here, over an ARBITRARY cell, with two facts:
    - `c_eval_ascCom`   — a fold of conjugations conjugates by the fold of the matrices;
    - `ascMat_on_basis` — if every cell is DIAGONAL on one basis assignment, the fold is that
                          assignment times the PRODUCT of the cells' scalars.

  ⚠ `ascMat_on_basis` is about ONE `f`, not about all of them.  That is exactly right for a phase
  layer (which never moves the assignment) and exactly wrong for anything that writes a wire — a
  row whose cells permute basis states must NOT reach for this.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.Corpus.Rail

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.CorpusAsc

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.CorpusRail
open FormalRV.Framework.BaseCom (c_eval c_eval_embedU)

/-! ## §1 THE FOLD, AS A RECURSION -/

/-- `cell 0 ; cell 1 ; … ; cell (m-1)`, left-nested exactly as `toBaseCom` builds it. -/
noncomputable def ascCom (dim : Nat) (cell : Nat → BaseCom dim) : Nat → BaseCom dim
  | 0     => Com.cskip
  | k + 1 => Com.useq (ascCom dim cell k) (cell k)

/-- …and the matrix it conjugates by.  ⚠ The NEW factor is on the LEFT: `useq a b` runs `a` first,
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

/-! ## §2 THE CHANNEL IDENTITY -/

/-- ★★★★★ **A FOLD OF CONJUGATIONS CONJUGATES BY THE FOLD.** -/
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

/-! ## §3 THE BASIS ACTION -/

/-- ★★★★★★ **A DIAGONAL FOLD IS THE PRODUCT OF ITS SCALARS.**

⚠ The hypothesis is BOUNDED (`k < m`) for the reason every loop rule in this tree is: a cell family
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

/-! ## §4 THE LOWERING -/

theorem ascCom_eq_foldl (dim : Nat) (cell : Nat → BaseCom dim) :
    ∀ m, ascCom dim cell m
      = (List.range m).foldl (fun acc k => Com.useq acc (cell k)) Com.cskip := by
  intro m
  induction m with
  | zero => rfl
  | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih]
      rfl

/-- ★★★★★ **AN ASCENDING `Circ` LOOP LOWERS TO `ascCom`** — the cell's own lowering is the only
thing that names what the loop does. -/
theorem toBaseCom_unrollAsc_asc {dim : Nat} (aenv : ArrEnv) (venv : List (String × Nat))
    (off : Nat) (g : Nat → Circ) (cell : Nat → BaseCom dim)
    (hg : ∀ k, (g k).toBaseCom aenv dim venv off = some (cell k)) :
    ∀ n, (FormalRV.QParam.unrollAsc g n).toBaseCom aenv dim venv off
        = some (ascCom dim cell n) := by
  intro n
  rw [toBaseCom_unrollAsc aenv dim venv off g cell hg n, ascCom_eq_foldl]

/-! ## §5 ⚠ ANTI-VACUITY -/

/-- ⚠⚠ §3 IS NOT VACUOUS, AND NOT AT A TRIVIAL SCALAR: two `Z`s on wire `0` over `|1⟩` multiply to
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

end FormalRV.QParamSpec.CorpusAsc
