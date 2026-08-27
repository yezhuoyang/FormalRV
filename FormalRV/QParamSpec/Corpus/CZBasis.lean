/-
  FormalRV.QParamSpec.Corpus.CZBasis — ★★★★★ **`CZ` ON A BASIS STATE IS THE SIGN `(-1)^(a∧b)`.**

  ⚠ `Circ.CZ a b` is `.ctrl a (.Rz b 0)`, and `GateLangLower` emits it as a FIVE-GATE term —
  `Rz(-π/2) a ; CNOT a b ; Rz(π/2) b ; CNOT a b ; Rz(-π/2) b` — because `Gate` has no `CZ` and the
  frozen program layer cannot import the controlled-phase theory.  So a row that wants the sign has
  to compose the five, and this is that composition, once.

  ★ THE MIDDLE `CNOT` PAIR RESTORES THE TARGET: `b ↦ b ⊕ a ↦ b`.  So the map on bit values is the
  IDENTITY and everything the gadget does is in the scalar — which is why a `CZ` layer is a phase
  row and not a basis row.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.Corpus.AscProductBasis

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.CorpusCZ

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.CorpusRail
open FormalRV.QParamSpec.CorpusAsc
open FormalRV.Framework.BaseCom (c_eval c_eval_embedU)

/-- the five-gate term `Circ.CZ` lowers to, at `k = 0` (so `lam = -π`). -/
noncomputable def czUCom (dim a b : Nat) : BaseUCom dim :=
  UCom.seq (BaseUCom.Rz (-(Real.pi) / 2) a)
    (UCom.seq (BaseUCom.CNOT a b)
      (UCom.seq (BaseUCom.Rz (-(-(Real.pi) / 2)) b)
        (UCom.seq (BaseUCom.CNOT a b)
          (BaseUCom.Rz (-(Real.pi) / 2) b))))

theorem exp_neg_half_pi : Complex.exp (((-(Real.pi) / 2 : ℝ) : ℂ) * Complex.I) = -Complex.I := by
  rw [show (((-(Real.pi) / 2 : ℝ) : ℂ)) = -((Real.pi : ℂ) / 2) by push_cast; ring,
    neg_mul, Complex.exp_neg, Complex.exp_mul_I]
  rw [show ((Real.pi : ℂ) / 2) = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  push_cast
  rw [zero_add, one_mul]
  simp [Complex.inv_I]

theorem exp_half_pi : Complex.exp (((-(-(Real.pi) / 2) : ℝ) : ℂ) * Complex.I) = Complex.I := by
  rw [show (((-(-(Real.pi) / 2) : ℝ) : ℂ)) = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  push_cast
  rw [zero_add, one_mul]

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **THE SIGN.**  ⚠ Read the five factors in order: the first `Rz` sees `a`, the middle
`Rz` sees `a ⊕ b` (the first `CNOT` put it there), the last sees `b` again (the second `CNOT` put
it back).  `(-i)^a · i^(a⊕b) · (-i)^b` is `-1` exactly when both bits are set. -/
theorem f_to_vec_cz (dim a b : Nat) (ha : a < dim) (hb : b < dim) (hne : a ≠ b) (f : BasisFn) :
    uc_eval (czUCom dim a b) * f_to_vec dim f
      = (if f a && f b then (-1 : ℂ) else 1) • f_to_vec dim f := by
  have hfa : update f b (xor (f b) (f a)) a = f a := update_neq _ _ _ _ hne
  have hupd : update (update f b (xor (f b) (f a))) b
      (xor (update f b (xor (f b) (f a)) b) (update f b (xor (f b) (f a)) a)) = f := by
    rw [update_eq, hfa]
    funext w
    by_cases hw : w = b
    · rw [hw, update_eq]
      cases f b <;> cases f a <;> simp
    · rw [update_neq _ _ _ _ hw, update_neq _ _ _ _ hw]
  -- ⚠ `uc_eval (seq c₁ c₂) = uc_eval c₂ * uc_eval c₁`, so the five factors come out LEFT-
  --   associated; the lemmas below want them applied to the vector one at a time.
  have hE : uc_eval (czUCom dim a b) * f_to_vec dim f
      = uc_eval (BaseUCom.Rz (-(Real.pi) / 2) b : BaseUCom dim)
        * (uc_eval (BaseUCom.CNOT a b : BaseUCom dim)
          * (uc_eval (BaseUCom.Rz (-(-(Real.pi) / 2)) b : BaseUCom dim)
            * (uc_eval (BaseUCom.CNOT a b : BaseUCom dim)
              * (uc_eval (BaseUCom.Rz (-(Real.pi) / 2) a : BaseUCom dim)
                * f_to_vec dim f)))) := by
    show ((((_ * _) * _) * _) * _) * f_to_vec dim f = _
    simp only [Matrix.mul_assoc]
  -- ★ one gate at a time; `simp only [Matrix.mul_smul]` floats each scalar clear of the
  --   matrices still to its left, so the next lemma sees a bare `M * f_to_vec _`.
  rw [hE, f_to_vec_Rz_uc_eval dim a ha _ f]
  simp only [Matrix.mul_smul]
  rw [FormalRV.Framework.f_to_vec_CNOT_proved dim a b f ha hb hne,
    f_to_vec_Rz_uc_eval dim b hb _ _]
  simp only [Matrix.mul_smul]
  rw [FormalRV.Framework.f_to_vec_CNOT_proved dim a b _ ha hb hne, hupd,
    f_to_vec_Rz_uc_eval dim b hb _ f]
  simp only [smul_smul]
  rw [exp_neg_half_pi, exp_half_pi, update_eq]
  cases hfa' : f a <;> cases hfb' : f b <;>
    simp [Complex.I_mul_I, Complex.ext_iff]

/-! ## §2 THE MASKED CELL — a `CZ` that is PRESENT ONLY IF a classical table bit is set

⚠ The mask is resolved at ELABORATION time (`Circ.ite` on a `GPred`, `Elab.elab_ite`), so the
absent case is a genuinely empty `Com.cskip` and not a controlled anything.  That is what keeps the
gadget UNITARY and so keeps its headline sign provable at all. -/

noncomputable def czCom (dim a b : Nat) : BaseCom dim := Com.embedU (czUCom dim a b)

noncomputable def czCell (dim : Nat) (m : Bool) (a b : Nat) : BaseCom dim :=
  if m then czCom dim a b else Com.cskip

noncomputable def czCellMat (dim : Nat) (m : Bool) (a b : Nat) : Square dim :=
  if m then uc_eval (czUCom dim a b) else 1

theorem c_eval_czCell (dim : Nat) (m : Bool) (a b : Nat) (ρ : DensityMat dim) :
    c_eval (czCell dim m a b) ρ
      = czCellMat dim m a b * ρ * (czCellMat dim m a b).conjTranspose := by
  cases m with
  | true =>
      show c_eval (Com.embedU (czUCom dim a b)) ρ = _
      rw [c_eval_embedU]
      rfl
  | false =>
      show ρ = (1 : Square dim) * ρ * (1 : Square dim).conjTranspose
      rw [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul]

theorem czCellMat_on_basis (dim : Nat) (m : Bool) (a b : Nat)
    (ha : a < dim) (hb : b < dim) (hne : a ≠ b) (f : BasisFn) :
    czCellMat dim m a b * f_to_vec dim f
      = (if m && f a && f b then (-1 : ℂ) else 1) • f_to_vec dim f := by
  cases m with
  | true =>
      show uc_eval (czUCom dim a b) * f_to_vec dim f = _
      rw [f_to_vec_cz dim a b ha hb hne f, Bool.true_and]
  | false =>
      rw [show czCellMat dim false a b = (1 : Square dim) from rfl, Matrix.one_mul,
        Bool.false_and, Bool.false_and, if_neg (by simp), one_smul]

/-! ## §2b THE LOWERING OF ONE `CZ`

⚠ `Circ.CZ a b` is stored as `.ctrl a (.Rz b 0)`, so this is the shape that ACTUALLY appears after
elaboration; nothing in the corpus ever sees a `CZ` constructor. -/

theorem toBaseCom_cz (dim a b : Nat) (aenv : ArrEnv) (venv : VarEnv) :
    (Circ.ctrl (GExpr.lit a) (Circ.Rz (GExpr.lit b) (GExpr.lit 0))).toBaseCom aenv dim venv 0
      = some (czCom dim a b) := by
  have hang : -(Real.pi / (2 : Real) ^ (0 : Nat)) / 2 = -(Real.pi) / 2 := by norm_num
  show some (Com.embedU
      (UCom.seq (BaseUCom.Rz (-(Real.pi / (2 : Real) ^ (0 : Nat)) / 2) (0 + a))
        (UCom.seq (BaseUCom.CNOT (0 + a) (0 + b))
          (UCom.seq (BaseUCom.Rz (-(-(Real.pi / (2 : Real) ^ (0 : Nat)) / 2)) (0 + b))
            (UCom.seq (BaseUCom.CNOT (0 + a) (0 + b))
              (BaseUCom.Rz (-(Real.pi / (2 : Real) ^ (0 : Nat)) / 2) (0 + b)))))))
    = _
  rw [hang, czCom, czUCom, Nat.zero_add, Nat.zero_add]

/-- ...and the masked cell, on both branches. -/
theorem toBaseCom_czCell (dim : Nat) (m : Bool) (a b : Nat) (aenv : ArrEnv) (venv : VarEnv) :
    (if m then Circ.ctrl (GExpr.lit a) (Circ.Rz (GExpr.lit b) (GExpr.lit 0))
      else Circ.skip).toBaseCom aenv dim venv 0
      = some (czCell dim m a b) := by
  cases m with
  | true => exact toBaseCom_cz dim a b aenv venv
  | false => rfl

/-! ## §3 THE SIGN BOOKKEEPING -/

/-- ★ a product of `±1`s is `(-1)` to the COUNT of the minus signs. -/
theorem prod_ite_neg_one (P : Nat → Bool) : ∀ n : Nat,
    (∏ k ∈ Finset.range n, (if P k then (-1 : ℂ) else 1))
      = (-1 : ℂ) ^ (∑ k ∈ Finset.range n, (if P k then 1 else 0 : Nat)) := by
  intro n
  induction n with
  | zero => simp
  | succ m ih =>
      rw [Finset.prod_range_succ, ih, Finset.sum_range_succ, pow_add]
      cases P m <;> simp

/-- ★ …and a product of signs is the sign of the SUM of the exponents. -/
theorem prod_pow_neg_one (a : Nat → Nat) : ∀ n : Nat,
    (∏ k ∈ Finset.range n, ((-1 : ℂ) ^ a k))
      = (-1 : ℂ) ^ (∑ k ∈ Finset.range n, a k) := by
  intro n
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.prod_range_succ, ih, Finset.sum_range_succ, pow_add]

/-! ## §4 THE GRID — `for mL: for mH: if mask: CZ(lo mL, hi mH)`

★ TWO LOOPS, ONE RULE.  Both levels are `CorpusAsc.ascCom`; the outer loop's cell IS an inner
loop, which is why the recursion had to be stated over an arbitrary cell rather than over `CZ`. -/

noncomputable def czRowCom (dim : Nat) (msk : Nat → Bool) (a : Nat) (hi : Nat → Nat)
    (nH : Nat) : BaseCom dim :=
  ascCom dim (fun j => czCell dim (msk j) a (hi j)) nH

noncomputable def czRowMat (dim : Nat) (msk : Nat → Bool) (a : Nat) (hi : Nat → Nat)
    (nH : Nat) : Square dim :=
  ascMat dim (fun j => czCellMat dim (msk j) a (hi j)) nH

noncomputable def czGridCom (dim : Nat) (msk : Nat → Nat → Bool) (lo hi : Nat → Nat)
    (nL nH : Nat) : BaseCom dim :=
  ascCom dim (fun i => czRowCom dim (msk i) (lo i) hi nH) nL

noncomputable def czGridMat (dim : Nat) (msk : Nat → Nat → Bool) (lo hi : Nat → Nat)
    (nL nH : Nat) : Square dim :=
  ascMat dim (fun i => czRowMat dim (msk i) (lo i) hi nH) nL

theorem c_eval_czRowCom (dim : Nat) (msk : Nat → Bool) (a : Nat) (hi : Nat → Nat) (nH : Nat)
    (ρ : DensityMat dim) :
    c_eval (czRowCom dim msk a hi nH) ρ
      = czRowMat dim msk a hi nH * ρ * (czRowMat dim msk a hi nH).conjTranspose :=
  c_eval_ascCom dim _ _ (fun j => c_eval_czCell dim (msk j) a (hi j)) nH ρ

theorem c_eval_czGridCom (dim : Nat) (msk : Nat → Nat → Bool) (lo hi : Nat → Nat)
    (nL nH : Nat) (ρ : DensityMat dim) :
    c_eval (czGridCom dim msk lo hi nL nH) ρ
      = czGridMat dim msk lo hi nL nH * ρ * (czGridMat dim msk lo hi nL nH).conjTranspose :=
  c_eval_ascCom dim _ _ (fun i => c_eval_czRowCom dim (msk i) (lo i) hi nH) nL ρ

theorem czRowMat_on_basis (dim : Nat) (msk : Nat → Bool) (a : Nat) (hi : Nat → Nat) (nH : Nat)
    (ha : a < dim) (hhi : ∀ j, j < nH → hi j < dim) (hne : ∀ j, j < nH → a ≠ hi j)
    (f : BasisFn) :
    czRowMat dim msk a hi nH * f_to_vec dim f
      = (-1 : ℂ) ^ (∑ j ∈ Finset.range nH, (if msk j && f a && f (hi j) then 1 else 0 : Nat))
          • f_to_vec dim f := by
  rw [czRowMat, ascMat_on_basis dim _ (fun j => if msk j && f a && f (hi j) then (-1 : ℂ) else 1)
      f nH (fun j hj => czCellMat_on_basis dim (msk j) a (hi j) ha (hhi j hj) (hne j hj) f),
    prod_ite_neg_one]

/-- ★★★★★★ **THE GRID'S SIGN.**  Every cell is diagonal on `f`, so nothing moves and the whole
    layer is `(-1)` to the number of `(mL, mH)` at which the mask AND both wires are set. -/
theorem czGridMat_on_basis (dim : Nat) (msk : Nat → Nat → Bool) (lo hi : Nat → Nat)
    (nL nH : Nat)
    (hlo : ∀ i, i < nL → lo i < dim) (hhi : ∀ j, j < nH → hi j < dim)
    (hne : ∀ i, i < nL → ∀ j, j < nH → lo i ≠ hi j) (f : BasisFn) :
    czGridMat dim msk lo hi nL nH * f_to_vec dim f
      = (-1 : ℂ) ^ (∑ i ∈ Finset.range nL, ∑ j ∈ Finset.range nH,
            (if msk i j && f (lo i) && f (hi j) then 1 else 0 : Nat)) • f_to_vec dim f := by
  rw [czGridMat, ascMat_on_basis dim _
      (fun i => (-1 : ℂ) ^ (∑ j ∈ Finset.range nH,
        (if msk i j && f (lo i) && f (hi j) then 1 else 0 : Nat))) f nL
      (fun i hi' => czRowMat_on_basis dim (msk i) (lo i) hi nH (hlo i hi') hhi
        (fun j hj => hne i hi' j hj) f),
    prod_pow_neg_one]

/-! ## §5 ⚠ ANTI-VACUITY — THE GRID REALLY FLIPS A SIGN

⚠ A `(-1)^…` layer whose exponent is always even would satisfy every statement above while doing
nothing.  At a `1×1` grid with the mask set and both wires `1`, the exponent is `1`. -/
theorem czGridMat_on_basis_is_satisfiable (dim : Nat) (h1 : 1 < dim) :
    czGridMat dim (fun _ _ => true) (fun _ => 0) (fun _ => 1) 1 1
        * f_to_vec dim (fun _ => true)
      = (-1 : ℂ) • f_to_vec dim (fun _ => true) := by
  rw [czGridMat_on_basis dim _ _ _ 1 1 (fun _ _ => by omega) (fun _ _ => by omega)
    (fun _ _ _ _ => by omega) _]
  norm_num

end FormalRV.QParamSpec.CorpusCZ
