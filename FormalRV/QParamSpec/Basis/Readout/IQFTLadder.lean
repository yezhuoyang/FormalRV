import FormalRV.QParamSpec.Basis.Readout.QftPhases
import FormalRV.QParam.Ex1_ParallelH
import FormalRV.QPE.ControlledGates

/-!
# The inverse-QFT ladder: lowering, matrices and basis action

The inverse QFT as the `BaseCom` the lowering emits and as the matrix it denotes. `ascCom` is the
ascending `useq`-fold a `for` lowers to (`rung_lower`), `stageCom` one stage (the rung chain, then a
Hadamard), `swp` the three-CNOT swap cell and `qftInvCom` the whole gadget; `ascMat`, `rungMat`,
`stageMat`, `swpMat` and `qftInvMat` are their matrices, with `c_eval` a conjugation by them
(`c_eval_ascCom`, `c_eval_qftInvCom`). On a band ket over a general background (`bketOver`) the rung
chain is one phase (`rung_acts_over`), one stage is the rung phase and then the Hadamard split
(`stage_step_over`), the ladder is proved by induction on its invariant (`ladder_acts_over`), the
swap layer reverses the band (`swapLayer_acts_over`, with `revN_lt` and `revN_revN`), and the whole
gadget acts as `qftInvMat_acts_over`. The phases and the bit reversal are `QftPhases`'. Textbook's
`qftInv` row, the GE2021 and Cain-Xu readouts and `IQFTUniform` use it.
-/

namespace FormalRV.QParamSpec.QftInv

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.CorpusShor
open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Framework.BaseCom Matrix FormalRV.Arithmetic

/-! ## §Q.1 The lowered circuit — an ascending fold, the shape `toBaseCom_unrollAsc` emits -/

/-- The ascending `useq`-fold over `List.range n`, i.e. what a `for` lowers to. -/
noncomputable def ascCom {dim : Nat} (cell : Nat → BaseCom dim) (n : Nat) : BaseCom dim :=
  (List.range n).foldl (fun acc k => Com.useq acc (cell k)) Com.cskip

theorem ascCom_zero {dim : Nat} (cell : Nat → BaseCom dim) : ascCom cell 0 = Com.cskip := rfl

theorem ascCom_succ {dim : Nat} (cell : Nat → BaseCom dim) (m : Nat) :
    ascCom cell (m + 1) = Com.useq (ascCom cell m) (cell m) := by
  simp only [ascCom, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- stage `i`: the rung chain then `H (base+i)`. -/
noncomputable def stageCom (dim base i : Nat) : BaseCom dim :=
  Com.useq (ascCom (rungCell dim base i) i) (Com.embedU (BaseUCom.H (base + i)))

/-- the three-CNOT swap cell, as the corpus already names it. -/
noncomputable def swp (dim A B : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.CNOT A B))
    (Com.useq (Com.embedU (BaseUCom.CNOT B A)) (Com.embedU (BaseUCom.CNOT A B)))

/-- the whole gadget: the ladder, then the reversing swap layer. -/
noncomputable def qftInvCom (dim base n : Nat) : BaseCom dim :=
  Com.useq (ascCom (stageCom dim base) n)
    (ascCom (fun k => swp dim (base + k) (base + n - 1 - k)) (n / 2))

/-! ### the lowering, piece by piece -/

theorem rung_lower (dim base i : Nat) (venv : VarEnv) (m : Nat) :
    Circ.toBaseCom [] dim
        (FormalRV.QParam.unrollAsc
          (fun j => Circ.ctrl (.lit (base + j)) (Circ.Rz (.lit (base + i)) (.lit (i - j)))) m)
        venv 0
      = some (ascCom (rungCell dim base i) m) := by
  refine toBaseCom_unrollAsc [] dim venv 0
    (fun j => Circ.ctrl (.lit (base + j)) (Circ.Rz (.lit (base + i)) (.lit (i - j))))
    (rungCell dim base i) (fun k => ?_) m
  rw [show Circ.toBaseCom [] dim
        (Circ.ctrl (.lit (base + k)) (Circ.Rz (.lit (base + i)) (.lit (i - k)))) venv 0
      = some (Com.embedU (BaseUCom.controlled_Rz (0 + (base + k)) (0 + (base + i))
          (-(Real.pi / (2 : ℝ) ^ (i - k))))) from rfl]
  simp only [Nat.zero_add, rungCell]

/-! ## §Q.3 The matrices, and `c_eval` as a conjugation -/

noncomputable def ascMat {dim : Nat} (cell : Nat → Square dim) : Nat → Square dim
  | 0 => 1
  | m + 1 => cell m * ascMat cell m

theorem ascMat_zero {dim : Nat} (cell : Nat → Square dim) : ascMat cell 0 = 1 := rfl

theorem ascMat_succ {dim : Nat} (cell : Nat → Square dim) (m : Nat) :
    ascMat cell (m + 1) = cell m * ascMat cell m := rfl

theorem c_eval_ascCom {dim : Nat} (com : Nat → BaseCom dim) (mat : Nat → Square dim)
    (h : ∀ (k : Nat) (ρ : DensityMat dim), c_eval (com k) ρ = mat k * ρ * (mat k)ᴴ) :
    ∀ (m : Nat) (ρ : DensityMat dim),
      c_eval (ascCom com m) ρ = ascMat mat m * ρ * (ascMat mat m)ᴴ := by
  intro m
  induction m with
  | zero =>
      intro ρ
      show ρ = (1 : Square dim) * ρ * (1 : Square dim)ᴴ
      rw [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul]
  | succ k ih =>
      intro ρ
      rw [ascCom_succ]
      show c_eval (com k) (c_eval (ascCom com k) ρ) = _
      rw [h, ih, ascMat_succ, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]

noncomputable def rungMat (dim base i : Nat) (s : Nat) : Square dim :=
  uc_eval (BaseUCom.controlled_Rz (base + s) (base + i) (-(Real.pi / (2 : ℝ) ^ (i - s))))

noncomputable def stageMat (dim base i : Nat) : Square dim :=
  uc_eval (BaseUCom.H (base + i) : BaseUCom dim) * ascMat (rungMat dim base i) i

noncomputable def swpMat (dim A B : Nat) : Square dim :=
  uc_eval (BaseUCom.CNOT A B : BaseUCom dim)
    * (uc_eval (BaseUCom.CNOT B A : BaseUCom dim) * uc_eval (BaseUCom.CNOT A B : BaseUCom dim))

noncomputable def qftInvMat (dim base n : Nat) : Square dim :=
  ascMat (fun k => swpMat dim (base + k) (base + n - 1 - k)) (n / 2)
    * ascMat (stageMat dim base) n

theorem c_eval_stageCom (dim base i : Nat) (ρ : DensityMat dim) :
    c_eval (stageCom dim base i) ρ = stageMat dim base i * ρ * (stageMat dim base i)ᴴ := by
  show c_eval (Com.embedU (BaseUCom.H (base + i)))
      (c_eval (ascCom (rungCell dim base i) i) ρ) = _
  rw [BaseCom.c_eval_embedU,
      c_eval_ascCom (rungCell dim base i) (rungMat dim base i)
        (fun k σ => BaseCom.c_eval_embedU _ σ) i ρ,
      stageMat, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem c_eval_swp (dim A B : Nat) (ρ : DensityMat dim) :
    c_eval (swp dim A B) ρ = swpMat dim A B * ρ * (swpMat dim A B)ᴴ := by
  show c_eval (Com.useq (Com.embedU (BaseUCom.CNOT B A)) (Com.embedU (BaseUCom.CNOT A B)))
      (c_eval (Com.embedU (BaseUCom.CNOT A B)) ρ) = _
  show c_eval (Com.embedU (BaseUCom.CNOT A B))
      (c_eval (Com.embedU (BaseUCom.CNOT B A))
        (c_eval (Com.embedU (BaseUCom.CNOT A B)) ρ)) = _
  rw [BaseCom.c_eval_embedU, BaseCom.c_eval_embedU, BaseCom.c_eval_embedU, swpMat,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem c_eval_qftInvCom (dim base n : Nat) (ρ : DensityMat dim) :
    c_eval (qftInvCom dim base n) ρ
      = qftInvMat dim base n * ρ * (qftInvMat dim base n)ᴴ := by
  show c_eval (ascCom (fun k => swp dim (base + k) (base + n - 1 - k)) (n / 2))
      (c_eval (ascCom (stageCom dim base) n) ρ) = _
  rw [c_eval_ascCom (stageCom dim base) (stageMat dim base) (c_eval_stageCom dim base) n ρ,
      c_eval_ascCom (fun k => swp dim (base + k) (base + n - 1 - k))
        (fun k => swpMat dim (base + k) (base + n - 1 - k))
        (fun k σ => c_eval_swp dim _ _ σ) (n / 2),
      qftInvMat, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-! ## §Q.4 The bit calculus of a band value `y + 2^i * W` -/

/-- writing one wire of a band is writing one bit of its value. -/
theorem update_bandAssign (base n i : Nat) (hin : i < n) (b : Bool) (u v : Nat)
    (h : ∀ t, t < n → Nat.testBit v t = if t = i then b else Nat.testBit u t) :
    update (FormalRV.QParam.Ex1.bandAssign base n u) (base + i) b
      = FormalRV.QParam.Ex1.bandAssign base n v := by
  funext w
  by_cases hw : base ≤ w ∧ w < base + n
  · obtain ⟨h1, h2⟩ := hw
    have hj : w = base + (w - base) := by omega
    have hjn : w - base < n := by omega
    rw [hj, FormalRV.QParam.Ex1.bandAssign_band_bit base n v _ hjn, h _ hjn]
    by_cases he : w - base = i
    · rw [ite_eq_left he, he, update_eq]
    · rw [ite_eq_right he, update_neq _ _ _ _ (by omega), FormalRV.QParam.Ex1.bandAssign_band_bit
        base n u _ hjn]
  · rw [update_neq _ _ _ _ (by omega), FormalRV.QParam.Ex1.bandAssign_off_band_zero base n u w hw,
        FormalRV.QParam.Ex1.bandAssign_off_band_zero base n v w hw]

/-! ## §Q.5 The rung chain is one phase -/

noncomputable def bket (dim base n v : Nat) : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ :=
  f_to_vec dim (FormalRV.QParam.Ex1.bandAssign base n v)

/-- the rung angle is `ph (2^s) (i+1)`. -/
theorem exp_rung (i s : Nat) (h : s ≤ i) :
    Complex.exp (((-(Real.pi / (2 : ℝ) ^ (i - s)) : ℝ) : ℂ) * Complex.I) = ph (2 ^ s) (i + 1) := by
  rw [ph]
  congr 1
  have hi : i + 1 - s = (i - s) + 1 := by omega
  have h2 : ((2 : ℂ) ^ i * 2) ≠ 0 := by
    exact mul_ne_zero (pow_ne_zero _ two_ne_zero) two_ne_zero
  have hs : ((2 : ℂ) ^ s) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hsplit : ((2 : ℂ) ^ i) = 2 ^ s * 2 ^ (i - s) := by
    rw [← pow_add]
    congr 1
    omega
  push_cast
  rw [pow_succ, hsplit]
  have hd : ((2 : ℂ) ^ (i - s)) ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp

/-! ### The band ket over a general background

**A gadget row is about a zero background, and that is a spec-design choice, not a law.**
`Assertion.toVec` denotes from `(fun _ => false)`, so `bket dim base n v` — the state every `_acts`
theorem below is stated over — pins every wire outside the band to `|0⟩`.  That is exactly right for
`qftInv` standing alone and exactly wrong inside `Shor.prog`, where the layer meets a register
whose data band already holds `a^x mod N`.

The fix is to state the row parametrically in what it carries, the same discipline the corpus
already uses for a gadget's own operands (`adder`'s `∀`).  `bket` is then the `bg = fun _ => false`
instance (`bketOver_false`) — one proof, two readings, no duplication.

The overlay is `Ex1W.bandOverW`, the one canonical wire-family overlay; this file deliberately
does not introduce a contiguous spelling of its own (`WorkBand.bandOver` is that spelling, and it
lives above this file in the import order). -/

/-- the band ket over a general background. -/
noncomputable def bketOver (bg : Nat → Bool) (dim base n v : Nat) :
    Matrix (Fin (2 ^ dim)) (Fin 1) ℂ :=
  f_to_vec dim (FormalRV.QParam.Ex1W.bandOverW bg (fun i => base + i) n v)

/-- `bket` is the zero-background instance. -/
theorem bketOver_false (dim base n v : Nat) :
    bketOver (fun _ => false) dim base n v = bket dim base n v := by
  rw [bketOver, bket, FormalRV.QParam.Ex1W.bandOverW_false,
      ← FormalRV.QParam.Ex1.bandAssign_eq_bandAssignW]

/-- the on-band read, background-independent — the only thing the `_acts` proofs use. -/
theorem bandOverW_band_at (bg : Nat → Bool) (base n v j : Nat) (hj : j < n) :
    FormalRV.QParam.Ex1W.bandOverW bg (fun i => base + i) n v (base + j) = Nat.testBit v j :=
  FormalRV.QParam.Ex1W.bandOverW_at bg (fun i => base + i) v n j hj
    (fun _a _b _ _ h => Nat.add_left_cancel h)

/-- **The rung chain, over any background.**  The leaf
    (`controlled_Rz_acts_on_basis_correct`) was already stated for an arbitrary basis function; only
    the two band reads were specialised, and they are background-independent. -/
theorem rung_acts_over (dim base n i : Nat) (bg : Nat → Bool)
    (hbn : base + n ≤ dim) (hin : i < n) (V : Nat) :
    ∀ m, m ≤ i →
      ascMat (rungMat dim base i) m * bketOver bg dim base n V
        = ph (bnat (Nat.testBit V i) * (V % 2 ^ m)) (i + 1) • bketOver bg dim base n V := by
  intro m
  induction m with
  | zero =>
      intro _
      rw [ascMat_zero, Matrix.one_mul, pow_zero, Nat.mod_one, Nat.mul_zero, ph_zero, one_smul]
  | succ k ih =>
      intro hk
      rw [ascMat_succ, Matrix.mul_assoc, ih (by omega), Matrix.mul_smul]
      have hmd : base + k < dim := by omega
      have hid : base + i < dim := by omega
      have hne : base + k ≠ base + i := by omega
      have hcell : rungMat dim base i k * bketOver bg dim base n V
          = (if FormalRV.QParam.Ex1W.bandOverW bg (fun i => base + i) n V (base + k) = true
                ∧ FormalRV.QParam.Ex1W.bandOverW bg (fun i => base + i) n V (base + i) = true
              then ph (2 ^ k) (i + 1) else 1) • bketOver bg dim base n V := by
        show uc_eval (FormalRV.SQIRPort.controlled_Rz (base + k) (base + i)
              (-(Real.pi / (2 : ℝ) ^ (i - k))) : BaseUCom dim) * bketOver bg dim base n V = _
        rw [bketOver, FormalRV.SQIRPort.controlled_Rz_acts_on_basis_correct dim (base + k)
              (base + i) hmd hid hne _ _, exp_rung i k (by omega)]
      rw [hcell, smul_smul,
          bandOverW_band_at bg base n V k (by omega), bandOverW_band_at bg base n V i (by omega),
          nat_mod_two_pow_succ_eq V k]
      congr 1
      cases hbi : Nat.testBit V i <;> cases hbk : Nat.testBit V k <;>
        simp [bnat, ph_zero, ph_add]

/-- the zero-background reading, an instance of `rung_acts_over` — kept so the two cannot
    drift, and so nothing downstream of it changes. -/
theorem rung_acts (dim base n i : Nat) (hbn : base + n ≤ dim) (hin : i < n) (V : Nat) :
    ∀ m, m ≤ i →
      ascMat (rungMat dim base i) m * bket dim base n V
        = ph (bnat (Nat.testBit V i) * (V % 2 ^ m)) (i + 1) • bket dim base n V := by
  intro m hm
  rw [← bketOver_false dim base n V]
  exact rung_acts_over dim base n i (fun _ => false) hbn hin V m hm

/-! ## §Q.6 One stage — the rung phase, then the Hadamard split -/

theorem tb_div_two (W u : Nat) : Nat.testBit (W / 2) u = Nat.testBit W (u + 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      Nat.div_div_eq_div_mul, show (2 : Nat) * 2 ^ u = 2 ^ (u + 1) from by ring]

theorem sign_ph (b : Bool) (i : Nat) :
    (if b then (-1 : ℂ) else 1) = ph (bnat b * 2 ^ i) (i + 1) := by
  cases b
  · simp [bnat, ph_zero]
  · simp [bnat, ph_half]

/-- the band-write, over any background — off the band both sides are the background. -/
theorem update_bandOverW (bg : Nat → Bool) (base n i : Nat) (hin : i < n) (b : Bool) (u v : Nat)
    (h : ∀ t, t < n → Nat.testBit v t = if t = i then b else Nat.testBit u t) :
    update (FormalRV.QParam.Ex1W.bandOverW bg (fun i => base + i) n u) (base + i) b
      = FormalRV.QParam.Ex1W.bandOverW bg (fun i => base + i) n v := by
  funext w
  by_cases hw : base ≤ w ∧ w < base + n
  · obtain ⟨h1, h2⟩ := hw
    have hj : w = base + (w - base) := by omega
    have hjn : w - base < n := by omega
    rw [hj, bandOverW_band_at bg base n v _ hjn, h _ hjn]
    by_cases he : w - base = i
    · rw [ite_eq_left he, he, update_eq]
    · rw [ite_eq_right he, update_neq _ _ _ _ (by omega), bandOverW_band_at bg base n u _ hjn]
  · -- `omega` cannot see through `¬(a ≤ w ∧ w < b)` inside the lambda; push it first.
    simp only [not_and_or, not_le, not_lt] at hw
    rw [update_neq _ _ _ _ (by omega),
        FormalRV.QParam.Ex1W.bandOverW_off bg (fun i => base + i) u n w
          (fun t ht => by show w ≠ base + t; omega),
        FormalRV.QParam.Ex1W.bandOverW_off bg (fun i => base + i) v n w
          (fun t ht => by show w ≠ base + t; omega)]

theorem stage_step_over (dim base n i : Nat) (bg : Nat → Bool)
    (hbn : base + n ≤ dim) (hin : i < n)
    (y W : Nat) (hy : y < 2 ^ i) :
    stageMat dim base i * bketOver bg dim base n (y + 2 ^ i * W)
      = ((Real.sqrt 2 / 2 : ℂ) * ph (bnat (Nat.testBit W 0) * y) (i + 1))
          • bketOver bg dim base n (y + 2 ^ (i + 1) * (W / 2))
        + ((Real.sqrt 2 / 2 : ℂ) * ph (bnat (Nat.testBit W 0) * y) (i + 1)
            * ph (bnat (Nat.testBit W 0) * 2 ^ i) (i + 1))
          • bketOver bg dim base n ((2 ^ i + y) + 2 ^ (i + 1) * (W / 2)) := by
  have hylt : y < 2 ^ (i + 1) := by
    have : (2 : Nat) ^ i ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hylt2 : 2 ^ i + y < 2 ^ (i + 1) := by
    have : (2 : Nat) ^ (i + 1) = 2 ^ i + 2 ^ i := by ring
    omega
  have hbi : Nat.testBit (y + 2 ^ i * W) i = Nat.testBit W 0 := by
    rw [tb_band y W i i hy, ite_eq_right (by omega), Nat.sub_self]
  have hmod : (y + 2 ^ i * W) % 2 ^ i = y := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
  -- the false branch of the Hadamard
  have hfalse : update (FormalRV.QParam.Ex1W.bandOverW bg (fun i => base + i) n (y + 2 ^ i * W))
    (base + i) false
      = FormalRV.QParam.Ex1W.bandOverW bg (fun i => base + i) n (y + 2 ^ (i + 1) * (W / 2)) := by
    refine update_bandOverW bg base n i hin false _ _ (fun t _ => ?_)
    rw [tb_band y (W / 2) (i + 1) t hylt, tb_band y W i t hy]
    by_cases h1 : t < i
    · rw [ite_eq_left (show t < i + 1 from by omega), ite_eq_right (show ¬ (t = i) from by omega),
          ite_eq_left h1]
    · by_cases h2 : t = i
      · rw [ite_eq_left (show t < i + 1 from by omega), ite_eq_left h2, h2]
        exact Nat.testBit_lt_two_pow hy
      · rw [ite_eq_right (show ¬ (t < i + 1) from by omega), ite_eq_right h2, ite_eq_right h1,
          tb_div_two, show t - (i + 1) + 1 = t - i from by omega]
  -- the true branch
  have htrue : update (FormalRV.QParam.Ex1W.bandOverW bg (fun i => base + i) n (y + 2 ^ i * W))
    (base + i) true
      = FormalRV.QParam.Ex1W.bandOverW bg (fun i => base + i) n
      ((2 ^ i + y) + 2 ^ (i + 1) * (W / 2)) := by
    refine update_bandOverW bg base n i hin true _ _ (fun t _ => ?_)
    rw [tb_band (2 ^ i + y) (W / 2) (i + 1) t hylt2, tb_band y W i t hy,
        show (2 : Nat) ^ i + y = y + 2 ^ i * 1 from by ring]
    by_cases h1 : t < i
    · rw [ite_eq_left (show t < i + 1 from by omega), tb_band y 1 i t hy, ite_eq_left h1,
          ite_eq_right (show ¬ (t = i) from by omega), ite_eq_left h1]
    · by_cases h2 : t = i
      · rw [ite_eq_left (show t < i + 1 from by omega), tb_band y 1 i t hy,
            ite_eq_right (show ¬ (t < i) from by omega), ite_eq_left h2, h2, Nat.sub_self]
        rfl
      · rw [ite_eq_right (show ¬ (t < i + 1) from by omega), ite_eq_right h2, ite_eq_right h1,
          tb_div_two, show t - (i + 1) + 1 = t - i from by omega]
  have hH : uc_eval (BaseUCom.H (base + i) : BaseUCom dim) * bketOver bg dim base n (y + 2 ^ i * W)
      = (Real.sqrt 2 / 2 : ℂ) • bketOver bg dim base n (y + 2 ^ (i + 1) * (W / 2))
        + (ph (bnat (Nat.testBit W 0) * 2 ^ i) (i + 1) * (Real.sqrt 2 / 2 : ℂ))
            • bketOver bg dim base n ((2 ^ i + y) + 2 ^ (i + 1) * (W / 2)) := by
    rw [uc_eval_H_eq, bketOver,
        f_to_vec_H_proved dim (base + i) (by omega), hfalse, htrue,
        bandOverW_band_at bg base n (y + 2 ^ i * W) i (by omega), hbi, sign_ph]
    rfl
  rw [stageMat, Matrix.mul_assoc,
      rung_acts_over dim base n i bg hbn hin (y + 2 ^ i * W) i (le_refl i), hmod, hbi,
      Matrix.mul_smul, hH, smul_add, smul_smul, smul_smul]
  rw [show ph (bnat (Nat.testBit W 0) * y) (i + 1)
          * (ph (bnat (Nat.testBit W 0) * 2 ^ i) (i + 1) * (Real.sqrt 2 / 2 : ℂ))
        = (Real.sqrt 2 / 2 : ℂ) * ph (bnat (Nat.testBit W 0) * y) (i + 1)
            * ph (bnat (Nat.testBit W 0) * 2 ^ i) (i + 1) from by ring,
      show ph (bnat (Nat.testBit W 0) * y) (i + 1) * (Real.sqrt 2 / 2 : ℂ)
        = (Real.sqrt 2 / 2 : ℂ) * ph (bnat (Nat.testBit W 0) * y) (i + 1) from by ring]

/-- the zero-background reading, an instance of `stage_step_over`. -/
theorem stage_step (dim base n i : Nat) (hbn : base + n ≤ dim) (hin : i < n)
    (y W : Nat) (hy : y < 2 ^ i) :
    stageMat dim base i * bket dim base n (y + 2 ^ i * W)
      = ((Real.sqrt 2 / 2 : ℂ) * ph (bnat (Nat.testBit W 0) * y) (i + 1))
          • bket dim base n (y + 2 ^ (i + 1) * (W / 2))
        + ((Real.sqrt 2 / 2 : ℂ) * ph (bnat (Nat.testBit W 0) * y) (i + 1)
            * ph (bnat (Nat.testBit W 0) * 2 ^ i) (i + 1))
          • bket dim base n ((2 ^ i + y) + 2 ^ (i + 1) * (W / 2)) := by
  rw [← bketOver_false dim base n (y + 2 ^ i * W),
      ← bketOver_false dim base n (y + 2 ^ (i + 1) * (W / 2)),
      ← bketOver_false dim base n ((2 ^ i + y) + 2 ^ (i + 1) * (W / 2))]
  exact stage_step_over dim base n i (fun _ => false) hbn hin y W hy

/-! ## §Q.7 The ladder — the invariant, and its induction -/

/-- the state after `i` stages: a uniform superposition over the low `i` wires, each branch
    carrying the phase `e^{-2πi·y·rev(i,v₀)/2^i}`, with the high wires still holding `v₀`. -/
noncomputable def psi (dim base n i v0 : Nat) : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ :=
  ∑ y ∈ Finset.range (2 ^ i),
    ((Real.sqrt 2 / 2 : ℂ) ^ i * ph (y * revN i v0) i) • bket dim base n (y + 2 ^ i * (v0 / 2 ^ i))

/-- the state after `i` stages, over a general background — `psi` is the `bg = false` instance. -/
noncomputable def psiOver (bg : Nat → Bool) (dim base n i v0 : Nat) :
    Matrix (Fin (2 ^ dim)) (Fin 1) ℂ :=
  ∑ y ∈ Finset.range (2 ^ i),
    ((Real.sqrt 2 / 2 : ℂ) ^ i * ph (y * revN i v0) i)
      • bketOver bg dim base n (y + 2 ^ i * (v0 / 2 ^ i))

theorem psiOver_false (dim base n i v0 : Nat) :
    psiOver (fun _ => false) dim base n i v0 = psi dim base n i v0 := by
  simp only [psiOver, psi, bketOver_false]

theorem ladder_acts_over (dim base n : Nat) (bg : Nat → Bool)
    (hbn : base + n ≤ dim) (v0 : Nat) :
    ∀ i, i ≤ n → ascMat (stageMat dim base) i * bketOver bg dim base n v0 =
    psiOver bg dim base n i v0 := by
  intro i
  induction i with
  | zero =>
      intro _
      rw [ascMat_zero, Matrix.one_mul, psiOver]
      simp [ph_zero]
  | succ i ih =>
      intro hi1
      have hin : i < n := by omega
      have hW : v0 / 2 ^ (i + 1) = (v0 / 2 ^ i) / 2 := by
        rw [Nat.div_div_eq_div_mul, show (2 : Nat) ^ i * 2 = 2 ^ (i + 1) from by ring]
      have hbit : Nat.testBit (v0 / 2 ^ i) 0 = Nat.testBit v0 i := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        simp
      rw [ascMat_succ, Matrix.mul_assoc, ih (by omega), psiOver, Matrix.mul_sum]
      have hterm : ∀ y ∈ Finset.range (2 ^ i),
          stageMat dim base i
              * (((Real.sqrt 2 / 2 : ℂ) ^ i * ph (y * revN i v0) i)
                  • bketOver bg dim base n (y + 2 ^ i * (v0 / 2 ^ i)))
            = (((Real.sqrt 2 / 2 : ℂ) ^ i * ph (y * revN i v0) i)
                  * ((Real.sqrt 2 / 2 : ℂ) * ph (bnat (Nat.testBit v0 i) * y) (i + 1)))
                • bketOver bg dim base n (y + 2 ^ (i + 1) * (v0 / 2 ^ (i + 1)))
              + (((Real.sqrt 2 / 2 : ℂ) ^ i * ph (y * revN i v0) i)
                  * ((Real.sqrt 2 / 2 : ℂ) * ph (bnat (Nat.testBit v0 i) * y) (i + 1)
                      * ph (bnat (Nat.testBit v0 i) * 2 ^ i) (i + 1)))
                • bketOver bg dim base n ((2 ^ i + y) + 2 ^ (i + 1) * (v0 / 2 ^ (i + 1))) := by
        intro y hy
        rw [Finset.mem_range] at hy
        rw [Matrix.mul_smul,
            stage_step_over dim base n i bg hbn hin y (v0 / 2 ^ i) hy, hbit, hW, smul_add,
            smul_smul, smul_smul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, psiOver,
          show (2 : Nat) ^ (i + 1) = 2 ^ i + 2 ^ i from by ring, Finset.sum_range_add]
      have hpow : (2 : Nat) ^ i + 2 ^ i = 2 ^ (i + 1) := by ring
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl (fun y hy => ?_))
        (Finset.sum_congr rfl (fun y hy => ?_))
      · rw [Finset.mem_range] at hy
        rw [hpow, hW]
        congr 1
        rw [revN_succ i v0, pow_succ]
        rw [show y * (2 * revN i v0 + bnat (Nat.testBit v0 i))
              = 2 * (y * revN i v0) + bnat (Nat.testBit v0 i) * y from by ring,
            ph_add, ph_double]
        ring
      · rw [Finset.mem_range] at hy
        rw [hpow, hW]
        congr 1
        rw [revN_succ i v0, pow_succ]
        rw [show (2 ^ i + y) * (2 * revN i v0 + bnat (Nat.testBit v0 i))
              = (2 * (y * revN i v0) + (bnat (Nat.testBit v0 i) * y
                  + bnat (Nat.testBit v0 i) * 2 ^ i)) + 2 ^ (i + 1) * revN i v0 from by ring,
            ph_shift, ph_add, ph_add, ph_double]
        ring

/-- the zero-background reading, an instance of `ladder_acts_over`. -/
theorem ladder_acts (dim base n : Nat) (hbn : base + n ≤ dim) (v0 : Nat) :
    ∀ i, i ≤ n → ascMat (stageMat dim base) i * bket dim base n v0 = psi dim base n i v0 := by
  intro i hi
  rw [← bketOver_false dim base n v0, ← psiOver_false dim base n i v0]
  exact ladder_acts_over dim base n (fun _ => false) hbn v0 i hi

/-! ## §Q.8 The reversing swap layer -/

theorem swpMat_basis (dim A B : Nat) (hA : A < dim) (hB : B < dim) (hne : A ≠ B) (f : BasisFn) :
    swpMat dim A B * f_to_vec dim f = f_to_vec dim (swapAct A B f) := by
  rw [swpMat, Matrix.mul_assoc, Matrix.mul_assoc,
      f_to_vec_CNOT_proved dim A B f hA hB hne,
      f_to_vec_CNOT_proved dim B A _ hB hA (Ne.symm hne),
      f_to_vec_CNOT_proved dim A B _ hA hB hne]
  congr 1
  funext k
  simp only [swapAct, update]
  by_cases h0 : k = A <;> by_cases h1 : k = B <;>
    simp [h0, h1, hne, Ne.symm hne] <;> cases f A <;> cases f B <;> simp

theorem swapFoldMat_acts (dim : Nat) (wa wb : Nat → Nat) :
    ∀ (m : Nat), (∀ k, k < m → wa k < dim ∧ wb k < dim ∧ wa k ≠ wb k) → ∀ f : BasisFn,
      ascMat (fun k => swpMat dim (wa k) (wb k)) m * f_to_vec dim f
        = f_to_vec dim (swapFold wa wb m f) := by
  intro m
  induction m with
  | zero => intro _ f; rw [ascMat_zero, Matrix.one_mul]; rfl
  | succ k ih =>
      intro hd f
      obtain ⟨h1, h2, h3⟩ := hd k (by omega)
      rw [ascMat_succ, Matrix.mul_assoc, ih (fun j hj => hd j (by omega)) f,
          swpMat_basis dim (wa k) (wb k) h1 h2 h3, swapFold_succ]

theorem swapFold_band_over (bg : Nat → Bool) (base n w : Nat) :
    swapFold (fun k => base + k) (fun k => base + n - 1 - k) (n / 2)
        (FormalRV.QParam.Ex1W.bandOverW bg (fun i => base + i) n w)
      = FormalRV.QParam.Ex1W.bandOverW bg (fun i => base + i) n (revN n w) := by
  have hwa : ∀ a b, a < n / 2 → b < n / 2 → base + a = base + b → a = b := by
    intro a b _ _ h; omega
  have hwb : ∀ a b, a < n / 2 → b < n / 2 → base + n - 1 - a = base + n - 1 - b → a = b := by
    intro a b ha hb h; omega
  have hab : ∀ a b, a < n / 2 → b < n / 2 → base + a ≠ base + n - 1 - b := by
    intro a b ha hb; omega
  funext j
  by_cases hj : base ≤ j ∧ j < base + n
  · obtain ⟨hj1, hj2⟩ := hj
    have hjt : j = base + (j - base) := by omega
    have htn : j - base < n := by omega
    rw [hjt, bandOverW_band_at bg base n (revN n w) _ htn, testBit_revN n w _ htn]
    by_cases hc1 : j - base < n / 2
    · rw [(swapFold_at (fun k => base + k) (fun k => base + n - 1 - k)
            (FormalRV.QParam.Ex1W.bandOverW bg (fun i => base + i) n w) (n / 2) hwa hwb hab
            (n / 2) (le_refl _) (j - base) hc1).1,
          show base + n - 1 - (j - base) = base + (n - 1 - (j - base)) from by omega,
          bandOverW_band_at bg base n w _ (by omega)]
    · by_cases hc2 : n - 1 - (j - base) < n / 2
      · have hh := (swapFold_at (fun k => base + k) (fun k => base + n - 1 - k)
            (FormalRV.QParam.Ex1W.bandOverW bg (fun i => base + i) n w) (n / 2)
            hwa hwb hab (n / 2) (le_refl _) (n - 1 - (j - base)) hc2).2
        rw [show base + n - 1 - (n - 1 - (j - base)) = base + (j - base) from by omega] at hh
        rw [hh, bandOverW_band_at bg base n w _ (by omega)]
      · rw [swapFold_off (fun k => base + k) (fun k => base + n - 1 - k)
              (FormalRV.QParam.Ex1W.bandOverW bg (fun i => base + i) n w)
              (base + (j - base)) (n / 2)
              (fun i hi => ⟨show base + (j - base) ≠ base + i from by omega,
                            show base + (j - base) ≠ base + n - 1 - i from by omega⟩),
            bandOverW_band_at bg base n w _ htn]
        congr 1
        omega
  · have hj' : j < base ∨ base + n ≤ j := by omega
    rw [swapFold_off (fun k => base + k) (fun k => base + n - 1 - k)
          (FormalRV.QParam.Ex1W.bandOverW bg (fun i => base + i) n w) j (n / 2)
          (fun i hi => ⟨show j ≠ base + i from by omega,
                        show j ≠ base + n - 1 - i from by omega⟩),
        FormalRV.QParam.Ex1W.bandOverW_off bg (fun i => base + i) w n j
          (fun t ht => show j ≠ base + t from by omega), FormalRV.QParam.Ex1W.bandOverW_off bg
          (fun i => base + i) (revN n w) n j (fun t ht => show j ≠ base + t from by omega)]

theorem swapLayer_acts_over (dim base n : Nat) (bg : Nat → Bool)
    (hbn : base + n ≤ dim) (w : Nat) :
    ascMat (fun k => swpMat dim (base + k) (base + n - 1 - k)) (n / 2) * bketOver bg dim base n w
      = bketOver bg dim base n (revN n w) := by
  rw [bketOver, swapFoldMat_acts dim (fun k => base + k) (fun k => base + n - 1 - k) (n / 2)
        (fun k hk => ⟨show base + k < dim from by omega,
                      show base + n - 1 - k < dim from by omega,
                      show base + k ≠ base + n - 1 - k from by omega⟩) _,
      swapFold_band_over bg base n w, bketOver]

/-- zero-background instances of the two above. -/
theorem swapFold_band (base n w : Nat) :
    swapFold (fun k => base + k) (fun k => base + n - 1 - k) (n / 2)
        (FormalRV.QParam.Ex1.bandAssign base n w)
      = FormalRV.QParam.Ex1.bandAssign base n (revN n w) := by
  have h := swapFold_band_over (fun _ => false) base n w
  simpa only [FormalRV.QParam.Ex1W.bandOverW_false,
    ← FormalRV.QParam.Ex1.bandAssign_eq_bandAssignW] using h

theorem swapLayer_acts (dim base n : Nat) (hbn : base + n ≤ dim) (w : Nat) :
    ascMat (fun k => swpMat dim (base + k) (base + n - 1 - k)) (n / 2) * bket dim base n w
      = bket dim base n (revN n w) := by
  rw [← bketOver_false dim base n w, ← bketOver_false dim base n (revN n w)]
  exact swapLayer_acts_over dim base n (fun _ => false) hbn w

/-! ## §Q.8b `rev` is an involution on `[0, 2ⁿ)` -/

theorem revN_lt (n v : Nat) : revN n v < 2 ^ n := by
  have h : revN n v = funbool_to_nat n (fun j => Nat.testBit v j) := by
    rw [show revN n v = revBitsN n n v from rfl, revBitsN_eq_fb n v n (le_refl n)]
    simp
  rw [h]
  exact funbool_to_nat_lt n _

theorem revN_revN (n x : Nat) (hx : x < 2 ^ n) : revN n (revN n x) = x := by
  refine Nat.eq_of_testBit_eq (fun t => ?_)
  by_cases ht : t < n
  · rw [testBit_revN n (revN n x) t ht, testBit_revN n x _ (by omega),
        show n - 1 - (n - 1 - t) = t from by omega]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (revN_lt n (revN n x))
          (Nat.pow_le_pow_right (by norm_num) (by omega))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx
          (Nat.pow_le_pow_right (by norm_num) (by omega)))]

/-! ## §Q.8c The whole gadget, as a state map -/

theorem qftInvMat_acts_over (dim base n : Nat) (bg : Nat → Bool)
    (hbn : base + n ≤ dim) (x : Nat) (hx : x < 2 ^ n) :
    qftInvMat dim base n * bketOver bg dim base n (revN n x)
      = ∑ y ∈ Finset.range (2 ^ n),
          ((Real.sqrt 2 / 2 : ℂ) ^ n * ph (y * x) n) • bketOver bg dim base n (revN n y) := by
  rw [qftInvMat, Matrix.mul_assoc,
      ladder_acts_over dim base n bg hbn (revN n x) n (le_refl n), psiOver,
      revN_revN n x hx, Nat.div_eq_of_lt (revN_lt n x), Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun y hy => ?_)
  rw [Matrix.mul_smul, Nat.mul_zero, Nat.add_zero,
      swapLayer_acts_over dim base n bg hbn y]

/-- the zero-background reading, an instance of `qftInvMat_acts_over`. -/
theorem qftInvMat_acts (dim base n : Nat) (hbn : base + n ≤ dim) (x : Nat) (hx : x < 2 ^ n) :
    qftInvMat dim base n * bket dim base n (revN n x)
      = ∑ y ∈ Finset.range (2 ^ n),
          ((Real.sqrt 2 / 2 : ℂ) ^ n * ph (y * x) n) • bket dim base n (revN n y) := by
  rw [← bketOver_false dim base n (revN n x)]
  rw [qftInvMat_acts_over dim base n (fun _ => false) hbn x hx]
  exact Finset.sum_congr rfl (fun y _ => by rw [bketOver_false])

end FormalRV.QParamSpec.QftInv
