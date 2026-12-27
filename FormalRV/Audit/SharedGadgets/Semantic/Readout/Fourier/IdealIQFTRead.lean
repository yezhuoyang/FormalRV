import FormalRV.QParamSpec.Basis.Readout.IQFTLadder

/-!
# One trip of the semi-classical inverse QFT: `gIdealIQFTRead`: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Fourier.IdealIQFTRead` that read no
program: `iqrFloor`, `iqrDepth`, `iqrCom`, `geRevBody`, `IQRParamsAt`. CainXu2026, Gidney2025 and
GidneyEkera2021 use them. `FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Fourier.IdealIQFTRead` keeps the
rows that read `GE2021.prog`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParam (elabAt unrollAsc)
open FormalRV.QParamSpec.CorpusShor
open FormalRV.QParamSpec.QftInv
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.Ex1W (bandOverW)
-- `c_eval` is `FormalRV.Framework.BaseCom.c_eval`; without this open every mention of it in a
--   `show` becomes an unknown identifier rather than a shape mismatch.
open FormalRV.Framework.BaseCom
open Matrix

/-- the window's floor `L = (m*wExp // nA)*nA`. -/
def iqrFloor (wExp mv nA : Nat) : Nat := mv * wExp / nA * nA

theorem iqrFloor_le (wExp mv nA : Nat) : iqrFloor wExp mv nA ≤ mv * wExp :=
  Nat.div_mul_le_self _ _

/-- `D = ladderLen(wExp, nA, m, 0)`, in ℕ. -/
def iqrDepth (wExp mv nA : Nat) : Nat := mv * wExp - iqrFloor wExp mv nA

/-- the circuit `gIdealIQFTRead` lowers to: stages `D … D+wExp-1` of the same swap-free
    inverse-QFT ladder the vanilla lane already proved, over the band starting at `expWire + L`. -/
noncomputable def iqrCom (dim base' D w : Nat) : BaseCom dim :=
  ascCom (fun j => stageCom dim base' (D + j)) w

variable {aenv : ArrEnv}

/-! ## §2 The band write is `bandOverW` -/

theorem iqr_writeBits_eq_bandOverW (b n V : Nat) (g : BasisFn) :
    writeBits (strideWires b 1 n) V g = bandOverW g (fun i => b + i) n V := by
  funext w
  by_cases h : ∃ i, i < n ∧ w = b + i
  · obtain ⟨i, hi, rfl⟩ := h
    have h1 : writeBits (strideWires b 1 n) V g (b + i) = Nat.testBit V i := by
      have := writeBits_stride_at b 1 V (by omega) n g i hi
      rw [show b + 1 * i = b + i from by omega] at this
      exact this
    have h2 : bandOverW g (fun i => b + i) n V (b + i) = Nat.testBit V i :=
      FormalRV.QParam.Ex1W.bandOverW_at g (fun i => b + i) V n i hi
        (fun a c _ _ hh => Nat.add_left_cancel hh)
    rw [h1, h2]
  · push_neg at h
    have h1 : writeBits (strideWires b 1 n) V g w = g w :=
      writeBits_stride_off b 1 V n g w (fun i hi => by have := h i hi; omega)
    have h2 : bandOverW g (fun i => b + i) n V w = g w :=
      FormalRV.QParam.Ex1W.bandOverW_off g (fun i => b + i) V n w (fun i hi => h i hi)
    rw [h1, h2]

/-- the three-band `assumes` writer, as one `bandOverW` over the `p` background. -/
theorem iqr_writeBits_splice (b D wd x z : Nat) (g : BasisFn) (hx : x < 2 ^ D) :
    writeBits (strideWires (b + D) 1 wd) z (writeBits (strideWires b 1 D) x g)
      = bandOverW g (fun i => b + i) (D + wd) (x + 2 ^ D * z) := by
  funext w
  by_cases h1 : ∃ i, i < D ∧ w = b + i
  · obtain ⟨i, hi, rfl⟩ := h1
    have hA : writeBits (strideWires (b + D) 1 wd) z
          (writeBits (strideWires b 1 D) x g) (b + i)
        = writeBits (strideWires b 1 D) x g (b + i) :=
      writeBits_stride_off (b + D) 1 z wd _ (b + i) (fun j hj => by omega)
    have hB : writeBits (strideWires b 1 D) x g (b + i) = Nat.testBit x i := by
      have := writeBits_stride_at b 1 x (by omega) D g i hi
      rw [show b + 1 * i = b + i from by omega] at this
      exact this
    have hC : bandOverW g (fun i => b + i) (D + wd) (x + 2 ^ D * z) (b + i)
        = Nat.testBit (x + 2 ^ D * z) i :=
      FormalRV.QParam.Ex1W.bandOverW_at g (fun i => b + i) _ (D + wd) i (by omega)
        (fun a c _ _ hh => Nat.add_left_cancel hh)
    rw [hA, hB, hC, tb_lo x z D i hi]
  · by_cases h2 : ∃ j, j < wd ∧ w = b + D + j
    · obtain ⟨j, hj, rfl⟩ := h2
      rw [show b + D + j = b + (D + j) from Nat.add_assoc b D j]
      have hA : writeBits (strideWires (b + D) 1 wd) z
            (writeBits (strideWires b 1 D) x g) (b + (D + j)) = Nat.testBit z j := by
        have := writeBits_stride_at (b + D) 1 z (by omega) wd
          (writeBits (strideWires b 1 D) x g) j hj
        rw [show b + D + 1 * j = b + (D + j) from by omega] at this
        exact this
      have hC : bandOverW g (fun i => b + i) (D + wd) (x + 2 ^ D * z) (b + (D + j))
          = Nat.testBit (x + 2 ^ D * z) (D + j) :=
        FormalRV.QParam.Ex1W.bandOverW_at g (fun i => b + i) _ (D + wd) (D + j) (by omega)
          (fun a c _ _ hh => Nat.add_left_cancel hh)
      rw [hA, hC, tb_hi x z D j hx]
    · push_neg at h1 h2
      have hA : writeBits (strideWires (b + D) 1 wd) z
            (writeBits (strideWires b 1 D) x g) w = writeBits (strideWires b 1 D) x g w :=
        writeBits_stride_off (b + D) 1 z wd _ w
          (fun j hj => by have := h2 j hj; omega)
      have hB : writeBits (strideWires b 1 D) x g w = g w :=
        writeBits_stride_off b 1 x D g w (fun i hi => by have := h1 i hi; omega)
      have hC : bandOverW g (fun i => b + i) (D + wd) (x + 2 ^ D * z) w = g w := by
        refine FormalRV.QParam.Ex1W.bandOverW_off g (fun i => b + i) _ (D + wd) w ?_
        intro i hi
        show w ≠ b + i
        by_cases hiD : i < D
        · exact h1 i hiD
        · have h3 := h2 (i - D) (by omega)
          omega
      rw [hA, hB, hC]

/-! ## §3 The partial ladder — stages `D … D+j-1`, over the already-transformed low band -/

noncomputable def iqrPsi (bg : Nat → Bool) (dim base' n' D j x z : Nat) :
    Matrix (Fin (2 ^ dim)) (Fin 1) ℂ :=
  ∑ y ∈ Finset.range (2 ^ j),
    ((Real.sqrt 2 / 2 : ℂ) ^ j * ph ((x + 2 ^ D * y) * revN j z) (D + j))
      • bketOver bg dim base' n' (x + 2 ^ D * y + 2 ^ (D + j) * (z / 2 ^ j))

theorem iqr_revN_zero (z : Nat) : revN 0 z = 0 := rfl

theorem iqr_ladder_acts (dim base' n' D wd x z : Nat) (bg : Nat → Bool)
    (hbn : base' + n' ≤ dim) (hx : x < 2 ^ D) (hfit : D + wd ≤ n') :
    ∀ j, j ≤ wd →
      ascMat (fun t => stageMat dim base' (D + t)) j
          * bketOver bg dim base' n' (x + 2 ^ D * z)
        = iqrPsi bg dim base' n' D j x z := by
  intro j
  induction j with
  | zero =>
      intro _
      rw [ascMat_zero, Matrix.one_mul, iqrPsi]
      simp [iqr_revN_zero, ph_zero]
  | succ j ih =>
      intro hj1
      have hjw : j < wd := by omega
      have hin : D + j < n' := by omega
      have hpp : (2 : Nat) ^ D * 2 ^ j = 2 ^ (D + j) := (pow_add 2 D j).symm
      have hW : z / 2 ^ (j + 1) = (z / 2 ^ j) / 2 := by
        rw [Nat.div_div_eq_div_mul, show (2 : Nat) ^ j * 2 = 2 ^ (j + 1) from by ring]
      have hbit : Nat.testBit (z / 2 ^ j) 0 = Nat.testBit z j := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        simp
      rw [ascMat_succ, Matrix.mul_assoc, ih (by omega), iqrPsi, Matrix.mul_sum]
      have hterm : ∀ y ∈ Finset.range (2 ^ j),
          stageMat dim base' (D + j)
              * (((Real.sqrt 2 / 2 : ℂ) ^ j * ph ((x + 2 ^ D * y) * revN j z) (D + j))
                  • bketOver bg dim base' n' (x + 2 ^ D * y + 2 ^ (D + j) * (z / 2 ^ j)))
            = (((Real.sqrt 2 / 2 : ℂ) ^ j * ph ((x + 2 ^ D * y) * revN j z) (D + j))
                  * ((Real.sqrt 2 / 2 : ℂ)
                      * ph (bnat (Nat.testBit z j) * (x + 2 ^ D * y)) (D + j + 1)))
                • bketOver bg dim base' n'
                    (x + 2 ^ D * y + 2 ^ (D + j + 1) * (z / 2 ^ (j + 1)))
              + (((Real.sqrt 2 / 2 : ℂ) ^ j * ph ((x + 2 ^ D * y) * revN j z) (D + j))
                  * ((Real.sqrt 2 / 2 : ℂ)
                      * ph (bnat (Nat.testBit z j) * (x + 2 ^ D * y)) (D + j + 1)
                      * ph (bnat (Nat.testBit z j) * 2 ^ (D + j)) (D + j + 1)))
                • bketOver bg dim base' n'
                    ((2 ^ (D + j) + (x + 2 ^ D * y)) + 2 ^ (D + j + 1) * (z / 2 ^ (j + 1))) := by
        intro y hy
        rw [Finset.mem_range] at hy
        have hA : x + 2 ^ D * y < 2 ^ (D + j) := by
          have h1 : y + 1 ≤ 2 ^ j := by omega
          have h2 : 2 ^ D * (y + 1) ≤ 2 ^ D * 2 ^ j := Nat.mul_le_mul_left _ h1
          have h3 : 2 ^ D * (y + 1) = 2 ^ D * y + 2 ^ D := by ring
          omega
        rw [Matrix.mul_smul,
            stage_step_over dim base' n' (D + j) bg hbn hin (x + 2 ^ D * y) (z / 2 ^ j) hA,
            hbit, hW, smul_add, smul_smul, smul_smul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, iqrPsi,
          show (2 : Nat) ^ (j + 1) = 2 ^ j + 2 ^ j from by ring, Finset.sum_range_add]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl (fun y hy => ?_))
        (Finset.sum_congr rfl (fun y hy => ?_))
      · rw [Finset.mem_range] at hy
        congr 1
        rw [← Nat.add_assoc D j 1, revN_succ j z, pow_succ]
        rw [show (x + 2 ^ D * y) * (2 * revN j z + bnat (Nat.testBit z j))
              = 2 * ((x + 2 ^ D * y) * revN j z)
                + bnat (Nat.testBit z j) * (x + 2 ^ D * y) from by ring,
            ph_add, ph_double]
        ring
      · rw [Finset.mem_range] at hy
        have hvec : 2 ^ (D + j) + (x + 2 ^ D * y) = x + 2 ^ D * (2 ^ j + y) := by
          rw [Nat.mul_add, hpp]; omega
        rw [hvec]
        congr 1
        rw [← Nat.add_assoc D j 1, revN_succ j z, pow_succ]
        rw [show (x + 2 ^ D * (2 ^ j + y)) * (2 * revN j z + bnat (Nat.testBit z j))
              = (2 * ((x + 2 ^ D * y) * revN j z)
                  + (bnat (Nat.testBit z j) * (x + 2 ^ D * y)
                     + bnat (Nat.testBit z j) * 2 ^ (D + j)))
                + 2 ^ (D + j + 1) * revN j z from by
              rw [← hpp]; ring,
            ph_shift, ph_add, ph_add, ph_double]
        ring

/-! ## §4 The matrix side, assembled -/

noncomputable def iqrMat (dim base' D w : Nat) : Square dim :=
  ascMat (fun t => stageMat dim base' (D + t)) w

theorem c_eval_iqrCom (dim base' D w : Nat) (ρ : DensityMat dim) :
    c_eval (iqrCom dim base' D w) ρ
      = iqrMat dim base' D w * ρ * (iqrMat dim base' D w)ᴴ :=
  c_eval_ascCom (fun t => stageCom dim base' (D + t)) (fun t => stageMat dim base' (D + t))
    (fun k σ => c_eval_stageCom dim base' (D + k) σ) w ρ

theorem iqr_acts (dim base' n' D w x z : Nat) (bg : Nat → Bool)
    (hbn : base' + n' ≤ dim) (hx : x < 2 ^ D) (hz : z < 2 ^ w) (hfit : D + w ≤ n') :
    iqrMat dim base' D w * bketOver bg dim base' n' (x + 2 ^ D * z)
      = ∑ y ∈ Finset.range (2 ^ w),
          ((Real.sqrt 2 / 2 : ℂ) ^ w * ph ((x + 2 ^ D * y) * revN w z) (D + w))
            • bketOver bg dim base' n' (x + 2 ^ D * y) := by
  rw [iqrMat, iqr_ladder_acts dim base' n' D w x z bg hbn hx hfit w (le_refl w), iqrPsi]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Nat.div_eq_of_lt hz]
  simp

/-! ## §5 The two `define` value chains the block spends -/

def geRevBody : SExpr :=
  SExpr.sum "i" (.var "n")
    ((SExpr.app "bit" [.var "x", .var "i"]).mul
      ((SExpr.lit 2).pow (((SExpr.var "n").sub (.lit 1)).sub (.var "i"))))

def geLadderBody : SExpr :=
  (((SExpr.var "m").mul (.var "wExp")).add (.var "i")).sub
    ((((SExpr.var "m").mul (.var "wExp")).fdiv (.var "nA")).mul (.var "nA"))

theorem ge_revBitsN_foldl (w x : Nat) : ∀ k,
    revBitsN k w x = (List.range k).foldl (fun acc j => acc + bitN x j * 2 ^ (w - 1 - j)) 0 := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
      show revBitsN k w x + bitN x k * 2 ^ (w - 1 - k) = _
      rw [ih, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-! ## §6 The parse -/

def iqrLE : SExpr := (((SExpr.var "m").mul (.var "wExp")).fdiv (.var "nA")).mul (.var "nA")
def iqrHIA : SExpr := (SExpr.var "expWire").add iqrLE
def iqrHIB : SExpr := (SExpr.var "expWire").add ((SExpr.var "m").mul (.var "wExp"))
def iqrHIC : SExpr := (SExpr.var "expWire").add (((SExpr.var "m").add (.lit 1)).mul (.var "wExp"))
def iqrLAD : SExpr := SExpr.app "ladderLen" [.var "wExp", .var "nA", .var "m", .lit 0]
/-! ## §7 The four parameter lookups, and what they determine -/

structure IQRParamsAt (cc : Ctx) (wExp expWire mv nA : Nat) : Prop where
  lw : cc.lookupVar "wExp" = ((wExp : Nat) : ℂ)
  le : cc.lookupVar "expWire" = ((expWire : Nat) : ℂ)
  lm : cc.lookupVar "m" = ((mv : Nat) : ℂ)
  ln : cc.lookupVar "nA" = ((nA : Nat) : ℂ)

end FormalRV.Audit.GidneyEkera2021.SemanticProof
