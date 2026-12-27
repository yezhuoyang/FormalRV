import FormalRV.Audit.SharedGadgets.Semantic.Readout.Fourier.IdealIQFTRead
import FormalRV.QParamSpec.Basis.Coset.CosetReadout
import FormalRV.QParamSpec.Basis.Readout.IQFTLadder
import FormalRV.QParamSpec.Hoare.FiniteFamilyWriter

/-!
# The `gIdealIQFT` loop as two inverse-QFT ladders: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Fourier.ChainIdealIQFT` that read no
program: `giqftCom`, `giqftMat`, `c_eval_giqftCom`. CainXu2026 and GidneyEkera2021 use them.
`FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Fourier.ChainIdealIQFT` keeps the rows that read
`GE2021.prog`.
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
open FormalRV.Framework.BaseCom
open Matrix

/-! ## §0 The composed circuit and its matrix -/

/-- the circuit the caller's `for` lowers to: trip `m` is the CALLEE's own `iqrCom`. -/
noncomputable def giqftCom (dim wExp expWire numMults nA : Nat) : BaseCom dim :=
  ascCom (fun m => iqrCom dim (expWire + iqrFloor wExp m nA) (iqrDepth wExp m nA) wExp) numMults

/-- …and its matrix, trip by trip the callee's own `iqrMat`. -/
noncomputable def giqftMat (dim wExp expWire numMults nA : Nat) : Square dim :=
  ascMat (fun m => iqrMat dim (expWire + iqrFloor wExp m nA) (iqrDepth wExp m nA) wExp) numMults

theorem c_eval_giqftCom (dim wExp expWire numMults nA : Nat) (ρ : DensityMat dim) :
    c_eval (giqftCom dim wExp expWire numMults nA) ρ
      = giqftMat dim wExp expWire numMults nA * ρ * (giqftMat dim wExp expWire numMults nA)ᴴ :=
  c_eval_ascCom _ _ (fun _ σ => c_eval_iqrCom dim _ _ _ σ) numMults ρ

variable {aenv : ArrEnv}

/-! ## §2 The splice — `numMults` chunks of `wExp` stages are two ladders -/

/-- a fold of `p + q` cells is the last `q` on top of the first `p`. -/
theorem giqft_ascMat_chunk {dim : Nat} (cell : Nat → Square dim) (p : Nat) :
    ∀ q, ascMat cell (p + q) = ascMat (fun t => cell (p + t)) q * ascMat cell p := by
  intro q
  induction q with
  | zero => rw [Nat.add_zero, ascMat_zero, Matrix.one_mul]
  | succ i ih =>
      rw [show p + (i + 1) = (p + i) + 1 from by omega, ascMat_succ, ih, ascMat_succ,
          Matrix.mul_assoc]

/-- **The low phase** — while `k*wExp ≤ nA` the floor is `0` and the trips are stages
    `0 … k*wExp-1` of the ladder at `expWire`. -/
theorem giqft_phase1 (dim wExp expWire nA : Nat) (hwE : 0 < wExp) :
    ∀ k, k * wExp ≤ nA →
      ascMat (fun m => iqrMat dim (expWire + iqrFloor wExp m nA) (iqrDepth wExp m nA) wExp) k
        = ascMat (stageMat dim expWire) (k * wExp) := by
  intro k
  induction k with
  | zero => intro _; rw [Nat.zero_mul, ascMat_zero, ascMat_zero]
  | succ j ih =>
      intro hle
      have hsplit : (j + 1) * wExp = j * wExp + wExp := by ring
      have hj : j * wExp + wExp ≤ nA := by omega
      have hfl : iqrFloor wExp j nA = 0 := by
        simp only [iqrFloor]
        rw [Nat.div_eq_of_lt (show j * wExp < nA by omega), Nat.zero_mul]
      have hdp : iqrDepth wExp j nA = j * wExp := by
        simp only [iqrDepth, hfl, Nat.sub_zero]
      rw [ascMat_succ, ih (by omega)]
      simp only [hfl, hdp, Nat.add_zero, iqrMat]
      rw [hsplit, giqft_ascMat_chunk (stageMat dim expWire) (j * wExp) wExp]

/-- **The high phase** — from trip `mA = nA / wExp` on, the floor is `nA` and the trips are the
    stages of the ladder at `expWire + nA`, on top of the whole low ladder. -/
theorem giqft_phase2 (dim wExp expWire numMults nA mA : Nat) (hwE : 0 < wExp)
    (hmA : nA = mA * wExp) (hnT : numMults * wExp ≤ 2 * nA) :
    ∀ j, mA + j ≤ numMults →
      ascMat (fun m => iqrMat dim (expWire + iqrFloor wExp m nA) (iqrDepth wExp m nA) wExp)
          (mA + j)
        = ascMat (stageMat dim (expWire + nA)) (j * wExp)
          * ascMat (stageMat dim expWire) nA := by
  intro j
  induction j with
  | zero =>
      intro _
      rw [Nat.add_zero, giqft_phase1 dim wExp expWire nA hwE mA (by omega), Nat.zero_mul,
          ascMat_zero, Matrix.one_mul, hmA]
  | succ i ih =>
      intro hle
      have hsplit : (i + 1) * wExp = i * wExp + wExp := by ring
      have hprod : (mA + i) * wExp = mA * wExp + i * wExp := by ring
      have hnext : (mA + i + 1) * wExp = (mA + i) * wExp + wExp := by ring
      have hup : (mA + i + 1) * wExp ≤ numMults * wExp :=
        Nat.mul_le_mul (by omega) (le_refl wExp)
      have hlo : nA ≤ (mA + i) * wExp := by omega
      have hhi2 : (mA + i) * wExp < 2 * nA := by omega
      have hdiv : (mA + i) * wExp / nA = 1 := by
        have hrem : (mA + i) * wExp - nA < nA := by omega
        have hrw : (mA + i) * wExp = nA * 1 + ((mA + i) * wExp - nA) := by omega
        rw [hrw, Nat.mul_add_div (show 0 < nA by omega), Nat.div_eq_of_lt hrem, Nat.add_zero]
      have hfl : iqrFloor wExp (mA + i) nA = nA := by
        simp only [iqrFloor, hdiv, Nat.one_mul]
      have hdp : iqrDepth wExp (mA + i) nA = i * wExp := by
        simp only [iqrDepth, hfl]; omega
      rw [show mA + (i + 1) = (mA + i) + 1 from by omega, ascMat_succ, ih (by omega)]
      simp only [hfl, hdp, iqrMat]
      rw [hsplit, giqft_ascMat_chunk (stageMat dim (expWire + nA)) (i * wExp) wExp,
          Matrix.mul_assoc]

/-- **The composed matrix is the two ladders.**  The hypotheses are exactly the block's own
    `requires` conjuncts, read in ℕ. -/
theorem giqft_mat_splits (dim wExp expWire numMults nA : Nat)
    (hwE : 0 < wExp) (hnA : 0 < nA) (hmod : nA % wExp = 0)
    (hlt : nA < numMults * wExp) (hhi : numMults * wExp - nA ≤ nA) :
    giqftMat dim wExp expWire numMults nA
      = ascMat (stageMat dim (expWire + nA)) (numMults * wExp - nA)
        * ascMat (stageMat dim expWire) nA := by
  have hmA : nA = nA / wExp * wExp := (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)).symm
  have hnT : numMults * wExp ≤ 2 * nA := by omega
  have hmAlt : nA / wExp < numMults := by
    by_contra hcon
    have hcc : numMults * wExp ≤ nA / wExp * wExp := Nat.mul_le_mul (by omega) (le_refl wExp)
    omega
  have hj : nA / wExp + (numMults - nA / wExp) = numMults := by omega
  have hjw : (numMults - nA / wExp) * wExp = numMults * wExp - nA := by
    have h1 : (numMults - nA / wExp) * wExp + nA / wExp * wExp = numMults * wExp := by
      rw [← Nat.add_mul]
      congr 1
      omega
    omega
  have h := giqft_phase2 dim wExp expWire numMults nA (nA / wExp) hwE hmA hnT
    (numMults - nA / wExp) (by omega)
  rw [hj] at h
  rw [giqftMat, h, hjw]

/-! ## §3 The band algebra -/

/-- two writes on disjoint contiguous bands commute. -/
theorem giqft_writes_comm (b D wd x z : Nat) (g : BasisFn) :
    writeBits (strideWires (b + D) 1 wd) z (writeBits (strideWires b 1 D) x g)
      = writeBits (strideWires b 1 D) x (writeBits (strideWires (b + D) 1 wd) z g) := by
  exact FormalRV.QParamSpec.BasisCosetReadout.write_bands_commute
    b D (b + D) wd x z (Or.inl le_rfl) g

/-! ## §4 The ladders act — the callee's `iqr_acts` at `D = 0` -/

theorem giqft_iqrMat_zero (dim base n : Nat) :
    iqrMat dim base 0 n = ascMat (stageMat dim base) n := by
  simp only [iqrMat, Nat.zero_add]

/-- **A whole ladder, over any background** — `iqr_acts` (the CALLEE's action lemma) at
    depth `0`.  Nothing about the rotations is proved here. -/
theorem giqft_ladder_acts (dim base n' w z : Nat) (bg : Nat → Bool)
    (hbn : base + n' ≤ dim) (hz : z < 2 ^ w) (hfit : w ≤ n') :
    ascMat (stageMat dim base) w * bketOver bg dim base n' z
      = ∑ y ∈ Finset.range (2 ^ w),
          ((Real.sqrt 2 / 2 : ℂ) ^ w * ph (y * revN w z) w) • bketOver bg dim base n' y := by
  have h := iqr_acts dim base n' 0 w 0 z bg hbn (by norm_num) hz (by omega)
  simpa only [giqft_iqrMat_zero, pow_zero, one_mul, Nat.zero_add] using! h

/-! ## §6 The four parameter lookups, the bands, and the coefficient -/

structure GIQFTParamsAt (cc : Ctx) (wExp expWire numMults nA : Nat) : Prop where
  lw : cc.lookupVar "wExp" = ((wExp : Nat) : ℂ)
  le : cc.lookupVar "expWire" = ((expWire : Nat) : ℂ)
  lm : cc.lookupVar "numMults" = ((numMults : Nat) : ℂ)
  ln : cc.lookupVar "nA" = ((nA : Nat) : ℂ)

theorem GIQFTParamsAt.withVar (cc : Ctx) (wExp expWire numMults nA : Nat)
    (h : GIQFTParamsAt cc wExp expWire numMults nA) (v : String) (zz : ℂ)
    (h1 : (v == "wExp") = false) (h2 : (v == "expWire") = false)
    (h3 : (v == "numMults") = false) (h4 : (v == "nA") = false) :
    GIQFTParamsAt (cc.withVar v zz) wExp expWire numMults nA :=
  ⟨by rw [lookupVar_withVar_ne _ _ _ _ h1]; exact h.lw,
   by rw [lookupVar_withVar_ne _ _ _ _ h2]; exact h.le,
   by rw [lookupVar_withVar_ne _ _ _ _ h3]; exact h.lm,
   by rw [lookupVar_withVar_ne _ _ _ _ h4]; exact h.ln⟩

/-! ### §6b The `requires` column, decoded

`a-requires-conjunct-restated-in-nat-is-not-the-parsed-one`: `gIdealIQFT_correct` takes its six
side conditions in ℕ, and a ℕ restatement is not the parsed text.  These two theorems close that
gap — the ℕ hypotheses are **derived from** `geIQFTReq.requires`, so `gIdealIQFT_correct_of_requires`
holds at every point the block's own `requires` admits. -/

/-- the `sub` arm is honest ℂ subtraction, so its `toI` is an ℤ difference — not ℕ monus. -/
theorem giqft_toI_sub (x y : Nat) :
    toI (((x : Nat) : ℂ) - ((y : Nat) : ℂ)) = (x : ℤ) - (y : ℤ) := by
  have hc : (((x : Nat) : ℂ) - ((y : Nat) : ℂ)) = ((((x : ℤ) - (y : ℤ)) : ℤ) : ℂ) := by
    push_cast; ring
  rw [hc, toI]
  simp

/-! ## §6c The coherent row's two assertions, evaluated -/

/-- both ladders over an arbitrary background: the two exponent halves are transformed and every
    other wire is kept.  (Also stated downstream in `HoareModularIQFT`; it is needed here because
    the row's `ensures` quantifies over the spectators.) -/
theorem giqft_ladders_over (dim base na nb x z : Nat) (bg : Nat → Bool)
    (hfit : base + (na + nb) ≤ dim) (hx : x < 2 ^ na) (hz : z < 2 ^ nb) :
    (ascMat (stageMat dim (base + na)) nb * ascMat (stageMat dim base) na) *
        f_to_vec dim (writeBits (strideWires (base + na) 1 nb) z
          (writeBits (strideWires base 1 na) x bg)) =
      ∑ j ∈ Finset.range (2 ^ na), ∑ k ∈ Finset.range (2 ^ nb),
        (((Real.sqrt 2 / 2 : ℂ) ^ na * ph (j * revN na x) na) *
          ((Real.sqrt 2 / 2 : ℂ) ^ nb * ph (k * revN nb z) nb)) •
        f_to_vec dim (writeBits (strideWires (base + na) 1 nb) k
          (writeBits (strideWires base 1 na) j bg)) := by
  have hstart : f_to_vec dim (writeBits (strideWires (base + na) 1 nb) z
        (writeBits (strideWires base 1 na) x bg)) =
      bketOver (writeBits (strideWires (base + na) 1 nb) z bg) dim base na x := by
    rw [bketOver, ← iqr_writeBits_eq_bandOverW, giqft_writes_comm]
  rw [hstart, Matrix.mul_assoc,
    giqft_ladder_acts dim base na na x _ (by omega) hx le_rfl, Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hswap : bketOver (writeBits (strideWires (base + na) 1 nb) z bg) dim base na j =
      bketOver (writeBits (strideWires base 1 na) j bg) dim (base + na) nb z := by
    rw [bketOver, bketOver, ← iqr_writeBits_eq_bandOverW,
      ← iqr_writeBits_eq_bandOverW, giqft_writes_comm]
  rw [Matrix.mul_smul, hswap,
    giqft_ladder_acts dim (base + na) nb nb z _ (by omega) hz le_rfl, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_smul, bketOver, ← iqr_writeBits_eq_bandOverW]

end FormalRV.Audit.GidneyEkera2021.SemanticProof
