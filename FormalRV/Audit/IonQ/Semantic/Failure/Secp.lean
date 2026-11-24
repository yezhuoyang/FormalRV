import FormalRV.Audit.IonQ.Semantic.Failure.Sample
import FormalRV.Audit.IonQ.Semantic.Failure.GcdCount
import FormalRV.Audit.IonQ.Resource.Logical.SuccessModel

/-!
# The failure bound at secp256k1

* `winFacts_secp`: the window's facts at secp256k1's values (`Exact/AddValue.IqField`), on a curve
  with `a₁ = a₂ = a₃ = 0`;
* `winA_secp`, `winR_secp`: the counts per accumulator point and per mask, evaluated;
* `pf_secp`: **with twenty-eight point additions, windows of `18` and `16` bits and secp256k1's
  order, the bound of `Sample.hp_masks` is at most `p_f = 0.03346`** when the recorded division and
  multiplication each fail on at most the paper's fraction `0.000149304` of their input pairs (the
  paper's Monte Carlo estimate, the bound's only premise not proved). Evaluated, the bound is
  `0.03344486`: `0.03344410` from the two GCDs, `7.6·10⁻⁷` from every other operation and the
  exceptional points.
* `gcdFacts_secp`, `betaD_secp`, `betaM_secp`: the replays' facts and per-step counts, `2^-30` of
  the field each;
* `pf_of_rb`: the bound with the replays' failing pairs bounded by the records' fraction `ρ`;
* `pf_rec_secp`: **the bound is at most `0.03353`** when only the records of the binary GCD fail
  (or are not generic, `GcdCount.RecGen`) on at most the paper's fraction `0.000149304` of the
  inputs `u ≠ 0`: the replays' failures are proved (`GcdCount.card_QD_le`, `card_QM_le`).
  Evaluated, `0.03352851`.
-/

set_option autoImplicit false

namespace FormalRV.Audit.IonQ.Failure

open Finset
open FormalRV.Audit.IonQ.Compilation.Exact
open FormalRV.Audit.IonQ.Compilation.Run

variable {v : String → Nat}

theorem iqTc_le (hS : IqField v) : ∀ j, iqTc v j ≤ 32 := by
  intro j
  rcases j with _ | _ | _ | _ | _ | j <;> simp [iqTc, hS.d0, hS.d1, hS.d2, hS.d3, hS.d4]

theorem p_secp (hS : IqField v) : iqP v = 2 ^ 256 - (2 ^ 32 + 977) := by
  unfold iqP; rw [hS.nb, hS.cc]

theorem two_ne_zero_of {p : Nat} (hp : 3 < p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
  exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)

theorem three_ne_zero_of {p : Nat} (hp : 3 < p) : (3 : ZMod p) ≠ 0 := by
  intro h
  have := (ZMod.natCast_eq_zero_iff 3 p).mp (by exact_mod_cast h)
  exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)

/-- **The window's facts at secp256k1's values**, on a curve with `a₁ = a₂ = a₃ = 0`. -/
theorem winFacts_secp (hS : IqField v) [Fact (iqP v).Prime]
    {W : WeierstrassCurve.Affine (ZMod (iqP v))} (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0)
    (ha₃ : W.a₃ = 0) : WinFacts (winPar v) W := by
  have hp3 : 3 < 2 ^ (winPar v).nb - (winPar v).K := by
    show 3 < iqP v; rw [p_secp hS]; norm_num
  have ht := iqTc_le hS
  refine ⟨ha₁, ha₂, ha₃, two_ne_zero_of hp3, three_ne_zero_of hp3, ?_, ?_, ?_,
    iqField_dig hS, ?_, ?_⟩
  · show 1 ≤ v "cc"; rw [hS.cc]; norm_num
  · show v "cc" ≤ 2 ^ v "kappa"; rw [hS.cc, hS.kappa]; norm_num
  · show SqParams (iqTc v) (v "nb") (v "kappa") (v "delta") (v "cc") (v "gwid") (v "rho")
    rw [hS.nb, hS.kappa, hS.delta, hS.cc, hS.gwid, hS.rho]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      fun j ↦ by have := ht j; omega, fun j ↦ by have := ht j; omega,
      fun j ↦ by have := ht j; omega, fun j ↦ by have := ht j; omega, by norm_num⟩
  · show v "tauz" ≤ v "nb"; rw [hS.tauz, hS.nb]; norm_num
  · intro X hX
    show ChainOk (fun i ↦ hsVal (iqSg v i) (iqTc v i) (v "nb") (v "hwid")
        ((X >>> (v "nb" / 2) % 2 ^ (v "nb" / 2)) ^ 2))
        (fun i H ↦ HsExact (iqSg v i) (iqTc v i) (v "nb") (v "hwid")
          ((X >>> (v "nb" / 2) % 2 ^ (v "nb" / 2)) ^ 2) H) 5 0 ∧
      ChainOk (fun i ↦ gVal (iqSg v i) (v "gwid") (v "hwid") (iqTc v i)
          (cmH (iqSg v) (iqTc v) (v "nb") (v "hwid") ((X >>> (v "nb" / 2) % 2 ^ (v "nb" / 2)) ^ 2)))
        (fun i G ↦ GExact (iqSg v i) (v "gwid") (v "hwid") (iqTc v i)
          (cmH (iqSg v) (iqTc v) (v "nb") (v "hwid")
            ((X >>> (v "nb" / 2) % 2 ^ (v "nb" / 2)) ^ 2)) G) 5 0 ∧
      cmG (iqSg v) (iqTc v) (v "nb") (v "gwid") (v "hwid")
        ((X >>> (v "nb" / 2) % 2 ^ (v "nb" / 2)) ^ 2) < 2 ^ v "gwid"
    rw [hS.nb, hS.hwid, hS.gwid]
    exact cmHG_secp (by simp [iqSg, hS.e0]) (by simp [iqSg, hS.e1]) (by simp [iqSg, hS.e2])
      (by simp [iqSg, hS.e3]) (by simp [iqSg, hS.e4]) (by simp [iqTc, hS.d0])
      (by simp [iqTc, hS.d1]) (by simp [iqTc, hS.d2]) (by simp [iqTc, hS.d3])
      (by simp [iqTc, hS.d4]) (sq_lt_pow (Nat.mod_lt _ (by positivity)))

/-- `winA` at secp256k1's values. -/
theorem winA_secp (hS : IqField v) :
    winA (winPar v) = 889678344266076734526005623656438552862949604571758113535155868020176 := by
  simp only [winA, betaS, betaA, betaN, winPar, hS.nb, hS.cc, hS.kappa, hS.delta, hS.tauz]
  norm_num

/-- `winR` at secp256k1's values. -/
theorem winR_secp (hS : IqField v) :
    winR (winPar v) =
      2264635765349789561663513518012299635541123672773458858067343823640744 := by
  simp only [winR, betaA, sqBad, winPar, hS.nb, hS.cc, hS.kappa, hS.delta, hS.rho]
  norm_num

/-- **The failure bound at the paper's point**: with twenty-eight point additions, windows of
`18` and `16` bits, secp256k1's order, and the recorded division and multiplication each failing on
at most the paper's fraction `0.000149304` of the pairs `(u, v)`, `u ≠ 0`, the bound of
`Sample.hp_masks` is at most `p_f = 0.03346`. -/
theorem pf_secp (hS : IqSecp v) (hnW : v "nWin" = 28) {r : Nat}
    (hr : r = Resource.Logical.secpOrder) [Fact (iqP v).Prime]
    (hQD : (QD (winPar v) : ℝ) ≤ 149304 / 10 ^ 9 * ((iqP v : ℝ) * (iqP v - 1)))
    (hQM : (QM (winPar v) : ℝ) ≤ 149304 / 10 ^ 9 * ((iqP v : ℝ) * (iqP v - 1))) :
    (v "nWin" : ℝ) * ((winA (winPar v) : ℝ) / (r - 2 ^ 18 : ℕ) +
        (winR (winPar v) : ℝ) / iqP v +
        4 * ((QD (winPar v) + QM (winPar v) : ℕ) : ℝ) /
          (((r - 2 ^ 18 : ℕ) : ℝ) * ((r - 2 ^ 16 : ℕ) : ℝ))) ≤
      Resource.Logical.pFail := by
  have hp := p_secp hS.toIqField
  have hS' : ((r - 2 ^ 18 : ℕ) : ℝ) =
      115792089237316195423570985008687907852837564279074904382605163141518161232193 := by
    rw [hr]; unfold Resource.Logical.secpOrder; norm_num
  have hM' : ((r - 2 ^ 16 : ℕ) : ℝ) =
      115792089237316195423570985008687907852837564279074904382605163141518161428801 := by
    rw [hr]; unfold Resource.Logical.secpOrder; norm_num
  have hpr : (iqP v : ℝ) =
      115792089237316195423570985008687907853269984665640564039457584007908834671663 := by
    rw [hp]; norm_num
  have hq : ((QD (winPar v) + QM (winPar v) : ℕ) : ℝ) ≤
      2 * (149304 / 10 ^ 9 * ((iqP v : ℝ) * (iqP v - 1))) := by
    push_cast; linarith
  rw [hpr] at hq
  rw [hnW, winA_secp hS.toIqField, winR_secp hS.toIqField, hS', hM', hpr]
  unfold Resource.Logical.pFail
  have hpos : (0 : ℝ) < 115792089237316195423570985008687907852837564279074904382605163141518161232193 *
      115792089237316195423570985008687907852837564279074904382605163141518161428801 := by
    norm_num
  have h4 : 4 * ((QD (winPar v) + QM (winPar v) : ℕ) : ℝ) /
      (115792089237316195423570985008687907852837564279074904382605163141518161232193 *
        115792089237316195423570985008687907852837564279074904382605163141518161428801) ≤
      4 * (2 * (149304 / 10 ^ 9 *
        (115792089237316195423570985008687907853269984665640564039457584007908834671663 *
          (115792089237316195423570985008687907853269984665640564039457584007908834671663 -
            1)))) /
      (115792089237316195423570985008687907852837564279074904382605163141518161232193 *
        115792089237316195423570985008687907852837564279074904382605163141518161428801) :=
    div_le_div_of_nonneg_right (by linarith) hpos.le
  push_cast
  nlinarith [h4]

#verify_clean winFacts_secp
#verify_clean pf_secp

/-- **The replays' facts at secp256k1's values.** -/
theorem gcdFacts_secp (hS : IqField v) : GcdFacts (winPar v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [winPar, hS.nb, hS.cc, hS.kappa, hS.delta, hS.tauz]
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact topAll_secp

/-- `betaD` at secp256k1's values: `2^226`, a fraction `2^-30` of the field. -/
theorem betaD_secp (hS : IqField v) :
    betaD (winPar v) =
      107839792801330954651455166615644789168438666222163559165776160096256 := by
  simp only [betaD, betaA, winPar, hS.nb, hS.cc, hS.kappa, hS.delta, hS.tauz]
  norm_num

/-- `betaM` at secp256k1's values. -/
theorem betaM_secp (hS : IqField v) :
    betaM (winPar v) =
      107839792801330954651455166615644789168438666222163559165789045001075 := by
  simp only [betaM, betaA, winPar, hS.nb, hS.cc, hS.kappa, hS.delta, hS.tauz]
  norm_num

/-- **The failure bound from the records' fraction**: on secp256k1's field, when the binary GCD's
record of `u` is inexact or not generic for at most a fraction `ρ` of the inputs `u ≠ 0`, the
bound of `Sample.hp_masks` is at most its value with the replays' failing pairs replaced by
`GcdCount.card_QD_le` and `card_QM_le`: `2ρ(p − 1)p + (p − 1)(2 + (3·gG − 1)(βD + βM))`. -/
theorem pf_of_rb (hS : IqField v) {r : Nat} [Fact (iqP v).Prime] (ρ : ℝ)
    (hRB : (RB (winPar v) : ℝ) ≤ ρ * ((iqP v : ℝ) - 1)) :
    (v "nWin" : ℝ) * ((winA (winPar v) : ℝ) / (r - 2 ^ 18 : ℕ) +
        (winR (winPar v) : ℝ) / iqP v +
        4 * ((QD (winPar v) + QM (winPar v) : ℕ) : ℝ) /
          (((r - 2 ^ 18 : ℕ) : ℝ) * ((r - 2 ^ 16 : ℕ) : ℝ))) ≤
      (v "nWin" : ℝ) * ((winA (winPar v) : ℝ) / (r - 2 ^ 18 : ℕ) +
        (winR (winPar v) : ℝ) / iqP v +
        4 * (2 * (ρ * ((iqP v : ℝ) - 1)) * iqP v + ((iqP v : ℝ) - 1) *
          (2 + ((3 * (winPar v).gG - 1 : ℕ) : ℝ) *
            ((betaD (winPar v) : ℝ) + betaM (winPar v)))) /
          (((r - 2 ^ 18 : ℕ) : ℝ) * ((r - 2 ^ 16 : ℕ) : ℝ))) := by
  have F := gcdFacts_secp hS
  have hD := card_QD_le F
  have hM := card_QM_le F
  have hP : 2 ^ (winPar v).nb - (winPar v).K = iqP v := rfl
  rw [hP] at hD hM
  have hp1 : 1 ≤ iqP v := (Fact.out : (iqP v).Prime).one_lt.le
  generalize 3 * (winPar v).gG - 1 = n1 at hD hM ⊢
  have hq : ((QD (winPar v) + QM (winPar v) : ℕ) : ℝ) ≤
      2 * (ρ * ((iqP v : ℝ) - 1)) * iqP v + ((iqP v : ℝ) - 1) *
        (2 + (n1 : ℝ) * ((betaD (winPar v) : ℝ) + betaM (winPar v))) := by
    have h := (Nat.cast_le (α := ℝ)).mpr (Nat.add_le_add hD hM)
    push_cast [Nat.cast_sub hp1] at h
    have hpos : (0 : ℝ) ≤ iqP v := Nat.cast_nonneg _
    have h2 : (RB (winPar v) : ℝ) * iqP v ≤ ρ * ((iqP v : ℝ) - 1) * iqP v :=
      mul_le_mul_of_nonneg_right hRB hpos
    push_cast
    linarith
  have hden : (0 : ℝ) ≤ ((r - 2 ^ 18 : ℕ) : ℝ) * ((r - 2 ^ 16 : ℕ) : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h4 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq (by norm_num : (0 : ℝ) ≤ 4))
    hden
  exact mul_le_mul_of_nonneg_left (add_le_add (le_refl _) h4) (Nat.cast_nonneg _)

/-- **The failure bound at the paper's point from the records alone**: with twenty-eight point
additions, windows of `18` and `16` bits and secp256k1's order, when the binary GCD's record of
`u` is inexact or not generic for at most the paper's fraction `0.000149304` of the inputs
`u ≠ 0`, the bound of `Sample.hp_masks` is at most `0.03353`: the replays' failing pairs are
proved (`GcdCount.card_QD_le`, `card_QM_le`). -/
theorem pf_rec_secp (hS : IqSecp v) (hnW : v "nWin" = 28) {r : Nat}
    (hr : r = Resource.Logical.secpOrder) [Fact (iqP v).Prime]
    (hRB : (RB (winPar v) : ℝ) ≤ 149304 / 10 ^ 9 * ((iqP v : ℝ) - 1)) :
    (v "nWin" : ℝ) * ((winA (winPar v) : ℝ) / (r - 2 ^ 18 : ℕ) +
        (winR (winPar v) : ℝ) / iqP v +
        4 * ((QD (winPar v) + QM (winPar v) : ℕ) : ℝ) /
          (((r - 2 ^ 18 : ℕ) : ℝ) * ((r - 2 ^ 16 : ℕ) : ℝ))) ≤ 3353 / 100000 := by
  refine (pf_of_rb hS.toIqField _ hRB).trans ?_
  have hS' : ((r - 2 ^ 18 : ℕ) : ℝ) =
      115792089237316195423570985008687907852837564279074904382605163141518161232193 := by
    rw [hr]; unfold Resource.Logical.secpOrder; norm_num
  have hM' : ((r - 2 ^ 16 : ℕ) : ℝ) =
      115792089237316195423570985008687907852837564279074904382605163141518161428801 := by
    rw [hr]; unfold Resource.Logical.secpOrder; norm_num
  have hpr : (iqP v : ℝ) =
      115792089237316195423570985008687907853269984665640564039457584007908834671663 := by
    rw [p_secp hS.toIqField]; norm_num
  have hG : (winPar v).gG = 134 := hS.gG
  rw [hnW, winA_secp hS.toIqField, winR_secp hS.toIqField, hS', hM', hpr, hG,
    betaD_secp hS.toIqField, betaM_secp hS.toIqField]
  norm_num
#verify_clean pf_rec_secp

end FormalRV.Audit.IonQ.Failure
