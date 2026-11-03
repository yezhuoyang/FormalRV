import FormalRV.Audit.Gidney2025.Semantic.Composition.Top.TopStart
import FormalRV.Audit.Gidney2025.Semantic.Composition.Success.IdealWord
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareResidueWindowWord
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareResidueReconstruction
import FormalRV.Shor.Program.Gidney2025ResidueDeviation
import FormalRV.Shor.EkeraHastad.SourceEvent

/-!
# Accumulator word against the ideal word (theorem T4)

This module proves theorem T4 of finding S2, stage 6: the accumulator word stays near the ideal word.
After the approximate modexp the accumulator holds `eA = (s + Σ table entries) mod trunc` (`TopStart`),
and the ideal masked state holds `eI = (s + f(y) >> t) mod (N >> t)` (`IdealWord`). Under the parsed
`requires` of `gidney2025` the two words are within cyclic distance `accDelta` modulo `trunc = N >> t`,
for every exponent word `y < 2^m` and mask value `s` (`eA_near_eI_of_top`, and over the family of the
masked state `eA_near_eI_on_S2_of_top`). `devDelta_paper_point` evaluates the budget at the RSA-2048
point.

## The reconstruction law

The statement is false without the reconstruction law `CrtUnits` (`HoareResidueReconstruction`). The
program states it (finding S12 of docs/maintenance/SOUNDNESS_AUDIT_2026-10-10.md): the 65th and last
conjunct of the parsed `requires` is `∀ i < P . contribOf(resProd(P), pAt(i)) % pAt(i) = 1` (`c64`), and
`crtUnits_of_top` reads `CrtUnits T (u "P")` off it. Two forms of each result are kept:

* `eA_near_eI_of_crtUnits`, `eA_near_eI_on_S2`: the law is an explicit hypothesis on the instance's
  tables; these forms also serve a table whose law is known some other way
  (`crtUnits_of_distinct_primes`);
* `eA_near_eI_of_top`, `eA_near_eI_on_S2_of_top`: no hypothesis besides the parsed `requires`.

Every other fact is read off the parsed `requires` in both.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025.TopFramed

open HoareDlogTables (Tables)
open scoped BigOperators
open Finset
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs gTopReq)
open OnePrimeFramed (conj holds_conj)
open PrimesFramed (pre)
open ApproxFramed (aFuel)
open HoareContributionValues (crtCoefficient resProdN residuePrefix contributionValue
  windowContribution_eq resProd_app_value)
open HoareResidueWindowWord (wordX)
open HoareResidueReconstruction (CrtUnits crt_sum_of_crtUnits crtClause holds_crtClause_iff)
open FormalRV.Shor.Program.Gidney2025Residue (devNum devDelta devNum_mod_left devNum_mod_right
  devNum_add_left windowed_sum_deviation)
open FormalRV.Shor.EkeraHastad.SourceEvent (bmodAbsBody evalF_bmodAbs bmodAbs_nat_eq_abs_cresid)

/-- The row `trow` and the resource row `gTopReq` parse the same `requires`. -/
theorem trow_requires : trow.requires = gTopReq.requires := rfl

/-- The 65th and last conjunct of the parsed `requires` is the residue-system clause
`∀ i < P . contribOf(resProd(P), pAt(i)) % pAt(i) = 1` (finding S12). -/
theorem c64 : conj 64 trow.requires = crtClause := rfl

/-- **The deviation budget of the instance**, in units of the truncated modulus: the design's
`δ = A·(1 + (T+1)/2^f) + 1`, rounded down, at `A = P·W4` table entries and `T = trunc`. -/
def accDelta (u : String → Nat) : Nat := devDelta (u "P" * u "W4") (u "trunc") (u "f")

/-- The budget at the RSA-2048 point: `P = 20980`, `W4 = 5`, `trunc = N >> 2015`, `f = 33`. -/
theorem devDelta_paper_point : devDelta (20980 * 5) 4753864465 33 = 162955 := by decide

/-- The top's fuel (`topFuel F u = aFuel (F + 1) (uA u)`) covers the evaluation of every prime's
residue label. -/
theorem residue_fuel_le (F : Nat) (u : String → Nat) :
    2 * u "P" + u "W1" + u "w1" + 14 ≤ aFuel F (uA u) := by
  unfold aFuel PrimesFramed.pFuel
  rw [uA_ne u "P" (by decide), uA_ne u "W1" (by decide), uA_ne u "w1" (by decide)]
  omega

section top
variable (FL : Nat) (c : Ctx) (T : Tables) (u : String → Nat)
  (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hTab : T.At c)
  (hr : SProp'.holds gDefs FL c trow.requires)
include hu hTab hr

/-- The `requires` conjunct `2^f * bmodAbs(resProd(P), modN) < modN`, decoded at the instance's
primes: `Δ_N(L) < 2^-f`. -/
theorem deviation_of_top (hFL : 4 ≤ FL) (hN : 0 < u "modN") :
    2 ^ u "f" * (if resProdN T (u "P") % u "modN" < (u "modN" + 1) / 2
        then resProdN T (u "P") % u "modN" else u "modN" - resProdN T (u "P") % u "modN") <
      u "modN" := by
  obtain ⟨F, rfl⟩ : ∃ F, FL = F + 4 := ⟨FL - 4, by omega⟩
  have hd : gDefs.find? (fun p => p.1 == "bmodAbs") =
      some ("bmodAbs", ⟨["u", "nMod"], [], bmodAbsBody "u" "nMod"⟩) := rfl
  have hres := resProd_app_value F c (.var "P") (u "P") T hTab (valN_var _ _ _ _ _ (hu "P"))
  have hb : SExpr.evalF gDefs (F + 4) c
      (.app "bmodAbs" [.app "resProd" [.var "P"], .var "modN"]) =
      (((if resProdN T (u "P") % u "modN" < (u "modN" + 1) / 2
        then resProdN T (u "P") % u "modN" else u "modN" - resProdN T (u "P") % u "modN" :
          Nat)) : ℂ) := by
    rw [evalF_bmodAbs gDefs (F + 3) c "u" "nMod" (by decide) _ _ (resProdN T (u "P")) (u "modN")
      hN hd hres (valN_var _ _ _ _ _ (hu "modN")), ← bmodAbs_nat_eq_abs_cresid _ _ hN]
    exact Int.cast_natCast _
  exact lt_of_holds gDefs (F + 4) c _ _ _ (u "modN")
    (evalF_mul_nat _ _ _ _ _ _ _
      (valN_pow _ _ _ _ _ 2 (u "f") (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hu "f"))) hb)
    (valN_var _ _ _ _ _ (hu "modN")) (holds_conj _ _ _ 62 _ hr)

/-- **The reconstruction law, from the parsed `requires`** (finding S12). The 65th conjunct
`∀ i < P . contribOf(resProd(P), pAt(i)) % pAt(i) = 1`, decoded at the instance's primes (each at
least `2`, by the per-prime clause): every coefficient is `1` modulo its own prime. -/
theorem crtUnits_of_top (hFL : 4 ≤ FL) : CrtUnits T (u "P") := by
  obtain ⟨F, rfl⟩ : ∃ F, FL = F + 4 := ⟨FL - 4, by omega⟩
  have hg : SProp'.holds gDefs (F + 4) c gTopReq.requires := trow_requires ▸ hr
  have h := holds_conj gDefs (F + 4) c 64 _ hr
  rw [c64] at h
  exact (holds_crtClause_iff F c T hTab (u "P") (hu "P") fun i hi =>
    (HoarePrimeAdmission.prime_values_of_top (F + 2) c u hu T hTab hg i hi).1).mp h

/-- Every prime fits the `W4` loop-4 windows of `w4` bits (`pAt(i) ≤ 2^ell`,
`ell + 1 ≤ W4*w4`). -/
theorem prime_fits_windows (hFL : 2 ≤ FL) : ∀ i < u "P", T.pr i ≤ 2 ^ (u "W4" * u "w4") := by
  intro i hi
  obtain ⟨F, rfl⟩ : ∃ F, FL = F + 2 := ⟨FL - 2, by omega⟩
  have h9 : u "ell" + 1 ≤ u "W4" * u "w4" := le_of_holds gDefs (F + 2) c _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hu "ell")) (evalF_lit_any _ _ _ _))
    (evalF_mul_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hu "W4")) (valN_var _ _ _ _ _ (hu "w4")))
    (holds_conj _ _ _ 9 _ hr)
  have hp := HoarePrimeAdmission.prime_values_of_top F c u hu T hTab (trow_requires ▸ hr) i hi
  exact hp.2.2.1.trans (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- The accumulated residue of the `P` primes is the windowed table sum at the window word:
prime `i` contributes, per loop-4 window `j`, the truncated entry selected by window `j` of
`X(y) mod pAt(i)`. -/
theorem pre_eq_table_sum (hFL : 2 * u "P" + u "W1" + u "w1" + 14 ≤ FL) (y : Nat) :
    pre T (uA u) (u "P") y =
      ∑ i ∈ range (u "P"), ∑ j ∈ range (u "W4"),
        crtCoefficient (resProdN T (u "P")) (T.pr i) * 2 ^ (j * u "w4") *
          (wordX u y % T.pr i / 2 ^ (j * u "w4") % 2 ^ u "w4") % resProdN T (u "P") % u "modN" /
            2 ^ u "shT" % (u "modN" / 2 ^ u "shT") := by
  have hg : SProp'.holds gDefs FL c gTopReq.requires := trow_requires ▸ hr
  obtain ⟨F, hF⟩ : ∃ F, FL = F + 2 := ⟨FL - 2, by omega⟩
  have hN : 0 < u "modN" := by
    have := HoareDlogAdmission.modN_gt_one_of_top (F + 1) c u hu (hF ▸ hg)
    omega
  have hXL := (HoareResidueWindowWord.wordX_lt_pow FL c u hu hg (by omega) y).trans_le
    (HoareResidueWindowWord.pow_le_resProd FL c u hu hg T hTab (by omega))
  have hL : 0 < resProdN T (u "P") := by omega
  unfold pre residuePrefix contributionValue
  simp only [uA_ne u "P" (by decide), uA_ne u "D" (by decide), uA_ne u "w1" (by decide),
    uA_ne u "W1" (by decide), uA_ne u "W4" (by decide), uA_ne u "w4" (by decide),
    uA_ne u "modN" (by decide), uA_ne u "shT" (by decide)]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j _ => ?_
  have hi' := mem_range.mp hi
  have hp := HoarePrimeAdmission.prime_values_of_top F c u hu T hTab (hF ▸ hg) i hi'
  rw [HoareResidueWindowWord.residueValue_eq_wordX FL c u hu hg T hTab hFL i hi' y,
    windowContribution_eq T _ _ _ _ i j _ (by have := hp.1; omega) hL hN]

/-- **T4 with the reconstruction law as a hypothesis.** Under the parsed `requires` of
`gidney2025` and `CrtUnits` (stated on the instance's tables; `eA_near_eI_of_top` reads it off the
`requires`), for every exponent word `y < 2^m` and mask value `s`, the program's accumulator word
`eA` is within cyclic distance `accDelta` (modulo `trunc = N >> t`) of the ideal word `eI`. -/
theorem eA_near_eI_of_crtUnits (hFL : 2 * u "P" + u "W1" + u "w1" + 14 ≤ FL)
    (hcrt : CrtUnits T (u "P")) (y : Nat) (hy : y < 2 ^ u "m") (s : Nat) :
    devNum (u "trunc") (eA T u (y, s)) (eI u (y, s)) ≤ accDelta u := by
  have hg : SProp'.holds gDefs FL c gTopReq.requires := trow_requires ▸ hr
  obtain ⟨F, hF⟩ : ∃ F, FL = F + 2 := ⟨FL - 2, by omega⟩
  have hN : 0 < u "modN" := by
    have := HoareDlogAdmission.modN_gt_one_of_top (F + 1) c u hu (hF ▸ hg)
    omega
  have htr : u "trunc" = u "modN" / 2 ^ u "shT" :=
    HoareMaskAdmission.trunc_eq_of_top (F + 1) c u hu (hF ▸ hg)
  have hXL := (HoareResidueWindowWord.wordX_lt_pow FL c u hu hg (by omega) y).trans_le
    (HoareResidueWindowWord.pow_le_resProd FL c u hu hg T hTab (by omega))
  have hsum := crt_sum_of_crtUnits hcrt
    (fun i hi => (HoarePrimeAdmission.prime_values_of_top F c u hu T hTab (hF ▸ hg) i hi).1)
    (wordX u y)
  have hdev := windowed_sum_deviation T.pr (fun i => crtCoefficient (resProdN T (u "P")) (T.pr i))
    (u "P") (u "W4") (u "w4") (u "modN") (u "shT") (u "f") (wordX u y)
    (prime_fits_windows FL c T u hu hTab hr (by omega)) hsum hXL
    (deviation_of_top FL c T u hu hTab hr (by omega) hN)
  have hf : fExact u y = wordX u y % u "modN" :=
    (HoareResidueWindowWord.wordX_mod_modN FL c u hu hg y hy).symm
  unfold accDelta eA eI tModN
  rw [htr, devNum_mod_left, devNum_mod_right, devNum_add_left,
    pre_eq_table_sum FL c T u hu hTab hr hFL y, hf]
  exact hdev

/-- The same over the family of the masked state, `PrimesFramed.SxQ u`: every member `(y, s)` with
`y < 2^m` and `s < 2^maskBits`. -/
theorem eA_near_eI_on_S2 (hFL : 2 * u "P" + u "W1" + u "w1" + 14 ≤ FL)
    (hcrt : CrtUnits T (u "P")) :
    ∀ x ∈ PrimesFramed.SxQ u, devNum (u "trunc") (eA T u x) (eI u x) ≤ accDelta u := fun x hx =>
  eA_near_eI_of_crtUnits FL c T u hu hTab hr hFL hcrt x.1
    (mem_range.mp (mem_product.mp hx).1) x.2

/-- **T4, from the parsed `requires` alone** (finding S12). For every exponent word
`y < 2^m` and mask value `s`, the program's accumulator word `eA` is within cyclic distance
`accDelta` (modulo `trunc = N >> t`) of the ideal word `eI`. No hypothesis on the tables is left:
the reconstruction law is the 65th conjunct (`crtUnits_of_top`). -/
theorem eA_near_eI_of_top (hFL : 2 * u "P" + u "W1" + u "w1" + 14 ≤ FL)
    (y : Nat) (hy : y < 2 ^ u "m") (s : Nat) :
    devNum (u "trunc") (eA T u (y, s)) (eI u (y, s)) ≤ accDelta u :=
  eA_near_eI_of_crtUnits FL c T u hu hTab hr hFL
    (crtUnits_of_top FL c T u hu hTab hr (by omega)) y hy s

/-- The same over the family of the masked state, `PrimesFramed.SxQ u`, from the parsed `requires`
alone. -/
theorem eA_near_eI_on_S2_of_top (hFL : 2 * u "P" + u "W1" + u "w1" + 14 ≤ FL) :
    ∀ x ∈ PrimesFramed.SxQ u, devNum (u "trunc") (eA T u x) (eI u x) ≤ accDelta u :=
  eA_near_eI_on_S2 FL c T u hu hTab hr hFL (crtUnits_of_top FL c T u hu hTab hr (by omega))

end top

#verify_clean devDelta_paper_point
#verify_clean residue_fuel_le
#verify_clean deviation_of_top
#verify_clean crtUnits_of_top
#verify_clean prime_fits_windows
#verify_clean pre_eq_table_sum
#verify_clean eA_near_eI_of_crtUnits
#verify_clean eA_near_eI_on_S2
#verify_clean eA_near_eI_of_top
#verify_clean eA_near_eI_on_S2_of_top

end FormalRV.Audit.Gidney2025.TopFramed
