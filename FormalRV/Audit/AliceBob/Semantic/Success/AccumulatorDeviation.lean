import FormalRV.Audit.AliceBob.Semantic.Success.WindowResidues
import FormalRV.Audit.Gidney2025.Semantic.Composition.Success.AccumulatorDeviation

/-!
# Accumulator word against the ideal word, from the `requires` of `alicebob`

This module proves theorem T4 of Gidney2025's success bound
(`Composition/Success/AccumulatorDeviation`) from the `requires` of `alicebob` (`abtrow.requires`):
the accumulator word `eA` of the approximate modexp stays within cyclic distance `accDelta u` of the
ideal word `eI`, modulo `trunc = N >> t`, for every exponent word `y < 2^m` and mask value `s`
(`ab_eA_near_eI`, and over the family of the masked state `ab_eA_near_eI_on_S2`). The words, the
budget `accDelta` and the reconstruction law `CrtUnits` are Gidney2025's definitions.

The clauses read are the residue system's: the deviation clause 62 (`ab_deviation`), the
reconstruction law of clause 64 (`ab_crtUnits`), the prime clause 25 and the window residues of
`WindowResidues`. Every prime fits the `W4` loop-4 windows of `w4` bits (`ab_prime_fits_windows`):
`pAt(i) ≤ 2^ell` of clause 25 and clause 9 of `alicebob`, `ell ≤ W4*w4`. Gidney2025's clause 9,
`ell + 1 ≤ W4*w4`, is not used.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.AliceBob.Semantic.Success

open scoped BigOperators
open Finset
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.TopFramed
open FormalRV.Audit.AliceBob.Semantic.Top
open ResourceProof (gDefs)
open OnePrimeFramed (conj holds_conj)
open PrimesFramed (pre)
open HoareDlogTables (Tables)
open HoareContributionValues (crtCoefficient resProdN residuePrefix contributionValue
  windowContribution_eq resProd_app_value)
open HoareResidueWindowWord (wordX)
open HoareResidueReconstruction (CrtUnits crt_sum_of_crtUnits crtClause holds_crtClause_iff)
open FormalRV.Shor.Program.Gidney2025Residue (devNum devDelta devNum_mod_left devNum_mod_right
  devNum_add_left windowed_sum_deviation)
open FormalRV.Shor.EkeraHastad.SourceEvent (bmodAbsBody evalF_bmodAbs bmodAbs_nat_eq_abs_cresid)

/-- Clause 62, `2^f * bmodAbs(resProd(P), modN) < modN`, decoded at the instance's primes:
`Δ_N(L) < 2^-f`. -/
theorem ab_deviation (FL : Nat) (c : Ctx) (T : Tables) (u : String → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hTab : T.At c)
    (hr : SProp'.holds gDefs FL c abtrow.requires) (hFL : 4 ≤ FL) (hN : 0 < u "modN") :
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
    (valN_var _ _ _ _ _ (hu "modN")) (ab_clause (F + 4) c hr 62)

/-- The reconstruction law, from clause 64, `∀ i < P . contribOf(resProd(P), pAt(i)) % pAt(i) = 1`,
decoded at the instance's primes (each at least `2`, by clause 25): every coefficient is `1`
modulo its own prime. -/
theorem ab_crtUnits (FL : Nat) (c : Ctx) (T : Tables) (u : String → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hTab : T.At c)
    (hr : SProp'.holds gDefs FL c abtrow.requires) (hFL : 4 ≤ FL) : CrtUnits T (u "P") := by
  obtain ⟨F, rfl⟩ : ∃ F, FL = F + 4 := ⟨FL - 4, by omega⟩
  have h := ab_clause (F + 4) c hr 64
  rw [c64] at h
  exact (holds_crtClause_iff F c T hTab (u "P") (hu "P") fun i hi =>
    (ab_prime_values (F + 2) c u hu T hTab hr i hi).1).mp h

/-- Every prime fits the `W4` loop-4 windows of `w4` bits: `pAt(i) ≤ 2^ell` (clause 25) and
`ell ≤ W4*w4` (clause 9 of `alicebob`). -/
theorem ab_prime_fits_windows (FL : Nat) (c : Ctx) (T : Tables) (u : String → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hTab : T.At c)
    (hr : SProp'.holds gDefs FL c abtrow.requires) (hFL : 2 ≤ FL) :
    ∀ i < u "P", T.pr i ≤ 2 ^ (u "W4" * u "w4") := by
  intro i hi
  obtain ⟨F, rfl⟩ : ∃ F, FL = F + 2 := ⟨FL - 2, by omega⟩
  have h9 : u "ell" ≤ u "W4" * u "w4" := le_of_holds gDefs (F + 2) c _ _ _ _
    (valN_var _ _ _ _ _ (hu "ell"))
    (evalF_mul_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hu "W4")) (valN_var _ _ _ _ _ (hu "w4")))
    (abtrow_conj9 ▸ holds_conj _ _ _ 9 _ hr)
  have hp := ab_prime_values F c u hu T hTab hr i hi
  exact hp.2.2.1.trans (Nat.pow_le_pow_right (by norm_num) h9)

/-- The accumulated residue of the `P` primes is the windowed table sum at the window word:
prime `i` contributes, per loop-4 window `j`, the truncated entry selected by window `j` of
`X(y) mod pAt(i)`. -/
theorem ab_pre_eq_table_sum (FL : Nat) (c : Ctx) (T : Tables) (u : String → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hTab : T.At c)
    (hr : SProp'.holds gDefs FL c abtrow.requires)
    (hFL : 2 * u "P" + u "W1" + u "w1" + 14 ≤ FL) (y : Nat) :
    pre T (uA u) (u "P") y =
      ∑ i ∈ range (u "P"), ∑ j ∈ range (u "W4"),
        crtCoefficient (resProdN T (u "P")) (T.pr i) * 2 ^ (j * u "w4") *
          (wordX u y % T.pr i / 2 ^ (j * u "w4") % 2 ^ u "w4") % resProdN T (u "P") % u "modN" /
            2 ^ u "shT" % (u "modN" / 2 ^ u "shT") := by
  obtain ⟨F, hF⟩ : ∃ F, FL = F + 2 := ⟨FL - 2, by omega⟩
  have hN : 0 < u "modN" := by
    have := ab_modN_gt_one (F + 1) c u hu (hF ▸ hr)
    omega
  have hXL := (ab_wordX_lt_pow FL c u hu hr (by omega) y).trans_le
    (ab_pow_le_resProd FL c u hu hr T hTab (by omega))
  have hL : 0 < resProdN T (u "P") := by omega
  unfold pre residuePrefix contributionValue
  simp only [uA_ne u "P" (by decide), uA_ne u "D" (by decide), uA_ne u "w1" (by decide),
    uA_ne u "W1" (by decide), uA_ne u "W4" (by decide), uA_ne u "w4" (by decide),
    uA_ne u "modN" (by decide), uA_ne u "shT" (by decide)]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j _ => ?_
  have hi' := mem_range.mp hi
  have hp := ab_prime_values F c u hu T hTab (hF ▸ hr) i hi'
  rw [ab_residueValue_eq_wordX FL c u hu hr T hTab hFL i hi' y,
    windowContribution_eq T _ _ _ _ i j _ (by have := hp.1; omega) hL hN]

/-- **T4 with the reconstruction law as a hypothesis.** Under the `requires` of `alicebob` and
`CrtUnits` on the instance's tables, for every exponent word `y < 2^m` and mask value `s`, the
accumulator word `eA` is within cyclic distance `accDelta` (modulo `trunc = N >> t`) of the ideal
word `eI`. -/
theorem ab_eA_near_eI_of_crtUnits (FL : Nat) (c : Ctx) (T : Tables) (u : String → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hTab : T.At c)
    (hr : SProp'.holds gDefs FL c abtrow.requires)
    (hFL : 2 * u "P" + u "W1" + u "w1" + 14 ≤ FL)
    (hcrt : CrtUnits T (u "P")) (y : Nat) (hy : y < 2 ^ u "m") (s : Nat) :
    devNum (u "trunc") (eA T u (y, s)) (eI u (y, s)) ≤ accDelta u := by
  obtain ⟨F, hF⟩ : ∃ F, FL = F + 2 := ⟨FL - 2, by omega⟩
  have hN : 0 < u "modN" := by
    have := ab_modN_gt_one (F + 1) c u hu (hF ▸ hr)
    omega
  have htr : u "trunc" = u "modN" / 2 ^ u "shT" := ab_trunc_eq (F + 1) c u hu (hF ▸ hr)
  have hXL := (ab_wordX_lt_pow FL c u hu hr (by omega) y).trans_le
    (ab_pow_le_resProd FL c u hu hr T hTab (by omega))
  have hsum := crt_sum_of_crtUnits hcrt
    (fun i hi => (ab_prime_values F c u hu T hTab (hF ▸ hr) i hi).1) (wordX u y)
  have hdev := windowed_sum_deviation T.pr (fun i => crtCoefficient (resProdN T (u "P")) (T.pr i))
    (u "P") (u "W4") (u "w4") (u "modN") (u "shT") (u "f") (wordX u y)
    (ab_prime_fits_windows FL c T u hu hTab hr (by omega)) hsum hXL
    (ab_deviation FL c T u hu hTab hr (by omega) hN)
  have hf : fExact u y = wordX u y % u "modN" :=
    (ab_wordX_mod_modN FL c u hu hr y hy).symm
  unfold accDelta eA eI tModN
  rw [htr, devNum_mod_left, devNum_mod_right, devNum_add_left,
    ab_pre_eq_table_sum FL c T u hu hTab hr hFL y, hf]
  exact hdev

/-- The same over the family of the masked state, `PrimesFramed.SxQ u`: every member `(y, s)` with
`y < 2^m` and `s < 2^maskBits`. -/
theorem ab_eA_near_eI_on_S2_of_crtUnits (FL : Nat) (c : Ctx) (T : Tables) (u : String → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hTab : T.At c)
    (hr : SProp'.holds gDefs FL c abtrow.requires)
    (hFL : 2 * u "P" + u "W1" + u "w1" + 14 ≤ FL) (hcrt : CrtUnits T (u "P")) :
    ∀ x ∈ PrimesFramed.SxQ u, devNum (u "trunc") (eA T u x) (eI u x) ≤ accDelta u := fun x hx =>
  ab_eA_near_eI_of_crtUnits FL c T u hu hTab hr hFL hcrt x.1
    (mem_range.mp (mem_product.mp hx).1) x.2

/-- **T4, from the `requires` of `alicebob` alone.** For every exponent word `y < 2^m` and mask
value `s`, the accumulator word `eA` is within cyclic distance `accDelta` (modulo
`trunc = N >> t`) of the ideal word `eI`; the reconstruction law is clause 64 (`ab_crtUnits`). -/
theorem ab_eA_near_eI (FL : Nat) (c : Ctx) (T : Tables) (u : String → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hTab : T.At c)
    (hr : SProp'.holds gDefs FL c abtrow.requires)
    (hFL : 2 * u "P" + u "W1" + u "w1" + 14 ≤ FL) (y : Nat) (hy : y < 2 ^ u "m") (s : Nat) :
    devNum (u "trunc") (eA T u (y, s)) (eI u (y, s)) ≤ accDelta u :=
  ab_eA_near_eI_of_crtUnits FL c T u hu hTab hr hFL
    (ab_crtUnits FL c T u hu hTab hr (by omega)) y hy s

/-- The same over the family of the masked state, `PrimesFramed.SxQ u`, from the `requires` of
`alicebob` alone. -/
theorem ab_eA_near_eI_on_S2 (FL : Nat) (c : Ctx) (T : Tables) (u : String → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hTab : T.At c)
    (hr : SProp'.holds gDefs FL c abtrow.requires)
    (hFL : 2 * u "P" + u "W1" + u "w1" + 14 ≤ FL) :
    ∀ x ∈ PrimesFramed.SxQ u, devNum (u "trunc") (eA T u x) (eI u x) ≤ accDelta u :=
  ab_eA_near_eI_on_S2_of_crtUnits FL c T u hu hTab hr hFL
    (ab_crtUnits FL c T u hu hTab hr (by omega))

#verify_clean ab_deviation
#verify_clean ab_crtUnits
#verify_clean ab_prime_fits_windows
#verify_clean ab_pre_eq_table_sum
#verify_clean ab_eA_near_eI_of_crtUnits
#verify_clean ab_eA_near_eI_on_S2_of_crtUnits
#verify_clean ab_eA_near_eI
#verify_clean ab_eA_near_eI_on_S2

end FormalRV.Audit.AliceBob.Semantic.Success
