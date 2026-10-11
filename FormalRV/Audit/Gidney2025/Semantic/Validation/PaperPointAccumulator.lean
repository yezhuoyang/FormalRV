import FormalRV.Audit.Gidney2025.Semantic.Validation.PaperPointRequires
import FormalRV.Audit.Gidney2025.Semantic.Composition.AccumulatorDeviation
import FormalRV.Shor.Witness.RSA2048Residue.Distinct

/-!
# The accumulator word at the RSA-2048 paper point (finding S2, stage 6, theorem T4)

`Composition.AccumulatorDeviation.eA_near_eI_of_crtUnits` needs, besides the parsed `requires`,
the reconstruction law `CrtUnits` of the prime table, which the `requires` does not state.  At
the paper point both are proved:

* `paper_point_crtUnits`: the 21696 entries of `TR.pr` are primes (`prime_and_order`, the Lucas
  certificates) and pairwise distinct (`primes_getD_inj`), so the law holds;
* `paper_point_accumulator`: for every value function the point's context `pctx` realizes, every
  exponent word `y < 2^1280` and every mask value `s`, the program's accumulator word `eA` is
  within cyclic distance `168516` of the ideal word `eI`, modulo `N >> 2015 = 4753864465`.

No hypothesis is left at the point.
-/

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 16000000

namespace FormalRV.Audit.Gidney2025.PaperPointAccumulator

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open ResourceProof (gDefs)
open WitnessPoint (gAdmDefs_is_gDefs gAdmTopReq_is_gTopReq)
open PaperPointTables (TR pctx tables_at pv_P pv_m pv_w1 pv_W1 pv_W4 pv_f pv_trunc)
open PaperPointRequires (paper_point_satisfies_parsed_requires)
open HoareResidueReconstruction (CrtUnits crtUnits_of_distinct_primes)
open TopFramed (trow trow_requires eA eI accDelta devDelta_paper_point eA_near_eI_of_crtUnits)
open FormalRV.Shor.Program.Gidney2025Residue (devNum)
open FormalRV.Shor.Witness.RSA2048Residue (prime_and_order primes_getD_inj)

/-- ★ **The paper point's prime table satisfies the reconstruction law**: its 21696 entries are
distinct primes. -/
theorem paper_point_crtUnits : CrtUnits TR 21696 :=
  crtUnits_of_distinct_primes TR 21696 (fun i hi => (prime_and_order i hi).1) primes_getD_inj

/-- ★★ **T4 at the RSA-2048 paper point, with no hypothesis left.** For every exponent word of
`m = 1280` bits and every mask value, the accumulator word is within cyclic distance `168516` of
the ideal word, on the circle of `trunc = N >> 2015 = 4753864465` points. -/
theorem paper_point_accumulator (u : String → Nat) (hu : ∀ s, pctx.lookupVar s = (u s : ℂ))
    (y : Nat) (hy : y < 2 ^ 1280) (s : Nat) :
    devNum 4753864465 (eA TR u (y, s)) (eI u (y, s)) ≤ 168516 := by
  have V (name : String) (n : Nat) (h : pctx.lookupVar name = ((n : Nat) : ℂ)) : u name = n := by
    exact_mod_cast (hu name).symm.trans h
  have hP := V "P" 21696 pv_P
  have hm := V "m" 1280 pv_m
  have hw1 := V "w1" 6 pv_w1
  have hW1 := V "W1" 214 pv_W1
  have hW4 := V "W4" 5 pv_W4
  have hf := V "f" 33 pv_f
  have htr := V "trunc" 4753864465 pv_trunc
  have hreq : SProp'.holds gDefs (0 + 44000) pctx trow.requires := by
    have h := paper_point_satisfies_parsed_requires 0
    rw [gAdmDefs_is_gDefs, gAdmTopReq_is_gTopReq] at h
    exact trow_requires ▸ h
  have h := eA_near_eI_of_crtUnits (0 + 44000) pctx TR u hu tables_at hreq
    (by rw [hP, hW1, hw1]; norm_num) (by rw [hP]; exact paper_point_crtUnits) y
    (by rw [hm]; exact hy) s
  unfold accDelta at h
  rw [hP, hW4, htr, hf, devDelta_paper_point] at h
  exact h

#verify_clean paper_point_crtUnits
#verify_clean paper_point_accumulator

end FormalRV.Audit.Gidney2025.PaperPointAccumulator
