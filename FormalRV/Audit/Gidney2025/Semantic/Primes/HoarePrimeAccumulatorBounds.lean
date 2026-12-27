import FormalRV.Audit.Gidney2025.Semantic.Primes.HoarePrimeStepAdmission

/-!
# Range of the `gOnePrime` accumulator binder

This module shows that the accumulator binder of `gOnePrime` ranges over every word below `trunc`
(`source_accumulator_binder`, `accumulator_bound_value`), and that each prefix of the prime loop, reduced
modulo `trunc`, is such a word (`actual_prefix_fits_binder`). No state-transition premise is used.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 500000

namespace FormalRV.Audit.Gidney2025.HoarePrimeAccumulatorBounds
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs gPrimesReq gOnePrimeReq)
open HoarePrimeStepAdmission HoareMaskAdmission

def accumulatorBound : SExpr := .var "trunc"

/-- The bound is taken by the third sum in the actual parsed input assertion. -/
theorem source_accumulator_binder : ∃ (Z Y : SExpr) (body : Ket),
    gOnePrimeReq.assumes.map (fun a ↦ a.ket) =
      some (.sum "z" Z (.sum "y" Y (.sum "a" accumulatorBound body))) := ⟨_, _, _, rfl⟩

/-- The source binder evaluates to the accumulator modulus. -/
theorem accumulator_bound_value (F : Nat) (c : Ctx) (trunc : Nat)
    (ht : c.lookupVar "trunc" = (trunc : ℂ)) :
    SExpr.evalF gDefs F c accumulatorBound = (trunc : ℂ) :=
  valN_var _ _ _ _ _ ht

/-- The accumulator modulus is positive: the parent row bounds it below by the truncated modulus,
which is at least one. -/
theorem trunc_pos_of_primes (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hreq : SProp'.holds gDefs (F + 1) c gPrimesReq.requires) : 0 < v "trunc" :=
  lt_of_lt_of_le (mtrunc_pos_of_primes F c v hv hreq) (mtrunc_le_of_primes F c v hv hreq)

/-- This range fact concerns the parsed prefix expression, reduced modulo `trunc`, and the parsed
callee bound, including their actual evaluator contexts. No state-transition premise is used. -/
theorem actual_prefix_fits_binder (F : Nat) (c : Ctx) (v : String → Nat)
    (i s : Nat) (Y : SExpr)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hreq : SProp'.holds gDefs (F + 1) c gPrimesReq.requires) :
    (s + toN (SExpr.evalF gDefs (F + 1) c (.app "approxResidue" [.lit i, Y]))) % v "trunc" <
      toN (SExpr.evalF gDefs (F + 1) (stepCtx c v i) accumulatorBound) := by
  have vt : (stepCtx c v i).lookupVar "trunc" = (v "trunc" : ℂ) := by
    simpa [stepValues] using! step_values c v i hv "trunc"
  rw [accumulator_bound_value (F + 1) _ _ vt, toN_natCast]
  exact Nat.mod_lt _ (trunc_pos_of_primes F c v hv hreq)

#verify_clean source_accumulator_binder
#verify_clean accumulator_bound_value
#verify_clean trunc_pos_of_primes
#verify_clean actual_prefix_fits_binder
end FormalRV.Audit.Gidney2025.HoarePrimeAccumulatorBounds
