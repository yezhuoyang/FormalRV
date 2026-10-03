import FormalRV.Audit.Gidney2025.Semantic.Primes.HoarePrimeStepAdmission
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareContributionBounds

/-! Each prefix of the prime loop fits the actual accumulator binder of gOnePrime.
The reserve for the next iteration follows from the parent's parsed mask budget. -/
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 500000

namespace FormalRV.Audit.Gidney2025.HoarePrimeAccumulatorBounds
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs gPrimesReq gOnePrimeReq)
open HoarePrimeStepAdmission HoareMaskAdmission HoareContributionBounds

def accumulatorBound : SExpr :=
  .sub (.var "trunc") (.mul (.var "W4") (.sub modulusTrunc (.lit 1)))

/-- The bound is taken by the third sum in the actual parsed input assertion. -/
theorem source_accumulator_binder : ∃ (Z Y : SExpr) (body : Ket),
    gOnePrimeReq.assumes.map (fun a ↦ a.ket) =
      some (.sum "z" Z (.sum "y" Y (.sum "a" accumulatorBound body))) := ⟨_, _, _, rfl⟩

/-- The source binder evaluates to natural subtraction under its no-wrap guard
(at `Mtrunc(modN, shT) = n / 2^t ≥ 1`). -/
theorem accumulator_bound_value (F : Nat) (c : Ctx) (trunc windows : Nat)
    (ht : c.lookupVar "trunc" = (trunc : ℂ)) (hw : c.lookupVar "W4" = (windows : ℂ))
    (n t : Nat) (hn : c.lookupVar "modN" = (n : ℂ)) (hsh : c.lookupVar "shT" = (t : ℂ))
    (hM : 0 < n / 2 ^ t)
    (hfit : windows * (n / 2 ^ t - 1) ≤ trunc) :
    SExpr.evalF gDefs (F + 1) c accumulatorBound =
      ((trunc - windows * (n / 2 ^ t - 1) : Nat) : ℂ) :=
  valN_sub _ _ _ _ _ _ _ (valN_var _ _ _ _ _ ht)
    (valN_mul _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hw)
      (valN_sub _ _ _ _ _ _ 1 (truncated_modulus_value F _ _ _ hn hsh) (valN_lit _ _ _ _) hM))
    hfit

/-- The already accumulated contribution leaves enough room for the next prime. -/
theorem prefix_reserve (F : Nat) (c : Ctx) (v : String → Nat) (i s a : Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (hi : i < v "P")
    (hs : s < 2 ^ v "maskBits") (ha : a ≤ i * v "W4" * (v "modN" / 2 ^ v "shT" - 1))
    (hreq : SProp'.holds gDefs (F + 1) c gPrimesReq.requires) :
    s + a < v "trunc" - v "W4" * (v "modN" / 2 ^ v "shT" - 1) := by
  have hb := (accumulator_reserve_of_primes F c v hv hreq).1
  have hmul := Nat.mul_le_mul_right (v "W4" * (v "modN" / 2 ^ v "shT" - 1))
    (Nat.succ_le_of_lt hi)
  have hnext : s + a + v "W4" * (v "modN" / 2 ^ v "shT" - 1) < v "trunc" := by nlinarith
  omega

/-- This range fact concerns the parsed prefix expression and parsed callee bound,
including their actual evaluator contexts. No state-transition premise is used. -/
theorem actual_prefix_fits_binder (F : Nat) (c : Ctx) (v : String → Nat)
    (i s : Nat) (Y : SExpr)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (hi : i < v "P")
    (hs : s < 2 ^ v "maskBits")
    (hreq : SProp'.holds gDefs (F + 1) c gPrimesReq.requires) :
    s + toN (SExpr.evalF gDefs (F + 1) c (.app "approxResidue" [.lit i, Y])) <
      toN (SExpr.evalF gDefs (F + 1) (stepCtx c v i) accumulatorBound) := by
  obtain ⟨a, ha, he⟩ := residue_value_bounded (F + 1) c (.lit i) Y i (v "W4")
    (fun f ↦ valN_lit gDefs f c i) (hv "W4") (v "modN") (v "shT") (hv "modN") (hv "shT")
  have hM := HoareMaskAdmission.mtrunc_pos_of_primes F c v hv hreq
  have hr := (accumulator_reserve_of_primes F c v hv hreq).2
  have hc := step_values c v i hv
  have vt : (stepCtx c v i).lookupVar "trunc" = (v "trunc" : ℂ) := by
    simpa [stepValues] using hc "trunc"
  have vw : (stepCtx c v i).lookupVar "W4" = (v "W4" : ℂ) := by
    simpa [stepValues] using hc "W4"
  have vn : (stepCtx c v i).lookupVar "modN" = (v "modN" : ℂ) := by
    simpa [stepValues] using hc "modN"
  have vs : (stepCtx c v i).lookupVar "shT" = (v "shT" : ℂ) := by
    simpa [stepValues] using hc "shT"
  have hlimit : SExpr.evalF gDefs (F + 1) (stepCtx c v i) accumulatorBound =
      ((v "trunc" - v "W4" * (v "modN" / 2 ^ v "shT" - 1) : Nat) : ℂ) :=
    accumulator_bound_value F _ _ _ vt vw _ _ vn vs hM (by omega)
  rw [he, hlimit, toN_natCast, toN_natCast]
  exact prefix_reserve F c v i s a hv hi hs ha hreq

#verify_clean source_accumulator_binder
#verify_clean accumulator_bound_value
#verify_clean prefix_reserve
#verify_clean actual_prefix_fits_binder
end FormalRV.Audit.Gidney2025.HoarePrimeAccumulatorBounds
