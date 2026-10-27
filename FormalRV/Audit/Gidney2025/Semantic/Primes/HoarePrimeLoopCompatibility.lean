import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.State.HoareLoop3Power
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoarePrimeReduction
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoarePrimeAdmission

/-!
# The prime loop's reduction/exponentiation compatibility law

This module discharges the prime loop's parsed reduction/exponentiation compatibility law. The recurrence
meanings are proved independently and joined at the source boundary: `source_compatibility` shows that the
nested source expressions agree at every admitted input exponent, and `compatibility_of_top` discharges the
caller clause `compatibilityClause` from the canonical top guard, which states the clause itself in its
per-prime conjunct.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.Gidney2025.HoarePrimeLoopCompatibility
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs gTopReq gApproxReq gPrimesReq pAt_app_value)
open HoarePrimeArithmetic HoareLoop3Power HoareDlogTables

def compatibilityFuel (F D cl wa wb : Nat) : Nat :=
  F + 2 * (wa - 2) + wb + 2 * (D - cl) + 20

def compatibilityBody : SProp' := .cmp .eq
  (.app "pyLoop3" [.var "w3", .var "W3a", .var "W3b", .var "i",
    .mod (.app "pyLoop2" [.var "D", .var "cl",
      .sub (.app "pAt" [.var "i"]) (.lit 1), .var "x0"])
      (.pow (.lit 2) (.var "cl"))])
  (.app "powMod" [.app "gpAt" [.var "i"], .var "x0", .app "pAt" [.var "i"]])

def compatibilityClause : SProp' := .allLt "i" (.var "P")
  (.allLt "x0" (.mul (.sub (.app "pAt" [.var "i"]) (.lit 1))
    (.pow (.lit 2) (.sub (.var "D") (.var "cl")))) compatibilityBody)

/-- The actual nested source expressions agree at every admitted input exponent. -/
theorem source_compatibility (F : Nat) (c : Ctx) (D cl w wa wb i x0 : Nat)
    (hD : c.lookupVar "D" = (D : ℂ)) (hclv : c.lookupVar "cl" = (cl : ℂ))
    (hw : c.lookupVar "w3" = (w : ℂ)) (ha : c.lookupVar "W3a" = (wa : ℂ))
    (hb : c.lookupVar "W3b" = (wb : ℂ)) (hi : c.lookupVar "i" = (i : ℂ))
    (hxv : c.lookupVar "x0" = (x0 : ℂ))
    (T : Tables) (hT : T.At c) (hp : 1 < T.pr i)
    (hferm : T.gr i ^ (T.pr i - 1) % T.pr i = 1)
    (hcl : cl ≤ D) (hwa : 2 ≤ wa) (hclw : cl ≤ wa * w)
    (hwidth : T.pr i - 1 < 2 ^ cl) (hcap : T.pr i ≤ 2 ^ (wb * w))
    (hx : x0 < (T.pr i - 1) * 2 ^ (D - cl)) :
    SProp'.holds gDefs (compatibilityFuel F D cl wa wb) c compatibilityBody := by
  let G := F + 2 * (wa - 2) + wb + 13
  have hpi := pAt_app_value (2 * (D - cl) + G + 3) c (.var "i") i
    (valN_var _ _ _ _ _ hi) T.pr hT.1
  have hloop := Loop2LoopValue.gPyLoop2_value G c _ _ _ _ D cl (T.pr i - 1) x0
    (valN_var _ _ _ _ _ hD) (valN_var _ _ _ _ _ hclv)
    (valN_sub _ _ _ _ _ _ 1 hpi (valN_lit _ _ _ _) (by omega))
    (valN_var _ _ _ _ _ hxv) hcl
  have hred := valN_mod gDefs (2 * (D - cl) + G + 6) c _ _ _ (2 ^ cl) hloop
    (valN_pow _ _ _ _ _ 2 cl (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hclv))
    (Nat.two_pow_pos cl)
  rw [Loop2Reduction.loop_low_eq_remainder D cl (T.pr i - 1) x0 hcl
    (by omega) hwidth hx] at hred
  have hredWidth : x0 % (T.pr i - 1) < 2 ^ (wa * w) :=
    ((Nat.mod_lt _ (by omega)).trans hwidth).trans_le
      (Nat.pow_le_pow_right (by omega) hclw)
  have hleft := pyLoop3_full_power (F + 2 * (D - cl) + 10) c
    (.var "w3") (.var "W3a") (.var "W3b") (.var "i")
    (.mod (.app "pyLoop2" [.var "D", .var "cl",
      .sub (.app "pAt" [.var "i"]) (.lit 1), .var "x0"])
      (.pow (.lit 2) (.var "cl"))) w wa wb i
    (x0 % (T.pr i - 1)) T hT hp (valN_var _ _ _ _ _ hw) (valN_var _ _ _ _ _ ha)
    (valN_var _ _ _ _ _ hb) (valN_var _ _ _ _ _ hi) (by
      rw [show F + 2 * (D - cl) + 10 + 2 * (wa - 2) + wb + 9 =
        2 * (D - cl) + G + 6 by dsimp [G]; omega]
      exact hred) hwa hcap hredWidth
  rw [show F + 2 * (D - cl) + 10 + 2 * (wa - 2) + wb + 10 =
    compatibilityFuel F D cl wa wb by unfold compatibilityFuel; omega] at hleft
  let H := F + 2 * (wa - 2) + wb + 2 * (D - cl) + 17
  have hpf := pAt_app_value H c (.var "i") i (valN_var _ _ _ _ _ hi) T.pr hT.1
  have hgf := gpAt_app_value H c (.var "i") i (valN_var _ _ _ _ _ hi) T.gr hT.2.1
  have hright := powMod_app_value (H + 2) c _ _ _ (T.gr i) x0 (T.pr i)
    hgf (valN_var _ _ _ _ _ hxv) hpf hp
  change SExpr.evalF gDefs (compatibilityFuel F D cl wa wb) c _ = _ at hright
  have hpower := Loop2Reduction.reduction_preserves_power D cl (T.pr i - 1) x0
    (T.gr i) (T.pr i) hcl (by omega) hwidth hx hferm
  rw [Loop2Reduction.loop_low_eq_remainder D cl (T.pr i - 1) x0 hcl
    (by omega) hwidth hx] at hpower
  exact holds_eq _ _ _ _ _ _ _ hleft hright hpower

/-- Both caller rows require exactly the compatibility clause proved here. -/
theorem compatibility_clause_of_callees (de : DefEnv) (F : Nat) (c : Ctx) :
    (SProp'.holds de F c gApproxReq.requires → SProp'.holds de F c compatibilityClause) ∧
      (SProp'.holds de F c gPrimesReq.requires → SProp'.holds de F c compatibilityClause) := by
  constructor <;> intro hreq
  · unfold gApproxReq at hreq
    simp only [compatibilityClause, compatibilityBody, SProp'.holds] at hreq ⊢
    intro i hi
    repeat' first
      | (have hp := hfield i hi
         exact hp.2.2.2.2.2.2.2)
      | obtain ⟨hfield, hreq⟩ := hreq
  · unfold gPrimesReq at hreq
    simp only [compatibilityClause, compatibilityBody, SProp'.holds] at hreq ⊢
    intro i hi
    repeat' first
      | (have hp := hfield i hi
         exact hp.2.2.2.2.2.2.2)
      | obtain ⟨hfield, hreq⟩ := hreq

/-- Discharge the actual caller clause from the canonical top guard. Since 2026-09-30 the top
guard states the clause itself (propagated verbatim from `spec gApproxModexp`, together with
`W3a*w3 ≤ cl` in place of `cl ≤ W3a*w3`), so it is read off the per-prime conjunct. -/
theorem compatibility_of_top (F : Nat) (c : Ctx) (v : String → Nat)
    (_hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (htop : SProp'.holds gDefs
      (compatibilityFuel F (v "D") (v "cl") (v "W3a") (v "W3b")) c gTopReq.requires) :
    SProp'.holds gDefs
      (compatibilityFuel F (v "D") (v "cl") (v "W3a") (v "W3b")) c compatibilityClause := by
  unfold gTopReq at htop
  simp only [compatibilityClause, compatibilityBody, SProp'.holds] at htop ⊢
  intro i hi
  repeat' first
    | (have hp := hfield i hi
       exact hp.2.2.2.2.2.2.2)
    | obtain ⟨hfield, htop⟩ := htop

#verify_clean source_compatibility
#verify_clean compatibility_clause_of_callees
#verify_clean compatibility_of_top
end FormalRV.Audit.Gidney2025.HoarePrimeLoopCompatibility
