import FormalRV.Audit.Gidney2025.Semantic.Primes.HoarePrimeArithmetic
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareDlogTables
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop2.Composition.Loop2Reduction

/-!
# The prime loop's reduction preserves the modular power

This module shows that the prime loop's reduction preserves the modular power its next gadget must compute
(`source_reduction_preserves_prime_power`): the expression passed from reduction to modular exponentiation
has the same modular power as the unreduced exponent. Both sides are evaluated from the canonical source
definitions, without assuming that identity.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 500000

namespace FormalRV.Audit.Gidney2025.HoarePrimeReduction
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs pAt_app_value)
open HoarePrimeArithmetic HoareDlogTables

/-- The exact expression passed from reduction to modular exponentiation has
the same modular power as the unreduced exponent, without assuming that identity. -/
theorem source_reduction_preserves_prime_power (F : Nat) (c : Ctx) (D cl i x0 : Nat)
    (hD : c.lookupVar "D" = (D : ℂ)) (hclv : c.lookupVar "cl" = (cl : ℂ))
    (hi : c.lookupVar "i" = (i : ℂ)) (hxv : c.lookupVar "x0" = (x0 : ℂ))
    (T : Tables) (hT : T.At c) (hp : 1 < T.pr i) (hferm : T.gr i ^ (T.pr i - 1) % T.pr i = 1)
    (hcl : cl ≤ D) (hwidth : T.pr i - 1 < 2 ^ cl)
    (hx : x0 < (T.pr i - 1) * 2 ^ (D - cl)) :
    SProp'.holds gDefs (2 * (D - cl) + F + 9) c (.cmp .eq
      (.app "powMod" [.app "gpAt" [.var "i"],
        .mod (.app "pyLoop2" [.var "D", .var "cl",
          .sub (.app "pAt" [.var "i"]) (.lit 1), .var "x0"])
          (.pow (.lit 2) (.var "cl")), .app "pAt" [.var "i"]])
      (.app "powMod" [.app "gpAt" [.var "i"], .var "x0", .app "pAt" [.var "i"]])) := by
  have hpi := pAt_app_value (2 * (D - cl) + F + 5) c (.var "i") i
    (valN_var _ _ _ _ _ hi) T.pr hT.1
  have hloop := Loop2LoopValue.gPyLoop2_value (F + 2) c _ _ _ _ D cl (T.pr i - 1) x0
    (valN_var _ _ _ _ _ hD) (valN_var _ _ _ _ _ hclv)
    (valN_sub _ _ _ _ _ _ 1 hpi (evalF_lit_any _ _ _ _) (by omega))
    (valN_var _ _ _ _ _ hxv) hcl
  have hmod := valN_mod gDefs (2 * (D - cl) + F + 8) c _ _ _ (2 ^ cl) hloop
    (valN_pow _ _ _ _ _ 2 cl (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hclv))
    (Nat.two_pow_pos cl)
  rw [Loop2Reduction.loop_low_eq_remainder D cl (T.pr i - 1) x0 hcl
    (by omega) hwidth hx] at hmod
  have hpf := pAt_app_value (2 * (D - cl) + F + 6) c (.var "i") i
    (valN_var _ _ _ _ _ hi) T.pr hT.1
  have hgf := gpAt_app_value (2 * (D - cl) + F + 6) c (.var "i") i
    (valN_var _ _ _ _ _ hi) T.gr hT.2.1
  have hleft := powMod_app_value (2 * (D - cl) + F + 8) c _ _ _ (T.gr i)
    (x0 % (T.pr i - 1)) (T.pr i) hgf hmod hpf hp
  have hright := powMod_app_value (2 * (D - cl) + F + 8) c _ _ _ (T.gr i)
    x0 (T.pr i) hgf (valN_var _ _ _ _ _ hxv) hpf hp
  have hpower := Loop2Reduction.reduction_preserves_power D cl (T.pr i - 1) x0
    (T.gr i) (T.pr i) hcl (by omega) hwidth hx hferm
  rw [Loop2Reduction.loop_low_eq_remainder D cl (T.pr i - 1) x0 hcl
    (by omega) hwidth hx] at hpower
  exact holds_eq _ _ _ _ _ _ _ hleft hright hpower

#verify_clean source_reduction_preserves_prime_power
end FormalRV.Audit.Gidney2025.HoarePrimeReduction
