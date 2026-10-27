import FormalRV.QParamSpec.Congr.DefEnvCongr

/-!
# Source proposition semantics across agreeing define environments

This module transports the source proposition semantics across a checked define closure.
`SProp'.appsOf` collects the definition names a proposition applies, and `holds_defEnv_congr` shows that
`SProp'.holds` gives the same answer under two define environments that agree on, and are closed over,
a list containing those names.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.QParamSpec.DefCongr

open Meaning

def SProp'.appsOf : SProp' → List String
  | .tt | .ff => []
  | .cmp _ a b => SExpr.appsOf a ++ SExpr.appsOf b
  | .not p => SProp'.appsOf p
  | .and p q | .or p q | .imp p q | .iff p q => SProp'.appsOf p ++ SProp'.appsOf q
  | .allLt _ b p | .exLt _ b p => SExpr.appsOf b ++ SProp'.appsOf p
  | .allAmp _ p => SProp'.appsOf p

theorem holds_defEnv_congr (de1 de2 : DefEnv) (names : List String)
    (agree : DefAgreeOn de1 de2 names) (closed : DefClosedOn de1 names) (fuel : Nat) :
    ∀ p : SProp', (∀ name ∈ SProp'.appsOf p, name ∈ names) → ∀ c : Ctx,
      SProp'.holds de1 fuel c p ↔ SProp'.holds de2 fuel c p := by
  have E := evalF_defEnv_congr de1 de2 names agree closed fuel
  intro p
  induction p with
  | tt | ff => intro _ _; rfl
  | cmp op a b =>
    intro h c
    simp only [SProp'.appsOf] at h
    simp only [SProp'.holds, E a (memL h) c, E b (memR h) c]
  | not p ih =>
    intro h c
    simp only [SProp'.appsOf] at h
    simp only [SProp'.holds, ih h c]
  | and p q ihp ihq | or p q ihp ihq | imp p q ihp ihq | iff p q ihp ihq =>
    intro h c
    simp only [SProp'.appsOf] at h
    simp only [SProp'.holds, ihp (memL h) c, ihq (memR h) c]
  | allLt name bound p ih | exLt name bound p ih =>
    intro h c
    simp only [SProp'.appsOf] at h
    simp only [SProp'.holds, E bound (memL h) c, ih (memR h)]
  | allAmp name p ih =>
    intro h c
    simp only [SProp'.appsOf] at h
    simp only [SProp'.holds, ih h]

#verify_clean holds_defEnv_congr

end FormalRV.QParamSpec.QParamSpec.DefCongr
