import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Top.IqftBand

/-!
# The parsed top row of `ge2021Ideal` and define-table congruence

This module parses the top program `ge2021Ideal` of `GE2021.prog` (`newTop`) and proves
`assertionHolds_congr`: a parsed assertion reads the define tables only through its names, so it holds
in one table exactly when it holds in another that agrees on those names.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## The top-level row's definitions: production and proposed tables agree

The proposed source only adds defines. Every define the top row reaches (its `requires`,
`ensures` and `outcomes`, closed under the bodies) resolves to the same entry in both tables, so the
production decoders of the top `requires` and the production bound apply to the proposed row. -/

namespace GEFullStatePilot

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.DefCongr (DefAgreeOn DefClosedOn CallsWithin evalF_defEnv_congr
  holds_defEnv_congr)
open FormalRV.QParamSpec.Hoare
open GEWordContract

qparmspec_def newTop from
  "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "ge2021Ideal"

/-- a parsed assertion reads the tables only through its names -/
theorem assertionHolds_congr (de₁ de₂ : DefEnv) (names : List String)
    (hag : DefAgreeOn de₁ de₂ names) (hcl : DefClosedOn de₁ names)
    (fuel dim : Nat) (a : Option Assertion)
    (ha : ∀ p ∈ a.toList, ∀ x ∈ FormalRV.QParamSpec.QParamSpec.DefCongr.Assertion.appsOf p,
      x ∈ names)
    (c : Ctx) (ρ : DensityMat dim) :
    AssertionHolds de₁ fuel c dim a ρ ↔ AssertionHolds de₂ fuel c dim a ρ := by
  cases a with
  | none => rfl
  | some p =>
    have hp := ha p (by simp)
    unfold AssertionHolds postHolds
    dsimp only
    cases hw : Assertion.asWriter p with
    | none =>
      exact FormalRV.QParamSpec.QParamSpec.DefCongr.satisfiesKetStab_defEnv_congr de₁ de₂
        names hag hcl fuel dim p.ket hp c ρ
    | some w =>
      have he : p.ket = .w w := FormalRV.QParamSpec.QParamSpec.CtxCongr.asWriter_spec hw
      exact FormalRV.QParamSpec.QParamSpec.DefCongr.satisfiesWriter_defEnv_congr de₁ de₂ names hag
        hcl fuel dim w (by simpa only [FormalRV.QParamSpec.QParamSpec.DefCongr.Assertion.appsOf, he,
          FormalRV.QParamSpec.QParamSpec.DefCongr.Ket.appsOf] using hp) c ρ

end GEFullStatePilot

