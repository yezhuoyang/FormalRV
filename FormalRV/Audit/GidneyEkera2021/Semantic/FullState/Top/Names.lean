import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Top.IqftBand

/-!
# The parsed top row of `ge2021Ideal` and define-table congruence

This module parses the top program `ge2021Ideal` of `GE2021.prog` (`newTop`). A parsed assertion
reads the define tables only through its names, so it holds in one table exactly when it holds in
another that agrees on those names (`QParamSpec.Hoare.assertionHolds_defEnv_congr`).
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

end GEFullStatePilot

