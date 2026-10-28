import FormalRV.Audit.CainXu2026.Semantic.ModExp.HoareModExpInput
import FormalRV.Audit.GidneyEkera2021.Semantic.ModExp.HoareLoadedStateSource
import FormalRV.QParamSpec.Congr.DefEnvCongr

/-!
# Cain–Xu modexp output tensor

This module defines `outputWriter`, the parsed output tensor of the Cain–Xu modexp call, as the source
writer at the post-state words of the finite-register recurrence, and lists the source `define`s the
recurrence uses (`definitions`). The source evaluator and the arithmetic recurrence are reused, with no
circuit hypothesis.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.CainXu2026.HoareModExpOutput
open FormalRV.Framework FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.QParamSpec.DefCongr
open HoareModExpInput
open ProgramProof (cxDefs)
open FormalRV.Audit.GidneyEkera2021.HoareLoadedStateSource (postLow postHigh)
open FormalRV.Audit.GidneyEkera2021.HoareLoadedStateValue (stateN state_bound)
open FormalRV.Audit.GidneyEkera2021.HoareLoadedModExpWriters (familyKet)

private def definitions : List String :=
  ["geModState", "geModStep", "geMulP", "geMulW", "gePassSum"]

def outputWriter : Writer := sourceWriter postLow postHigh false
end FormalRV.Audit.CainXu2026.HoareModExpOutput
