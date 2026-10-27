import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.HoareLoop4LoopWriters

/-!
# Fourth-loop source-row module boundary

This module keeps the fourth loop's source-row module boundary and declares nothing in its namespace
`HoareLoop4LoopContract`. It contains no proof that uses callee-body locality, and none of the claims that
depended on such proofs; it does not prove the whole-parent composition.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace FormalRV.Audit.Gidney2025.HoareLoop4LoopContract

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.Hoare
open ResourceProof (gDefs gGadgets gL4Req)
open HoareLoop4StepCells (fuel)
open HoareLoop4Admission (LoopGuard stepSize stepValues)
open HoareLoop4LoopLowering (command stepCmd)
open HoareLoop4LoopCells (family input output)
open HoareLoop4LoopFamily (context values context_values family_density)
open HoareLoop4LoopWriters (input_basis output_basis accumulator_eq_prefix
  source_input_mem source_output_mem)
open HoareLoop4LoopCoherent (discard discard_bounds step_layout)
open HoareLoop4LoopAdmission (guard_of_requires)


end FormalRV.Audit.Gidney2025.HoareLoop4LoopContract
