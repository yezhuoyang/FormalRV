import FormalRV.QParamSpecPPM.BinaryResourceTactics
import FormalRV.QParamSpecPPM.LegacyOperationResources

/-! The three legacy QROM gadgets instantiate one binary resource certificate. Their
control parameters, operand arithmetic, and SSA numbering are read from their own files. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.RecursiveQromClients

open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open BinaryRetainedResources ResourceUsage ResourceExpressions
open FormalRV.Shor.Program.GateLang (GExpr VarEnv ArrEnv)

qppm_operation_gadget_def lookup from "FormalRV/Examples/Lookup/Lookup.qppm"
  for "unaryQROMSegCoh"
qppm_operation_gadget_def exampleLookup from "FormalRV/Examples/Lookup/LookupLegacy.qppm"
  for "unaryQROMSegCoh"
qppm_operation_gadget_def cain from "FormalRV/Audit/CainXu2026/CainXu2026.qppm"
  for "unaryQROMSegCoh"

def lookupCapsule : Capsule lookup.gadget "d" "W" := by
  qppm_binary_capsule (⟨6, 8, 0⟩ : Cost) overhead (⟨79, 82, 7⟩ : Cost)

def exampleCapsule : Capsule exampleLookup.gadget "d" "W" := by
  qppm_binary_capsule (⟨6, 8, 0⟩ : Cost) overhead (⟨79, 82, 7⟩ : Cost)

def cainCapsule : Capsule cain.gadget "d" "W" := by
  qppm_binary_capsule (⟨6, 8, 0⟩ : Cost) overhead (⟨79, 82, 7⟩ : Cost)

theorem lookup_found : lookup.file.gadgets.find? (fun g ↦ g.name == lookup.gadget.name) =
    some lookup.gadget := rfl

theorem example_found : exampleLookup.file.gadgets.find?
    (fun g ↦ g.name == exampleLookup.gadget.name) = some exampleLookup.gadget := rfl

theorem cain_found : cain.file.gadgets.find? (fun g ↦ g.name == cain.gadget.name) =
    some cain.gadget := rfl

#verify_clean lookupCapsule
#verify_clean exampleCapsule
#verify_clean cainCapsule
#verify_clean lookup_found
#verify_clean example_found
#verify_clean cain_found

end FormalRV.Audit.CompilationApproximation_2026_09_05.RecursiveQromClients
