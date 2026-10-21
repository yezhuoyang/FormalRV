import FormalRV.Audit.Beverland2022.Semantic.Bindings.Source
import FormalRV.Audit.GidneyEkera2021.Semantic.Bindings.Bindings
import FormalRV.QParamSpec.GenvCongr

/-!
# Semantic transport of the imported arithmetic

The entire imported dependency closure agrees with GE2021. Therefore arbitrary finite
elaboration fuel, arrays, parameter environments and call placements produce the same circuit.
This includes measurements and their conditional corrections. The new recycled-window driver
is deliberately outside this closure and needs its own composition proof.
-/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Beverland2022.Semantic

open FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open CxGenvCongr
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets)

/-- All imported contracts use the same parsed definition environment. -/
theorem beverland_arithmetic_definitions :
    bvDefs = FormalRV.Audit.GidneyEkera2021.SemanticProof.geDefs := rfl

/-- The imported arithmetic closure, excluding Beverland's new orchestration. -/
def importedArithmeticNames : List String :=
  ["cosetPrepFromZero", "gePrepareRunways", "geInsertRunways", "geInsertRunway", "geShiftUp",
    "geSubRunway", "mulInPlaceConst", "mulAccConst", "mulAccConstLow", "mulFromLowConst",
    "ctrlAddConst", "addConstInto", "cPrepMasked", "cPrepConst", "cxCascade", "accYSwapG",
    "relocAdder", "relocMajChain", "relocUmaChainRev", "cuccaroMAJ", "cuccaroUMA", "hadamards",
    "holdCtrl", "gMultiplicationRwLoaded", "gMultiplyAddRwLoaded", "gLaRwAtLoaded",
    "copyWindowTo", "geFoldOne", "geUnfoldOne", "geFoldRunways", "geUnfoldRunways",
    "geCopyFoldedWindow", "gLaRunwayAt", "gRunwayAdd", "unaryQROMSegCoh",
    "ge2021UnlookPhaseup", "maskedPhaseParity", "ge2021Unlookup", "powerProduct",
    "powerProductRelease", "readout"]

/-- Every named member resolves to a real parsed implementation. -/
theorem beverland_arithmetic_present :
    importedArithmeticNames.all
      (fun name => (bvGadgets.find? (fun d => d.name == name)).isSome) = true := rfl

/-- Equality covers each callee recursively, including reverse calls and mapped calls. -/
theorem beverland_arithmetic_environment :
    GenvAgree bvGadgets geGadgets importedArithmeticNames where
  find n hn := by
    simp only [importedArithmeticNames, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl <;> rfl
  closed n hn d hd x hx := by
    simp only [importedArithmeticNames, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl <;> (conv at hd => lhs; whnf) <;> cases hd <;>
      simp_all [callNames, importedArithmeticNames, resolved, isRev, dropRev] <;> tauto
  resolve n hn := by
    simp only [importedArithmeticNames, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl <;> decide

/-- The imported arithmetic elaborates identically for every fuel and environment. -/
theorem beverland_arithmetic_elab (aenv : ArrEnv) (fuel : Nat) (env : VarEnv) (body : Circ)
    (hbody : ∀ name ∈ callNames body, name ∈ importedArithmeticNames) :
    elabAt bvGadgets aenv fuel env body = elabAt geGadgets aenv fuel env body := by
  simp only [elabAt_eq_instantiate]
  exact instantiate_genv_congr beverland_arithmetic_environment aenv fuel env body hbody

#verify_clean beverland_arithmetic_definitions
#verify_clean beverland_arithmetic_present
#verify_clean beverland_arithmetic_environment
#verify_clean beverland_arithmetic_elab

end FormalRV.Audit.Beverland2022.Semantic
