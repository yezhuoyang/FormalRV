import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Bindings
import FormalRV.Audit.GidneyEkera2021.Semantic.Bindings.Bindings
import FormalRV.QParamSpec.GenvCongr

/-!
# Parsed source of the Zhou et al. 2025 logical program

`Zhou2025.prog` is the Gidney–Ekerå windowed arithmetic that Zhou et al. (arXiv:2505.15907v1,
Sec. 3.2) describe by reference, at their Table II parameters, driven by iterative phase
estimation in groups of `w_exp` exponent bits (their Fig. 5(a)). These declarations bind the
parsed file (its gadgets, program, definitions and top specification `zhTop`) and show that
every imported arithmetic gadget is the GE2021 one, so the existing GE2021 resource and semantic
theorems apply to it unchanged. The new recycled-window driver `zhRecycled` is outside that
closure.

This binds the logical program only. The paper's transversal-gate execution, atom movement and
correlated decoding have no FormalRV representation and are not certified here.
No `sorry`, no `axiom`, no `native_decide`.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Zhou2025.Semantic

open FormalRV.QParam.GateLang
open FormalRV.QParam
open FormalRV.QParamSpec.GenvCongr
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets)

prog_env zhGadgets from "FormalRV/Audit/Zhou2025/Zhou2025.prog"
prog_def zhProgram from "FormalRV/Audit/Zhou2025/Zhou2025.prog"
qparmspec_defs zhDefs from "FormalRV/Audit/Zhou2025/Zhou2025.prog"
qparmspec_def zhTop from "FormalRV/Audit/Zhou2025/Zhou2025.prog" for "zhou2025"

/-- All imported contracts use GE2021's parsed definition environment. -/
theorem zhou_arithmetic_definitions :
    zhDefs = FormalRV.Audit.GidneyEkera2021.SemanticProof.geDefs := rfl

/-- …which is the table GE2021's resource and layout lemmas evaluate in. -/
theorem zhou_resource_definitions :
    zhDefs = FormalRV.Audit.GidneyEkera2021.ResourceProof.geDefs := rfl

/-- The imported arithmetic closure: every GE2021 gadget the driver can reach. -/
def importedArithmeticNames : List String :=
  ["cosetPrepFromZero", "gePrepareRunways", "geInsertRunways", "geInsertRunway", "geShiftUp",
    "geSubRunway", "mulInPlaceConst", "mulAccConst", "mulAccConstLow", "mulFromLowConst",
    "ctrlAddConst", "addConstInto", "cPrepMasked", "cPrepConst", "cxCascade", "accYSwapG",
    "relocAdder", "relocMajChain", "relocUmaChainRev", "cuccaroMAJ", "cuccaroUMA", "hadamards",
    "holdCtrl", "gMultiplicationRwLoaded", "gMultiplyAddRwLoaded", "gLaRwAtLoaded",
    "copyWindowTo", "geFoldOne", "geUnfoldOne", "geFoldRunways", "geUnfoldRunways",
    "geCopyFoldedWindow", "gLaRunwayAt", "gRunwayAdd", "unaryQROMSegCoh",
    "ge2021UnlookPhaseup", "maskedPhaseParity", "ge2021Unlookup", "powerProduct",
    "powerProductRelease"]

/-- Every named member resolves to a parsed implementation. -/
theorem zhou_arithmetic_present :
    importedArithmeticNames.all
      (fun name => (zhGadgets.find? (fun d => d.name == name)).isSome) = true := rfl

/-- The driver is present and is not one of GE2021's gadgets. -/
theorem zhou_driver_is_not_a_ge_gadget :
    (zhGadgets.find? (fun d => d.name == "zhRecycled")).isSome = true
      ∧ (geGadgets.find? (fun d => d.name == "zhRecycled")).isSome = false := ⟨rfl, rfl⟩

/-- Equality covers each callee recursively, including reverse calls and mapped calls. -/
theorem zhou_arithmetic_environment :
    GenvAgree zhGadgets geGadgets importedArithmeticNames where
  find n hn := by
    simp only [importedArithmeticNames, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl <;> rfl
  closed n hn d hd x hx := by
    simp only [importedArithmeticNames, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl <;> (conv at hd => lhs; whnf) <;> cases hd <;>
      simp_all [callNames, importedArithmeticNames, resolved, isRev, dropRev] <;> tauto
  resolve n hn := by
    simp only [importedArithmeticNames, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl <;> decide

/-- The imported arithmetic elaborates identically for every fuel, environment and placement. -/
theorem zhou_arithmetic_elab (aenv : ArrEnv) (fuel : Nat) (env : VarEnv) (body : Circ)
    (hbody : ∀ name ∈ callNames body, name ∈ importedArithmeticNames) :
    elabAt zhGadgets aenv fuel env body = elabAt geGadgets aenv fuel env body := by
  simp only [elabAt_eq_instantiate]
  exact instantiate_genv_congr zhou_arithmetic_environment aenv fuel env body hbody

#verify_clean zhou_arithmetic_definitions
#verify_clean zhou_resource_definitions
#verify_clean zhou_arithmetic_present
#verify_clean zhou_driver_is_not_a_ge_gadget
#verify_clean zhou_arithmetic_environment
#verify_clean zhou_arithmetic_elab

end FormalRV.Audit.Zhou2025.Semantic
