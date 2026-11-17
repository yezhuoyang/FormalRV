import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Bindings
import FormalRV.QParamSpec.GenvCongr

/-!
# The program's gadgets

`abGadgets` is the gadget table of `AliceBob.prog`, read off the file. The 47 gadgets it takes
from `Gidney2025.prog` by `use` are Gidney2025's, recursively (`ab_g25_environment`): a body that
calls only them elaborates as in Gidney2025 (`ab_g25_elab`), so every lowering the Gidney2025 audit
proves for them holds in this program. Among them are the steps of the exponent's reduction and of
its inverse, `gLoop2Step` and `gUnloop2Step`, which this program calls on a window.

The gadgets written for this program are not among them: the reduction of the exponent and its
inverse (`abReduce`, `abUnreduce`), the body of one prime (`abOnePrime`), the loop over the primes
(`abPrimes`) and the approximate modular exponentiation (`abApproxModexp`). `ab_own_gadgets`
states that they are in the table.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

namespace FormalRV.Audit.AliceBob.Semantic

open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt elabAt_eq_instantiate)
open CxGenvCongr (GenvAgree callNames resolved instantiate_genv_congr)
open FormalRV.Audit.Gidney2025.ResourceProof (gGadgets)

prog_env abGadgets from "FormalRV/Audit/AliceBob/AliceBob.prog"

/-- the Gidney2025 gadgets this program uses -/
def g25Names : List String :=
  ["gidneyAddNoCarry", "gidneyForward", "gidneyForwardProp", "gidneyFirst", "gidneyInterior",
    "gidneyLast", "finalCxCascade", "gidneyMeasInteriorRev", "gidneyMeasFirstRev", "gGradientPrep",
    "gQftStage", "gQftMeasure", "gLoop1", "gLoop2Step", "gUnloop2Step",
    "gLoop3Step", "gLoop3", "gLoop4Step", "gLoop4", "gUnloop3Step", "gUnloop3HalfA", "gUnloop3HalfB",
    "gUnloop3Round", "gUnloop3Rounds", "gUnloop3", "mxDescending", "mzDescending", "lookupPP",
    "ventCorrectAt", "gidneyModAddSub", "gidneyModAddBack", "gidneyModAddBackRec", "gidneyAddMeasured",
    "gidneyMeasReverse", "gidneyMeasLastRev", "prepMaskedP", "prepConst", "conditionalAddPNC",
    "addConstMeasured", "addConstNoCarry", "gidneyCompare", "cxCascade", "scatterBand", "powerProduct",
    "powerProductRelease", "accYSwapG", "tailAfterPrimes"]

theorem g25Names_length : g25Names.length = 47 := rfl

theorem g25Names_find : ∀ n ∈ g25Names, GadgetEnv.find abGadgets n = GadgetEnv.find gGadgets n := by
  intro n hn
  simp only [g25Names, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
    <;> rfl

theorem g25Names_closed : ∀ n ∈ g25Names, ∀ d, GadgetEnv.find abGadgets n = some d →
    ∀ x ∈ callNames d.body, x ∈ g25Names := by
  intro n hn d hd x hx
  simp only [g25Names, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
    <;> (conv at hd => lhs; whnf) <;> cases hd <;>
    simp_all [callNames, g25Names, resolved, isRev, dropRev] <;> tauto

/-- the Gidney2025 gadgets this program uses are Gidney2025's, recursively -/
theorem ab_g25_environment : GenvAgree abGadgets gGadgets g25Names where
  find := g25Names_find
  closed := g25Names_closed
  resolve n hn := by
    simp only [g25Names, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
      <;> decide

/-- a body that calls only Gidney2025's gadgets elaborates as in Gidney2025 -/
theorem ab_g25_elab (aenv : ArrEnv) (fuel : Nat) (env : VarEnv) (body : Circ)
    (hbody : ∀ name ∈ callNames body, name ∈ g25Names) :
    elabAt abGadgets aenv fuel env body = elabAt gGadgets aenv fuel env body := by
  simp only [elabAt_eq_instantiate]
  exact instantiate_genv_congr ab_g25_environment aenv fuel env body hbody

/-- the gadgets written for this program -/
def ownNames : List String :=
  ["abReduce", "abUnreduce", "abOnePrime", "abPrimes", "abApproxModexp"]

/-- every gadget written for this program is in the table, and none is a Gidney2025 gadget -/
theorem ab_own_gadgets :
    (∀ n ∈ ownNames, (GadgetEnv.find abGadgets n).isSome = true)
      ∧ (∀ n ∈ ownNames, GadgetEnv.find gGadgets n = none) := by
  refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩ <;>
    simp only [ownNames, List.mem_cons, List.not_mem_nil, or_false] at hn <;>
    rcases hn with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- the table holds the 47 Gidney2025 gadgets and the five of this program, and nothing else -/
theorem abGadgets_count : abGadgets.length = 52 := rfl

#verify_clean ab_g25_environment
#verify_clean ab_g25_elab
#verify_clean ab_own_gadgets

end FormalRV.Audit.AliceBob.Semantic
