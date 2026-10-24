import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneRowBlock
import FormalRV.QParamSpec.GenvCongr

/-!
# The lane program's gadgets

`lGadgets` is the lane program's gadget table, read off the file. The 49 Gidney2025 gadgets it
uses are Gidney2025's, recursively (`lane_g25_environment`): any body that calls only them
elaborates as in Gidney2025 (`lane_g25_elab`), so every lowering Gidney2025 proves for them holds
in the lane program.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

namespace FormalRV.Audit.Gidney2025Fixed.Lanes

open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt elabAt_eq_instantiate)
open CxGenvCongr (GenvAgree callNames resolved instantiate_genv_congr)
open FormalRV.Audit.Gidney2025.ResourceProof (gGadgets)

prog_env lGadgets from "FormalRV/Audit/Gidney2025Fixed/Gidney2025FixedLanes.prog"

/-- the Gidney2025 gadgets the lane program uses -/
def g25Names : List String :=
  ["gidneyAddNoCarry", "gidneyForward", "gidneyForwardProp", "gidneyFirst", "gidneyInterior",
    "gidneyLast", "finalCxCascade", "gidneyMeasInteriorRev", "gidneyMeasFirstRev", "gGradientPrep",
    "gQftStage", "gQftMeasure", "gLoop1", "gLoop2Step", "gLoop2", "gUnloop2Step", "gUnloop2",
    "gLoop3Step", "gLoop3", "gLoop4Step", "gLoop4", "gUnloop3Step", "gUnloop3HalfA", "gUnloop3HalfB",
    "gUnloop3Round", "gUnloop3Rounds", "gUnloop3", "mxDescending", "mzDescending", "lookupPP",
    "ventCorrectAt", "gidneyModAddSub", "gidneyModAddBack", "gidneyModAddBackRec", "gidneyAddMeasured",
    "gidneyMeasReverse", "gidneyMeasLastRev", "prepMaskedP", "prepConst", "conditionalAddPNC",
    "addConstMeasured", "addConstNoCarry", "gidneyCompare", "cxCascade", "scatterBand", "powerProduct",
    "powerProductRelease", "accYSwapG", "tailAfterPrimes"]

theorem g25Names_find : ∀ n ∈ g25Names, GadgetEnv.find lGadgets n = GadgetEnv.find gGadgets n := by
  intro n hn
  simp only [g25Names, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> rfl

theorem g25Names_closed : ∀ n ∈ g25Names, ∀ d, GadgetEnv.find lGadgets n = some d →
    ∀ x ∈ callNames d.body, x ∈ g25Names := by
  intro n hn d hd x hx
  simp only [g25Names, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
    <;> (conv at hd => lhs; whnf) <;> cases hd <;>
    simp_all [callNames, g25Names, resolved, isRev, dropRev] <;> tauto

/-- ★ the Gidney2025 gadgets the lane program uses are Gidney2025's, recursively -/
theorem lane_g25_environment : GenvAgree lGadgets gGadgets g25Names where
  find := g25Names_find
  closed := g25Names_closed
  resolve n hn := by
    simp only [g25Names, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> decide

/-- ★ a body that calls only Gidney2025's gadgets elaborates as in Gidney2025 -/
theorem lane_g25_elab (aenv : ArrEnv) (fuel : Nat) (env : VarEnv) (body : Circ)
    (hbody : ∀ name ∈ callNames body, name ∈ g25Names) :
    elabAt lGadgets aenv fuel env body = elabAt gGadgets aenv fuel env body := by
  simp only [elabAt_eq_instantiate]
  exact instantiate_genv_congr lane_g25_environment aenv fuel env body hbody

#verify_clean lane_g25_environment
#verify_clean lane_g25_elab

end FormalRV.Audit.Gidney2025Fixed.Lanes
