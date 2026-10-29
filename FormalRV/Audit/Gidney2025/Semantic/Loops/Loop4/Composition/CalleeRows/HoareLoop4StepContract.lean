import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.CalleeRows.HoareLoop4WholeTailRows
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Readout.HoareLoop4FirstReadoutGraph
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Readout.HoareLoop4ConditionalGraphRows
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Readout.HoareLoop4ReadoutGraphBindings
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.StepRow.HoareLoop4Family
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.State.HoareLoop4TableLaws
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.State.HoareLoop4StepOutput
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.CalleeRows.HoareLoop4WholePhaseRows
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.CalleeRows.HoareLoop4WholeProductRows
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.CalleeRows.HoareLoop4ProductRows
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.Calls.HoareLoop4StepComposition
import FormalRV.QParamSpec.Hoare.Frame.PreparedFrame

/-!
# Fourth-step channel with table obligations from its source row

This module reads every table obligation of the fourth-step channel from its parsed source row. `contribution`
is the step's logical contribution, the tables' window value at the row's `P`, `modN`, `shT`;
`contribution_lt` bounds it, and `accumulator_value` shows that the step's accumulator expression evaluates to
`(acc + contribution) % trunc`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace FormalRV.Audit.Gidney2025.HoareLoop4StepContract

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.Hoare
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open ResourceProof (gDefs gGadgets gL4StepReq)
open HoareLoop4StepCells (fuel Layout guard_of_requires law_numeric)
open HoareLoop4StepCoherent (addr addr_lt lab0 t1 t2 accOut)
open HoareLoop4StepOutput (records)
open HoareLoop4StepLowering (command)
open ReadoutGraphSemantic (absoluteContext)
open HoareDlogTables (Tables)

/-- The step's logical contribution: the tables' window value at the row's `P`, `modN`, `shT`. -/
def contribution (T : Tables) (v : String → Nat) (r : Nat) : Nat :=
  HoareContributionValues.windowContribution T (v "P") (v "modN") (v "shT") (v "w4") (v "i")
    (v "j") (addr v r)

theorem contribution_lt (T : Tables) (v : String → Nat) (h : Layout v) (r : Nat) :
    contribution T v r < v "trunc" :=
  HoareLoop4StepCells.window_lt_trunc T v h.trunc_pos h.trunc_ge _ _ _ _


theorem contribution_value (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (T : Tables) (hT : T.At c) :
    SExpr.evalF gDefs (fuel F v) c HoareLoop4Admission.lookupBody =
      (contribution T v (v "res") : ℂ) := by
  rw [HoareLoop4Admission.source_lookup_body]
  have he := HoareContributionValues.lookup4_app_value
    (F + AnfFold.anfFuel (v "w4") (v "f" + 1) (2 ^ v "w4") + 3) c (.var "w4") (.var "i")
    (.var "j") HoareLoop4Window.windowExpr (v "w4") (v "i") (v "j")
    (HoareLoop4Window.window v (v "res")) T hT (v "P") (v "modN") (v "shT") (hv "P") (hv "modN")
    (hv "shT") (valN_var _ _ _ _ _ (hv "w4"))
    (valN_var _ _ _ _ _ (hv "i")) (valN_var _ _ _ _ _ (hv "j"))
    (HoareLoop4Window.window_value _ c v hv)
  have hf : F + AnfFold.anfFuel (v "w4") (v "f" + 1) (2 ^ v "w4") + 3 + v "w4" + 5 =
      fuel F v := by unfold fuel; omega
  rw [hf] at he
  exact he

theorem accumulator_value (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (hp : 0 < v "trunc") (T : Tables) (hT : T.At c) :
    toN (SExpr.evalF gDefs (fuel F v) c HoareLoop4Admission.stepAccumulatorExpr) =
      (v "acc" + contribution T v (v "res")) % v "trunc" := by
  rw [HoareLoop4Admission.step_accumulator_value _ c v hv hp, contribution_value F c v hv T hT,
    toN_natCast, toN_natCast]


#verify_clean contribution_lt
#verify_clean contribution_value
#verify_clean accumulator_value

end FormalRV.Audit.Gidney2025.HoareLoop4StepContract
