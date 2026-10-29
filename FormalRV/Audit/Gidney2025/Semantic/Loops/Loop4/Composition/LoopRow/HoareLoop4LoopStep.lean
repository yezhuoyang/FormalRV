import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.LoopRow.HoareLoop4LoopLowering
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.LoopRow.HoareLoop4LoopAdmission
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.StepRow.HoareLoop4Specialize

/-!
# Fourth-loop caller consuming its coherent step row

The fourth-loop caller consumes its coherent step row at a basis family member. `step_cells_of_row` shows that
the parent supplies every clause of the step's `requires` at every callee amplitude.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareLoop4LoopStep

open HoareDlogTables (Tables)

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.CallFrame (CellStep)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open ResourceProof (gDefs gL4StepReq gL4Req)
open HoareLoop4StepCells (fuel)
open HoareLoop4Admission (stepValues stepCtx step_values)
open HoareLoop4StepContract (contribution)
open HoareLoop4LoopLowering (stepCmd)

/-- The parent supplies every clause of `requires`, at every callee amplitude. -/
theorem step_cells_of_row (F : Nat) (c : Ctx) (T : Tables) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs (fuel F v) c gL4Req.requires)
    (hi : v "i" < v "P") (hres : v "res" < 2 ^ (v "ell" + 1))
    (aenv : ArrEnv) (tb : Nat → Nat)
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hT : T.At c)
    (j : Nat) (hj : j < v "W4") (a : Nat) (ha : a < v "trunc")
    (hB : Block gL4StepReq gDefs (fuel F v) (stepCtx c v j a) (v "dim")
      (stepCmd v aenv tb j a)) :
    CellStep (v "dim") (stepCmd v aenv tb j a)
      (HoareLoop4Window.state (stepValues v j a) (v "res") a 0)
      (HoareLoop4Family.outputCells v
        ((a + contribution T (stepValues v j a) (v "res")) % v "trunc") (v "res")) :=
  HoareLoop4Specialize.cells_of_block F (stepCtx c v j a) T (stepValues v j a)
    (step_values c v j a hv) hT hi
    (fun α ↦ HoareLoop4LoopAdmission.step_requires_at_amplitude F c v hv hr
      (arrAt aenv "Tanf") tb ht hb T hT j hj a ha α) a (v "res") ha hres _ hB


#verify_clean step_cells_of_row

end FormalRV.Audit.Gidney2025.HoareLoop4LoopStep
