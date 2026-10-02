import FormalRV.Audit.CompilationApproximation_2026_09_05.QromQuantitativeStep
import FormalRV.Audit.CompilationApproximation_2026_09_05.QromQuantumReadOnly

/-! Assemble a complete recursive Lookup node from its two recursively proved children and
the three accepted local compiler packets. Resource cursors and public guard disjointness
are discharged from the actual child offsets and scalar geometry. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.QromRecursiveQuantumStep

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM ContextualAllocation ScopedGuardedPacket
open QromTargetParameters QromSourceCallFacts QromQuantumGeometry QromQuantumReadOnly
open QromTargetSpine QromAllDepthScoping QromAllDepthAllocation QromRecursiveQuantumContract
open QromLocalQuantumDrafts ClosedQromData ClosedScopeSpine

theorem step (d : Nat) (p : Parameters) (base n1 n2 : GExpr)
    (hd : value p.depth = d+1) (hb : closedE base = true)
    (hc1 : closedE n1 = true) (hc2 : closedE n2 = true)
    (hw1 : n1.eval [] [] = base.eval [] []+21+sites d (value p.width))
    (hw2 : n2.eval [] [] = n1.eval [] []+3+sites d (value p.width))
    (ctx : QromTargetOutput.Context p.sigma base n1) (out1 out2 : QParamPPMAST)
    (ih1 : Certified d p.high (advance base 21) out1)
    (ih2 : Certified d p.low (advance n1 3) out2) :
    Certified (d+1) p base (.ite (.nonzero p.depth.1) (ctx.fill out1 out2 n2) .nop) := by
  exact QromQuantitativeContract.forget (QromQuantitativeStep.step
    (fun _ ↦ True) (fun _ ↦ True) (by intros; trivial)
    d p base n1 n2 hd hb hc1 hc2 hw1 hw2 ctx out1 out2
    (QromQuantitativeContract.trivial ih1) (QromQuantitativeContract.trivial ih2))

#verify_clean step

end FormalRV.Audit.CompilationApproximation_2026_09_05.QromRecursiveQuantumStep
