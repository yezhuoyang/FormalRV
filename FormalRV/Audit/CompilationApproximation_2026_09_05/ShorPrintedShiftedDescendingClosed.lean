import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedCarryLoopAdmission

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedDescendingClosed
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorPrintedReadout (printedContext)
open ShorCarryChain (Kind parentName gadget parentGadget)

def leafKind : Kind → ShorControlledCarry.Kind
  | .inverse => .majInv
  | .unmajority => .uma

def args : List GExpr :=
  [.var "bits", .lit 2, ShorShiftedCarry.localControl, ShorShiftedCarry.localScratch]

def bindings : List (String × GExpr) :=
  [("n", .var "bits"), ("base", .lit 2),
    ("__cw", ShorShiftedCarry.localControl), ("__anc", ShorShiftedCarry.localScratch)]

theorem binder_pin (body : QParamPPMAST) (site : GExpr) (hs : "k" ∉ site.freeVars []) :
    QParamPPMAST.underBinder bindings "k" body (site.freeVars []) = ("k", bindings) := by
  simp [QParamPPMAST.underBinder, bindings, ShorShiftedCarry.localControl,
    ShorShiftedCarry.localScratch, FormalRV.Symbolic.NExpr.freeVars, hs]

theorem source_pin (kind : Kind) :
    Circ.forRangeDown "k" (.var "bits") (ShorPrintedShiftedCarry.source (leafKind kind)) =
      ScopedCallBoundary.sourceBody (gadget kind) args := by
  cases kind <;> qppm_kernel_rfl

theorem target_pin (kind : Kind) (site : GExpr) (hs : "k" ∉ site.freeVars []) :
    QParamPPMAST.forRangeDown "k" (.var "bits") (ShorPrintedShiftedCarry.target (leafKind kind)) =
      ScopedCallBoundary.targetBody (parentGadget kind) args site := by
  have shape : (parentGadget kind).body = ShorCarryChain.target kind := by
    cases kind <;> qppm_kernel_rfl
  have params : (parentGadget kind).params.zip args = bindings := by
    cases kind <;> qppm_kernel_rfl
  unfold ScopedCallBoundary.targetBody
  rw [shape, params]
  have hm : MapExpr.idM.freeVars [] = [] := by qppm_kernel_rfl
  rw [hm, List.append_nil]
  change _ = (ShorCarryChain.target kind).substEWithAvoid (site.freeVars []) bindings
  unfold ShorCarryChain.target
  rw [QParamPPMAST.substEWithAvoid, binder_pin _ site hs]
  cases kind <;> qppm_kernel_rfl

attribute [local irreducible] ShorPrintedShiftedCarry.loopCertificate
noncomputable def called (kind : Kind) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hs : "k" ∉ site.freeVars []) :
    CertifiedPacket.Certificate (printedContext dim D R M) 18 2051
      ⟨site, []⟩ ⟨record, cmap⟩ off
      (.call (parentName kind) args MapExpr.idM) (.call (parentName kind) args MapExpr.idM) :=
  CertifiedPacket.callWithEntryBodies (g := gadget kind) (pg := parentGadget kind)
    (by cases kind <;> qppm_kernel_rfl) (by cases kind <;> qppm_kernel_rfl)
    (by cases kind <;> qppm_kernel_rfl)
    (ShorPrintedShiftedCarry.loopCertificate (leafKind kind)
      dim D R M cmap off site record hs).forget
    rfl rfl (source_pin kind) (target_pin kind site hs)

theorem physical_admission (kind : Kind) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (env : VarEnv)
    (ho : "k" ∉ off.freeVars []) (hs : "k" ∉ site.freeVars [])
    (hr : "k" ∉ record.freeVars [])
    (hdata : off.eval env [] + 3 * (GExpr.var "bits").eval env [] + 5 ≤ D)
    (hanc : D + site.eval env [] + 103 * (GExpr.var "bits").eval env [] ≤ R)
    (hrec : R + record.eval env [] + 309 * (GExpr.var "bits").eval env [] ≤ M)
    (hfit : M < dim) :
    (called kind dim D R M cmap off site record hs).packet.conditions env := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
    ShorPrintedShiftedCarry.loop_physical_admission (leafKind kind) dim D R M cmap
      off site record env ho hs hr hdata hanc hrec hfit⟩
  all_goals cases kind <;> first | qppm_kernel_rfl | decide

#verify_clean source_pin
#verify_clean target_pin
#verify_clean called
#verify_clean physical_admission
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedDescendingClosed
