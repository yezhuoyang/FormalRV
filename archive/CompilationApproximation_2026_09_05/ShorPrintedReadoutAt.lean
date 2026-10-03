import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedReadout
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorStatements
import FormalRV.QParamSpecPPM.CertifiedReadoutLoop

/-! The actual final Shor statement in the printed gadget environment, at a caller-supplied
offset and allocation entry. The retained call uses m, zero, rec and rec+m exactly as parsed. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedReadoutAt
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc CitedCallSemantics ContextualAllocation ScopedProductionCore
open ShorPrintedReadout (printedContext printedGs targetGadget)

def args : List GExpr :=
  [.var "m", .lit 0, .var "rec", .add (.var "rec") (.var "m")]

def target : QParamPPMAST := .call "measurePhase" args MapExpr.idM

def q : GExpr := .add (.lit 0) (.var "i")

def r : GExpr := .add (.add (.var "rec") (.var "m")) (.var "i")

def targetBody : QParamPPMAST :=
  .forRange "i" (.lit 0) (.var "m") (CertifiedReadoutLoop.target q r)

theorem target_pin (site : GExpr) (hs : "i" ∉ site.freeVars []) :
    ScopedCallBoundary.targetBody targetGadget args site = targetBody := by
  have hb : targetGadget.body = .forRange "i" (.lit 0) (.var "n")
      (ContractiveMeasurementPacket.readoutTarget
        (.add (.var "base") (.var "i")) (.add (.var "cb") (.var "i"))) := by
    qppm_kernel_rfl
  have hp : targetGadget.params = ["n", "base", "rec", "cb"] := by qppm_kernel_rfl
  unfold ScopedCallBoundary.targetBody
  rw [hb, hp]
  simp [targetBody, CertifiedReadoutLoop.target, ContractiveMeasurementPacket.readoutTarget,
    SingleZMeasurement.target, QParamPPMAST.substEWithAvoid, QParamPPMAST.underBinder,
    args, q, r, RetainedFramePacket.Recipe.target, CSite.subst,
    FormalRV.Symbolic.NExpr.subst, FormalRV.Symbolic.NExpr.freeVars, MapExpr.idM, MapExpr.freeVars, hs]

theorem hygiene (site : GExpr) (hs : "i" ∉ site.freeVars []) :
    loopLayoutOK "i" (.lit 0) site (.lit 0) = true := by
  simp [loopLayoutOK, FormalRV.Symbolic.NExpr.freeVars, hs]

noncomputable def body (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hs : "i" ∉ site.freeVars []) :=
  CertifiedReadoutLoop.certificate (printedContext dim D R M) 4 123
    ⟨site, []⟩ ⟨record, cmap⟩ off "i" (.lit 0) (.var "m") q r (hygiene site hs)

noncomputable def called (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hs : "i" ∉ site.freeVars []) :
    CertifiedPacket.Certificate (printedContext dim D R M) 9 128
      ⟨site, []⟩ ⟨record, cmap⟩ off ShorStatements.measurePhaseStmt target :=
  CertifiedPacket.callWithEntryBodies (g := ShorLocalCallees.measurePhase) (pg := targetGadget)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl)
    (body dim D R M cmap off site record hs) rfl rfl
    (by qppm_kernel_rfl) (target_pin site hs).symm

theorem unit_bounds (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hs : "i" ∉ site.freeVars []) (env : VarEnv) :
    (called dim D R M cmap off site record hs).packet.bounds env = Bounds.exact := by
  rw [called, CertifiedPacket.callWithEntryBodies_bounds]
  exact CertifiedReadoutLoop.unit_bounds _ _ _ _ _ _ _ _ _ _ _ _ env

#verify_clean target_pin
#verify_clean hygiene
#verify_clean body
#verify_clean called
#verify_clean unit_bounds
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedReadoutAt
