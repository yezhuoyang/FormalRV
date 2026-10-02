import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedMCPEncodeLeafFacts
import FormalRV.QParamSpecPPM.CertifiedLoopSuccess

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedMCPEncodeLoop
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc CitedCallSemantics ContextualAllocation
open ShorPrintedReadout (printedContext printedGs)
attribute [local irreducible] ShorPrintedMCPEncodeLeaf.called

def leaf : Circ := .call "!ctl!qubitSwap" ShorPrintedMCPEncodeLeaf.args MapExpr.idM
def targetLeaf : QParamPPMAST := .call "!ctl!qubitSwap" ShorPrintedMCPEncodeLeaf.args MapExpr.idM

def count : CitedScopeSummary.Summary printedGs 1025
    ⟨.lit 0, []⟩ targetLeaf where
  out := (ShorPrintedMCPEncodeLeaf.scope (.lit 0)).out
  after := (ShorPrintedMCPEncodeLeaf.scope (.lit 0)).after
  records := (ShorPrintedMCPEncodeLeaf.scope (.lit 0)).records
  scope := by qppm_kernel_rfl
  width := (ShorPrintedMCPEncodeLeaf.scope (.lit 0)).width

def recordStep : GExpr := recordPitch "r" (.var "bits") count.records

def insideSite (site : GExpr) : GExpr :=
  addIndex site (mulIndex (loopOrdinal "r" (.lit 0)) (.lit 61))

def insideRecord (record : GExpr) : GExpr :=
  .add record (.mul (.sub (.var "r") (.lit 0)) recordStep)

theorem footprint : loopFootprint "r" (.var "bits") count.after.next =
    some (.lit 61) := by qppm_kernel_rfl

theorem record_scalar (env : VarEnv) : recordStep.eval env [] = 183 := by qppm_kernel_rfl

theorem bounded : (FormalRV.QParam.ExprBounds.upperBound "r" (.var "bits")
    count.records).isSome = true := by qppm_kernel_rfl

noncomputable def child (dim D R M : Nat) (off : GExpr) (s : Scope) (r : Cursor) :
    Option (CertifiedPacket.Certificate (printedContext dim D R M) 31 1025
      s r off leaf targetLeaf) :=
  if hnames : s.names = [] then
    some (CertifiedPacket.atEntry
      (ShorPrintedMCPEncodeLeaf.called dim D R M r.cmap off s.next r.base)
      (by cases s; simp_all) (by cases r; rfl))
  else none

noncomputable def buildAt (dim D R M : Nat) (cmap : CMap) (off site record : GExpr) :=
  CertifiedPacket.deriveLoop (s0 := ⟨site, []⟩) (r0 := ⟨record, cmap⟩)
    false "r" (.lit 0) (.var "bits") count (child dim D R M off)

theorem buildsAt (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hs : "r" ∉ site.freeVars []) :
    (buildAt dim D R M cmap off site record).isSome = true := by
  let c := ShorPrintedMCPEncodeLeaf.called dim D R M cmap off
    (insideSite site) (insideRecord record)
  unfold buildAt
  refine CertifiedPacket.deriveLoop_isSome
    (ctx := printedContext dim D R M) (sf := 31) (tf := 1025)
    (s0 := ⟨site, []⟩) (r0 := ⟨record, cmap⟩) "r" (.lit 0) (.var "bits")
    count (child dim D R M off) (.lit 61) footprint ?_ c ?_ ?_ ?_
  · simp [loopLayoutOK, FormalRV.Symbolic.NExpr.freeVars, hs]
  · unfold child
    rfl
  · exact ShorPrintedMCPEncodeLeaf.width_same dim D R M cmap off
      (insideSite site) (insideRecord record)
  · change (FormalRV.QParam.ExprBounds.upperBound "r" (.var "bits") c.width).isSome = true
    rw [ShorPrintedMCPEncodeLeaf.width_same]
    exact bounded

noncomputable def certificateAt (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hs : "r" ∉ site.freeVars []) :=
  (buildAt dim D R M cmap off site record).get (buildsAt dim D R M cmap off site record hs)

#verify_clean count
#verify_clean footprint
#verify_clean record_scalar
#verify_clean bounded
#verify_clean buildsAt
#verify_clean certificateAt
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedMCPEncodeLoop
