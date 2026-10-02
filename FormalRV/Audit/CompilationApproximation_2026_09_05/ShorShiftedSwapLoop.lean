import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedSwapLeafOutputs
import FormalRV.QParamSpecPPM.CertifiedLoopSuccess

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedSwapLoop
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc CitedCallSemantics ContextualAllocation
open ShorLocalCallees (context)
attribute [local irreducible] ShorShiftedSwapLeaf.called

def leaf : Circ := .call "!ctl!qubitSwap" ShorShiftedSwapLeaf.args MapExpr.idM
def targetLeaf : QParamPPMAST := .call "!ctl!qubitSwap" ShorShiftedSwapLeaf.args MapExpr.idM

def count : CitedScopeSummary.Summary ShorCompileStages.resolvedGs 142
    ⟨.lit 0, []⟩ targetLeaf where
  out := (ShorShiftedSwapLeaf.scope (.lit 0)).out
  after := (ShorShiftedSwapLeaf.scope (.lit 0)).after
  records := (ShorShiftedSwapLeaf.scope (.lit 0)).records
  scope := by qppm_kernel_rfl
  width := (ShorShiftedSwapLeaf.scope (.lit 0)).width

def recordStep : GExpr := recordPitch "s" (.var "bits") count.records

def insideSite (site : GExpr) : GExpr :=
  addIndex site (mulIndex (loopOrdinal "s" (.lit 0)) (.lit 61))

def insideRecord (record : GExpr) : GExpr :=
  .add record (.mul (.sub (.var "s") (.lit 0)) recordStep)

theorem footprint : loopFootprint "s" (.var "bits") count.after.next =
    some (.lit 61) := by qppm_kernel_rfl

theorem record_scalar (env : VarEnv) : recordStep.eval env [] = 183 := by qppm_kernel_rfl

theorem bounded : (FormalRV.QParam.ExprBounds.upperBound "s" (.var "bits")
    count.records).isSome = true := by qppm_kernel_rfl

noncomputable def child (dim D R M : Nat) (off : GExpr) (s : Scope) (r : Cursor) :
    Option (CertifiedPacket.Certificate (context dim D R M) 31 142 s r off leaf targetLeaf) :=
  if hnames : s.names = [] then
    some (CertifiedPacket.atEntry
      (ShorShiftedSwapLeaf.called dim D R M r.cmap off s.next r.base)
      (by cases s; simp_all) (by cases r; rfl))
  else none

noncomputable def buildAt (dim D R M : Nat) (cmap : CMap) (off site record : GExpr) :=
  CertifiedPacket.deriveLoop (s0 := ⟨site, []⟩) (r0 := ⟨record, cmap⟩)
    false "s" (.lit 0) (.var "bits") count (child dim D R M off)

theorem buildsAt (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hs : "s" ∉ site.freeVars []) :
    (buildAt dim D R M cmap off site record).isSome = true := by
  let c := ShorShiftedSwapLeaf.called dim D R M cmap off
    (insideSite site) (insideRecord record)
  unfold buildAt
  refine CertifiedPacket.deriveLoop_isSome
    (ctx := context dim D R M) (sf := 31) (tf := 142)
    (s0 := ⟨site, []⟩) (r0 := ⟨record, cmap⟩) "s" (.lit 0) (.var "bits")
    count (child dim D R M off) (.lit 61) footprint ?_ c ?_ ?_ ?_
  · simp [loopLayoutOK, FormalRV.Symbolic.NExpr.freeVars, hs]
  · unfold child
    rfl
  · exact ShorShiftedSwapLeaf.width_same dim D R M cmap off
      (insideSite site) (insideRecord record)
  · change (FormalRV.QParam.ExprBounds.upperBound "s" (.var "bits") c.width).isSome = true
    rw [ShorShiftedSwapLeaf.width_same]
    exact bounded

noncomputable def certificateAt (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hs : "s" ∉ site.freeVars []) :=
  (buildAt dim D R M cmap off site record).get (buildsAt dim D R M cmap off site record hs)

#verify_clean count
#verify_clean footprint
#verify_clean record_scalar
#verify_clean bounded
#verify_clean buildsAt
#verify_clean certificateAt
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedSwapLoop
