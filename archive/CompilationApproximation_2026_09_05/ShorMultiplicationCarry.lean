import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorConstantInstanceContracts

/-! The three carry cells at multiplication's actual base, offset and private entries. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCarry

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc
open ShorControlledCarry (Kind name)
open ShorLocalCallees (context)

def cell : GExpr := .add (.lit 2) (.mul (.lit 2) (.var "k"))

def args : List GExpr :=
  [cell, .add cell (.lit 1), .add cell (.lit 2), .var "__cw", .var "__anc"]

def source (kind : Kind) : Circ := .call (name kind) args MapExpr.idM

def target (kind : Kind) : QParamPPMAST := .call (name kind) args MapExpr.idM

def body (kind : Kind) : Circ :=
  ScopedCallBoundary.sourceBody (ShorCarryFamily.gadget kind) args

def bodyTarget (kind : Kind) (site : GExpr) : QParamPPMAST :=
  ScopedCallBoundary.targetBody (ShorCarryFamily.targetGadget kind) args site

def scopedBody (kind : Kind) (site : GExpr) : QParamPPMAST × GExpr × AMap :=
  (inlineAt ShorCompileStages.resolvedGs 130 site [] (bodyTarget kind site)).get
    (by cases kind <;> qppm_kernel_rfl)

structure Capacity where
  sf : Nat
  tf : Nat
  cmap : CMap := []
  runScope : ∀ kind site,
    inlineAt ShorCompileStages.resolvedGs tf site [] (bodyTarget kind site) =
      some (scopedBody kind site)
  leafScope : ∀ kind site,
    inlineAt ShorCompileStages.resolvedGs (tf + 1) site [] (target kind) =
      some ((scopedBody kind site).1, (scopedBody kind site).2.1, [])

def standard (cmap : CMap) : Capacity where
  sf := 20
  tf := 130
  cmap := cmap
  runScope := by intro kind site; cases kind <;> qppm_kernel_rfl
  leafScope := by intro kind site; cases kind <;> qppm_kernel_rfl

noncomputable def bodyDraft (cap : Capacity) (kind : Kind) (dim D R M : Nat)
    (off site record : GExpr) :
    CitedBackwardDraft.Draft (context dim D R M) cap.sf cap.tf
      ⟨site, []⟩ ⟨record, cap.cmap⟩ off (body kind) (bodyTarget kind site) :=
  CitedBackwardDraft.runAt (context dim D R M) cap.sf cap.tf ⟨site, []⟩
    ⟨(scopedBody kind site).2.1, (scopedBody kind site).2.2⟩ ⟨record, cap.cmap⟩
    off site (body kind) (bodyTarget kind site)
    (by cases kind <;> qppm_kernel_rfl) (by
      change inlineAt ShorCompileStages.resolvedGs cap.tf site [] (bodyTarget kind site) = _
      rw [cap.runScope]
      cases kind <;> qppm_kernel_rfl)

noncomputable def draft (cap : Capacity) (kind : Kind) (dim D R M : Nat)
    (off site record : GExpr) :
    CitedBackwardDraft.Draft (context dim D R M) (cap.sf + 1) (cap.tf + 1)
      ⟨site, []⟩ ⟨record, cap.cmap⟩ off (source kind) (target kind) :=
  CitedBackwardDraft.call (g := ShorCarryFamily.gadget kind)
    (pg := ShorCarryFamily.targetGadget kind)
    (by cases kind <;> qppm_kernel_rfl) (by cases kind <;> qppm_kernel_rfl)
    (bodyDraft cap kind dim D R M off site record)

theorem actual_leaf_pin (kind : Kind) :
    (ShorCarryLoopFamily.sourceBody kind).substE [("base", .lit 2)] = source kind := by
  cases kind <;> qppm_kernel_rfl

def parameters (k control scratch offset site record : Nat) : VarEnv :=
  [("k", k), ("__cw", control), ("__anc", scratch),
    ("offset", offset), ("site", site), ("record", record)]

theorem conditions (kind : Kind) (dim D R M k control scratch offset site record : Nat)
    (cmap : CMap) (hdata : offset + 2 * k + 4 < D)
    (hc : offset + control < D) (hs : offset + scratch < D)
    (hcontrol : control < 2 * k + 2 ∨ 2 * k + 4 < control)
    (hscratch : scratch < 2 * k + 2 ∨ 2 * k + 4 < scratch)
    (hcs : control ≠ scratch)
    (hanc : D + site + 103 ≤ R) (hrec : R + record + 309 ≤ M) (hfit : M < dim) :
    (draft (standard cmap) kind dim D R M (.var "offset") (.var "site")
      (.var "record")).conditions (parameters k control scratch offset site record) := by
  cases kind <;> qppm_solve_closed [context, parameters, args, cell, GExpr.subst,
    FormalRV.Descent.CtrlGadget.ctlCwParam, FormalRV.Descent.CtrlGadget.ctlAncParam]

theorem error_zero (cap : Capacity) (kind : Kind) (dim D R M : Nat)
    (off site record : GExpr) (env : VarEnv) :
    ((draft cap kind dim D R M off site record).bounds env).error = 0 := rfl

#verify_clean standard
#verify_clean bodyDraft
#verify_clean draft
#verify_clean actual_leaf_pin
#verify_clean conditions
#verify_clean error_zero

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCarry
