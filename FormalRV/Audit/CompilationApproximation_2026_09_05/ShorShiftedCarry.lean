import FormalRV.QParamSpecPPM.CertifiedBackwardLoop
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCarryFamilyDraft
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCarryChainCompiler
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMajorityChainCompiler

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCarry
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)
open ShorControlledCarry (Kind name)

def cell : GExpr := .add (.lit 2) (.mul (.lit 2) (.var "k"))

def localControl : GExpr := .add (.mul (.lit 3) (.var "bits")) (.lit 3)

def localScratch : GExpr := .add (.mul (.lit 3) (.var "bits")) (.lit 4)

def args : List GExpr :=
  [ShorShiftedCarry.cell, .add ShorShiftedCarry.cell (.lit 1),
    .add ShorShiftedCarry.cell (.lit 2),
    ShorShiftedCarry.localControl, ShorShiftedCarry.localScratch]

def source (kind : Kind) : Circ := .call (name kind) args MapExpr.idM

def target (kind : Kind) : QParamPPMAST := .call (name kind) args MapExpr.idM

def body (kind : Kind) : Circ :=
  ScopedCallBoundary.sourceBody (ShorCarryFamily.gadget kind) args

def bodyTarget (kind : Kind) (site : GExpr) : QParamPPMAST :=
  ScopedCallBoundary.targetBody (ShorCarryFamily.targetGadget kind) args site

def scopedBody (kind : Kind) (site : GExpr) :=
  (ScopedCalls.inlineAt ShorCompileStages.resolvedGs 127 site [] (bodyTarget kind site)).get
    (by cases kind <;> qppm_kernel_rfl)

noncomputable def bodyCertificate (kind : Kind) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) :
    CertifiedBackwardLocal.Certificate (context dim D R M) 15 127
      ⟨site, []⟩ ⟨record, cmap⟩ off (body kind) (bodyTarget kind site) :=
  CertifiedBackwardLocal.run site
    (CitedScopeSummary.Summary.local (out := (scopedBody kind site).1)
      (after := ⟨(scopedBody kind site).2.1, (scopedBody kind site).2.2⟩)
      (by cases kind <;> qppm_kernel_rfl) (by cases kind <;> qppm_kernel_rfl))
    (by cases kind <;> qppm_kernel_rfl)
    (by cases kind <;> qppm_kernel_rfl) (by cases kind <;> qppm_kernel_rfl)

noncomputable def certificate (kind : Kind) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) :
    CertifiedBackwardLocal.Certificate (context dim D R M) 16 128
      ⟨site, []⟩ ⟨record, cmap⟩ off (source kind) (target kind) :=
  CertifiedBackwardLocal.call (g := ShorCarryFamily.gadget kind)
    (pg := ShorCarryFamily.targetGadget kind)
    (by cases kind <;> qppm_kernel_rfl) (by cases kind <;> qppm_kernel_rfl)
    (by cases kind <;> qppm_kernel_rfl) (bodyCertificate kind dim D R M cmap off site record)

#verify_clean bodyCertificate
#verify_clean certificate
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCarry

