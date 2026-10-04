import FormalRV.QParamSpecPPM.Capsules.CXCompilerResources
import FormalRV.QParamSpecPPM.Certificates.ExactLoop
import FormalRV.Examples.Primer.Proof

/-! A parametric certificate for the source DJ oracle, assembled from the checked conditional
CX cells. The source body is pinned to the imported Primer gadget. -/

set_option autoImplicit false

namespace FormalRV.Examples.DJ.OracleCompilerCertificate

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.Descent FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.PendingApproximation FormalRV.QParamSpecPPM.StructuralApproximation

def guard : GPred := .testBit (.var "a") (.var "i")
def sourceCell : Circ := .ite guard (.CX (.var "i") (.var "n")) .skip
def source : Circ := .forRange "i" (.lit 0) (.var "n") sourceCell

theorem source_pin : ∃ d : GadgetDef,
    GadgetEnv.find FormalRV.QParamSpec.CorpusPrimer.primerGadgets "djOracle" = some d ∧
      d.params = ["n", "a"] ∧ d.body = source :=
  FormalRV.QParamSpec.CorpusPrimer.djOracle_defines_corpus

def branchSite (site : GExpr) : GExpr := (PendingRun.emptyAt site).flushAt.2
def branchRun (site : GExpr) : PendingRun :=
  ⟨cxRotsSym (.var "i") (.var "n"), [(.var "i", .var "n")], branchSite site⟩
def nextCell (site : GExpr) : GExpr :=
  .add (branchRun site).flushAt.2
    (.sub (PendingRun.emptyAt (branchSite site)).flushAt.2 (branchSite site))
def rawCell (site : GExpr) : QParamPPMAST :=
  .ite guard (CXCompilerCertificate.axisBlock (branchSite site) (.var "i") (.var "n")) .nop

theorem cell_derivation (site : GExpr) :
    PendingDerivation (.emptyAt site) sourceCell (rawCell site) (.emptyAt (nextCell site)) := by
  have hx := PendingDerivation.cx (.emptyAt (branchSite site)) (.var "i") (.var "n")
  have he := PendingDerivation.skip (.emptyAt (branchSite site))
  have h := PendingDerivation.ite (guard := guard) (p := .emptyAt site) hx he
  simpa only [sourceCell, rawCell, nextCell, branchRun, branchSite, PendingRun.push,
    PendingRun.emptyAt, Circ.runDistinct, List.nil_append, PendingRun.flush, PendingRun.flushAt,
    CXCompilerCertificate.merge_cx, CXCompilerCertificate.axisBlock, QParamPPMAST.appS] using h

theorem cell_graph (site : GExpr) : PendingCertificate.Graph
    (.closed site (.emptyAt (nextCell site))) sourceCell (rawCell site) := by
  refine ⟨rawCell site, cell_derivation site, ?_⟩
  rfl

theorem skip_certificate (dim : Nat) (env : VarEnv) (ae : ArrEnv) (off : Nat)
    (site : GExpr) (W : List Nat) :
    PendingCertificate.Certificate dim ae (.closed site (.emptyAt site)) env off
      .skip .nop W Com.cskip Com.cskip id 0 := by
  have h : PendingCertificate.Certificate dim ae (.pending (.emptyAt site) (.emptyAt site)) env off
      .skip .nop W Com.cskip Com.cskip id 0 := by
    have hr := PendingCertificate.Certificate.run
      (dim := dim) (aenv := ae) (env := env) (off := off)
      (pin := .emptyAt site) (c := Circ.skip) (rs := []) (W := W) (Cs := Com.cskip)
      (show Circ.runRots .skip = some [] from rfl)
      (by intro ρ; simp only [idealRotations_nil, c_eval_skip])
    simpa only [PendingRun.push, PendingRun.emptyAt, Circ.runDistinct, List.nil_append] using hr
  exact PendingCertificate.Certificate.close_empty h

theorem cell_certificate (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim : Nat) (site : GExpr)
    (h : CXCompilerCertificate.Valid cfg st env ae dim (branchSite site) (.var "i") (.var "n")) :
    PendingCertificate.Certificate dim ae (.closed site (.emptyAt (nextCell site)))
      env (cfg.dataOff.eval env ae) sourceCell (rawCell site) (CXCompilerCertificate.clean cfg st env ae)
      (if guard.eval env ae then CXCompilerCertificate.command cfg st env ae dim
        (branchSite site) (.var "i") (.var "n") else Com.cskip)
      (if guard.eval env ae then Com.embedU (BaseUCom.CNOT
        (cfg.dataOff.eval env ae + (GExpr.var "i").eval env ae)
        (cfg.dataOff.eval env ae + (GExpr.var "n").eval env ae)) else Com.cskip)
      (if guard.eval env ae then CXCompilerCertificate.junk cfg st env ae dim (branchSite site) else id) 0 := by
  have hx := CXCompilerCertificate.closed cfg st env ae dim (branchSite site) (.var "i") (.var "n") h
  have hs := skip_certificate dim env ae (cfg.dataOff.eval env ae) (branchSite site)
    (CXCompilerCertificate.clean cfg st env ae)
  have hi := PendingCertificate.Certificate.ite (pin := .emptyAt site) guard hx hs
  have hc := PendingCertificate.Certificate.close_empty (PendingCertificate.Certificate.enter_empty hi)
  simpa only [sourceCell, rawCell, nextCell, branchRun, branchSite,
    PendingRun.flush, PendingRun.flushAt, CXCompilerCertificate.merge_cx,
    CXCompilerCertificate.axisBlock, QParamPPMAST.appS, ite_self] using hc

def countRun : PendingRun := .emptyAt (nextCell (.lit 0))
def cellSite : GExpr := .add (PendingRun.emptyAt (.lit 0)).flushAt.2
  (.mul (.var "i") (loopPitch countRun.flushAt.2))
def nextSite : GExpr := .add (PendingRun.emptyAt (.lit 0)).flushAt.2
  (.mul (.sub (.var "n") (.lit 0)) (loopPitch countRun.flushAt.2))
def rawTarget : QParamPPMAST := .forRange "i" (.lit 0) (.var "n") (rawCell cellSite)

theorem count_value : countRun.flushAt.2.eval [] [] = 3 := by
  simp only [countRun, nextCell, branchRun, branchSite, PendingRun.emptyAt, PendingRun.flushAt,
    CXCompilerCertificate.merge_cx]
  rfl

theorem pitch_value : loopPitch countRun.flushAt.2 = .lit 3 := by
  unfold loopPitch
  rw [show closedE countRun.flushAt.2 = true by decide, count_value]
  rfl

theorem site_eval (env : VarEnv) (ae : ArrEnv) (k : Nat) :
    (branchSite cellSite).eval (("i", k) :: env) ae = 3*k := by
  have empty_next (s : GExpr) : (PendingRun.emptyAt s).flushAt.2 = .add s (.lit 0) := rfl
  unfold branchSite
  rw [empty_next]
  unfold cellSite
  rw [pitch_value, empty_next]
  simp [nexpr_eval, Nat.mul_comm]

#verify_clean FormalRV.Examples.DJ.OracleCompilerCertificate.source_pin
#verify_clean FormalRV.Examples.DJ.OracleCompilerCertificate.cell_derivation
#verify_clean FormalRV.Examples.DJ.OracleCompilerCertificate.cell_certificate
#verify_clean FormalRV.Examples.DJ.OracleCompilerCertificate.site_eval

end FormalRV.Examples.DJ.OracleCompilerCertificate
