import FormalRV.QParamSpecPPM.ScopedCheckedCall
import FormalRV.Audit.CompilationApproximation_2026_09_05.MeasAdderRunProducer

/-! Exercise the reusable producer through an actual parsed gadget call, with a compound
symbolic argument. The generated library is obtained from the production compiler. This
certifies gidneyInterior(j+1), not the whole measured-adder program or its saved .qppm file. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.MeasAdderCallProducer

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM FormalRV.QParam
open FormalRV.QParamSpecPPM.ScopedCallBoundary
open FormalRV.QParamSpecPPM.RunCertificateProducer
open FormalRV.QParamSpecPPM.ScopedCheckedRun (merged junk)
open FormalRV.QParamSpecPPM.ScopedRunAllocation (preparationCount)
open FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open MeasAdderRunProducer (gadgets)

def callee : GadgetDef :=
  (GadgetEnv.find gadgets "gidneyInterior").getD ⟨"missing", [], .skip, ""⟩

def compiled : PPMGadget :=
  ⟨"gidneyInterior", callee.params, (Circ.toQParamPPMAST callee.body).getD .nop⟩

def args : List GExpr := [.add (.var "j") (.lit 1)]
def invocation : Circ := .call "gidneyInterior" args MapExpr.idM
def emitted : QParamPPMAST := .call "gidneyInterior" args MapExpr.idM
def body : Circ := sourceBody callee args
def count : Nat := preparationCount (merged body)

theorem linked : Linked gadgets [compiled] "gidneyInterior" args callee compiled := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  rfl

theorem compatible : Compatible callee compiled args (.lit 0) := by
  unfold Compatible
  decide

theorem shape : SourceCallSubstitution.binderFree callee.body = true := by decide

theorem source_depth : depth callee.body ≤ 8 := by decide

theorem backend : ScopedCheckedRunIntervals.backendCheck body = true := by decide

theorem body_shape : body = MeasAdderRunProducer.body.substE [("i", .add (.var "j") (.lit 1))] :=
  rfl

theorem admitted (D j : Nat) (hD : 3 * (j + 1) + 5 ≤ D) :
    check D [("j", j)] [] 0 body = true := by
  rw [body_shape]
  simp [MeasAdderRunProducer.body, MeasAdderRunProducer.base, MeasAdderRunProducer.index,
    Circ.substE, FormalRV.Symbolic.NExpr.subst, nexpr_eval, check]
  omega

theorem correct (dim j : Nat) (ab mb ma : GExpr)
    (hda : 3 * (j + 1) + 5 ≤ ab.eval [("j", j)] [])
    (har : ab.eval [("j", j)] [] + count ≤ mb.eval [("j", j)] [])
    (hrm : mb.eval [("j", j)] [] + 3 * count ≤ ma.eval [("j", j)] [])
    (hm : ma.eval [("j", j)] [] < dim) :
    ∃ Cs : BaseCom dim,
      Circ.toQParamPPMAST invocation = some emitted ∧
      PendingCompiler.SourceAt gadgets 9 [] dim [("j", j)] 0 invocation Cs ∧
      ∃ actual : BaseCom dim,
        ScopedInterpretation.denoteExact [compiled] ((merged body).length + 16 + 1) [] dim
          ab mb ma [("j", j)] emitted = some actual ∧
        ApproxLowersUpToJunkOn
          (pool (ma.eval [("j", j)] []) (mb.eval [("j", j)] [])
            (mb.eval [("j", j)] [] + 3 * count)) actual Cs
          (junk ⟨ab, mb, ma, .lit 0⟩ ⟨.lit 0, []⟩ [("j", j)] [] dim (.lit 0) body) 0 :=
  ScopedCheckedCall.correct gadgets 8 [compiled] ((merged body).length + 16) [("j", j)] []
    dim (3 * (j + 1) + 5) ab mb ma "gidneyInterior" args callee compiled linked compatible
    shape source_depth le_rfl (admitted _ j le_rfl) backend hda har hrm hm

/-- Scalar intervals are satisfiable for every j, so success is not an implication from
an impossible layout. The real CCX/CX run, call arguments, and library stay parametric. -/
theorem canonical (j : Nat) :
    ∃ Cs : BaseCom (3 * (j + 1) + 6 + 4 * count),
      Circ.toQParamPPMAST invocation = some emitted ∧
      PendingCompiler.SourceAt gadgets 9 [] (3 * (j + 1) + 6 + 4 * count)
        [("j", j)] 0 invocation Cs ∧
      ∃ actual : BaseCom (3 * (j + 1) + 6 + 4 * count),
        ScopedInterpretation.denoteExact [compiled] ((merged body).length + 16 + 1) []
          (3 * (j + 1) + 6 + 4 * count) (.lit (3 * (j + 1) + 5))
          (.lit (3 * (j + 1) + 5 + count)) (.lit (3 * (j + 1) + 5 + 4 * count))
          [("j", j)] emitted = some actual ∧
        ApproxLowersUpToJunkOn
          (pool (3 * (j + 1) + 5 + 4 * count) (3 * (j + 1) + 5 + count)
            (3 * (j + 1) + 5 + count + 3 * count)) actual Cs
          (junk ⟨.lit (3 * (j + 1) + 5), .lit (3 * (j + 1) + 5 + count),
            .lit (3 * (j + 1) + 5 + 4 * count), .lit 0⟩ ⟨.lit 0, []⟩ [("j", j)] []
            (3 * (j + 1) + 6 + 4 * count) (.lit 0) body) 0 := by
  exact correct _ j _ _ _ le_rfl le_rfl (by simp only [nexpr_eval]; omega)
    (by simp only [nexpr_eval]; omega)

/-- Changing the compiled body or omitting an argument is detected before a packet exists. -/
theorem changed_body_rejected :
    ¬ Compatible callee { compiled with body := .nop } args (.lit 0) := by
  unfold Compatible
  decide

theorem missing_argument_rejected :
    QParamPPM.ScopedCalls.inlineCallsScoped [compiled] 128
      (.call "gidneyInterior" [] MapExpr.idM) = none := by decide

#verify_clean linked
#verify_clean compatible
#verify_clean shape
#verify_clean source_depth
#verify_clean backend
#verify_clean body_shape
#verify_clean admitted
#verify_clean correct
#verify_clean canonical
#verify_clean changed_body_rejected
#verify_clean missing_argument_rejected

end FormalRV.Audit.CompilationApproximation_2026_09_05.MeasAdderCallProducer
