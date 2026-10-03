import FormalRV.QParamSpecPPM.ScopedRzLoopCallSpec
import FormalRV.Examples.Primer.RzLadderMechanical

/-! A call to the real Primer Rz-loop gadget, with compound symbolic arguments.
Both libraries and the target quantum row come from the existing .prog/.qppm files.
The shared producer builds the target proof; the existing source phase theorem supplies
source correctness. This is the saved gadget contract under invocation, not the Primer's
whole top-level program or a certificate for the independent probability/resource columns. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.RzLadderCall

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.CorpusPrimer
open FormalRV.Examples.Primer
open FormalRV.Examples.Primer.ArtifactIsTheCompilation (primerQppm)
open FormalRV.Examples.Primer.RzLadderApproximation (targetSpec targetSpec_defs specCtx source_spec)

def callee : GadgetDef :=
  (GadgetEnv.find primerGadgets "rzLadder").getD ⟨"missing", [], .skip, ""⟩
def rawGadget : PPMGadget :=
  (primerQppm.gadgets.find? (fun d ↦ d.name == "rzLadder")).getD ⟨"missing", [], .nop⟩
def resolvedGadgets : PPMGadgetEnv :=
  (Synthesis.resolveGadgets Synthesis.truncate primerQppm.gadgets).getD []
def resolvedGadget : PPMGadget :=
  { rawGadget with body := ScopedRzLoop.target "i" (.var "n") }

def count : GExpr := .add (.var "m") (.lit 1)
def wire : GExpr := .add (.var "b") (.lit 2)
def exponent : GExpr := .add (.var "h") (.lit 1)
def args : List GExpr := [count, wire, exponent]
def invocation : Circ := .call "rzLadder" args MapExpr.idM
def emitted : QParamPPMAST := .call "rzLadder" args MapExpr.idM
def env (b m h : Nat) : VarEnv := [("b", b), ("m", m), ("h", h)]

/-- Lookup, actual body compilation, policy resolution, hygiene and parameter substitution
are all checked on the parsed libraries, independently of any parameter values. -/
theorem checked : ScopedRzLoopCall.Checked primerGadgets primerQppm.gadgets resolvedGadgets
    "rzLadder" args callee rawGadget resolvedGadget "i" count wire exponent := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, ?_⟩, ?_, ?_, rfl, rfl, ?_, ?_, ?_, ?_⟩
  all_goals rfl

theorem count_value (b m h : Nat) : count.eval (env b m h) [] = m + 1 := rfl
theorem wire_value (b m h : Nat) : wire.eval (env b m h) [] = b + 2 := rfl
theorem exponent_value (b m h : Nat) : exponent.eval (env b m h) [] = h + 1 := rfl

/-- Reuse the existing proved source phase spec, rather than re-proving the target loop.
The result proves the quantum row already written in Examples/Primer/primer.qppm. -/
theorem parsed_spec (dim b m h F : Nat) (hfit : b + 3 < dim) :
    ∃ actual : BaseCom dim,
      ScopedInterpretation.denote Synthesis.truncate primerQppm.gadgets 3 [] dim
        (.lit (b+3)) (.lit (b+3)) (.lit (b+3)) (env b m h) emitted = some actual ∧
      SpecErrorResolved.approxSpecTriple targetSpec targetSpec_defs F
        (specCtx dim (b+2) (m+1) (h+1)) dim actual := by
  have hp := ScopedRzLoopCallSpec.exact_source primerGadgets primerQppm.gadgets resolvedGadgets
    (env b m h) [] dim (b+3) (b+3) (b+3) (.lit (b+3)) (.lit (b+3)) (.lit (b+3))
    "rzLadder" args callee rawGadget resolvedGadget "i" count wire exponent targetSpec_defs F
    (specCtx dim (b+2) (m+1) (h+1)) rzLadderReq (some RzLadderMechanical.compilerError) (.lit 1)
    checked (by decide) (by decide) (by rw [wire_value]; omega) le_rfl le_rfl hfit
    (by
      rw [wire_value, count_value, exponent_value, RzLadderMechanical.source_model]
      exact source_spec dim (b+2) (m+1) (h+1) F (by omega))
    (by
      rw [count_value, exponent_value]
      exact RzLadderMechanical.inputs dim (b+2) (m+1) (h+1) F (by omega))
  obtain ⟨_, _, actual, ht, hs⟩ := hp
  exact ⟨actual, ht, hs⟩

theorem compilation : Circ.toQParamPPMAST invocation = some emitted := rfl

theorem written_error (dim b m h F : Nat) (post : Assertion) :
    ApproximateSpec.errorValue targetSpec_defs F (specCtx dim (b+2) (m+1) (h+1))
      { post with err := some RzLadderMechanical.compilerError } =
        ((m+1 : Nat) : ℝ) * RzTruncationPacket.error (h+1) :=
  RzLadderMechanical.compiler_value dim (b+2) (m+1) (h+1) F post

theorem positive_error (m h : Nat) :
    0 < ((m+1 : Nat) : ℝ) * RzTruncationPacket.error (h+1) :=
  RzLadderPacket.nonzero_error (m+1) (h+1) (by omega)

theorem small_error : 3 * RzTruncationPacket.error 7 < 1 := by
  norm_num [RzTruncationPacket.error]
  nlinarith [Real.pi_lt_four]

/-- The displayed parameter instance satisfies the source precondition and the full
placement bound, with positive compiler allowance below one. -/
theorem nonvacuous (F : Nat) :
    rzLadderReq.pre targetSpec_defs F (specCtx 4 2 3 7) ∧ 0 + 3 < 4 := by
  constructor
  · norm_num [SpecBlock.pre, rzLadderReq, underBinders, SProp'.holds, SExpr.evalF,
      specCtx, Obligation.ctxOfEnv, RzLadderApproximation.runEnv, Ctx.lookupVar, toN, toI,
      CmpOp.rel, List.find?_cons, show ("dim" == "q0") = false from by decide,
      show ("dim" == "j") = false from by decide,
      show ("q0" == "j") = false from by decide,
      show ("n" == "j") = false from by decide]
  · omega

theorem missing_argument_rejected : ScopedCalls.inlineCallsScoped resolvedGadgets 3
    (.call "rzLadder" [count, wire] MapExpr.idM) = none := by decide

theorem captured_argument_rejected :
    SourceScopedSubstitution.avoidsCheck
      (callee.params.zip [count, .var "i", exponent]) callee.body = false := by decide

#verify_clean checked
#verify_clean count_value
#verify_clean wire_value
#verify_clean exponent_value
#verify_clean parsed_spec
#verify_clean compilation
#verify_clean written_error
#verify_clean positive_error
#verify_clean small_error
#verify_clean nonvacuous
#verify_clean missing_argument_rejected
#verify_clean captured_argument_rejected

end FormalRV.Audit.CompilationApproximation_2026_09_05.RzLadderCall
