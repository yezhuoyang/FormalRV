import FormalRV.QParamSpecPPM.RzLadderPacket
import FormalRV.QParamSpecPPM.InputLocality
import FormalRV.QParamSpecPPM.ScopedExactSpecTransport
import FormalRV.Examples.Primer.RzLadderApproximation

/-!
The real Primer source phase specification is reused through the shared scoped compiler
theorem. One local truncation packet and one structural loop rule generate the nonzero
compiler bound. Generic input locality supplies fresh VM wires from the parsed precondition.
The written error expression is the existing target's `n*synthEps[j+1]`, with the actual
channel tolerance explicitly supplied by the existing specification context.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Examples.Primer.RzLadderMechanical

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.CorpusPrimer
open FormalRV.Examples.Primer.RzLadderApproximation

def compilerError : SExpr := .mul (.var "n") (.idx "synthEps" (.add (.var "j") (.lit 1)))

theorem source_pin : sourceBody = RzLadderPacket.source := source_body_pin

theorem target_pin : targetBody = RzLadderPacket.raw := by decide

theorem source_model (dim q n j : Nat) :
    RzLadderPacket.sourceCommand dim q n j =
      FormalRV.QParam.ExB.rzChainCom dim q (fun _ ↦ -(Real.pi / (2 : ℝ) ^ j)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [RzLadderPacket.sourceCommand, List.range_succ, List.foldl_append,
      List.foldl_cons, List.foldl_nil, FormalRV.QParam.ExB.rzChainCom,
      RzTruncationPacket.sourceCommand] at ih ⊢
    rw [ih]

theorem compiler_value (dim q n j F : Nat) (post : Assertion) :
    ApproximateSpec.errorValue targetSpec_defs F (specCtx dim q n j)
      { post with err := some compilerError } = (n : ℝ) * RzTruncationPacket.error j := by
  have he := parsed_error_value dim q n j F
  have hpos : 0 < Real.pi / (2 : ℝ) ^ j := by positivity
  simpa only [ApproximateSpec.errorValue, target_post_error_pin, compilerError,
    RzTruncationPacket.error, abs_neg, abs_of_pos hpos] using he

/-- The only input-state reasoning is the generic theorem for unnamed wires. -/
theorem inputs (dim q n j F : Nat) (hfit : q + 1 < dim) :
    ScopedExactSpecTransport.Inputs targetSpec_defs F (specCtx dim q n j) dim
      rzLadderReq (some compilerError) (q+1) (RegionComposition.pool (q+1) (q+1) (q+1))
      ((n : ℝ) * RzTruncationPacket.error j) := by
  unfold ScopedExactSpecTransport.Inputs
  rw [rzLadder_binders, rzLadder_assumes, rzLadder_ensures]
  change _ ∧ _ ∧ _ ∧ _ ∧ _
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · have h := ErrorDefinitions.wellFormed_of_old (parsed_error_wellFormed dim q n j F)
    simpa only [ErrorDefinitions.wellFormed, ErrorDefinitions.inputsResolved,
      ApproximateSpec.errorArraysBound, ApproximateSpec.errorValue,
      target_post_error_pin, compilerError] using h
  · apply InputLocality.input_clean
    · exact RegionComposition.pool_bounds dim _ _ _ (le_refl _) hfit
    · intro w hw
      rw [RegionComposition.mem_pool] at hw
      simp only [Assertion.wires, Ket.wires, Writer.wires, Band.wires]
      simp [SExpr.evalF, specCtx, Obligation.ctxOfEnv, runEnv, Ctx.lookupVar, toN, toI]
      omega
  · rw [compiler_value]
  · simp [PostconditionLocality.postWiresBelow, Assertion.asWriter, Ket.wires,
      Writer.wires, Band.wires, SExpr.evalF, specCtx, Obligation.ctxOfEnv, runEnv,
      Ctx.lookupVar, toN, toI]

/-- Actual source compilation, policy resolution and scoped execution, with the generated
target quantum specification inherited from the already proved source phase theorem. -/
theorem compiled_spec (dim q n j F : Nat) (hfit : q + 1 < dim) :
    Circ.toQParamPPMAST RzLadderPacket.source = some RzLadderPacket.raw ∧
      PendingCompiler.SourceAt primerGadgets 2 [] dim (RzLadderPacket.env q n j) 0
        RzLadderPacket.source (RzLadderPacket.sourceCommand dim q n j) ∧
      ∃ actual : BaseCom dim,
        ScopedInterpretation.denote Synthesis.truncate [] 2 [] dim (.lit (q+1))
          (.lit (q+1)) (.lit (q+1)) (RzLadderPacket.env q n j) RzLadderPacket.raw = some actual ∧
        SpecErrorResolved.approxSpecTriple
          (SpecErrorEmission.block (some compilerError) (.lit 1) rzLadderReq)
          targetSpec_defs F (specCtx dim q n j) dim actual := by
  apply ScopedExactSpecTransport.compiled_spec_resolved targetSpec_defs F
    (specCtx dim q n j) rzLadderReq (some compilerError) (.lit 1)
    Synthesis.truncate [] [] 2 (.lit 0) RzLadderPacket.compilation rfl
    RzLadderPacket.resolution RzLadderPacket.scoping
    (RzLadderPacket.packet primerGadgets dim q n j (q+1) (q+1) (q+1)
      (.lit (q+1)) (.lit (q+1)) (.lit (q+1)) (by omega) (le_refl _) (le_refl _) hfit)
  · rw [source_model]
    exact source_spec dim q n j F (by omega)
  · exact inputs dim q n j F hfit

/-- The existing file's parsed quantum row has exactly the generated semantic assertion.
Resource and outcome columns keep their independent obligations. -/
theorem parsed_target_spec (dim q n j F : Nat) (hfit : q + 1 < dim) :
    ∃ actual : BaseCom dim,
      ScopedInterpretation.denote Synthesis.truncate [] 2 [] dim (.lit (q+1))
        (.lit (q+1)) (.lit (q+1)) (RzLadderPacket.env q n j) RzLadderPacket.raw = some actual ∧
      SpecErrorResolved.approxSpecTriple targetSpec targetSpec_defs F
        (specCtx dim q n j) dim actual := by
  obtain ⟨_, _, actual, ht, hs⟩ := compiled_spec dim q n j F hfit
  exact ⟨actual, ht, hs⟩

/-- Both the executable and quantum row are read from the existing Primer `.qppm` file. -/
theorem parsed_artifact (dim q n j F : Nat) (hfit : q + 1 < dim) :
    ∃ actual : BaseCom dim,
      ScopedInterpretation.denote Synthesis.truncate [] 2 [] dim (.lit (q+1))
        (.lit (q+1)) (.lit (q+1)) (RzLadderPacket.env q n j) targetBody = some actual ∧
      SpecErrorResolved.approxSpecTriple targetSpec targetSpec_defs F
        (specCtx dim q n j) dim actual := by
  rw [target_pin]
  exact parsed_target_spec dim q n j F hfit

theorem nonzero_written_error (dim q n j F : Nat) (hn : 0 < n) (post : Assertion) :
    0 < ApproximateSpec.errorValue targetSpec_defs F (specCtx dim q n j)
      { post with err := some compilerError } := by
  rw [compiler_value]
  exact RzLadderPacket.nonzero_error n j hn

theorem nonvacuous (F : Nat) :
    rzLadderReq.pre targetSpec_defs F (specCtx 2 0 1 4) ∧ 0 + 1 < 2 := by
  constructor
  · norm_num [SpecBlock.pre, rzLadderReq, underBinders, SProp'.holds, SExpr.evalF,
      specCtx, Obligation.ctxOfEnv, runEnv, Ctx.lookupVar, toN, toI, CmpOp.rel,
      List.find?_cons, show ("dim" == "q0") = false from by decide,
      show ("dim" == "j") = false from by decide,
      show ("q0" == "j") = false from by decide,
      show ("n" == "j") = false from by decide]
  · omega

#verify_clean source_pin
#verify_clean target_pin
#verify_clean source_model
#verify_clean compiler_value
#verify_clean inputs
#verify_clean compiled_spec
#verify_clean parsed_target_spec
#verify_clean parsed_artifact
#verify_clean nonzero_written_error
#verify_clean nonvacuous

end FormalRV.Examples.Primer.RzLadderMechanical
