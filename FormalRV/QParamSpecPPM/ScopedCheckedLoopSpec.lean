import FormalRV.QParamSpecPPM.ScopedCheckedRunLoops
import FormalRV.QParamSpecPPM.ScopedExactSpecTransport
import FormalRV.QParamSpecPPM.ScopedApproximateSpecTransport
import FormalRV.QParamSpecPPM.ScopedCheckedLoopAmplification
import FormalRV.QParamSpecPPM.ScopedSpecInputBounds

/-! Reuse a proved source quantum specification through the checked descending-loop producer.
The compilation and scoping equations identify the actual output syntax and are computational
checks. All quantum and allocation evidence is produced internally from scalar loop bounds.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ScopedCheckedLoopSpec

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParam
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM.ScopedCheckedRunLoops
open FormalRV.QParamSpecPPM.ScopedCheckedRun (merged target)
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.RegionComposition (pool)

/-- Only the source correctness theorem is a semantic input. The produced target row uses
the ordinary error emitter; saved-file clients additionally pin that row and its definitions. -/
theorem exact_source (gs : GadgetEnv) (sf : Nat) (pgs : PPMGadgetEnv) (tf : Nat)
    (ae : ArrEnv) (env : VarEnv) (dim D R M r pitch : Nat) (ab mb ma : GExpr)
    (v : String) (hi base : GExpr) (body : Circ) (p raw : QParamPPMAST) (width : GExpr)
    (de : DefEnv) (fuel : Nat) (ctx : Ctx) (source : SpecBlock)
    (compiler : Option SExpr) (continuity : SExpr)
    (hsf : depth body ≤ sf) (htf : (merged body).length + 16 ≤ tf)
    (bounds : Bounds ⟨ab, mb, ma, .lit 0⟩ ⟨.lit 0, []⟩ ae env dim 0 D R M r pitch
      v hi base body p)
    (compilation : Circ.toQParamPPMAST (.forRangeDown v hi body) = some raw)
    (scoping : ScopedCalls.inlineCallsScoped pgs tf raw =
      some (.forRangeDown v hi p, width))
    (source_proof : ∀ Cs : BaseCom dim,
      PendingCompiler.SourceAt gs (sf+1) ae dim env 0 (.forRangeDown v hi body) Cs →
        specTriple source de fuel ctx dim Cs)
    (inputs : ScopedExactSpecTransport.Inputs de fuel ctx dim source compiler D
      (pool M r (r + pitch * hi.eval env ae)) 0) :
    ∃ Cs : BaseCom dim,
      Circ.toQParamPPMAST (.forRangeDown v hi body) = some raw ∧
      PendingCompiler.SourceAt gs (sf+1) ae dim env 0 (.forRangeDown v hi body) Cs ∧
      ∃ actual : BaseCom dim,
        ScopedInterpretation.denoteExact pgs tf ae dim ab mb ma env raw = some actual ∧
        SpecErrorResolved.approxSpecTriple
          (SpecErrorEmission.block compiler continuity source) de fuel ctx dim actual := by
  have pk := (ScopedCheckedRunLoops.forRangeDown gs sf pgs tf ⟨ab, mb, ma, .lit 0⟩
    ⟨.lit 0, []⟩ ae env dim 0 D R M r pitch v hi base body p hsf htf bounds).toPacket
  exact ⟨_, ScopedExactSpecTransport.compiled_spec de fuel ctx source compiler continuity
    pgs tf width compilation scoping pk (source_proof _ pk.source.source) inputs⟩

#verify_clean exact_source

/-- The same producer reuses a previously approximate source. Its inherited-error factor
is bounded entirely by scalar loop counts; the source allowance is never dropped. -/
theorem approximate_source_ceiling (gs : GadgetEnv) (sf : Nat) (pgs : PPMGadgetEnv) (tf : Nat)
    (ae : ArrEnv) (env : VarEnv) (dim D R M r pitch : Nat) (ab mb ma : GExpr)
    (v : String) (hi base : GExpr) (body : Circ) (p raw : QParamPPMAST) (width : GExpr)
    (de : DefEnv) (fuel : Nat) (ctx : Ctx) (source : SpecBlock)
    (compiler : Option SExpr) (continuity : SExpr)
    (hsf : depth body ≤ sf) (htf : (merged body).length + 16 ≤ tf)
    (bounds : Bounds ⟨ab, mb, ma, .lit 0⟩ ⟨.lit 0, []⟩ ae env dim 0 D R M r pitch
      v hi base body p)
    (compilation : Circ.toQParamPPMAST (.forRangeDown v hi body) = some raw)
    (scoping : ScopedCalls.inlineCallsScoped pgs tf raw =
      some (.forRangeDown v hi p, width))
    (source_proof : ∀ Cs : BaseCom dim,
      PendingCompiler.SourceAt gs (sf+1) ae dim env 0 (.forRangeDown v hi body) Cs →
        SpecErrorResolved.approxSpecTriple source de fuel ctx dim Cs)
    (inputs : ScopedApproximateSpecTransport.Inputs de fuel ctx dim source compiler continuity D
      (pool M r (r + pitch * hi.eval env ae)) 0
      (((576 : ℝ)^(merged body).length)^(hi.eval env ae) *
        (2 : ℝ)^(1 + pitch * hi.eval env ae))) :
    ∃ Cs : BaseCom dim,
      Circ.toQParamPPMAST (.forRangeDown v hi body) = some raw ∧
      PendingCompiler.SourceAt gs (sf+1) ae dim env 0 (.forRangeDown v hi body) Cs ∧
      ∃ actual : BaseCom dim,
        ScopedInterpretation.denoteExact pgs tf ae dim ab mb ma env raw = some actual ∧
        SpecErrorResolved.approxSpecTriple
          (SpecErrorEmission.block compiler continuity source) de fuel ctx dim actual := by
  have pk := (ScopedCheckedRunLoops.forRangeDown gs sf pgs tf ⟨ab, mb, ma, .lit 0⟩
    ⟨.lit 0, []⟩ ae env dim 0 D R M r pitch v hi base body p hsf htf bounds).toPacket
  exact ⟨_, ScopedApproximateSpecTransport.compiled_spec de fuel ctx source compiler continuity
    pgs tf width compilation scoping pk (source_proof _ pk.source.source)
    (inputs.mono le_rfl (ScopedCheckedLoopAmplification.inherited_le ⟨ab, mb, ma, .lit 0⟩
      ⟨.lit 0, []⟩ ae env dim 0 D R M r pitch v hi base body p bounds))⟩

#verify_clean approximate_source_ceiling

/-- Saved-file endpoint. The artifact pin checks the renderer's exact normalization of the
compiler output; `Bounds.body_shape` transports allocation to the normalized loop body. -/
theorem exact_artifact (gs : GadgetEnv) (sf : Nat) (pgs : PPMGadgetEnv) (tf : Nat)
    (ae : ArrEnv) (env : VarEnv) (dim D R M r pitch : Nat) (ab mb ma : GExpr)
    (v : String) (hi base : GExpr) (body : Circ) (p raw printed : QParamPPMAST) (width : GExpr)
    (de : DefEnv) (fuel : Nat) (ctx : Ctx) (source : SpecBlock)
    (compiler : Option SExpr) (continuity : SExpr)
    (hsf : depth body ≤ sf) (htf : (merged body).length + 16 ≤ tf)
    (bounds : Bounds ⟨ab, mb, ma, .lit 0⟩ ⟨.lit 0, []⟩ ae env dim 0 D R M r pitch
      v hi base body p)
    (compilation : Circ.toQParamPPMAST (.forRangeDown v hi body) = some raw)
    (artifact : printed = DJTransport.railNorm raw)
    (scoping : ScopedCalls.inlineCallsScoped pgs tf printed = some (.forRangeDown v hi p, width))
    (source_proof : ∀ Cs : BaseCom dim,
      PendingCompiler.SourceAt gs (sf+1) ae dim env 0 (.forRangeDown v hi body) Cs →
        specTriple source de fuel ctx dim Cs)
    (inputs : ScopedExactSpecTransport.Inputs de fuel ctx dim source compiler D
      (pool M r (r + pitch * hi.eval env ae)) 0) :
    ∃ Cs : BaseCom dim,
      Circ.toQParamPPMAST (.forRangeDown v hi body) = some raw ∧
      printed = DJTransport.railNorm raw ∧
      PendingCompiler.SourceAt gs (sf+1) ae dim env 0 (.forRangeDown v hi body) Cs ∧
      ∃ actual : BaseCom dim,
        ScopedInterpretation.denoteExact pgs tf ae dim ab mb ma env printed = some actual ∧
        SpecErrorResolved.approxSpecTriple
          (SpecErrorEmission.block compiler continuity source) de fuel ctx dim actual := by
  have pk := (ScopedCheckedRunLoops.forRangeDown gs sf pgs tf ⟨ab, mb, ma, .lit 0⟩
    ⟨.lit 0, []⟩ ae env dim 0 D R M r pitch v hi base body p hsf htf bounds).toPacket
  obtain ⟨actual, ha, he⟩ := (ScopedInterpretation.RealizesExact.of_allocated scoping pk.allocated).denote
  have conditions := ScopedExactSpecTransport.conditions_of_lowering inputs pk.region
    (fun ρ hρ ↦ by rw [he]; exact pk.region.lowering ρ hρ)
  exact ⟨_, compilation, artifact, pk.source.source, actual, ha,
    SpecErrorResolved.spec_of_exact_source de fuel ctx dim source compiler continuity _ actual
      (fun _ ↦ _) (source_proof _ pk.source.source) conditions⟩

#verify_clean exact_artifact

/-- The saved-file endpoint also retains an inherited source allowance. The written
continuity need only dominate a ceiling calculated from the loop's scalar counts. -/
theorem approximate_artifact_ceiling
    (gs : GadgetEnv) (sf : Nat) (pgs : PPMGadgetEnv) (tf : Nat)
    (ae : ArrEnv) (env : VarEnv) (dim D R M r pitch : Nat) (ab mb ma : GExpr)
    (v : String) (hi base : GExpr) (body : Circ) (p raw printed : QParamPPMAST) (width : GExpr)
    (de : DefEnv) (fuel : Nat) (ctx : Ctx) (source : SpecBlock)
    (compiler : Option SExpr) (continuity : SExpr)
    (hsf : depth body ≤ sf) (htf : (merged body).length + 16 ≤ tf)
    (bounds : Bounds ⟨ab, mb, ma, .lit 0⟩ ⟨.lit 0, []⟩ ae env dim 0 D R M r pitch
      v hi base body p)
    (compilation : Circ.toQParamPPMAST (.forRangeDown v hi body) = some raw)
    (artifact : printed = DJTransport.railNorm raw)
    (scoping : ScopedCalls.inlineCallsScoped pgs tf printed = some (.forRangeDown v hi p, width))
    (source_proof : ∀ Cs : BaseCom dim,
      PendingCompiler.SourceAt gs (sf+1) ae dim env 0 (.forRangeDown v hi body) Cs →
        SpecErrorResolved.approxSpecTriple source de fuel ctx dim Cs)
    (inputs : ScopedApproximateSpecTransport.Inputs de fuel ctx dim source compiler continuity D
      (pool M r (r + pitch * hi.eval env ae)) 0
      (((576 : ℝ)^(merged body).length)^(hi.eval env ae) *
        (2 : ℝ)^(1 + pitch * hi.eval env ae))) :
    ∃ Cs : BaseCom dim,
      Circ.toQParamPPMAST (.forRangeDown v hi body) = some raw ∧
      printed = DJTransport.railNorm raw ∧
      PendingCompiler.SourceAt gs (sf+1) ae dim env 0 (.forRangeDown v hi body) Cs ∧
      ∃ actual : BaseCom dim,
        ScopedInterpretation.denoteExact pgs tf ae dim ab mb ma env printed = some actual ∧
        SpecErrorResolved.approxSpecTriple
          (SpecErrorEmission.block compiler continuity source) de fuel ctx dim actual := by
  have pk := (ScopedCheckedRunLoops.forRangeDown gs sf pgs tf ⟨ab, mb, ma, .lit 0⟩
    ⟨.lit 0, []⟩ ae env dim 0 D R M r pitch v hi base body p hsf htf bounds).toPacket
  obtain ⟨actual, ha, he⟩ :=
    (ScopedInterpretation.RealizesExact.of_allocated scoping pk.allocated).denote
  have inputs' := inputs.mono le_rfl
    (ScopedCheckedLoopAmplification.inherited_le ⟨ab, mb, ma, .lit 0⟩
      ⟨.lit 0, []⟩ ae env dim 0 D R M r pitch v hi base body p bounds)
  have conditions := ScopedApproximateSpecTransport.conditions_of_lowering inputs' pk.region
    (fun ρ hρ ↦ by rw [he]; exact pk.region.lowering ρ hρ)
  exact ⟨_, compilation, artifact, pk.source.source, actual, ha,
    SpecErrorResolved.spec_of_source de fuel ctx dim source compiler continuity _ actual
      (fun _ ↦ _) (source_proof _ pk.source.source) conditions⟩

#verify_clean approximate_artifact_ceiling

end FormalRV.QParamSpecPPM.ScopedCheckedLoopSpec
