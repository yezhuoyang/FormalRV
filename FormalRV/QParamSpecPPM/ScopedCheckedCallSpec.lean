import FormalRV.QParamSpecPPM.ScopedCheckedCall
import FormalRV.QParamSpecPPM.ScopedExactSpecTransport
import FormalRV.QParamSpecPPM.ScopedApproximateSpecTransport

/-! Automatic source quantum-specification transfer through a checked gadget call.
All child compilation packets and execution pins are constructed internally. The emitted
quantum row is the existing error emitter's result; an approximate source contributes its
written error multiplied by an explicit continuity bound. Artifact, outcomes and resource
columns still require their separate checks. This does not treat verification labels as proofs. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ScopedCheckedCallSpec

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParam
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM.ScopedCallBoundary
open FormalRV.QParamSpecPPM.RunCertificateProducer
open FormalRV.QParamSpecPPM.ScopedCheckedRun (merged runFactor)
open FormalRV.QParamSpecPPM.ScopedRunAllocation (preparationCount)
open FormalRV.QParamSpecPPM.RegionComposition (pool)

theorem exact_source (gs : GadgetEnv) (sf : Nat) (pgs : PPMGadgetEnv) (tf : Nat)
    (env : VarEnv) (ae : ArrEnv) (dim D : Nat) (ab mb ma : GExpr)
    (name : String) (args : List GExpr) (g : GadgetDef) (pg : PPMGadget)
    (de : DefEnv) (fuel : Nat) (ctx : Ctx) (source : SpecBlock)
    (compiler : Option SExpr) (continuity : SExpr)
    (link : Linked gs pgs name args g pg) (compat : Compatible g pg args (.lit 0))
    (shape : SourceCallSubstitution.binderFree g.body = true)
    (hsf : depth g.body ≤ sf) (htf : (merged (sourceBody g args)).length + 16 ≤ tf)
    (hc : check D env ae 0 (sourceBody g args) = true)
    (hb : ScopedCheckedRunIntervals.backendCheck (sourceBody g args) = true)
    (hda : D ≤ ab.eval env ae)
    (har : ab.eval env ae + preparationCount (merged (sourceBody g args)) ≤ mb.eval env ae)
    (hrm : mb.eval env ae + 3 * preparationCount (merged (sourceBody g args)) ≤ ma.eval env ae)
    (hm : ma.eval env ae < dim)
    (source_proof : ∀ Cs : BaseCom dim,
      PendingCompiler.SourceAt gs (sf + 1) ae dim env 0 (.call name args MapExpr.idM) Cs →
        specTriple source de fuel ctx dim Cs)
    (inputs : ScopedExactSpecTransport.Inputs de fuel ctx dim source compiler D
      (pool (ma.eval env ae) (mb.eval env ae)
        (mb.eval env ae + 3 * preparationCount (merged (sourceBody g args)))) 0) :
    ∃ Cs : BaseCom dim,
      Circ.toQParamPPMAST (.call name args MapExpr.idM) = some (.call name args MapExpr.idM) ∧
      PendingCompiler.SourceAt gs (sf + 1) ae dim env 0 (.call name args MapExpr.idM) Cs ∧
      ∃ actual : BaseCom dim,
        ScopedInterpretation.denoteExact pgs (tf + 1) ae dim ab mb ma env
          (.call name args MapExpr.idM) = some actual ∧
        SpecErrorResolved.approxSpecTriple
          (SpecErrorEmission.block compiler continuity source) de fuel ctx dim actual := by
  obtain ⟨Cs, hs, pk⟩ := ScopedCheckedCall.packet gs sf pgs tf
    ⟨ab, mb, ma, .lit 0⟩ ⟨.lit 0, []⟩ env ae dim D (.lit 0) [] name args g pg
    link compat shape hsf htf hc hb hda har hrm hm
  have scoping := QParamPPM.ScopedCalls.root_derives pgs (tf + 1) _ _ _ [] hs
  exact ⟨Cs, ScopedExactSpecTransport.compiled_spec de fuel ctx source compiler continuity
    pgs (tf + 1) _ (compile_call name args MapExpr.idM) scoping pk
    (source_proof Cs pk.source.source) inputs⟩

theorem approximate_source (gs : GadgetEnv) (sf : Nat) (pgs : PPMGadgetEnv) (tf : Nat)
    (env : VarEnv) (ae : ArrEnv) (dim D : Nat) (ab mb ma : GExpr)
    (name : String) (args : List GExpr) (g : GadgetDef) (pg : PPMGadget)
    (de : DefEnv) (fuel : Nat) (ctx : Ctx) (source : SpecBlock)
    (compiler : Option SExpr) (continuity : SExpr)
    (link : Linked gs pgs name args g pg) (compat : Compatible g pg args (.lit 0))
    (shape : SourceCallSubstitution.binderFree g.body = true)
    (hsf : depth g.body ≤ sf) (htf : (merged (sourceBody g args)).length + 16 ≤ tf)
    (hc : check D env ae 0 (sourceBody g args) = true)
    (hb : ScopedCheckedRunIntervals.backendCheck (sourceBody g args) = true)
    (hda : D ≤ ab.eval env ae)
    (har : ab.eval env ae + preparationCount (merged (sourceBody g args)) ≤ mb.eval env ae)
    (hrm : mb.eval env ae + 3 * preparationCount (merged (sourceBody g args)) ≤ ma.eval env ae)
    (hm : ma.eval env ae < dim)
    (source_proof : ∀ Cs : BaseCom dim,
      PendingCompiler.SourceAt gs (sf + 1) ae dim env 0 (.call name args MapExpr.idM) Cs →
        SpecErrorResolved.approxSpecTriple source de fuel ctx dim Cs)
    (inputs : ScopedApproximateSpecTransport.Inputs de fuel ctx dim source compiler continuity D
      (pool (ma.eval env ae) (mb.eval env ae)
        (mb.eval env ae + 3 * preparationCount (merged (sourceBody g args)))) 0
      (runFactor ⟨ab, mb, ma, .lit 0⟩ ⟨.lit 0, []⟩ env ae dim (.lit 0) (sourceBody g args) *
        ExactChannelBounds.factor (resetChain dim (pool (ma.eval env ae) (mb.eval env ae)
          (mb.eval env ae + 3 * preparationCount (merged (sourceBody g args))))))) :
    ∃ Cs : BaseCom dim,
      Circ.toQParamPPMAST (.call name args MapExpr.idM) = some (.call name args MapExpr.idM) ∧
      PendingCompiler.SourceAt gs (sf + 1) ae dim env 0 (.call name args MapExpr.idM) Cs ∧
      ∃ actual : BaseCom dim,
        ScopedInterpretation.denoteExact pgs (tf + 1) ae dim ab mb ma env
          (.call name args MapExpr.idM) = some actual ∧
        SpecErrorResolved.approxSpecTriple
          (SpecErrorEmission.block compiler continuity source) de fuel ctx dim actual := by
  obtain ⟨Cs, hs, pk⟩ := ScopedCheckedCall.packet gs sf pgs tf
    ⟨ab, mb, ma, .lit 0⟩ ⟨.lit 0, []⟩ env ae dim D (.lit 0) [] name args g pg
    link compat shape hsf htf hc hb hda har hrm hm
  have scoping := QParamPPM.ScopedCalls.root_derives pgs (tf + 1) _ _ _ [] hs
  exact ⟨Cs, ScopedApproximateSpecTransport.compiled_spec de fuel ctx source compiler continuity
    pgs (tf + 1) _ (compile_call name args MapExpr.idM) scoping pk
    (source_proof Cs pk.source.source) inputs⟩

#verify_clean exact_source
#verify_clean approximate_source

end FormalRV.QParamSpecPPM.ScopedCheckedCallSpec
