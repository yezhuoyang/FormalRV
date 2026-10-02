import FormalRV.QParamSpecPPM.ScopedCheckedRunIntervals
import FormalRV.QParamSpecPPM.ScopedExactSpecTransport
import FormalRV.QParamSpecPPM.ScopedApproximateSpecTransport
import FormalRV.QParamSpecPPM.ScopedSpecInputBounds
import FormalRV.QParamSpecPPM.PrimitiveAmplificationBounds

/-!
Source-specification reuse for any admitted coherent run. The two executable checks and
four scalar intervals generate the actual compiler/scoper pins and the complete local
packet. Clients supply their already-proved source specification and spatial/numerical
specification checks; no target command or target correctness premise is accepted.

The output row is the ordinary error emitter's AST. A saved-file client must additionally
pin that AST and its executable to the separately parsed artifact. These endpoints transfer
the quantum column; labels, probability columns, and resource rows are separate obligations.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ScopedCheckedRunSpec

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParam
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.RunCertificateProducer
open FormalRV.QParamSpecPPM.ScopedCheckedRun
open FormalRV.QParamSpecPPM.ScopedRunAllocation (preparationCount)
open FormalRV.QParamSpecPPM.RegionComposition (pool)

/-- An exact source proof transfers through the generated run packet. The source-proof
function is only over executions of the fixed source AST, pinned by the existing interpreter. -/
theorem exact_source (gs : GadgetEnv) (sf : Nat) (pgs : PPMGadgetEnv) (tf : Nat)
    (env : VarEnv) (ae : ArrEnv) (dim D : Nat) (ab mb ma : GExpr) (src : Circ)
    (de : DefEnv) (fuel : Nat) (ctx : Ctx) (source : SpecBlock)
    (compiler : Option SExpr) (continuity : SExpr)
    (hsf : depth src ≤ sf) (htf : (merged src).length + 16 ≤ tf)
    (hc : check D env ae 0 src = true) (hb : ScopedCheckedRunIntervals.backendCheck src = true)
    (hda : D ≤ ab.eval env ae)
    (har : ab.eval env ae + preparationCount (merged src) ≤ mb.eval env ae)
    (hrm : mb.eval env ae + 3 * preparationCount (merged src) ≤ ma.eval env ae)
    (hm : ma.eval env ae < dim)
    (source_proof : ∀ Cs : BaseCom dim, PendingCompiler.SourceAt gs sf ae dim env 0 src Cs →
      specTriple source de fuel ctx dim Cs)
    (inputs : ScopedExactSpecTransport.Inputs de fuel ctx dim source compiler D
      (pool (ma.eval env ae) (mb.eval env ae)
        (mb.eval env ae + 3 * preparationCount (merged src))) 0) :
    ∃ Cs : BaseCom dim,
      Circ.toQParamPPMAST src = some (PendingRun.flush ⟨rotations src, distinct src, .lit 0⟩) ∧
      PendingCompiler.SourceAt gs sf ae dim env 0 src Cs ∧
      ∃ actual : BaseCom dim,
        ScopedInterpretation.denoteExact pgs tf ae dim ab mb ma env
          (PendingRun.flush ⟨rotations src, distinct src, .lit 0⟩) = some actual ∧
        SpecErrorResolved.approxSpecTriple
          (SpecErrorEmission.block compiler continuity source) de fuel ctx dim actual := by
  have hl := ScopedCheckedRunIntervals.layout ⟨ab, mb, ma, .lit 0⟩ ⟨.lit 0, []⟩ env ae
    dim D (.lit 0) src hc hb hda har hrm hm
  obtain ⟨Cs, hp, hs, packet⟩ := ScopedCheckedRun.packet gs sf pgs tf
    ⟨ab, mb, ma, .lit 0⟩ ⟨.lit 0, []⟩ env ae dim D (ma.eval env ae)
    (mb.eval env ae) (mb.eval env ae + 3 * preparationCount (merged src))
    (.lit 0) (.lit 0) [] src (List.range D) hsf htf hc hl.ready
    (by omega) (by omega) hrm hm hl.clean hl.touched
  have hcompile : Circ.toQParamPPMAST src =
      some (PendingRun.flush ⟨rotations src, distinct src, .lit 0⟩) := by
    simp only [Circ.toQParamPPMAST, PendingRun.empty, hp, Option.map_some, QParamPPMAST.appS]
  have hscope := ScopedCalls.root_derives pgs tf
    (PendingRun.flush ⟨rotations src, distinct src, .lit 0⟩) (target (.lit 0) src)
    (ScopedRunAllocation.finalBase (.lit 0) (merged src))
    (ScopedRunAllocation.finalMap [] (merged src)) hs
  exact ⟨Cs, ScopedExactSpecTransport.compiled_spec de fuel ctx source compiler continuity
    pgs tf _ hcompile hscope packet (source_proof Cs packet.source.source) inputs⟩

/-- An already approximate source uses the same generated run packet. Its nonzero allowance
is multiplied by the proved resource-map/reset continuity, never silently discarded. -/
theorem approximate_source (gs : GadgetEnv) (sf : Nat) (pgs : PPMGadgetEnv) (tf : Nat)
    (env : VarEnv) (ae : ArrEnv) (dim D : Nat) (ab mb ma : GExpr) (src : Circ)
    (de : DefEnv) (fuel : Nat) (ctx : Ctx) (source : SpecBlock)
    (compiler : Option SExpr) (continuity : SExpr)
    (hsf : depth src ≤ sf) (htf : (merged src).length + 16 ≤ tf)
    (hc : check D env ae 0 src = true) (hb : ScopedCheckedRunIntervals.backendCheck src = true)
    (hda : D ≤ ab.eval env ae)
    (har : ab.eval env ae + preparationCount (merged src) ≤ mb.eval env ae)
    (hrm : mb.eval env ae + 3 * preparationCount (merged src) ≤ ma.eval env ae)
    (hm : ma.eval env ae < dim)
    (source_proof : ∀ Cs : BaseCom dim, PendingCompiler.SourceAt gs sf ae dim env 0 src Cs →
      SpecErrorResolved.approxSpecTriple source de fuel ctx dim Cs)
    (inputs : ScopedApproximateSpecTransport.Inputs de fuel ctx dim source compiler continuity D
      (pool (ma.eval env ae) (mb.eval env ae)
        (mb.eval env ae + 3 * preparationCount (merged src))) 0
      (runFactor ⟨ab, mb, ma, .lit 0⟩ ⟨.lit 0, []⟩ env ae dim (.lit 0) src *
        ExactChannelBounds.factor (resetChain dim (pool (ma.eval env ae) (mb.eval env ae)
          (mb.eval env ae + 3 * preparationCount (merged src)))))) :
    ∃ Cs : BaseCom dim,
      Circ.toQParamPPMAST src = some (PendingRun.flush ⟨rotations src, distinct src, .lit 0⟩) ∧
      PendingCompiler.SourceAt gs sf ae dim env 0 src Cs ∧
      ∃ actual : BaseCom dim,
        ScopedInterpretation.denoteExact pgs tf ae dim ab mb ma env
          (PendingRun.flush ⟨rotations src, distinct src, .lit 0⟩) = some actual ∧
        SpecErrorResolved.approxSpecTriple
          (SpecErrorEmission.block compiler continuity source) de fuel ctx dim actual := by
  have hl := ScopedCheckedRunIntervals.layout ⟨ab, mb, ma, .lit 0⟩ ⟨.lit 0, []⟩ env ae
    dim D (.lit 0) src hc hb hda har hrm hm
  obtain ⟨Cs, hp, hs, packet⟩ := ScopedCheckedRun.packet gs sf pgs tf
    ⟨ab, mb, ma, .lit 0⟩ ⟨.lit 0, []⟩ env ae dim D (ma.eval env ae)
    (mb.eval env ae) (mb.eval env ae + 3 * preparationCount (merged src))
    (.lit 0) (.lit 0) [] src (List.range D) hsf htf hc hl.ready
    (by omega) (by omega) hrm hm hl.clean hl.touched
  have hcompile : Circ.toQParamPPMAST src =
      some (PendingRun.flush ⟨rotations src, distinct src, .lit 0⟩) := by
    simp only [Circ.toQParamPPMAST, PendingRun.empty, hp, Option.map_some, QParamPPMAST.appS]
  have hscope := ScopedCalls.root_derives pgs tf
    (PendingRun.flush ⟨rotations src, distinct src, .lit 0⟩) (target (.lit 0) src)
    (ScopedRunAllocation.finalBase (.lit 0) (merged src))
    (ScopedRunAllocation.finalMap [] (merged src)) hs
  exact ⟨Cs, ScopedApproximateSpecTransport.compiled_spec de fuel ctx source compiler continuity
    pgs tf _ hcompile hscope packet (source_proof Cs packet.source.source) inputs⟩

#verify_clean exact_source
#verify_clean approximate_source

/-- The conservative scalar ceiling eliminates all per-program matrix-norm arithmetic.
The existing specification checks must still prove that this ceiling fits the written
continuity expression, under the actual source binders. -/
theorem approximate_source_ceiling (gs : GadgetEnv) (sf : Nat) (pgs : PPMGadgetEnv) (tf : Nat)
    (env : VarEnv) (ae : ArrEnv) (dim D : Nat) (ab mb ma : GExpr) (src : Circ)
    (de : DefEnv) (fuel : Nat) (ctx : Ctx) (source : SpecBlock)
    (compiler : Option SExpr) (continuity : SExpr)
    (hsf : depth src ≤ sf) (htf : (merged src).length + 16 ≤ tf)
    (hc : check D env ae 0 src = true) (hb : ScopedCheckedRunIntervals.backendCheck src = true)
    (hda : D ≤ ab.eval env ae)
    (har : ab.eval env ae + preparationCount (merged src) ≤ mb.eval env ae)
    (hrm : mb.eval env ae + 3 * preparationCount (merged src) ≤ ma.eval env ae)
    (hm : ma.eval env ae < dim)
    (source_proof : ∀ Cs : BaseCom dim, PendingCompiler.SourceAt gs sf ae dim env 0 src Cs →
      SpecErrorResolved.approxSpecTriple source de fuel ctx dim Cs)
    (inputs : ScopedApproximateSpecTransport.Inputs de fuel ctx dim source compiler continuity D
      (pool (ma.eval env ae) (mb.eval env ae)
        (mb.eval env ae + 3 * preparationCount (merged src))) 0
      ((576 : ℝ)^(merged src).length * 2^(1 + 3 * preparationCount (merged src)))) :
    ∃ Cs : BaseCom dim,
      Circ.toQParamPPMAST src = some (PendingRun.flush ⟨rotations src, distinct src, .lit 0⟩) ∧
      PendingCompiler.SourceAt gs sf ae dim env 0 src Cs ∧
      ∃ actual : BaseCom dim,
        ScopedInterpretation.denoteExact pgs tf ae dim ab mb ma env
          (PendingRun.flush ⟨rotations src, distinct src, .lit 0⟩) = some actual ∧
        SpecErrorResolved.approxSpecTriple
          (SpecErrorEmission.block compiler continuity source) de fuel ctx dim actual := by
  exact approximate_source gs sf pgs tf env ae dim D ab mb ma src de fuel ctx source
    compiler continuity hsf htf hc hb hda har hrm hm source_proof
    (inputs.mono le_rfl (PrimitiveAmplificationBounds.checkedRun_reset_le
      env ae dim D ab mb ma src hc hb hda har hrm hm))

#verify_clean approximate_source_ceiling

end FormalRV.QParamSpecPPM.ScopedCheckedRunSpec
