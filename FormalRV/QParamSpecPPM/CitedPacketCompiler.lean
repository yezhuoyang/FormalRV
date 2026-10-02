import FormalRV.QParamSpecPPM.CitedCompile
import FormalRV.QParamSpecPPM.CitedCallPacket

/-! The existing resolved compiler endpoint for already-proved retained-call packets. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CitedPacketDraft

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM ContextualAllocation CitedCallSemantics
open ScopedProductionCore (Bounds)
open Junk RegionComposition
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning

theorem correct {gs rawGs pgs policy sf tf dim D M lo hi ae env ab mb ma after recordsAfter src b}
    (compiled : CitedCompile.At policy src)
    (library : Synthesis.resolveGadgets policy rawGs = some pgs)
    (packet : ∃ P S : BaseCom dim, ∃ J : DensityMat dim → DensityMat dim,
      CitedCallPacket.Packet gs pgs sf tf ⟨ab, mb, ma, .lit 0⟩
        ⟨.lit 0, []⟩ after ⟨.lit 0, []⟩ recordsAfter ae dim env 0 D M lo hi
        src compiled.resolved P S J b) :
    Circ.toQParamPPMAST src = some compiled.raw ∧ ∃ S actual : BaseCom dim,
      PendingCompiler.SourceAt gs sf ae dim env 0 src S ∧
      ScopedInterpretation.denote policy rawGs tf ae dim ab mb ma env compiled.raw =
        some actual ∧
      ∃ J : DensityMat dim → DensityMat dim,
        ApproxLowersUpToJunkOn (pool M lo hi) actual S J b.error := by
  obtain ⟨P, S, J, h⟩ := packet
  obtain ⟨out, hs, hp⟩ := h.as_scoped
  obtain ⟨hc, hS, actual, ht, he⟩ := hp.correct_resolved policy rawGs pgs tf after.next
    compiled.compilation library compiled.resolution
    (ScopedCalls.root_derives pgs tf compiled.resolved out after.next after.names hs)
  exact ⟨hc, S, actual, hS, ht, J, he⟩

variable {gs : GadgetEnv} {rawGs pgs : PPMGadgetEnv} {policy : Synthesis.Policy}
variable {sf tf dim D M lo hi : Nat} {ae : ArrEnv} {env : VarEnv}
variable {ab mb ma : GExpr} {after : Scope} {recordsAfter : Cursor} {src : Circ} {b : Bounds}

theorem exact_source (compiled : CitedCompile.At policy src)
    (library : Synthesis.resolveGadgets policy rawGs = some pgs)
    (packet : ∃ P S : BaseCom dim, ∃ J : DensityMat dim → DensityMat dim,
      CitedCallPacket.Packet gs pgs sf tf ⟨ab, mb, ma, .lit 0⟩
        ⟨.lit 0, []⟩ after ⟨.lit 0, []⟩ recordsAfter ae dim env 0 D M lo hi
        src compiled.resolved P S J b)
    (de : DefEnv) (fuel : Nat) (ctx : Ctx) (source : SpecBlock)
    (compiler : Option SExpr) (continuity : SExpr)
    (sourceProof : ∀ S : BaseCom dim, PendingCompiler.SourceAt gs sf ae dim env 0 src S →
      specTriple source de fuel ctx dim S)
    (inputs : ScopedExactSpecTransport.Inputs de fuel ctx dim source compiler
      D (pool M lo hi) b.error) :
    ∃ S actual : BaseCom dim,
      PendingCompiler.SourceAt gs sf ae dim env 0 src S ∧
      ScopedInterpretation.denote policy rawGs tf ae dim ab mb ma env compiled.raw =
        some actual ∧
      SpecErrorResolved.approxSpecTriple (SpecErrorEmission.block compiler continuity source)
        de fuel ctx dim actual := by
  obtain ⟨P, S, J, h⟩ := packet
  obtain ⟨out, hs, hp⟩ := h.as_scoped
  obtain ⟨_, hS, actual, ht, hspec⟩ := ScopedExactSpecTransport.compiled_spec_resolved
    de fuel ctx source compiler continuity policy rawGs pgs tf after.next
    compiled.compilation library compiled.resolution
    (ScopedCalls.root_derives pgs tf compiled.resolved out after.next after.names hs) hp
    (sourceProof S hp.source.source) inputs
  exact ⟨S, actual, hS, ht, hspec⟩

theorem approximate_source (compiled : CitedCompile.At policy src)
    (library : Synthesis.resolveGadgets policy rawGs = some pgs)
    (packet : ∃ P S : BaseCom dim, ∃ J : DensityMat dim → DensityMat dim,
      CitedCallPacket.Packet gs pgs sf tf ⟨ab, mb, ma, .lit 0⟩
        ⟨.lit 0, []⟩ after ⟨.lit 0, []⟩ recordsAfter ae dim env 0 D M lo hi
        src compiled.resolved P S J b)
    (de : DefEnv) (fuel : Nat) (ctx : Ctx) (source : SpecBlock)
    (compiler : Option SExpr) (continuity : SExpr)
    (sourceProof : ∀ S : BaseCom dim, PendingCompiler.SourceAt gs sf ae dim env 0 src S →
      SpecErrorResolved.approxSpecTriple source de fuel ctx dim S)
    (inputs : ScopedApproximateSpecTransport.Inputs de fuel ctx dim source compiler continuity
      D (pool M lo hi) b.error
      (b.junkAmp * ExactChannelBounds.factor (resetChain dim (pool M lo hi)))) :
    ∃ S actual : BaseCom dim,
      PendingCompiler.SourceAt gs sf ae dim env 0 src S ∧
      ScopedInterpretation.denote policy rawGs tf ae dim ab mb ma env compiled.raw =
        some actual ∧
      SpecErrorResolved.approxSpecTriple (SpecErrorEmission.block compiler continuity source)
        de fuel ctx dim actual := by
  obtain ⟨P, S, J, h⟩ := packet
  obtain ⟨out, hs, hp⟩ := h.as_scoped
  obtain ⟨_, hS, actual, ht, hspec⟩ := ScopedApproximateSpecTransport.compiled_spec_resolved
    de fuel ctx source compiler continuity policy rawGs pgs tf after.next
    compiled.compilation library compiled.resolution
    (ScopedCalls.root_derives pgs tf compiled.resolved out after.next after.names hs) hp
    (sourceProof S hp.source.source) inputs
  exact ⟨S, actual, hS, ht, hspec⟩

#verify_clean correct
#verify_clean exact_source
#verify_clean approximate_source

end FormalRV.QParamSpecPPM.CitedPacketDraft
