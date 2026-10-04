import FormalRV.QParamSpecPPM.CertifiedPacket
import FormalRV.QParamSpecPPM.CitedPacketCompiler

/-! The compiler endpoint consumes the certificate returned by construction, not a separately
assumed whole-program Checked derivation. Source errors and resource amplification are retained.
This module is the semantic endpoint; the producer's supported syntax is a separate contract. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CertifiedCompiler

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM ContextualAllocation CitedCallSemantics
open ProductionDraft (Context)
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning

structure Generated (ctx : Context) (rawGs : PPMGadgetEnv) (sf : Nat) (src : Circ) where
  compiled : CitedCompile.At ctx.policy src
  library : Synthesis.resolveGadgets ctx.policy rawGs = some ctx.pgs
  certificate : CertifiedPacket.Certificate ctx sf ctx.tf
    ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0) src compiled.resolved

abbrev Generated.draft {ctx rawGs sf src} (g : Generated ctx rawGs sf src) :=
  g.certificate.packet

/-- Identify the artifact using compiler determinism, without unfolding a generated certificate. -/
theorem Generated.raw_eq {ctx rawGs sf src} (g : Generated ctx rawGs sf src)
    {target : QParamPPMAST} (compiled : Circ.toQParamPPMAST src = some target) :
    g.compiled.raw = target :=
  Option.some.inj (g.compiled.compilation.symm.trans compiled)

theorem Generated.correct {ctx rawGs sf src} (g : Generated ctx rawGs sf src)
    (env : VarEnv) (h : g.draft.conditions env) :
    Circ.toQParamPPMAST src = some g.compiled.raw ∧ ∃ S actual : BaseCom ctx.dim,
      PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S ∧
      ScopedInterpretation.denote ctx.policy rawGs ctx.tf ctx.ae ctx.dim ctx.ab ctx.mb ctx.ma
        env g.compiled.raw = some actual ∧
      ∃ J : DensityMat ctx.dim → DensityMat ctx.dim,
        Junk.ApproxLowersUpToJunkOn (RegionComposition.pool ctx.M
          (g.draft.lo env) (g.draft.hi env)) actual S J (g.draft.bounds env).error :=
  CitedPacketDraft.correct g.compiled g.library (g.draft.produced env h)

theorem Generated.exact_source {ctx rawGs sf src} (g : Generated ctx rawGs sf src)
    (env : VarEnv) (h : g.draft.conditions env)
    (de : DefEnv) (fuel : Nat) (qctx : Ctx) (source : SpecBlock)
    (compiler : Option SExpr) (continuity : SExpr)
    (sourceProof : ∀ S : BaseCom ctx.dim,
      PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S →
        specTriple source de fuel qctx ctx.dim S)
    (inputs : ScopedExactSpecTransport.Inputs de fuel qctx ctx.dim source compiler ctx.D
      (RegionComposition.pool ctx.M (g.draft.lo env) (g.draft.hi env))
      (g.draft.bounds env).error) :
    ∃ S actual : BaseCom ctx.dim,
      PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S ∧
      ScopedInterpretation.denote ctx.policy rawGs ctx.tf ctx.ae ctx.dim ctx.ab ctx.mb ctx.ma
        env g.compiled.raw = some actual ∧
      SpecErrorResolved.approxSpecTriple (SpecErrorEmission.block compiler continuity source)
        de fuel qctx ctx.dim actual :=
  CitedPacketDraft.exact_source g.compiled g.library (g.draft.produced env h)
    de fuel qctx source compiler continuity sourceProof inputs

theorem Generated.approximate_source {ctx rawGs sf src} (g : Generated ctx rawGs sf src)
    (env : VarEnv) (h : g.draft.conditions env)
    (de : DefEnv) (fuel : Nat) (qctx : Ctx) (source : SpecBlock)
    (compiler : Option SExpr) (continuity : SExpr)
    (sourceProof : ∀ S : BaseCom ctx.dim,
      PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S →
        SpecErrorResolved.approxSpecTriple source de fuel qctx ctx.dim S)
    (inputs : ScopedApproximateSpecTransport.Inputs de fuel qctx ctx.dim source compiler
      continuity ctx.D (RegionComposition.pool ctx.M (g.draft.lo env) (g.draft.hi env))
      (g.draft.bounds env).error
      ((g.draft.bounds env).junkAmp * ExactChannelBounds.factor
        (resetChain ctx.dim
          (RegionComposition.pool ctx.M (g.draft.lo env) (g.draft.hi env))))) :
    ∃ S actual : BaseCom ctx.dim,
      PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S ∧
      ScopedInterpretation.denote ctx.policy rawGs ctx.tf ctx.ae ctx.dim ctx.ab ctx.mb ctx.ma
        env g.compiled.raw = some actual ∧
      SpecErrorResolved.approxSpecTriple (SpecErrorEmission.block compiler continuity source)
        de fuel qctx ctx.dim actual :=
  CitedPacketDraft.approximate_source g.compiled g.library (g.draft.produced env h)
    de fuel qctx source compiler continuity sourceProof inputs

#verify_clean Generated.raw_eq
#verify_clean Generated.correct
#verify_clean Generated.exact_source
#verify_clean Generated.approximate_source

end FormalRV.QParamSpecPPM.CertifiedCompiler
