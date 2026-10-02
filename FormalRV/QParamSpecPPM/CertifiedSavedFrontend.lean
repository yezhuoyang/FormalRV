import FormalRV.QParamSpecPPM.CertifiedPrintedFrontend
import FormalRV.QParamSpecPPM.PPMCompileNorm

/-! Certify the printed compiler result through retained calls. The producer checks the
artifact against the actual compiler, resolves the printed library and program, and builds
certificates against that resolved syntax. It never assumes normalization preserves a channel.
Physical conditions, compiler error, and inherited source error remain explicit. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CertifiedSavedFrontend

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open ProductionDraft (Context)
open ContextualAllocation CitedCallSemantics Junk
open RegionComposition (pool)

structure Generated (ctx : Context) (sf : Nat) (src : Circ)
    (rawGs : PPMGadgetEnv) (saved : QParamPPMAST) where
  compiled : CitedCompile.At ctx.policy src
  artifact : saved = DJTransport.railNorm compiled.raw
  library : Synthesis.resolveGadgets ctx.policy rawGs = some ctx.pgs
  resolved : QParamPPMAST
  resolution : Synthesis.resolve ctx.policy saved = some resolved
  certificate : CertifiedPacket.Certificate ctx sf ctx.tf
    ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0) src resolved

abbrev Generated.draft {ctx sf src rawGs saved} (g : Generated ctx sf src rawGs saved) :=
  g.certificate.packet

/-- The typed builder may reuse callee certificates, but must certify the saved syntax. -/
noncomputable def buildWith (ctx : Context) (builder : CertifiedFrontend.Local ctx)
    (sf : Nat) (src : Circ) (rawGs : PPMGadgetEnv) (saved : QParamPPMAST)
    (library : Synthesis.resolveGadgets ctx.policy rawGs = some ctx.pgs) :
    Option (Generated ctx sf src rawGs saved) := do
  let compiled ← CitedCompile.compile ctx.policy src
  if ha : saved = DJTransport.railNorm compiled.raw then
    match hr : Synthesis.resolve ctx.policy saved with
    | none => none
    | some resolved => do
      let c ← builder sf ctx.tf ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0) src resolved
      return ⟨compiled, ha, library, resolved, hr, c⟩
  else none

noncomputable def build (ctx : Context) (bodies : CertifiedFrontend.Bodies ctx)
    (sf : Nat) (src : Circ) (rawGs : PPMGadgetEnv) (saved : QParamPPMAST)
    (library : Synthesis.resolveGadgets ctx.policy rawGs = some ctx.pgs) :
    Option (Generated ctx sf src rawGs saved) :=
  buildWith ctx (CertifiedPrintedFrontend.build ctx bodies) sf src rawGs saved library

variable {ctx : Context} {sf : Nat} {src : Circ} {rawGs : PPMGadgetEnv}
variable {saved : QParamPPMAST}

theorem Generated.execution (g : Generated ctx sf src rawGs saved)
    (env : VarEnv) (h : g.draft.conditions env) :
    ∃ P S : BaseCom ctx.dim, ∃ J : DensityMat ctx.dim → DensityMat ctx.dim,
      ∃ actual : BaseCom ctx.dim,
        CitedCallPacket.Packet ctx.gs ctx.pgs sf ctx.tf ctx.cfg
          ⟨.lit 0, []⟩ g.draft.after ⟨.lit 0, []⟩ g.draft.records
          ctx.ae ctx.dim env 0 ctx.D ctx.M (g.draft.lo env) (g.draft.hi env)
          src g.resolved P S J (g.draft.bounds env) ∧
        ScopedInterpretation.denote ctx.policy rawGs ctx.tf ctx.ae ctx.dim ctx.ab ctx.mb ctx.ma
          env saved = some actual ∧
        ∀ ρ, c_eval actual ρ = c_eval P ρ := by
  obtain ⟨P, S, J, pk⟩ := g.draft.produced env h
  obtain ⟨out, hs, scopedPacket⟩ := pk.as_scoped
  have ht := ScopedCalls.root_derives ctx.pgs ctx.tf g.resolved out
    g.draft.after.next g.draft.after.names hs
  obtain ⟨actual, ha, he⟩ :=
    (ScopedInterpretation.Realizes.of_allocated g.resolution ht scopedPacket.allocated).denote
      g.library
  exact ⟨P, S, J, actual, pk, ha, he⟩

theorem Generated.correct (g : Generated ctx sf src rawGs saved)
    (env : VarEnv) (h : g.draft.conditions env) :
    Circ.toQParamPPMAST src = some g.compiled.raw ∧ ∃ S actual : BaseCom ctx.dim,
      PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S ∧
      ScopedInterpretation.denote ctx.policy rawGs ctx.tf ctx.ae ctx.dim ctx.ab ctx.mb ctx.ma
        env saved = some actual ∧
      ∃ J : DensityMat ctx.dim → DensityMat ctx.dim,
        ApproxLowersUpToJunkOn (pool ctx.M (g.draft.lo env) (g.draft.hi env))
          actual S J (g.draft.bounds env).error := by
  obtain ⟨P, S, J, actual, pk, ha, he⟩ := g.execution env h
  refine ⟨g.compiled.compilation, S, actual, pk.source.source, ha, J, ?_⟩
  intro ρ hρ
  rw [he]
  exact pk.region.lowering ρ hρ

theorem Generated.exact_source (g : Generated ctx sf src rawGs saved)
    (env : VarEnv) (h : g.draft.conditions env)
    (de : DefEnv) (F : Nat) (sc : Ctx) (source : SpecBlock)
    (compiler : Option SExpr) (continuity : SExpr)
    (hs : ∀ S : BaseCom ctx.dim, PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S →
      specTriple source de F sc ctx.dim S)
    (hi : ScopedExactSpecTransport.Inputs de F sc ctx.dim source compiler ctx.D
      (pool ctx.M (g.draft.lo env) (g.draft.hi env)) (g.draft.bounds env).error) :
    ∃ S actual : BaseCom ctx.dim,
      PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S ∧
      ScopedInterpretation.denote ctx.policy rawGs ctx.tf ctx.ae ctx.dim ctx.ab ctx.mb ctx.ma
        env saved = some actual ∧
      SpecErrorResolved.approxSpecTriple (SpecErrorEmission.block compiler continuity source)
        de F sc ctx.dim actual := by
  obtain ⟨P, S, J, actual, pk, ha, he⟩ := g.execution env h
  have hl : ApproxLowersUpToJunkOn (pool ctx.M (g.draft.lo env) (g.draft.hi env))
      actual S J (g.draft.bounds env).error := by
    intro ρ hρ
    rw [he]
    exact pk.region.lowering ρ hρ
  exact ⟨S, actual, pk.source.source, ha,
    SpecErrorResolved.spec_of_exact_source de F sc ctx.dim source compiler continuity S actual
      (fun _ ↦ J) (hs S pk.source.source)
      (ScopedExactSpecTransport.conditions_of_lowering hi pk.region hl)⟩

theorem Generated.approximate_source (g : Generated ctx sf src rawGs saved)
    (env : VarEnv) (h : g.draft.conditions env)
    (de : DefEnv) (F : Nat) (sc : Ctx) (source : SpecBlock)
    (compiler : Option SExpr) (continuity : SExpr)
    (hs : ∀ S : BaseCom ctx.dim, PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S →
      SpecErrorResolved.approxSpecTriple source de F sc ctx.dim S)
    (hi : ScopedApproximateSpecTransport.Inputs de F sc ctx.dim source compiler continuity ctx.D
      (pool ctx.M (g.draft.lo env) (g.draft.hi env)) (g.draft.bounds env).error
      ((g.draft.bounds env).junkAmp * ExactChannelBounds.factor
        (resetChain ctx.dim (pool ctx.M (g.draft.lo env) (g.draft.hi env))))) :
    ∃ S actual : BaseCom ctx.dim,
      PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S ∧
      ScopedInterpretation.denote ctx.policy rawGs ctx.tf ctx.ae ctx.dim ctx.ab ctx.mb ctx.ma
        env saved = some actual ∧
      SpecErrorResolved.approxSpecTriple (SpecErrorEmission.block compiler continuity source)
        de F sc ctx.dim actual := by
  obtain ⟨P, S, J, actual, pk, ha, he⟩ := g.execution env h
  have hl : ApproxLowersUpToJunkOn (pool ctx.M (g.draft.lo env) (g.draft.hi env))
      actual S J (g.draft.bounds env).error := by
    intro ρ hρ
    rw [he]
    exact pk.region.lowering ρ hρ
  exact ⟨S, actual, pk.source.source, ha,
    SpecErrorResolved.spec_of_source de F sc ctx.dim source compiler continuity S actual
      (fun _ ↦ J ∘ forgetRest ctx.dim (pool ctx.M (g.draft.lo env) (g.draft.hi env)))
      (hs S pk.source.source)
      (ScopedApproximateSpecTransport.conditions_of_lowering hi pk.region hl)⟩

#verify_clean buildWith
#verify_clean build
#verify_clean Generated.execution
#verify_clean Generated.correct
#verify_clean Generated.exact_source
#verify_clean Generated.approximate_source

end FormalRV.QParamSpecPPM.CertifiedSavedFrontend
