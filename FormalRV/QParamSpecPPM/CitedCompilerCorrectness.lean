import FormalRV.QParamSpecPPM.CitedPacketCompiler
import FormalRV.QParamSpecPPM.CitedCallProducer

/-! Compiler-correctness and specification endpoints for retained-call certificates. The
compiler and library pins are the real production passes. The expanded scoping equation is
derived by the call-semantics adequacy theorem; clients do not reduce it. Specification inputs
remain the existing explicit checks on error, clean resources and postcondition locality. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CitedCompilerCorrectness

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.CitedCallSemantics FormalRV.QParamSpecPPM.CitedCallProducer
open FormalRV.QParamSpecPPM.ScopedProductionCore (Bounds)
open FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning

variable {gs : GadgetEnv} {compilerGs rawGs pgs : PPMGadgetEnv} {policy : Synthesis.Policy}
variable {sf tf dim D M lo hi : Nat} {ae : ArrEnv} {env : VarEnv}
variable {ab mb ma : GExpr} {after : Scope} {recordsAfter : Cursor} {src : Circ} {b : Bounds}

theorem correct (compiled : CitedCompile.At policy src)
    (library : Synthesis.resolveGadgets policy rawGs = some pgs)
    (checked : Checked gs compilerGs pgs ae dim sf tf ⟨ab, mb, ma, .lit 0⟩ env
      ⟨.lit 0, []⟩ after ⟨.lit 0, []⟩ recordsAfter 0 D M lo hi src compiled.resolved b) :
    Circ.toQParamPPMAST src = some compiled.raw ∧ ∃ S actual : BaseCom dim,
      PendingCompiler.SourceAt gs sf ae dim env 0 src S ∧
      ScopedInterpretation.denote policy rawGs tf ae dim ab mb ma env compiled.raw =
        some actual ∧
      ∃ J : DensityMat dim → DensityMat dim,
        ApproxLowersUpToJunkOn (pool M lo hi) actual S J b.error :=
  CitedPacketDraft.correct compiled library (produce checked)

theorem exact_source (compiled : CitedCompile.At policy src)
    (library : Synthesis.resolveGadgets policy rawGs = some pgs)
    (checked : Checked gs compilerGs pgs ae dim sf tf ⟨ab, mb, ma, .lit 0⟩ env
      ⟨.lit 0, []⟩ after ⟨.lit 0, []⟩ recordsAfter 0 D M lo hi src compiled.resolved b)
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
        de fuel ctx dim actual :=
  CitedPacketDraft.exact_source compiled library (produce checked)
    de fuel ctx source compiler continuity sourceProof inputs

theorem approximate_source (compiled : CitedCompile.At policy src)
    (library : Synthesis.resolveGadgets policy rawGs = some pgs)
    (checked : Checked gs compilerGs pgs ae dim sf tf ⟨ab, mb, ma, .lit 0⟩ env
      ⟨.lit 0, []⟩ after ⟨.lit 0, []⟩ recordsAfter 0 D M lo hi src compiled.resolved b)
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
        de fuel ctx dim actual :=
  CitedPacketDraft.approximate_source compiled library (produce checked)
    de fuel ctx source compiler continuity sourceProof inputs

#verify_clean correct
#verify_clean exact_source
#verify_clean approximate_source

end FormalRV.QParamSpecPPM.CitedCompilerCorrectness
