import FormalRV.QParamSpecPPM.CitedCallSemantics
import FormalRV.QParamSpecPPM.ScopedPacketProducer
import FormalRV.QParamSpecPPM.ScopedExactSpecTransport
import FormalRV.QParamSpecPPM.ScopedApproximateSpecTransport

/-!
# Compiler packets whose target keeps its calls

The source execution and resource/error capsule are the existing ones. Only the target
execution field uses the compositional call semantics. Each call pins both declared bodies,
their formal parameters, actual arguments and allocation state. Its error is the child's error.
The exact and approximate source transports below reuse the existing specification theory.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CitedCallPacket

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.CitedCallSemantics
open FormalRV.QParamSpecPPM.ScopedProductionCore (Bounds)
open FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning

/-- All semantic evidence is tied to the indexed source and target syntax. -/
structure Packet (gs : GadgetEnv) (pgs : PPMGadgetEnv) (sf tf : Nat) (cfg : Placement)
    (s0 s1 : Scope) (r0 r1 : Cursor) (ae : ArrEnv) (dim : Nat) (env : VarEnv)
    (off D M lo hi : Nat) (src : Circ) (target : QParamPPMAST)
    (Cp Cs : BaseCom dim) (J : DensityMat dim → DensityMat dim) (b : Bounds) : Prop where
  source : SourceExecution.At gs sf ae dim env off src Cs
  target : Runs pgs ae dim tf cfg env s0 s1 r0 r1 target Cp
  region : ApproximateRegionComposition.Capsule dim D M lo hi Cp Cs J
    b.error b.targetAmp b.idealAmp b.junkAmp

/-- Existing local producers supply their complete resource and channel certificate. -/
theorem Packet.of_scoped {gs pgs sf tf cfg s0 s1 r0 r1 ae dim env off D M lo hi}
    {src target out Cp Cs J b}
    (closed : callFree target = true)
    (scope : ScopedCalls.inlineAt pgs tf s0.next s0.names target =
      some (out, s1.next, s1.names))
    (h : ScopedProgramComposition.Packet gs sf cfg r0 r1 ae dim env off D M lo hi
      src out Cp Cs J b.error b.targetAmp b.idealAmp b.junkAmp) :
    Packet gs pgs sf tf cfg s0 s1 r0 r1 ae dim env off D M lo hi src target Cp Cs J b :=
  ⟨h.source, .region closed scope h.allocated, h.region⟩

/-- Cite precisely the source and resolved target definitions selected by the call. No free
child environment, body, offset, or target command can be substituted for these indices. -/
theorem Packet.call {gs pgs sf tf cfg s0 next names r0 r1 ae dim env off D M lo hi}
    {name g pg args Cp Cs J b}
    (sourceLookup : gs.find name = some g)
    (targetLookup : pgs.find? (fun d ↦ d.name == name) = some pg)
    (parameters : pg.params = g.params) (arity : g.params.length = args.length)
    (forward : isRev name = false)
    (capture : SourceScopedSubstitution.avoidsCheck (g.params.zip args) g.body = true)
    (calls : SourceScopedSubstitution.forwardCalls gs g.body = true)
    (fuel : FormalRV.QParam.depth g.body ≤ sf)
    (h : Packet gs pgs sf tf cfg ⟨s0.next, []⟩ ⟨next, names⟩ r0 r1 ae dim env off D M lo hi
      (ScopedCallBoundary.sourceBody g args) (ScopedCallBoundary.targetBody pg args s0.next)
      Cp Cs J b) :
    Packet gs pgs (sf + 1) (tf + 1) cfg s0 ⟨next, []⟩ r0 r1 ae dim env off D M lo hi
      (.call name args MapExpr.idM) (.call name args MapExpr.idM) Cp Cs J b :=
  ⟨SourceScopedSubstitution.call_id args sourceLookup forward capture calls fuel h.source,
    .call targetLookup (parameters ▸ arity) h.target, h.region⟩

theorem Packet.seq {gs pgs sf tf cfg s0 s1 s2 r0 r1 r2 ae dim env off D M lo mid hi}
    {src1 src2 target1 target2 P1 P2 S1 S2 J1 J2 b1 b2}
    (h1 : Packet gs pgs sf tf cfg s0 s1 r0 r1 ae dim env off D M lo mid
      src1 target1 P1 S1 J1 b1)
    (h2 : Packet gs pgs sf tf cfg s1 s2 r1 r2 ae dim env off D M mid hi
      src2 target2 P2 S2 J2 b2) :
    Packet gs pgs (sf + 1) (tf + 1) cfg s0 s2 r0 r2 ae dim env off D M lo hi
      (.seq src1 src2) (.app target1 target2) (Com.useq P1 P2) (Com.useq S1 S2)
      (J2 ∘ J1) (b1.seq b2) :=
  ⟨h1.source.seq h2.source, h1.target.app h2.target, h1.region.seq h2.region⟩

theorem Packet.embed {gs pgs sf tf cfg s0 s1 r0 r1 ae dim env off D M lo hi}
    {src target Cp Cs J b} (shift : GExpr)
    (h : Packet gs pgs sf tf { cfg with dataOff := .add cfg.dataOff shift }
      s0 s1 r0 r1 ae dim env (off + shift.eval env ae) D M lo hi src
      (target.substEWithAvoid (shift.freeVars []) []) Cp Cs J b) :
    Packet gs pgs (sf + 1) (tf + 1) cfg s0 s1 r0 r1 ae dim env off D M lo hi
      (.embed shift src) (.embed shift target) Cp Cs J b :=
  ⟨h.source.embed shift, .embed h.target, h.region⟩

theorem Packet.ite {gs pgs sf tf cfg s0 s1 s2 r0 r1 r2 ae dim env off D M lo mid hi}
    {a b ta tb P1 P2 S1 S2 J1 J2 b1 b2} (guard : GPred)
    (x : Packet gs pgs sf tf cfg s0 s1 r0 r1 ae dim env off D M lo mid a ta P1 S1 J1 b1)
    (y : Packet gs pgs sf tf cfg ⟨s1.next, s0.names⟩ s2 ⟨r1.base, r0.cmap⟩ r2
      ae dim env off D M mid hi b tb P2 S2 J2 b2) :
    Packet gs pgs (sf + 1) (tf + 1) cfg s0 ⟨s2.next, []⟩ r0 ⟨r2.base, r0.cmap⟩
      ae dim env off D M lo hi (.ite guard a b) (.ite guard ta tb)
      (if guard.eval env ae then P1 else P2) (if guard.eval env ae then S1 else S2)
      (if guard.eval env ae then J1 else J2) (if guard.eval env ae then b1 else b2) := by
  refine ⟨SourceExecution.At.ite guard x.source y.source, .ite x.target y.target, ?_⟩
  have h := x.region.ite (guard.eval env ae) y.region
  cases hg : guard.eval env ae <;> simpa only [hg, Bool.false_eq_true, if_false, if_true] using h

/-- Recover the existing packet for adequacy or legacy endpoints. This theorem constructs
the scoping equation; the caller does not reduce an expanded call tree to obtain it. -/
theorem Packet.as_scoped {gs pgs sf tf cfg s0 s1 r0 r1 ae dim env off D M lo hi}
    {src target Cp Cs J b}
    (h : Packet gs pgs sf tf cfg s0 s1 r0 r1 ae dim env off D M lo hi src target Cp Cs J b) :
    ∃ out, ScopedCalls.inlineAt pgs tf s0.next s0.names target =
        some (out, s1.next, s1.names) ∧
      ScopedProgramComposition.Packet gs sf cfg r0 r1 ae dim env off D M lo hi
        src out Cp Cs J b.error b.targetAmp b.idealAmp b.junkAmp := by
  obtain ⟨out, hs, ha⟩ := h.target.sound
  exact ⟨out, hs, h.source, ha, h.region⟩

/-- The public endpoint names the retained target syntax and the original compiler error. -/
theorem Packet.denotes {gs pgs sf tf ab mb ma s1 r1 ae dim env D M lo hi}
    {src target Cp Cs J b}
    (h : Packet gs pgs sf tf ⟨ab, mb, ma, .lit 0⟩ ⟨.lit 0, []⟩ s1 ⟨.lit 0, []⟩ r1
      ae dim env 0 D M lo hi src target Cp Cs J b) :
    Denotes pgs ae dim tf ab mb ma env target Cp ∧
      PendingCompiler.SourceAt gs sf ae dim env 0 src Cs ∧
      ApproxLowersUpToJunkOn (pool M lo hi) Cp Cs J b.error :=
  ⟨⟨s1, r1, h.target⟩, h.source.source, h.region.lowering⟩

/-- Reuse an exact input specification, retaining the checked compiler allowance. -/
theorem Packet.exact_source {gs pgs sf tf cfg s0 s1 r0 r1 ae dim env off D M lo hi}
    {src target Cp Cs J b}
    (h : Packet gs pgs sf tf cfg s0 s1 r0 r1 ae dim env off D M lo hi src target Cp Cs J b)
    (de : DefEnv) (fuel : Nat) (ctx : Ctx) (source : SpecBlock)
    (compiler : Option SExpr) (continuity : SExpr)
    (sourceProof : specTriple source de fuel ctx dim Cs)
    (inputs : ScopedExactSpecTransport.Inputs de fuel ctx dim source compiler
      D (pool M lo hi) b.error) :
    SpecErrorResolved.approxSpecTriple (SpecErrorEmission.block compiler continuity source)
      de fuel ctx dim Cp :=
  SpecErrorResolved.spec_of_exact_source de fuel ctx dim source compiler continuity Cs Cp
    (fun _ ↦ J) sourceProof
    (ScopedExactSpecTransport.conditions_of_lowering inputs h.region h.region.lowering)

/-- Approximate sources keep their inherited error and the certified amplification factor. -/
theorem Packet.approximate_source {gs pgs sf tf cfg s0 s1 r0 r1 ae dim env off D M lo hi}
    {src target Cp Cs J b}
    (h : Packet gs pgs sf tf cfg s0 s1 r0 r1 ae dim env off D M lo hi src target Cp Cs J b)
    (de : DefEnv) (fuel : Nat) (ctx : Ctx) (source : SpecBlock)
    (compiler : Option SExpr) (continuity : SExpr)
    (sourceProof : SpecErrorResolved.approxSpecTriple source de fuel ctx dim Cs)
    (inputs : ScopedApproximateSpecTransport.Inputs de fuel ctx dim source compiler continuity
      D (pool M lo hi) b.error
      (b.junkAmp * ExactChannelBounds.factor (resetChain dim (pool M lo hi)))) :
    SpecErrorResolved.approxSpecTriple (SpecErrorEmission.block compiler continuity source)
      de fuel ctx dim Cp :=
  SpecErrorResolved.spec_of_source de fuel ctx dim source compiler continuity Cs Cp
    (fun _ ↦ J ∘ forgetRest dim (pool M lo hi)) sourceProof
    (ScopedApproximateSpecTransport.conditions_of_lowering inputs h.region h.region.lowering)

#verify_clean Packet.call
#verify_clean Packet.seq
#verify_clean Packet.embed
#verify_clean Packet.ite
#verify_clean Packet.as_scoped
#verify_clean Packet.denotes
#verify_clean Packet.exact_source
#verify_clean Packet.approximate_source

end FormalRV.QParamSpecPPM.CitedCallPacket
