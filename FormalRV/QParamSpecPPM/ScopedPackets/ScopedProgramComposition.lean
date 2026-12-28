import FormalRV.QParamSpecPPM.Source.SourceExecution
import FormalRV.QParamSpecPPM.AllocatorTransport.BoundedAllocatedLoops
import FormalRV.QParamSpecPPM.Regions.ApproximateRegionComposition
import FormalRV.QParamSpecPPM.Allocator.ScopedInterpretation

/-!
# Structural compilation packets

This module defines `Packet`, a structural compilation packet that carries the source execution, the
actual target allocation and the local resource contract together. The sequence and parametric loop
constructors `Packet.seq` and `Packet.forRange` derive all three columns and the error recurrence,
and `Packet.call_id` handles identity calls. Clients supply only child packets and syntax and layout
checks, never a channel equality or a cleanliness or amplification proof for the enclosing sequence
or loop. `Packet.correct` and `Packet.correct_resolved` are the endpoints.

## Scope

The target index is the AST returned by the real scoping pass. The final endpoint checks this pass
explicitly; it does not equate the flat-call interpreter with scoped interpretation. This module
handles coherent and private-control region contracts. Retained-record feed-forward requires a
classical invariant and is outside this interface.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ScopedProgramComposition

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.ApproximateRegionComposition
open FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.RegionComposition (pool)

structure Packet (gs : GadgetEnv) (sf : Nat) (cfg : Placement) (before after : Cursor)
    (ae : ArrEnv) (dim : Nat) (env : VarEnv) (off D M lo hi : Nat)
    (src : Circ) (target : QParamPPMAST) (Cp Cs : BaseCom dim)
    (J : DensityMat dim → DensityMat dim) (ε K L B : ℝ) : Prop where
  source : SourceExecution.At gs sf ae dim env off src Cs
  allocated : AllocatedAs cfg before after ae dim env target Cp
  region : Capsule dim D M lo hi Cp Cs J ε K L B

variable {gs : GadgetEnv} {sf : Nat} {cfg : Placement} {s0 s1 s2 : Cursor}
variable {ae : ArrEnv} {dim : Nat} {env : VarEnv} {off D M a b c : Nat}
variable {src1 src2 : Circ} {target1 target2 : QParamPPMAST}
variable {P1 P2 S1 S2 : BaseCom dim} {J1 J2 : DensityMat dim → DensityMat dim}
variable {e1 e2 K1 K2 L1 L2 B1 B2 : ℝ}

/-- Parent execution and every semantic composition premise come from the two child packets.
The actual allocator state (including its SSA name map) must connect exactly. -/
theorem Packet.seq
    (h1 : Packet gs sf cfg s0 s1 ae dim env off D M a b src1 target1 P1 S1 J1 e1 K1 L1 B1)
    (h2 : Packet gs sf cfg s1 s2 ae dim env off D M b c src2 target2 P2 S2 J2 e2 K2 L2 B2) :
    Packet gs (sf + 1) cfg s0 s2 ae dim env off D M a c
      (.seq src1 src2) (.app target1 target2) (Com.useq P1 P2) (Com.useq S1 S2)
      (J2 ∘ J1) (L2 * e1 + e2 * K1) (K2 * K1) (L2 * L1) (B2 * B1) :=
  ⟨h1.source.seq h2.source, h1.allocated.app h2.allocated, h1.region.seq h2.region⟩

/-- One body theorem covers every runtime ordinal. The zero-trip case still checks the
allocator's body syntax. Only finite arithmetic bounds appear outside the child packets. -/
theorem Packet.forRange {body : Circ} {target : QParamPPMAST}
    (v : String) (lo hi : GExpr) (bodyAfter : Cursor) (bodyCirc : Circ)
    (r pitch : Nat) (F S : Nat → BaseCom dim)
    (J : Nat → DensityMat dim → DensityMat dim) (ε K L B : Nat → ℝ)
    (layout : recordLayoutOK v hi target = true)
    (hsyntax : allocCircAt cfg.ancBase cfg.mBase cfg.measAnc cfg.dataOff
      (.add s0.base (.mul (.sub (.var v) lo) (recordPitch v hi (mWidth target))))
      s0.cmap target = some (bodyCirc, bodyAfter.base, bodyAfter.cmap))
    (hr : D ≤ r) (hb : r + pitch * (hi.eval env ae - lo.eval env ae) ≤ M) (hM : M < dim)
    (hbody : ∀ k < hi.eval env ae - lo.eval env ae,
      Packet gs sf cfg
        ⟨.add s0.base (.mul (.sub (.var v) lo) (recordPitch v hi (mWidth target))), s0.cmap⟩
        bodyAfter ae dim ((v, lo.eval env ae + k) :: env) off D M
        (r + pitch * k) (r + pitch * (k + 1)) body target (F k) (S k) (J k)
        (ε k) (K k) (L k) (B k)) :
    Packet gs (sf + 1) cfg s0
      ⟨.add s0.base (.mul (.sub hi lo) (recordPitch v hi (mWidth target))), s0.cmap⟩
      ae dim env off D M r (r + pitch * (hi.eval env ae - lo.eval env ae))
      (.forRange v lo hi body) (.forRange v lo hi target)
      ((List.range (hi.eval env ae - lo.eval env ae)).foldl
        (fun C k ↦ Com.useq C (F k)) Com.cskip)
      ((List.range (hi.eval env ae - lo.eval env ae)).foldl
        (fun C k ↦ Com.useq C (S k)) Com.cskip)
      (junkFoldL J (List.range (hi.eval env ae - lo.eval env ae)) id)
      (errorFoldL ε L K (List.range (hi.eval env ae - lo.eval env ae)) 0 1)
      (ampFoldL K (List.range (hi.eval env ae - lo.eval env ae)) 1)
      (ampFoldL L (List.range (hi.eval env ae - lo.eval env ae)) 1)
      (ampFoldL B (List.range (hi.eval env ae - lo.eval env ae)) 1) :=
  ⟨SourceExecution.At.forRange v lo hi S (fun k hk ↦ (hbody k hk).source),
    AllocatedAs.forRange_bounded v lo hi target F bodyCirc layout hsyntax
      (fun k hk ↦ (hbody k hk).allocated),
    ApproximateRegionComposition.fold dim D M r pitch _ F S J ε K L B hr hb hM
      (fun k hk ↦ (hbody k hk).region)⟩

/-- A call reuses a child packet at the actual substituted source body and scoped target body.
The source call does not allocate a second set of resources and its frame is already closed. -/
theorem Packet.call_id {name : String} {g : GadgetDef} (args : List GExpr) (place : MapExpr)
    (hg : gs.find name = some g) (hf : isRev name = false) (hp : place.isId = true)
    (h : Packet gs sf cfg s0 s1 ae dim env off D M a b
      (g.body.substE (g.params.zip (args.map (fun e ↦ GExpr.lit (e.eval env ae)))))
      target1 P1 S1 J1 e1 K1 L1 B1) :
    Packet gs (sf + 1) cfg s0 s1 ae dim env off D M a b
      (.call name args place) target1 P1 S1 J1 e1 K1 L1 B1 :=
  ⟨SourceExecution.At.call_id args place hg hf hp h.source, h.allocated, h.region⟩

/-- Successful actual compilation, actual scoped interpretation, and its error theorem.
Both pins are syntax equalities, suitable for kernel reduction or a proved syntax checker;
neither pin is a target channel correctness assumption. -/
theorem Packet.correct {ab mb ma : GExpr} {after : Cursor} {src : Circ}
    {scopedAST raw : QParamPPMAST} {Cp Cs : BaseCom dim}
    {J : DensityMat dim → DensityMat dim} {ε K L B : ℝ}
    (targetGadgets : PPMGadgetEnv) (tf : Nat) (width : GExpr)
    (compilation : Circ.toQParamPPMAST src = some raw)
    (scoping : ScopedCalls.inlineCallsScoped targetGadgets tf raw = some (scopedAST, width))
    (h : Packet gs sf ⟨ab, mb, ma, .lit 0⟩ ⟨.lit 0, []⟩ after ae dim env 0 D M a b
      src scopedAST Cp Cs J ε K L B) :
    Circ.toQParamPPMAST src = some raw ∧
      PendingCompiler.SourceAt gs sf ae dim env 0 src Cs ∧
      ∃ actual : BaseCom dim,
        ScopedInterpretation.denoteExact targetGadgets tf ae dim ab mb ma env raw = some actual ∧
        ApproxLowersUpToJunkOn (pool M a b) actual Cs J ε := by
  have ht := ScopedInterpretation.RealizesExact.of_allocated scoping h.allocated
  obtain ⟨actual, ha, he⟩ := ht.denote
  exact ⟨compilation, h.source.source, actual, ha, fun ρ hρ ↦ by
    rw [he]
    exact h.region.lowering ρ hρ⟩

/-- The same endpoint with a certified synthesis implementation. Resolution and scoping pins
refer to the exact policy output, while the region packet supplies its derived approximation. -/
theorem Packet.correct_resolved {ab mb ma : GExpr} {after : Cursor} {src : Circ}
    {scopedAST raw resolved : QParamPPMAST} {Cp Cs : BaseCom dim}
    {J : DensityMat dim → DensityMat dim} {ε K L B : ℝ}
    (policy : Synthesis.Policy) (rawGadgets gadgets : PPMGadgetEnv) (tf : Nat) (width : GExpr)
    (compilation : Circ.toQParamPPMAST src = some raw)
    (library : Synthesis.resolveGadgets policy rawGadgets = some gadgets)
    (resolution : Synthesis.resolve policy raw = some resolved)
    (scoping : ScopedCalls.inlineCallsScoped gadgets tf resolved = some (scopedAST, width))
    (h : Packet gs sf ⟨ab, mb, ma, .lit 0⟩ ⟨.lit 0, []⟩ after ae dim env 0 D M a b
      src scopedAST Cp Cs J ε K L B) :
    Circ.toQParamPPMAST src = some raw ∧
      PendingCompiler.SourceAt gs sf ae dim env 0 src Cs ∧
      ∃ actual : BaseCom dim,
        ScopedInterpretation.denote policy rawGadgets tf ae dim ab mb ma env raw = some actual ∧
        ApproxLowersUpToJunkOn (pool M a b) actual Cs J ε := by
  have ht := ScopedInterpretation.Realizes.of_allocated resolution scoping h.allocated
  obtain ⟨actual, ha, he⟩ := ht.denote library
  exact ⟨compilation, h.source.source, actual, ha, fun ρ hρ ↦ by
    rw [he]
    exact h.region.lowering ρ hρ⟩

#verify_clean Packet.seq
#verify_clean Packet.forRange
#verify_clean Packet.call_id
#verify_clean Packet.correct
#verify_clean Packet.correct_resolved

end FormalRV.QParamSpecPPM.ScopedProgramComposition
