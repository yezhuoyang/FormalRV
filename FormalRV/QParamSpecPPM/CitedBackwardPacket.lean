import FormalRV.QParamSpecPPM.CitedCallPacket
import FormalRV.QParamSpecPPM.DescendingBounds
import FormalRV.QParamSpecPPM.GuardedBackwardIdentity
import FormalRV.QParamSpecPPM.CitedCompile
import FormalRV.QParamSpecPPM.ScopedCheckedRunBackward

/-! Retained-call certificates with preservation of earlier private intervals. The additional
resource-floor evidence comes from existing backward producers, never from a forward error
bound. Descending execution follows the real binder and the existing error recurrence. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CitedBackwardPacket

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.CitedCallSemantics
open FormalRV.QParamSpecPPM.ScopedProductionCore (Bounds)
open FormalRV.QParamSpecPPM.Junk

structure Packet (gs : GadgetEnv) (pgs : PPMGadgetEnv) (sf tf : Nat) (cfg : Placement)
    (s0 s1 : Scope) (r0 r1 : Cursor) (ae : ArrEnv) (dim : Nat) (env : VarEnv)
    (off D R M lo hi : Nat) (src : Circ) (target : QParamPPMAST)
    (Cp Cs : BaseCom dim) (J : DensityMat dim → DensityMat dim) (b : Bounds) : Prop where
  source : SourceExecution.At gs sf ae dim env off src Cs
  target : Runs pgs ae dim tf cfg env s0 s1 r0 r1 target Cp
  region : ApproximateRegionBackward.Capsule dim D R M lo hi Cp Cs J
    b.error b.targetAmp b.idealAmp b.junkAmp

theorem Packet.forget {gs pgs sf tf cfg s0 s1 r0 r1 ae dim env off D R M lo hi}
    {src target Cp Cs J b}
    (h : Packet gs pgs sf tf cfg s0 s1 r0 r1 ae dim env off D R M lo hi
      src target Cp Cs J b) :
    CitedCallPacket.Packet gs pgs sf tf cfg s0 s1 r0 r1 ae dim env off D M lo hi
      src target Cp Cs J b := ⟨h.source, h.target, h.region.toCapsule⟩

theorem Packet.of_scoped {gs pgs sf tf cfg s0 s1 r0 r1 ae dim env off D R M lo hi}
    {src target out Cp Cs J b}
    (closed : callFree target = true)
    (scope : ScopedCalls.inlineAt pgs tf s0.next s0.names target =
      some (out, s1.next, s1.names))
    (h : ScopedProgramComposition.BackwardPacket gs sf cfg r0 r1 ae dim env off D R M lo hi
      src out Cp Cs J b.error b.targetAmp b.idealAmp b.junkAmp) :
    Packet gs pgs sf tf cfg s0 s1 r0 r1 ae dim env off D R M lo hi src target Cp Cs J b :=
  ⟨h.source, .region closed scope h.allocated, h.region⟩

theorem Packet.call {gs pgs sf tf cfg s0 next names r0 r1 ae dim env off D R M lo hi}
    {name g pg args Cp Cs J b}
    (sourceLookup : gs.find name = some g)
    (targetLookup : pgs.find? (fun d ↦ d.name == name) = some pg)
    (parameters : pg.params = g.params) (arity : g.params.length = args.length)
    (forward : isRev name = false)
    (capture : SourceScopedSubstitution.avoidsCheck (g.params.zip args) g.body = true)
    (calls : SourceScopedSubstitution.forwardCalls gs g.body = true)
    (fuel : FormalRV.QParam.depth g.body ≤ sf)
    (h : Packet gs pgs sf tf cfg ⟨s0.next, []⟩ ⟨next, names⟩ r0 r1 ae dim env off D R M lo hi
      (ScopedCallBoundary.sourceBody g args) (ScopedCallBoundary.targetBody pg args s0.next)
      Cp Cs J b) :
    Packet gs pgs (sf + 1) (tf + 1) cfg s0 ⟨next, []⟩ r0 r1 ae dim env off D R M lo hi
      (.call name args MapExpr.idM) (.call name args MapExpr.idM) Cp Cs J b :=
  ⟨SourceScopedSubstitution.call_id args sourceLookup forward capture calls fuel h.source,
    .call targetLookup (parameters ▸ arity) h.target, h.region⟩


/-- Identity-resource exact leaves acquire past preservation from the existing theorem. -/
theorem Packet.of_exact_id {gs pgs sf tf cfg s0 s1 r0 r1 ae dim env off D R M lo hi}
    {src target Cp Cs b}
    (h : CitedCallPacket.Packet gs pgs sf tf cfg s0 s1 r0 r1 ae dim env off D M lo hi
      src target Cp Cs id b) (zero : b.error = 0) (hD : D ≤ R) (hR : R ≤ lo) :
    Packet gs pgs sf tf cfg s0 s1 r0 r1 ae dim env off D R M lo hi
      src target Cp Cs id b := by
  have hg := GuardedRegionComposition.of_plain h.region
  rw [zero] at hg
  have hb := GuardedRegionBackward.of_exact_id hg hD hR
  exact ⟨h.source, h.target, {
    toCapsule := h.region, record_floor := hR, floor_after_data := hD
    preserves_past := hb.preserves_past
    command_preserves_past := hb.command_preserves_past }⟩

/-- The existing truncation packet preserves earlier intervals because its target is skip. -/
theorem truncatedRz (gs : GadgetEnv) (pgs : PPMGadgetEnv) (sf tf : Nat) (cfg : Placement)
    (s0 : Scope) (r0 : Cursor) (ae : ArrEnv) (dim : Nat) (env : VarEnv)
    (D R M cursor : Nat) (q k : GExpr)
    (hq : cfg.dataOff.eval env ae + q.eval env ae < D)
    (hD : D ≤ R) (hR : R ≤ cursor) (hc : cursor ≤ M) (hM : M < dim) :
    Packet gs pgs (sf + 1) (tf + 1) cfg s0 s0 r0 r0 ae dim env
      (cfg.dataOff.eval env ae) D R M cursor cursor (.Rz q k) .nop Com.cskip
      (RzTruncationPacket.sourceCommand dim
        (cfg.dataOff.eval env ae + q.eval env ae) (k.eval env ae)) id
      ⟨RzTruncationPacket.error (k.eval env ae), 1, 1, 1⟩ := by
  have h := RzTruncationPacket.packet gs sf cfg r0 ae dim env D M cursor q k
    hq (hD.trans hR) hc hM
  exact ⟨h.source, .region rfl rfl h.allocated, {
    toCapsule := h.region, record_floor := hR, floor_after_data := hD
    preserves_past := fun _ _ _ _ _ hρ ↦ hρ
    command_preserves_past := fun _ _ _ _ _ _ hρ ↦ hρ }⟩

theorem Packet.forRangeDown {gs pgs sf tf cfg s0 r0 ae dim env off D R M r pitch src body v hi}
    (layout : DownLayout pgs tf cfg s0 r0 v hi body)
    (P S : Nat → BaseCom dim) (J : Nat → DensityMat dim → DensityMat dim) (b : Nat → Bounds)
    (hD : D ≤ R) (hr : R ≤ r) (hb : r + pitch * hi.eval env ae ≤ M) (hM : M < dim)
    (child : ∀ k < hi.eval env ae,
      Packet gs pgs sf tf cfg layout.inside layout.bodyScope
        layout.recordInside layout.bodyAfter ae dim ((v, k) :: env)
        off D R M (r + pitch * k) (r + pitch * (k + 1)) src body (P k) (S k) (J k) (b k)) :
    Packet gs pgs (sf + 1) (tf + 1) cfg s0 layout.after r0 layout.recordAfter ae dim env
      off D R M r (r + pitch * hi.eval env ae)
      (.forRangeDown v hi src) (.forRangeDown v hi body)
      ((List.range (hi.eval env ae)).reverse.foldl
        (fun C k ↦ Com.useq C (P k)) Com.cskip)
      ((List.range (hi.eval env ae)).reverse.foldl
        (fun C k ↦ Com.useq C (S k)) Com.cskip)
      (junkFoldL J (List.range (hi.eval env ae)).reverse id)
      (Bounds.down b (hi.eval env ae)) :=
  ⟨SourceExecution.At.forRangeDown v hi S (fun k hk ↦ (child k hk).source),
    .forRangeDown P layout (fun k hk ↦ (child k hk).target),
    ApproximateRegionBackward.foldDown dim D R M r pitch _ P S J
      (fun k ↦ (b k).error) (fun k ↦ (b k).targetAmp)
      (fun k ↦ (b k).idealAmp) (fun k ↦ (b k).junkAmp) hD hr hb hM
      (fun k hk ↦ (child k hk).region)⟩

theorem Packet.correct {gs rawGs pgs policy sf tf dim D R M lo hi ae env ab mb ma}
    {after : Scope} {recordsAfter : Cursor} {src : Circ} {P S J b}
    (compiled : CitedCompile.At policy src)
    (library : Synthesis.resolveGadgets policy rawGs = some pgs)
    (h : Packet gs pgs sf tf ⟨ab, mb, ma, .lit 0⟩
      ⟨.lit 0, []⟩ after ⟨.lit 0, []⟩ recordsAfter ae dim env 0 D R M lo hi
      src compiled.resolved P S J b) :
    Circ.toQParamPPMAST src = some compiled.raw ∧
      PendingCompiler.SourceAt gs sf ae dim env 0 src S ∧ ∃ actual : BaseCom dim,
      ScopedInterpretation.denote policy rawGs tf ae dim ab mb ma env compiled.raw =
        some actual ∧ ApproxLowersUpToJunkOn (RegionComposition.pool M lo hi)
          actual S J b.error := by
  obtain ⟨out, hs, hp⟩ := h.forget.as_scoped
  exact hp.correct_resolved policy rawGs pgs tf after.next
    compiled.compilation library compiled.resolution
    (ScopedCalls.root_derives pgs tf compiled.resolved out after.next after.names hs)

#verify_clean truncatedRz
#verify_clean Packet.of_exact_id
#verify_clean Packet.forget
#verify_clean Packet.of_scoped
#verify_clean Packet.call
#verify_clean Packet.forRangeDown
#verify_clean Packet.correct

end FormalRV.QParamSpecPPM.CitedBackwardPacket
