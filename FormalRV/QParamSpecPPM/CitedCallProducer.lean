import FormalRV.QParamSpecPPM.CitedCallLoops
import FormalRV.QParamSpecPPM.CitedBackwardPacket

/-!
# A producer that cites retained calls

Local leaves reuse `ScopedPacketProducer.Checked`. A call cites a checked callee at its
declared source and resolved target bodies. Lookup, parameters, arity and substitution checks
are explicit; no constructor accepts an arbitrary parent channel, source spec, or error bound.
The existing producer is unchanged for its current callers.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CitedCallProducer

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.CitedCallSemantics
open FormalRV.QParamSpecPPM.CitedCallPacket
open FormalRV.QParamSpecPPM.ScopedProductionCore (Bounds)

/-- Admission to the compositional producer. Existing local certificates supply all quantum
evidence; structural nodes cite child certificates without expanding their target calls. -/
inductive Checked (gs : GadgetEnv) (compilerGs pgs : PPMGadgetEnv) (ae : ArrEnv) (dim : Nat) :
    Nat → Nat → Placement → VarEnv → Scope → Scope → Cursor → Cursor →
      Nat → Nat → Nat → Nat → Nat → Circ → QParamPPMAST → Bounds → Prop where
  | backward {sf tf cfg env s0 s1 r0 r1 off D R M lo hi src target Cp Cs J b}
      (packet : CitedBackwardPacket.Packet gs pgs sf tf cfg s0 s1 r0 r1 ae dim env
        off D R M lo hi src target Cp Cs J b) :
      Checked gs compilerGs pgs ae dim sf tf cfg env s0 s1 r0 r1 off D M lo hi src target b
  | region {sf tf cfg env s0 s1 r0 r1 off D M lo hi src target out b}
      (closed : callFree target = true)
      (scope : ScopedCalls.inlineAt pgs tf s0.next s0.names target =
        some (out, s1.next, s1.names))
      (checked : ScopedPacketProducer.Checked gs compilerGs cfg ae dim D sf env
        r0 r1 off M lo hi src out b) :
      Checked gs compilerGs pgs ae dim sf tf cfg env s0 s1 r0 r1 off D M lo hi src target b
  | call {sf tf cfg env s0 next names r0 r1 off D M lo hi name g pg args b}
      (sourceLookup : gs.find name = some g)
      (targetLookup : pgs.find? (fun d ↦ d.name == name) = some pg)
      (parameters : pg.params = g.params) (arity : g.params.length = args.length)
      (forward : isRev name = false)
      (capture : SourceScopedSubstitution.avoidsCheck (g.params.zip args) g.body = true)
      (calls : SourceScopedSubstitution.forwardCalls gs g.body = true)
      (fuel : FormalRV.QParam.depth g.body ≤ sf)
      (child : Checked gs compilerGs pgs ae dim sf tf cfg env
        ⟨s0.next, []⟩ ⟨next, names⟩ r0 r1 off D M lo hi
        (ScopedCallBoundary.sourceBody g args) (ScopedCallBoundary.targetBody pg args s0.next) b) :
      Checked gs compilerGs pgs ae dim (sf + 1) (tf + 1) cfg env
        s0 ⟨next, []⟩ r0 r1 off D M lo hi
        (.call name args MapExpr.idM) (.call name args MapExpr.idM) b
  | seq {sf tf cfg env s0 s1 s2 r0 r1 r2 off D M lo mid hi src1 src2 t1 t2 b1 b2}
      (left : Checked gs compilerGs pgs ae dim sf tf cfg env s0 s1 r0 r1
        off D M lo mid src1 t1 b1)
      (right : Checked gs compilerGs pgs ae dim sf tf cfg env s1 s2 r1 r2
        off D M mid hi src2 t2 b2) :
      Checked gs compilerGs pgs ae dim (sf + 1) (tf + 1) cfg env s0 s2 r0 r2
        off D M lo hi (.seq src1 src2) (.app t1 t2) (b1.seq b2)
  | embed {sf tf cfg env s0 s1 r0 r1 off D M lo hi src target b} (shift : GExpr)
      (child : Checked gs compilerGs pgs ae dim sf tf
        { cfg with dataOff := .add cfg.dataOff shift } env s0 s1 r0 r1
        (off + shift.eval env ae) D M lo hi src
        (target.substEWithAvoid (shift.freeVars []) []) b) :
      Checked gs compilerGs pgs ae dim (sf + 1) (tf + 1) cfg env s0 s1 r0 r1 off D M lo hi
        (.embed shift src) (.embed shift target) b
  | ite {sf tf cfg env s0 s1 s2 r0 r1 r2 off D M lo mid hi a b ta tb b1 b2}
      (guard : GPred)
      (left : Checked gs compilerGs pgs ae dim sf tf cfg env s0 s1 r0 r1
        off D M lo mid a ta b1)
      (right : Checked gs compilerGs pgs ae dim sf tf cfg env
        ⟨s1.next, s0.names⟩ s2 ⟨r1.base, r0.cmap⟩ r2 off D M mid hi b tb b2) :
      Checked gs compilerGs pgs ae dim (sf + 1) (tf + 1) cfg env
        s0 ⟨s2.next, []⟩ r0 ⟨r2.base, r0.cmap⟩ off D M lo hi
        (.ite guard a b) (.ite guard ta tb) (if guard.eval env ae then b1 else b2)
  | forRange {sf tf cfg env s0 r0 off D M r pitch src body v lo hi}
      (layout : LoopLayout pgs tf cfg s0 r0 v lo hi body) (b : Nat → Bounds)
      (hD : D ≤ r) (hr : r + pitch * (hi.eval env ae - lo.eval env ae) ≤ M) (hM : M < dim)
      (child : ∀ k < hi.eval env ae - lo.eval env ae,
        Checked gs compilerGs pgs ae dim sf tf cfg ((v, lo.eval env ae + k) :: env)
          layout.inside layout.bodyScope layout.recordInside layout.bodyAfter
          off D M (r + pitch * k) (r + pitch * (k + 1)) src body (b k)) :
      Checked gs compilerGs pgs ae dim (sf + 1) (tf + 1) cfg env
        s0 layout.after r0 layout.recordAfter off D M r
        (r + pitch * (hi.eval env ae - lo.eval env ae))
        (.forRange v lo hi src) (.forRange v lo hi body)
        (Bounds.loop b (hi.eval env ae - lo.eval env ae))
  | forRangeH {sf tf cfg env s0 r0 off D M r pitch src body v lo hi}
      (layout : LoopLayout pgs tf cfg s0 r0 v lo hi body) (b : Nat → Bounds)
      (hD : D ≤ r) (hr : r + pitch * (hi.eval env ae - lo.eval env ae) ≤ M) (hM : M < dim)
      (child : ∀ k < hi.eval env ae - lo.eval env ae,
        Checked gs compilerGs pgs ae dim sf tf cfg ((v, lo.eval env ae + k) :: env)
          layout.inside layout.bodyScope layout.recordInside layout.bodyAfter
          off D M (r + pitch * k) (r + pitch * (k + 1)) src body (b k)) :
      Checked gs compilerGs pgs ae dim (sf + 1) (tf + 1) cfg env
        s0 layout.after r0 layout.recordAfter off D M r
        (r + pitch * (hi.eval env ae - lo.eval env ae))
        (.forRangeH v lo hi src) (.forRangeH v lo hi body)
        (Bounds.loop b (hi.eval env ae - lo.eval env ae))

/-- The source channel, target channel and resource map are constructed by the proof tree. -/
theorem produce {gs compilerGs pgs ae dim sf tf cfg env s0 s1 r0 r1 off D M lo hi src target b}
    (h : Checked gs compilerGs pgs ae dim sf tf cfg env s0 s1 r0 r1
      off D M lo hi src target b) :
    ∃ P S : BaseCom dim, ∃ J : DensityMat dim → DensityMat dim,
      Packet gs pgs sf tf cfg s0 s1 r0 r1 ae dim env off D M lo hi src target P S J b := by
  induction h with
  | backward packet => exact ⟨_, _, _, packet.forget⟩
  | region closed scope checked =>
    obtain ⟨P, S, J, h⟩ := ScopedPacketProducer.produce checked
    exact ⟨P, S, J, Packet.of_scoped closed scope h⟩
  | call hg hp hparams ha hf hc hcalls hdepth _ ih =>
    obtain ⟨P, S, J, h⟩ := ih
    exact ⟨P, S, J, h.call hg hp hparams ha hf hc hcalls hdepth⟩
  | seq _ _ ih1 ih2 =>
    obtain ⟨P1, S1, J1, h1⟩ := ih1
    obtain ⟨P2, S2, J2, h2⟩ := ih2
    exact ⟨_, _, _, h1.seq h2⟩
  | embed shift _ ih =>
    obtain ⟨P, S, J, h⟩ := ih
    exact ⟨P, S, J, h.embed shift⟩
  | ite guard _ _ ih1 ih2 =>
    obtain ⟨P1, S1, J1, h1⟩ := ih1
    obtain ⟨P2, S2, J2, h2⟩ := ih2
    exact ⟨_, _, _, h1.ite guard h2⟩
  | @forRange sf tf cfg env s0 r0 off D M r pitch src body v lo hi l b hD hr hM _ ih =>
    classical
    let n := hi.eval env ae - lo.eval env ae
    have chosen : ∀ k : Fin n, ∃ P S : BaseCom dim,
        ∃ J : DensityMat dim → DensityMat dim,
        Packet gs pgs sf tf cfg l.inside l.bodyScope l.recordInside l.bodyAfter
          ae dim ((v, lo.eval env ae + k.val) :: env) off D M
          (r + pitch * k.val) (r + pitch * (k.val + 1)) src body P S J (b k.val) :=
      fun k ↦ ih k.val k.isLt
    choose P S J hp using chosen
    let F := fun k ↦ if hk : k < n then P ⟨k, hk⟩ else Com.cskip
    let C := fun k ↦ if hk : k < n then S ⟨k, hk⟩ else Com.cskip
    let K := fun k ↦ if hk : k < n then J ⟨k, hk⟩ else id
    have hb : ∀ k < n,
        Packet gs pgs sf tf cfg l.inside l.bodyScope l.recordInside l.bodyAfter
          ae dim ((v, lo.eval env ae + k) :: env) off D M
          (r + pitch * k) (r + pitch * (k + 1)) src body (F k) (C k) (K k) (b k) := by
      intro k hk
      simpa only [F, C, K, dif_pos hk] using hp ⟨k, hk⟩
    exact ⟨_, _, _, Packet.forRange l F C K b hD hr hM hb⟩
  | @forRangeH sf tf cfg env s0 r0 off D M r pitch src body v lo hi l b hD hr hM _ ih =>
    classical
    let n := hi.eval env ae - lo.eval env ae
    have chosen : ∀ k : Fin n, ∃ P S : BaseCom dim,
        ∃ J : DensityMat dim → DensityMat dim,
        Packet gs pgs sf tf cfg l.inside l.bodyScope l.recordInside l.bodyAfter
          ae dim ((v, lo.eval env ae + k.val) :: env) off D M
          (r + pitch * k.val) (r + pitch * (k.val + 1)) src body P S J (b k.val) :=
      fun k ↦ ih k.val k.isLt
    choose P S J hp using chosen
    let F := fun k ↦ if hk : k < n then P ⟨k, hk⟩ else Com.cskip
    let C := fun k ↦ if hk : k < n then S ⟨k, hk⟩ else Com.cskip
    let K := fun k ↦ if hk : k < n then J ⟨k, hk⟩ else id
    have hb : ∀ k < n,
        Packet gs pgs sf tf cfg l.inside l.bodyScope l.recordInside l.bodyAfter
          ae dim ((v, lo.eval env ae + k) :: env) off D M
          (r + pitch * k) (r + pitch * (k + 1)) src body (F k) (C k) (K k) (b k) := by
      intro k hk
      simpa only [F, C, K, dif_pos hk] using hp ⟨k, hk⟩
    exact ⟨_, _, _, Packet.forRangeH l F C K b hD hr hM hb⟩

#verify_clean produce

end FormalRV.QParamSpecPPM.CitedCallProducer
