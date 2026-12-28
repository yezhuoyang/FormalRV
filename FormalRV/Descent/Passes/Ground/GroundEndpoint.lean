import FormalRV.Descent.Passes.Ground.GroundPrint

/-!
# The endpoint: a printed artifact means its source

`groundDenote` is the per-parameter semantics of a `.qppm` program: instantiate at the parameter
point, resolve the (now ground) synthesis requests by a policy, give every preparation a fresh
site, allocate a fresh record for every write, interpret.  `ground_endpoint` is the pass chain's
correctness at that semantics: the printed compilation of an admitted source body denotes a
channel that lowers the source's channel up to junk on fresh resources, within the synthesis
budget of the instantiated program — exactly, when that budget's requests are absent.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ScopedCalls FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.DJTransport (measNorm)
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.ContextualAllocation (Placement AllocatedAs)
open FormalRV.QParamSpecPPM.Junk (ApproxLowersUpToJunkOn)
open FormalRV.QParamSpecPPM.RegionComposition (pool)

local notation "ACursor" => FormalRV.QParamSpecPPM.ContextualAllocation.Cursor

/-! ## Instantiated programs call nothing -/

/-- No gadget call anywhere. -/
def CallFree : QParamPPMAST → Bool
  | .call _ _ _ => false
  | .app a b => CallFree a && CallFree b
  | .ite _ a b => CallFree a && CallFree b
  | .cond _ b => CallFree b
  | .condNot _ b => CallFree b
  | .embed _ b => CallFree b
  | .forRange _ _ _ b => CallFree b
  | .forRangeH _ _ _ b => CallFree b
  | .forRangeDown _ _ b => CallFree b
  | _ => true

theorem callFree_seqAll : ∀ L : List QParamPPMAST, (∀ x ∈ L, CallFree x = true) →
    CallFree (QParamPPMAST.seqAll L) = true
  | [], _ => rfl
  | [x], h => by simpa [QParamPPMAST.seqAll] using h x (by simp)
  | x :: y :: L, h => by
      simp only [QParamPPMAST.seqAll, CallFree, Bool.and_eq_true]
      exact ⟨h x (by simp), callFree_seqAll (y :: L) (fun z hz ↦ h z (by simp_all))⟩

theorem instOver_callFree : ∀ (ks : List Nat) (g : Nat → Option (List QParamPPMAST))
    (G : List QParamPPMAST),
    (∀ k L, g k = some L → ∀ x ∈ L, CallFree x = true) → instOver ks g = some G →
      ∀ x ∈ G, CallFree x = true := by
  intro ks g G hg h x hx
  obtain ⟨L, hL, rfl⟩ := instOver_inv ks g G h
  simp only [List.mem_flatMap] at hx
  obtain ⟨k, hk, hx⟩ := hx
  exact hg k (L k) (hL k hk) x hx

/-- An instantiated program calls nothing: `inst` inlines every call. -/
theorem inst_callFree (genv : PPMGadgetEnv) (ae : ArrEnv) :
    ∀ (f : Nat) (env : VarEnv) (p : QParamPPMAST) (G : List QParamPPMAST),
      inst genv ae f env p = some G → ∀ x ∈ G, CallFree x = true := by
  intro f
  induction f with
  | zero => intro env p G h; simp [inst] at h
  | succ f ih =>
    intro env p G h x hx
    cases p with
    | nop => simp [inst] at h; subst h; simp at hx
    | meas q c => simp [inst] at h; subst h; simp at hx; subst hx; rfl
    | measP P d => simp [inst] at h; subst h; simp at hx; subst hx; rfl
    | frameP P => simp [inst] at h; subst h; simp at hx; subst hx; rfl
    | prepMagic sp a => simp [inst] at h; subst h; simp at hx; subst hx; rfl
    | parityC v n s q d => simp [inst] at h; subst h; simp at hx; subst hx; rfl
    | prepAutoCcz a => simp [inst] at h; subst h; simp at hx; subst hx; rfl
    | app a b =>
        simp only [inst, Option.bind_eq_bind] at h
        obtain ⟨A, ha, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨B, hb, h⟩ := Option.bind_eq_some_iff.mp h
        simp only [Option.pure_def, Option.some.injEq] at h
        subst h
        rcases List.mem_append.mp hx with hx | hx
        · exact ih env a A ha x hx
        · exact ih env b B hb x hx
    | cond c b =>
        simp only [inst, Option.bind_eq_bind] at h
        obtain ⟨B, hb, h⟩ := Option.bind_eq_some_iff.mp h
        simp only [Option.pure_def, Option.some.injEq] at h
        subst h
        simp only [List.mem_singleton] at hx
        subst hx
        exact callFree_seqAll B (ih env b B hb)
    | condNot c b =>
        simp only [inst, Option.bind_eq_bind] at h
        obtain ⟨B, hb, h⟩ := Option.bind_eq_some_iff.mp h
        simp only [Option.pure_def, Option.some.injEq] at h
        subst h
        simp only [List.mem_singleton] at hx
        subst hx
        exact callFree_seqAll B (ih env b B hb)
    | embed o b =>
        simp only [inst, Option.bind_eq_bind] at h
        obtain ⟨B, hb, h⟩ := Option.bind_eq_some_iff.mp h
        simp only [Option.pure_def, Option.some.injEq] at h
        subst h
        simp only [List.mem_singleton] at hx
        subst hx
        exact callFree_seqAll B (ih env b B hb)
    | ite c a b =>
        simp only [inst] at h
        split at h
        · exact ih env a G h x hx
        · exact ih env b G h x hx
    | forRange v lo hi b =>
        simp only [inst] at h
        exact instOver_callFree _ _ G (fun k L hk ↦ ih _ b L hk) h x hx
    | forRangeH v lo hi b =>
        simp only [inst] at h
        exact instOver_callFree _ _ G (fun k L hk ↦ ih _ b L hk) h x hx
    | forRangeDown v hi b =>
        simp only [inst] at h
        exact instOver_callFree _ _ G (fun k L hk ↦ ih _ b L hk) h x hx
    | call name args place =>
        simp only [inst, Option.bind_eq_bind] at h
        obtain ⟨g, _, h⟩ := Option.bind_eq_some_iff.mp h
        split at h
        · simp at h
        · obtain ⟨s, _, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨X, hX, h⟩ := Option.bind_eq_some_iff.mp h
          cases s with
          | none =>
              simp only [Option.pure_def, Option.some.injEq] at h
              subst h
              exact ih _ g.body X hX x hx
          | some o =>
              simp only [Option.pure_def, Option.some.injEq] at h
              subst h
              simp only [List.mem_singleton] at hx
              subst hx
              exact callFree_seqAll X (ih _ g.body X hX)
    | gate g => simp [inst] at h
    | rot r => simp [inst] at h
    | frameC r => simp [inst] at h
    | ppmRot _ _ _ _ _ _ _ _ => simp [inst] at h; subst h; simp at hx; subst hx; rfl

theorem callFree_measNorm : ∀ p : QParamPPMAST, CallFree p = true → CallFree (measNorm p) = true
  | .meas _ _, _ => rfl
  | .app a b, h => by
      simp only [CallFree, Bool.and_eq_true] at h
      exact (by simp only [measNorm, CallFree, Bool.and_eq_true];
                exact ⟨callFree_measNorm a h.1, callFree_measNorm b h.2⟩)
  | .ite q a b, h => by
      simp only [CallFree, Bool.and_eq_true] at h
      exact (by simp only [measNorm, CallFree, Bool.and_eq_true];
                exact ⟨callFree_measNorm a h.1, callFree_measNorm b h.2⟩)
  | .cond c b, h => callFree_measNorm b h
  | .condNot c b, h => callFree_measNorm b h
  | .embed o b, h => callFree_measNorm b h
  | .forRange _ _ _ b, h => callFree_measNorm b h
  | .forRangeH _ _ _ b, h => callFree_measNorm b h
  | .forRangeDown _ _ b, h => callFree_measNorm b h
  | .call _ _ _, h => h
  | .nop, _ => rfl
  | .gate _, _ => rfl
  | .rot _, _ => rfl
  | .measP _ _, _ => rfl
  | .frameP _, _ => rfl
  | .frameC _, _ => rfl
  | .prepMagic _ _, _ => rfl
  | .parityC _ _ _ _ _, _ => rfl
  | .ppmRot _ _ _ _ _ _ _ _, _ => rfl
  | .prepAutoCcz _, _ => rfl

theorem callFree_subst (avoid : List String) :
    ∀ (p : QParamPPMAST) (σ : List (String × GExpr)),
      CallFree (p.substEWithAvoid avoid σ) = CallFree p := by
  intro p
  induction p with
  | app a b iha ihb => intro σ; simp [QParamPPMAST.substEWithAvoid, CallFree, iha, ihb]
  | ite q a b iha ihb => intro σ; simp [QParamPPMAST.substEWithAvoid, CallFree, iha, ihb]
  | cond c b ih => intro σ; simp [QParamPPMAST.substEWithAvoid, CallFree, ih]
  | condNot c b ih => intro σ; simp [QParamPPMAST.substEWithAvoid, CallFree, ih]
  | embed o b ih => intro σ; simp [QParamPPMAST.substEWithAvoid, CallFree, ih]
  | forRange v l h b ih => intro σ; simp [QParamPPMAST.substEWithAvoid, CallFree, ih]
  | forRangeH v l h b ih => intro σ; simp [QParamPPMAST.substEWithAvoid, CallFree, ih]
  | forRangeDown v h b ih => intro σ; simp [QParamPPMAST.substEWithAvoid, CallFree, ih]
  | gate g => intro σ; cases g <;> rfl
  | _ => intro σ; rfl

/-- The scoper consults its library only at a call. -/
theorem inlineAt_callFree (genv genv' : PPMGadgetEnv) :
    ∀ (f : Nat) (base : GExpr) (am : AMap) (p : QParamPPMAST), CallFree p = true →
      inlineAt genv f base am p = inlineAt genv' f base am p := by
  intro f
  induction f with
  | zero => intro base am p _; rfl
  | succ f ih =>
    intro base am p hp
    cases p with
    | app a b =>
        simp only [CallFree, Bool.and_eq_true] at hp
        have ha := fun base am ↦ ih base am a hp.1
        have hb := fun base am ↦ ih base am b hp.2
        simp only [inlineAt, ha, hb]
    | ite c a b =>
        simp only [CallFree, Bool.and_eq_true] at hp
        have ha := fun base am ↦ ih base am a hp.1
        have hb := fun base am ↦ ih base am b hp.2
        simp only [inlineAt, ha, hb]
    | cond c b =>
        have hb := fun base am ↦ ih base am b hp
        simp only [inlineAt, hb]
    | condNot c b =>
        have hb := fun base am ↦ ih base am b hp
        simp only [inlineAt, hb]
    | embed o b =>
        have hb := fun base am ↦ ih base am (b.substEWithAvoid (o.freeVars []) [])
          (by rw [callFree_subst]; exact hp)
        simp only [inlineAt, hb]
    | forRange v lo hi b =>
        have hb := fun base am ↦ ih base am b hp
        simp only [inlineAt, hb]
    | forRangeH v lo hi b =>
        have hb := fun base am ↦ ih base am b hp
        simp only [inlineAt, hb]
    | forRangeDown v hi b =>
        have hb := fun base am ↦ ih base am b hp
        simp only [inlineAt, hb]
    | call _ _ _ => simp [CallFree] at hp
    | _ => rfl

theorem scopeL_callFree (genv genv' : PPMGadgetEnv) (F : Nat) :
    ∀ (L : List QParamPPMAST) (base : GExpr) (am : AMap), (∀ x ∈ L, CallFree x = true) →
      scopeL genv F base am L = scopeL genv' F base am L
  | [], _, _, _ => rfl
  | p :: ps, base, am, h => by
      simp only [scopeL, inlineAt_callFree genv genv' F base am p (h p (by simp))]
      have := fun b a ↦ scopeL_callFree genv genv' F ps b a (fun x hx ↦ h x (by simp [hx]))
      simp only [this]

/-! ## Resolution keeps a program call-free -/

theorem callFree_resolve (pol : Synthesis.Policy)
    (hpol : ∀ q b, pol q = some b → CallFree b = true) :
    ∀ (x y : QParamPPMAST), CallFree x = true → Synthesis.resolve pol x = some y →
      CallFree y = true
  | .ppmRot .., y, _, h => hpol _ y h
  | .app a b, y, hx, h => by
      simp only [CallFree, Bool.and_eq_true] at hx
      simp only [Synthesis.resolve, Option.bind_eq_bind, Option.pure_def] at h
      obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b', hb, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [Option.some.injEq] at h
      subst h
      simp [CallFree, callFree_resolve pol hpol a a' hx.1 ha,
        callFree_resolve pol hpol b b' hx.2 hb]
  | .cond c b, y, hx, h => by
      simp only [Synthesis.resolve, Option.bind_eq_bind, Option.pure_def] at h
      obtain ⟨b', hb, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [Option.some.injEq] at h
      subst h
      exact callFree_resolve pol hpol b b' hx hb
  | .condNot c b, y, hx, h => by
      simp only [Synthesis.resolve, Option.bind_eq_bind, Option.pure_def] at h
      obtain ⟨b', hb, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [Option.some.injEq] at h
      subst h
      exact callFree_resolve pol hpol b b' hx hb
  | .embed o b, y, hx, h => by
      simp only [Synthesis.resolve, Option.bind_eq_bind, Option.pure_def] at h
      obtain ⟨b', hb, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [Option.some.injEq] at h
      subst h
      exact callFree_resolve pol hpol b b' hx hb
  | .ite q a b, y, hx, h => by
      simp only [CallFree, Bool.and_eq_true] at hx
      simp only [Synthesis.resolve, Option.bind_eq_bind, Option.pure_def] at h
      obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b', hb, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [Option.some.injEq] at h
      subst h
      simp [CallFree, callFree_resolve pol hpol a a' hx.1 ha,
        callFree_resolve pol hpol b b' hx.2 hb]
  | .forRange v l hi b, y, hx, h => by
      simp only [Synthesis.resolve, Option.bind_eq_bind, Option.pure_def] at h
      obtain ⟨b', hb, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [Option.some.injEq] at h
      subst h
      exact callFree_resolve pol hpol b b' hx hb
  | .forRangeH v l hi b, y, hx, h => by
      simp only [Synthesis.resolve, Option.bind_eq_bind, Option.pure_def] at h
      obtain ⟨b', hb, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [Option.some.injEq] at h
      subst h
      exact callFree_resolve pol hpol b b' hx hb
  | .forRangeDown v hi b, y, hx, h => by
      simp only [Synthesis.resolve, Option.bind_eq_bind, Option.pure_def] at h
      obtain ⟨b', hb, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [Option.some.injEq] at h
      subst h
      exact callFree_resolve pol hpol b b' hx hb
  | .call .., _, hx, _ => by simp [CallFree] at hx
  | .nop, y, _, h | .meas _ _, y, _, h | .measP _ _, y, _, h | .frameP _, y, _, h
  | .prepMagic _ _, y, _, h | .gate _, y, _, h | .rot _, y, _, h | .frameC _, y, _, h
  | .parityC _ _ _ _ _, y, _, h | .prepAutoCcz _, y, _, h => by
      simp only [Synthesis.resolve, Option.some.injEq] at h; subst h; rfl

theorem callFree_rsv (pol : Synthesis.Policy)
    (hpol : ∀ q b, pol q = some b → CallFree b = true) :
    ∀ (L L' : List QParamPPMAST), (∀ x ∈ L, CallFree x = true) → rsv pol L = some L' →
      ∀ y ∈ L', CallFree y = true
  | [], L', _, h => by
      simp only [rsv, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
      subst h; simp
  | x :: L, L', hL, h => by
      obtain ⟨x', L'', hx, hr, rfl⟩ := (rsv_cons pol x L L').mp h
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact callFree_resolve pol hpol x y (hL x (by simp)) hx
      · exact callFree_rsv pol hpol L L'' (fun z hz ↦ hL z (by simp [hz])) hr y hy

/-! ## The per-parameter semantics, and the endpoint -/

/-- **The per-parameter semantics of a `.qppm` program**: instantiate at the parameter point,
resolve every (now ground) synthesis request by the policy, give every preparation a fresh site
(the VM scoper), allocate a fresh record for every write, interpret.  The layout is data, then
`ab` ancilla sites, then `mb` records, then the parity workspace `ma`. -/
noncomputable def groundDenote (policy : Synthesis.Policy) (genv : PPMGadgetEnv) (f F : Nat)
    (ae : ArrEnv) (dim ab mb ma : Nat) (env : VarEnv) (p : QParamPPMAST) :
    Option (BaseCom dim) := do
  let G ← inst genv ae f env p
  let G' ← rsv policy G
  let (outs, _, _) ← scopeL genv F (.lit 0) [] G'
  let c ← toCircFresh (.lit ab) (.lit mb) (.lit ma) (QParamPPMAST.seqAll outs)
  c.toBaseCom ae dim [] 0

/-- The placement of a root program. -/
def rootCfg (ab mb ma : Nat) : Placement := ⟨.lit ab, .lit mb, .lit ma, .lit 0⟩

theorem rootCfg_layout (ae : ArrEnv) {dim D Bmax Rmax ab mb ma : Nat} (hD : D ≤ ab)
    (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < dim) :
    GLayout (rootCfg ab mb ma) ae dim D Bmax Rmax :=
  ⟨⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩, hD, hA, hR, hM⟩

/-- **The footprint of a `.qppm` program at a parameter point**, by computation: the
ancilla sites the scoper uses and the records the allocator uses, at fuel `f F`.  The layout fit
of the endpoint is this check. -/
def groundFit (policy : Synthesis.Policy) (genv : PPMGadgetEnv) (f F : Nat) (ae : ArrEnv)
    (ab mb ma : Nat) (env : VarEnv) (p : QParamPPMAST) : Option (Nat × Nat) := do
  let G ← inst genv ae f env p
  let G' ← rsv policy G
  let (outs, b, _) ← scopeL genv F (.lit 0) [] G'
  let (_, next, _) ← allocCircAt (.lit ab) (.lit mb) (.lit ma) (.lit 0) (.lit 0) []
    (QParamPPMAST.seqAll outs)
  pure (b.eval [] ae, next.eval [] ae)

theorem groundFit_some {policy : Synthesis.Policy} {genv : PPMGadgetEnv} {f F : Nat}
    {ae : ArrEnv} {ab mb ma : Nat} {env : VarEnv} {p : QParamPPMAST} {b r : Nat}
    (h : groundFit policy genv f F ae ab mb ma env p = some (b, r)) :
    ∃ (Gp G' outs : List QParamPPMAST) (bx : GExpr) (am' : AMap) (circ : Circ) (next : GExpr)
      (cm : CMap), inst genv ae f env p = some Gp ∧ rsv policy Gp = some G' ∧
      scopeL genv F (.lit 0) [] G' = some (outs, bx, am') ∧
      allocCircAt (.lit ab) (.lit mb) (.lit ma) (.lit 0) (.lit 0) [] (QParamPPMAST.seqAll outs) =
        some (circ, next, cm) ∧
      bx.eval [] ae = b ∧ next.eval [] ae = r := by
  simp only [groundFit, Option.bind_eq_bind] at h
  obtain ⟨Gp, hi, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨G', hv, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨outs, bx, am'⟩, hs, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨circ, next, cm⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  exact ⟨Gp, G', outs, bx, am', circ, next, cm, hi, hv, hs, ha, h.1, h.2⟩

/-- **The endpoint claim against a lowering relation `L`.**  The footprint check succeeds at some
fuel; and at every fuel where
it returns sites `b ≤ Bmax` and records `r ≤ Rmax`, the printed artifact denotes a channel,
which is an observable capsule for the channel of a command `L` compares the source body with,
on the records `[mb, mb + r)`,
within the synthesis budget of the instantiated artifact. -/
def EndpointR (policy : Synthesis.Policy) (eps : Synthesis.Request → ℝ)
    (genvC : PPMGadgetEnv) (ae : ArrEnv) (dim D Bmax Rmax ab mb ma : Nat)
    (L : VarEnv → Nat → Circ → BaseCom dim → Prop) (env : VarEnv)
    (c : Circ) (T : QParamPPMAST) : Prop :=
  (∃ f F b r, groundFit policy (printedLib genvC) f F ae ab mb ma env (printed T) = some (b, r)) ∧
  ∀ f F b r, groundFit policy (printedLib genvC) f F ae ab mb ma env (printed T) = some (b, r) →
    b ≤ Bmax → r ≤ Rmax →
    ∃ (actual Cs : BaseCom dim) (ε : ℝ) (Gp : List QParamPPMAST),
      groundDenote policy (printedLib genvC) f F ae dim ab mb ma env (printed T) = some actual ∧
      inst (printedLib genvC) ae f env (printed T) = some Gp ∧ ε ≤ budget eps Gp ∧
      L env 0 c Cs ∧
      OCapsule dim D ma mb (mb + r) actual (c_eval Cs) ε

/-- **The endpoint claim.**  `EndpointR` at the source's own execution: the printed artifact is an
observable capsule for the source body's channel. -/
abbrev Endpoint (gs : GadgetEnv) (policy : Synthesis.Policy) (eps : Synthesis.Request → ℝ)
    (genvC : PPMGadgetEnv) (ae : ArrEnv) (dim D Bmax Rmax ab mb ma : Nat) (env : VarEnv)
    (c : Circ) (T : QParamPPMAST) : Prop :=
  EndpointR policy eps genvC ae dim D Bmax Rmax ab mb ma (GAt gs ae dim) env c T

/-- **From a sound root program to its per-parameter meaning.**  A `Sound` claim for the
compiled body, read at the printed artifact and the printed library.  Its allocation pins the
records the footprint check reports; its scoping pins the sites. -/
theorem endpointR_of_sound (policy : Synthesis.Policy)
    (eps : Synthesis.Request → ℝ) (genvC : PPMGadgetEnv) (ae : ArrEnv)
    (dim D Bmax Rmax ab mb ma : Nat) {L : VarEnv → Nat → Circ → BaseCom dim → Prop}
    (env : VarEnv) (c : Circ) (T : QParamPPMAST)
    (hpol : ∀ q b, policy q = some b → CallFree b = true)
    (hs : SoundR genvC ae dim D Bmax Rmax policy eps L (rootCfg ab mb ma) env
      FormalRV.Descent.Passes.rootCursor 0 [] c T) :
    EndpointR policy eps genvC ae dim D Bmax Rmax ab mb ma L env c T := by
  obtain ⟨G, hG, G', hv, outs, bb', am', st', ⟨F0, hsc⟩, _, _, _, ⟨Q, hQ⟩, hgp⟩ := hs
  obtain ⟨f0, hf0⟩ := inst_printed genvC ae env T G hG
  have hcf : ∀ x ∈ G', CallFree x = true := by
    obtain ⟨f', hf'⟩ := hG
    refine callFree_rsv policy hpol _ G' (fun x hx ↦ ?_) hv
    simp only [List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact callFree_measNorm y (inst_callFree genvC ae f' env T G hf' y hy)
  have hsc' : ∀ F, F0 ≤ F →
      scopeL (printedLib genvC) F (.lit 0) [] G' = some (outs, .lit bb', am') := fun F hF ↦ by
    rw [scopeL_callFree _ genvC F _ _ _ hcf]; exact hsc F hF
  obtain ⟨circ, actual, halloc, hbc, heq⟩ := hQ
  have halloc' : allocCircAt (.lit ab) (.lit mb) (.lit ma) (.lit 0) (.lit 0) []
      (QParamPPMAST.seqAll outs) = some (circ, st'.base, st'.cmap) := halloc
  refine ⟨⟨f0, F0, bb', st'.base.eval [] ae, ?_⟩, fun f F b r hfit hB hR ↦ ?_⟩
  · simp only [groundFit, hf0, hv, hsc' F0 le_rfl, halloc', Option.bind_eq_bind,
      Option.bind_some, nexpr_eval]
    rfl
  obtain ⟨Gp, G'', outs', bx, am'', circ', next, cm, hi, hv', hs', ha', hb, hr⟩ :=
    groundFit_some hfit
  have hGp : Gp = G.map measNorm := Inst.unique ⟨f, hi⟩ ⟨f0, hf0⟩
  subst hGp
  rw [hv, Option.some.injEq] at hv'
  subst hv'
  have e := scopeL_mono _ F (max F F0) (le_max_left _ _) _ _ _ _ hs'
  rw [hsc' _ (le_max_right _ _), Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  rw [halloc', Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at ha'
  obtain ⟨rfl, rfl, rfl⟩ := ha'
  simp only [nexpr_eval] at hb
  subst hb hr
  obtain ⟨Cp, Cs, ε, hε, g⟩ := hgp hB hR
  refine ⟨actual, Cs, ε, G.map measNorm, ?_, hi, by rw [budget_measNorm]; exact hε, g.source,
    ?_⟩
  · simp only [groundDenote, hi, hv, hs', toCircFresh, Option.bind_eq_bind, Option.bind_some]
    simp [halloc', hbc]
  · obtain ⟨circ2, actual2, halloc2, hbc2, heq2⟩ := g.allocated
    have h2 : allocCircAt (.lit ab) (.lit mb) (.lit ma) (.lit 0) (.lit 0) []
        (QParamPPMAST.seqAll outs) = some (circ2, st'.base, st'.cmap) := halloc2
    rw [halloc', Option.some.injEq, Prod.mk.injEq] at h2
    obtain ⟨rfl, -⟩ := h2
    rw [hbc, Option.some.injEq] at hbc2
    subst hbc2
    have hr := g.region
    simp only [rootCfg, nexpr_eval, FormalRV.Descent.Passes.rootCursor, Nat.add_zero] at hr
    exact hr.target_congr (fun ρ ↦ by rw [heq2])

/-- The same for the source's own execution. -/
theorem endpoint_of_sound (gs : GadgetEnv) (policy : Synthesis.Policy)
    (eps : Synthesis.Request → ℝ) (genvC : PPMGadgetEnv) (ae : ArrEnv)
    (dim D Bmax Rmax ab mb ma : Nat) (env : VarEnv) (c : Circ) (T : QParamPPMAST)
    (hpol : ∀ q b, policy q = some b → CallFree b = true)
    (hs : Sound gs genvC ae dim D Bmax Rmax policy eps (rootCfg ab mb ma) env
      FormalRV.Descent.Passes.rootCursor 0 [] c T) :
    Endpoint gs policy eps genvC ae dim D Bmax Rmax ab mb ma env c T :=
  endpointR_of_sound policy eps genvC ae dim D Bmax Rmax ab mb ma env c T hpol hs

/-- **The pass chain's endpoint.**  If P3–P6 compile a source body `c` to `T`, and the
source's IR is admitted at the parameter point, then — once the program's preparations fit `Bmax`
sites and its records fit `Rmax` — the printed artifact denotes, under any call-free synthesis
policy, a channel that lowers the source's channel up to junk on the fresh resources, within the
synthesis budget of the instantiated artifact.  This form admits neither calls nor synthesised
runs; `ground_endpoint_synth` admits both. -/
theorem ground_endpoint (gs : GadgetEnv) (policy : Synthesis.Policy)
    (eps : Synthesis.Request → ℝ) (genvC : PPMGadgetEnv) (ae : ArrEnv)
    (dim D Bmax Rmax ab mb ma : Nat) (env : VarEnv)
    (c : Circ) (T : QParamPPMAST) (hT : compileK c = some T) (hshift : rawShiftFree c = true)
    (hpol : ∀ q b, policy q = some b → CallFree b = true)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < dim)
    (hadm : ∀ R, dict c = some R →
      AdmitL (fun _ _ _ _ _ ↦ False) (fun _ _ _ ↦ False) D ae env 0 R) :
    Endpoint gs policy eps genvC ae dim D Bmax Rmax ab mb ma env c T :=
  endpoint_of_sound gs policy eps genvC ae dim D Bmax Rmax ab mb ma env c T hpol
    (compile_sound gs genvC ae dim D Bmax Rmax policy eps (fun _ _ _ _ _ ↦ False)
      (fun _ _ _ ↦ False) (fun _ _ _ _ _ _ _ _ _ _ h ↦ h.elim)
      (fun _ _ _ _ _ _ _ _ _ _ _ h ↦ h.elim) c T hT hshift (rootCfg ab mb ma) env
      (rootCfg_layout ae hD hA hR hM) (fun R hR ↦ hadm R hR))

#verify_clean inlineAt_callFree
#verify_clean inst_callFree
#verify_clean callFree_rsv
#verify_clean groundFit_some
#verify_clean endpoint_of_sound
#verify_clean ground_endpoint

end FormalRV.Descent.Passes
