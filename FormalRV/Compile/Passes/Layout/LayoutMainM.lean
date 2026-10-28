import FormalRV.Compile.Passes.Layout.LayoutMain
import FormalRV.Compile.Passes.Layout.LayoutSoundM
import FormalRV.Compile.Passes.Layout.LayoutSoundFusedBM
import FormalRV.Compile.Passes.Layout.LayoutSoundHadM
import FormalRV.Compile.Passes.Layout.LayoutSoundPairM
import FormalRV.Compile.Passes.Ccz.CczSoundM
import FormalRV.Compile.Passes.Toffoli.ToffoliSoundM
import FormalRV.Compile.Passes.Layout.LayoutSoundFanM

/-!
# L5 over a family table is sound: the main theorem

The multi-family form of `FormalRV/Compile/Passes/Layout/LayoutMain.lean`: the same lemmas over a family table.

`lays_simK`: every derivation of `LayoutM.Lays` simulates its VQEC program, rule by rule, the
fused rules included (each surgery of a fused template at its own protocol `πm.at target`).
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.LayoutM

open Matrix Classical
open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Symbolic (ScalarEnv)
open FormalRV.Shor.Program.GateLang (GPred VarEnv ArrEnv)
open FormalRV.Compile.Passes.Select (TUnit Quart cczPorts cczRecords VProg VLeaf Operand VContext vWordL vWordsL vLeafL vFrameL PLayout PFam FusedGate Trio
  toffPorts toffRecords toffV toffVLeaves toffGItems
  vevalBody VCallAlgebra rvDatabase Visible vbinders vcalls visible_bind vbelow)
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.QEC.Semantics.CanonicalSurgery
open FormalRV.Compile.CanonicalSourceExecution (Word product)
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.EncodingIsometry (encodeDensity conjugation_transport measurement_transport)
open FormalRV.PauliRotation (projHalf rotOf)
open FormalRV.Compile.Passes.WireView (Wiring prepW bits wireOp OffWire reset0)
open FormalRV.Compile.PreparationExecution (arity ket)
open FormalRV.Compile.Passes.Layout
open scoped Kronecker

variable {width : Nat} {M : Model (Fin (2 ^ width))} {fams : List String} {N : PLayout} {dc lw k : Nat}
  {π : Protocol} {ck : String → Nat} {πm : ProtocolM} {sums : String → Option GSum}
  {C : IdxExpr} {bound : Nat} {F : List Fact}

variable (E : Encoding M N dc lw k) (vcall : VCallAlgebra (Density lw))
  (qcall : CallAlgebra (Fin (2 ^ width))) (R : String → List String) (P : VarEnv)
  (callOK : VContext → String → List IdxExpr → IdxExpr → Prop)
  (qcallOK : Env → String → List IdxExpr → Prop)
  (fcallOK : Env → String → List IdxExpr → Prop)

/-! ## §7. The main theorem -/

/-- The call algebras implement every summarised gadget at every call site whose rank lies
below `bound`: the call simulates from any state into the call rule's final state. -/
def CallsOK (bound : Nat) : Prop :=
  ∀ g sg, sums g = some sg → ∀ (Γ : LState) (args : List IdxExpr) (δ : IdxExpr),
    sg.params.length = args.length → args.all srcFree = true → srcFree δ = true →
    sg.finish.mirror = Γ.mirror →
      Simulates E vcall qcall R P callOK qcallOK fcallOK fams (.add (sg.callRank args δ) (.lit 1)) bound []
        Γ (Γ.afterCall sg args δ) (.call g args δ) (.call g (callActualsM fams args δ Γ.cur))

/-- The call algebras implement every self-call of a recursive gadget whose rank lies below
`bound`, wherever its rank formal is nonzero: the call simulates into the self-call rule's final
state. -/
def SelfCallsOK (bound : Nat) : Prop :=
  ∀ g sg ri, sums g = some sg → sg.recur = some ri → ∀ (Γ : LState) (args : List IdxExpr)
    (δ : IdxExpr), sg.params.length = args.length → args.all srcFree = true → srcFree δ = true →
    sg.finish.mirror = Γ.mirror →
      Simulates E vcall qcall R P callOK qcallOK fcallOK fams (.add (sg.callRank args δ) (.lit 1)) bound
        [.nz (.var ri.rank)] Γ (Γ.afterSelfCall sg ri args δ) (.call g args δ)
        (.call g (callActualsM fams args δ Γ.cur))

/-- **L5 is sound**: every derivation's emitted QEC program simulates its VQEC program through
a kernel, in every pair of agreeing environments, given the calls it makes. -/
theorem lays_simK (hM : M.Laws) (hchecks : ∀ b, (M.checks b).length = ck b.1)
    (hR : 0 < πm.floor) (hk : 0 < k) {bound : Nat}
    (hcalls : CallsOK E vcall qcall R P callOK qcallOK fcallOK (sums := sums) (fams := fams) bound)
    (hself : SelfCallsOK E vcall qcall R P callOK qcallOK fcallOK (sums := sums) (fams := fams) bound)
    {C : IdxExpr} {F : List Fact} {Γ Γ' : LState} {v : VProg} {q : Prog}
    (h : Lays fams πm ck sums C F Γ v q Γ') :
    Simulates E vcall qcall R P callOK qcallOK fcallOK fams C bound F Γ Γ' v q := by
  induction h with
  | skip => intro vctx env _ _ _ _ _ _ _ _ _; exact ⟨_, simK_skip E vcall qcall vctx env _⟩
  | seq _ _ iha ihb =>
      intro vctx env hA hvis hglob hbind hok hq hfan hF hC
      obtain ⟨Ka, ha⟩ := iha vctx env hA (hvis.mono fun x hx ↦ vbelow_append_left hx) hglob
        (fun x hx hx' ↦ hbind x (List.mem_append_left _ hx) (vbelow_append_left hx'))
        hok.1 hq.1 hfan.1 hF hC
      obtain ⟨Kb, hb⟩ := ihb vctx env hA (hvis.mono fun x hx ↦ vbelow_append_right hx) hglob
        (fun x hx hx' ↦ hbind x (List.mem_append_right _ hx) (vbelow_append_right hx'))
        hok.2 hq.2 hfan.2 hF hC
      exact ⟨_, simK_seq E vcall qcall ha hb⟩
  | measure width reserve ht hfree hdst hwidth _ hmir =>
      intro vctx env hA _ _ _ hok hq hfan _ _
      exact simK_measure E vcall qcall callOK qcallOK hM hchecks (πm.at_rounds_pos hR _) hA _ width reserve ht hfree
        hdst hwidth hok hq hmir
  | measureStore width reserve ht hfree hdst hwidth _ _ =>
      intro vctx env hA _ _ _ hok hq hfan _ _
      exact simK_measureStore E vcall qcall callOK qcallOK hM hchecks (πm.at_rounds_pos hR _) hA _ width reserve ht
        hfree hdst hwidth hok hq.1
  | readout ht hfree hdst _ hw0 hmir =>
      intro vctx env hA _ _ _ hok hq hfan _ _
      exact simK_readout E vcall qcall callOK qcallOK hM hA _ ht hfree hdst hw0 hok hq hmir
  | readoutStore ht hfree hdst _ hw0 _ =>
      intro vctx env hA _ _ _ hok hq hfan _ _
      exact simK_readoutStore E vcall qcall callOK qcallOK hM hA _ ht hfree hdst hw0 hok hq.1
  | fused w₁ r₁ w₂ r₂ hc ht hfree hrec hdist hports hkind hw₁ hw₂ _ _ _ hw0 hmir =>
      intro vctx env hA _ _ _ hok hq hfan _ _
      exact simK_fused E vcall qcall callOK qcallOK hM hchecks (πm.at_rounds_pos hR _) (πm.at_rounds_pos hR _) hA _ w₁ r₁ w₂ r₂ hc ht
        hfree hrec hdist hports hkind hw₁ hw₂ hw0 hmir hok hq
  | fusedH w₁ r₁ w₂ r₂ hc ht hfree hpfree hrec hdist hports hkind hw₁ hw₂ _ _ _ hw0 hmir =>
      intro vctx env hA _ _ _ hok hq hfan _ _
      exact simK_fusedH E vcall qcall callOK qcallOK hM hchecks (πm.at_rounds_pos hR _) (πm.at_rounds_pos hR _) hA _ w₁ r₁ w₂ r₂ hc ht
        hfree hpfree hrec hdist hports hkind hw₁ hw₂ hw0 hmir hok hq
  | fusedPair w₁ r₁ w₂ r₂ hc ht hu hfree hpfree hrec hdist hkind hw₁ hw₂ _ _ _ hw0 hmir =>
      intro vctx env hA _ _ _ hok hq hfan _ _
      exact simK_fusedPair E vcall qcall callOK qcallOK hM hchecks (πm.at_rounds_pos hR _) (πm.at_rounds_pos hR _) hA _ w₁ r₁ w₂ r₂ hc ht hu
        hfree hpfree hrec hdist hkind hw₁ hw₂ hw0 hmir hok hq
  | ccz wd ha hb hc hfree hpfree hrec hdist hkind hlen hwd hres hwx hwz hwx0 hwz0 hmir =>
      intro vctx env hA _ _ _ hok hq hfan _ _
      exact simK_ccz E vcall qcall callOK qcallOK hM hchecks (fun t ↦ πm.at_rounds_pos hR t) hk hA _ wd ha hb hc hfree hpfree hrec
        hdist hkind hlen hwd hres hwx hwz hwx0 hwz0 hmir hok hq
  | hadamard w₁ r₁ w₂ r₂ w₃ r₃ hq hfree hpfree hrec hdist hports hkind hw₁ hw₂ hw₃ _ _ _ _ hw0
      hmir =>
      intro vctx env hA _ _ _ hok hqok hfan _ _
      exact simK_had E vcall qcall callOK qcallOK hM hchecks (πm.at_rounds_pos hR _) (πm.at_rounds_pos hR _) (πm.at_rounds_pos hR _) hA _ w₁ r₁ w₂ r₂ w₃ r₃ hq hfree
        hpfree hrec hdist hports hkind hw₁ hw₂ hw₃ hw0 hmir hok hqok
  | frame ht hfree =>
      intro vctx env hA _ _ _ hok hq hfan _ _
      exact simK_frame E vcall qcall callOK qcallOK hA _ ht hfree hok hq
  | condFrame ht hfree hs hread =>
      intro vctx env hA _ _ _ hok hq hfan hF _
      exact simK_condFrame E vcall qcall callOK qcallOK hA _ ht hfree hs hread hF hok hq
  | condFrameSrc ht hfree hs hmir =>
      intro vctx env hA _ _ _ hok hq hfan _ _
      exact simK_condFrameSrc E vcall qcall callOK qcallOK hA _ ht hfree hs hmir hok hq
  | toffoli ha hb ht hfree hpfree hrec hdist hkind hlen hmir hbody ih =>
      intro vctx env hA hvis hglob hbind hok hq hfan hF hC
      obtain ⟨Kb, hKb⟩ := ih vctx env hA
        (fun x hx ↦ by simp [vbelow, Readout.toffVR, vcalls_leavesV] at hx) hglob
        (fun x hx ↦ by simp [Readout.toffVR, vbinders_leavesV] at hx)
        (leavesOK_toffVR _ hkind.2.2 hok) hq hfan hF hC
      exact ⟨_, simK_toffoli E vcall qcall callOK hA hpfree hrec hdist hkind hlen hmir hbody hok hKb⟩
  | guard hs hread hbody ih =>
      intro vctx env hA hvis hglob hbind hok hq hfan hF hC
      obtain ⟨Kb, hb⟩ := ih vctx env hA hvis hglob hbind hok hq hfan hF hC
      exact ⟨_, simK_guard E vcall qcall hA hs hread hF hbody hb⟩
  | guardSrc hs hmir hbody ih =>
      intro vctx env hA hvis hglob hbind hok hq hfan hF hC
      obtain ⟨Kb, hb⟩ := ih vctx env hA hvis hglob hbind hok hq hfan hF hC
      exact ⟨_, simK_guardSrc E vcall qcall hA hs hmir hbody hb⟩
  | ite g gv ev hg hgfree hgv hev hgvΓ hevΓ hgvF hevF hgvC hevC ha hb hgv₁ hev₂ iha ihb =>
      exact simulates_ite E vcall qcall R P callOK qcallOK fcallOK hg hgfree hgv hev hgvΓ hevΓ hgvF hevF
        hgvC hevC ha hb hgv₁ hev₂ iha ihb
  | iteTrue hp _ ih => exact simulates_iteTrue E vcall qcall R P callOK qcallOK fcallOK hp ih
  | iteFalse hp _ ih => exact simulates_iteFalse E vcall qcall R P callOK qcallOK fcallOK hp ih
  | forRange W ex hvd hlo hhi hvΓ hvlo hvhi hvW hvF hvC hbody hex hexn hpitch last hlast ih =>
      exact simulates_forRange E vcall qcall R P callOK qcallOK fcallOK hvd hlo hhi hvΓ hvlo hvhi hvW
        hvF hvC hbody hex hexn hpitch last hlast ih
  | forDown W hvd hk' hhi hkhi hvhi hvk hvΓ hkΓ hvW hkW hvF hkF hvC hkC hbody hpitch last hlast
      ih =>
      exact simulates_forDown E vcall qcall R P callOK qcallOK fcallOK hvd hk' hhi hkhi hvhi hvk hvΓ hkΓ
        hvW hkW hvF hkF hvC hkC hbody hpitch last hlast ih
  | @call F Γ g args δ sg hfind hlen hargs hδ hrank hmir =>
      intro vctx env hA hvis hglob hbind hok hq hfan hF hC
      exact hcalls g sg hfind Γ args δ hlen hargs hδ hmir vctx env hA hvis hglob hbind hok hq hfan
        (fun _ h ↦ absurd h List.not_mem_nil)
        (by have := hrank env hF; rw [Env.eval_add, Env.eval_lit]; omega)
  | prepare hslot =>
      intro vctx env hA _ _ _ hok hq hfan _ _
      exact simK_prepare E vcall qcall callOK qcallOK hk hA _ hslot hok hq
  | rotate ht hfree hexp =>
      intro vctx env hA _ _ _ hok hq hfan _ _
      exact simK_rotate E vcall qcall callOK qcallOK hA _ ht hfree hexp hok hq
  | @selfCall F Γ g args δ sg ri hfind hrec hlen hargs hδ hrank hpos hmir =>
      intro vctx env hA hvis hglob hbind hok hq hfan hF hC
      exact hself g sg ri hfind hrec Γ args δ hlen hargs hδ hmir vctx env hA hvis hglob hbind hok
        hq hfan
        (fun f hf ↦ by
          rcases List.mem_singleton.mp hf with rfl
          exact hpos env hF)
        (by have := hrank env hF; rw [Env.eval_add, Env.eval_lit]; omega)
  | fanArm G mask gname w₁ r₁ w₂ r₂ hc ht hfree hkind hvd hsrc hG hselG hmask hcv hdist hgt hband
      hw₁ hw₂ _ _ _ hw0 hmir =>
      exact simulates_fanArm E vcall qcall R P callOK qcallOK fcallOK hM hchecks hR G mask gname
        w₁ r₁ w₂ r₂ hc ht hfree hkind hvd hsrc hG hselG hmask hcv hdist hgt hband hw₁ hw₂ hw0 hmir
  | fan p hp _ ih => exact simulates_fan E vcall qcall R P callOK qcallOK fcallOK p hp ih
  | conv _ hc ih =>
      intro vctx env hA hvis hglob hbind hok hq hfan hF hC
      obtain ⟨K, hK⟩ := ih vctx env hA hvis hglob hbind hok hq hfan hF hC
      exact ⟨K, simKR_mono hK (fun _ _ h ↦ h) (fun _ _ h ↦ Rel.conv (hc env) h)⟩

/-- **The layout theorem.**  From related branches, the VQEC run and the emitted QEC run both
succeed, and the QEC branches have the mixture of branches related to the VQEC ones. -/
theorem layout_sound (hM : M.Laws) (hchecks : ∀ b, (M.checks b).length = ck b.1)
    (hR : 0 < πm.floor) (hk : 0 < k) {bound : Nat}
    (hcalls : CallsOK E vcall qcall R P callOK qcallOK fcallOK (sums := sums) (fams := fams) bound)
    (hself : SelfCallsOK E vcall qcall R P callOK qcallOK fcallOK (sums := sums) (fams := fams) bound)
    {C : IdxExpr} {F : List Fact} {Γ Γ' : LState} {v : VProg} {q : Prog}
    (h : Lays fams πm ck sums C F Γ v q Γ')
    (vctx : VContext) (env : Env) (hA : Agrees fams vctx env) (hvis : Visible (vbelow R v) P vctx)
    (hglob : env.globals = P) (hbind : ∀ x ∈ vbinders v, x ∉ vbelow R v)
    (hok : LeavesOK N dc lw callOK vctx v) (hq : QOK M qcallOK env q)
    (hfan : FanOK M (wireOf N dc lw k) fcallOK env q)
    (hF : FactsHold env F) (hC : env.eval C ≤ bound) (s : SState lw)
    (t : TState width) (hr : Rel E env Γ s t) :
    ∃ S' T', vevalBody (vLeafL N dc lw) vcall vctx v s = .ok S' ∧
      runBody M qcall env q t = .ok T' ∧ Sim E env Γ' S' T' := by
  obtain ⟨K, ⟨_, himp, _⟩, hpt⟩ := lays_simK E vcall qcall R P callOK qcallOK fcallOK hM hchecks hR
    hk hcalls hself h vctx env hA hvis hglob hbind hok hq hfan hF hC
  obtain ⟨S', hS', hsim⟩ := hpt s t hr
  exact ⟨S', K.apply t, hS', himp t hr.seam, hsim⟩

/-- The start of a program body: an encoded extended state, whose view is the source state, and
no bindings. -/
theorem rel_start (env : Env) (hlfam : env.logicalFamily = "LogicalAncilla") (cur : Cursors)
    (mir : List FormalRV.QParamPPM.CReg)
    (R : Density lw) (src : FormalRV.QParamPPM.CReg → Nat → Bool) (r y : Nat → Bool) :
    Rel E env { cur := cur, recs := [], ports := [], blk := 0, mirror := mir }
      ⟨(dataWiring dc lw).view R, src⟩ ⟨encoded E R, r, y, .idle, src⟩ :=
  ⟨⟨dataWiring dc lw, R, ⟨hlfam, fun w hw hwdc ↦ by simp [dataWiring, hwdc], trivial,
    fun e he hs ↦ by simp [dataWiring] at hs; omega⟩, rfl, (dataWiring dc lw).clean_view R⟩, rfl,
    trivial, trivial, fun _ _ ↦ rfl⟩

end FormalRV.Compile.Passes.LayoutM

open FormalRV.Compile.Passes.LayoutM in
#verify_clean lays_simK
open FormalRV.Compile.Passes.LayoutM in
#verify_clean layout_sound
open FormalRV.Compile.Passes.LayoutM in
#verify_clean rel_start
