import FormalRV.Compile.Passes.Toffoli.ToffoliSound

/-!
# L5 is sound: the main theorem

`lays_simK`: every derivation's emitted program simulates its VQEC program, rule by rule
(`LayoutSound`, `CczSound`); `layout_sound` from related branches.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Layout

open Matrix Classical
open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Symbolic (ScalarEnv)
open FormalRV.Shor.Program.GateLang (GPred VarEnv ArrEnv)
open FormalRV.Compile.Passes.Select (TUnit Quart cczPorts cczRecords VProg VLeaf Operand VContext vWord vWords vLeaf vFrame FusedGate Trio
  vevalBody VCallAlgebra rvDatabase Visible vbinders vcalls visible_bind vbelow)
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.QEC.Semantics.CanonicalSurgery
open FormalRV.Compile.CanonicalSourceExecution (Word product)
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.EncodingIsometry (encodeDensity conjugation_transport measurement_transport)
open FormalRV.PauliRotation (projHalf rotOf)
open FormalRV.Compile.Passes.WireView (Wiring prepW bits wireOp OffWire reset0)
open FormalRV.Compile.PreparationExecution (arity ket)
open scoped Kronecker

variable {width : Nat} {M : Model (Fin (2 ^ width))} {fam : String} {dc lw k : Nat}
  {π : Protocol} {nchecks : Nat} {sums : String → Option GSum}
  {C : IdxExpr} {bound : Nat} {F : List Fact}

variable (E : Encoding M fam dc lw k) (vcall : VCallAlgebra (Density lw))
  (qcall : CallAlgebra (Fin (2 ^ width))) (R : String → List String) (P : VarEnv)
  (callOK : VContext → String → List IdxExpr → IdxExpr → Prop)
  (qcallOK : Env → String → List IdxExpr → Prop)

/-! ## §7. The main theorem -/

/-- The call algebras implement every summarised gadget at every call site whose rank lies
below `bound`: the call simulates from any state into the call rule's final state. -/
def CallsOK (bound : Nat) : Prop :=
  ∀ g sg, sums g = some sg → ∀ (Γ : LState) (args : List IdxExpr) (δ : IdxExpr),
    sg.params.length = args.length → args.all srcFree = true → srcFree δ = true →
    sg.finish.mirror = Γ.mirror →
      Simulates E vcall qcall R P callOK qcallOK (.add (sg.callRank args δ) (.lit 1)) bound []
        Γ (Γ.afterCall sg args δ) (.call g args δ) (.call g (callActuals fam args δ Γ.cur))

/-- The call algebras implement every self-call of a recursive gadget whose rank lies below
`bound`, wherever its rank formal is nonzero: the call simulates into the self-call rule's final
state. -/
def SelfCallsOK (bound : Nat) : Prop :=
  ∀ g sg ri, sums g = some sg → sg.recur = some ri → ∀ (Γ : LState) (args : List IdxExpr)
    (δ : IdxExpr), sg.params.length = args.length → args.all srcFree = true → srcFree δ = true →
    sg.finish.mirror = Γ.mirror →
      Simulates E vcall qcall R P callOK qcallOK (.add (sg.callRank args δ) (.lit 1)) bound
        [.nz (.var ri.rank)] Γ (Γ.afterSelfCall sg ri args δ) (.call g args δ)
        (.call g (callActuals fam args δ Γ.cur))

/-- **L5 is sound**: every derivation's emitted QEC program simulates its VQEC program through
a kernel, in every pair of agreeing environments, given the calls it makes. -/
theorem lays_simK (hM : M.Laws) (hchecks : ∀ b, (M.checks b).length = nchecks)
    (hR : 0 < π.rounds) (hk : 0 < k) {bound : Nat}
    (hcalls : CallsOK E vcall qcall R P callOK qcallOK (sums := sums) (fam := fam) bound)
    (hself : SelfCallsOK E vcall qcall R P callOK qcallOK (sums := sums) (fam := fam) bound)
    {C : IdxExpr} {F : List Fact} {Γ Γ' : LState} {v : VProg} {q : Prog}
    (h : Lays fam π nchecks sums C F Γ v q Γ') :
    Simulates E vcall qcall R P callOK qcallOK C bound F Γ Γ' v q := by
  induction h with
  | skip => intro vctx env _ _ _ _ _ _ _ _; exact ⟨_, simK_skip E vcall qcall vctx env _⟩
  | seq _ _ iha ihb =>
      intro vctx env hA hvis hglob hbind hok hq hF hC
      obtain ⟨Ka, ha⟩ := iha vctx env hA (hvis.mono fun x hx ↦ vbelow_append_left hx) hglob
        (fun x hx hx' ↦ hbind x (List.mem_append_left _ hx) (vbelow_append_left hx'))
        hok.1 hq.1 hF hC
      obtain ⟨Kb, hb⟩ := ihb vctx env hA (hvis.mono fun x hx ↦ vbelow_append_right hx) hglob
        (fun x hx hx' ↦ hbind x (List.mem_append_right _ hx) (vbelow_append_right hx'))
        hok.2 hq.2 hF hC
      exact ⟨_, simK_seq E vcall qcall ha hb⟩
  | measure width reserve ht hfree hdst hwidth _ hmir =>
      intro vctx env hA _ _ _ hok hq _ _
      exact simK_measure E vcall qcall callOK qcallOK hM hchecks hR hA _ width reserve ht hfree
        hdst hwidth hok hq hmir
  | measureStore width reserve ht hfree hdst hwidth _ _ =>
      intro vctx env hA _ _ _ hok hq _ _
      exact simK_measureStore E vcall qcall callOK qcallOK hM hchecks hR hA _ width reserve ht
        hfree hdst hwidth hok hq.1
  | readout ht hfree hdst _ hw0 hmir =>
      intro vctx env hA _ _ _ hok hq _ _
      exact simK_readout E vcall qcall callOK qcallOK hM hA _ ht hfree hdst hw0 hok hq hmir
  | readoutStore ht hfree hdst _ hw0 _ =>
      intro vctx env hA _ _ _ hok hq _ _
      exact simK_readoutStore E vcall qcall callOK qcallOK hM hA _ ht hfree hdst hw0 hok hq.1
  | fused w₁ r₁ w₂ r₂ hc ht hfree hrec hdist hports hkind hw₁ hw₂ _ _ _ hw0 hmir =>
      intro vctx env hA _ _ _ hok hq _ _
      exact simK_fused E vcall qcall callOK qcallOK hM hchecks hR hA _ w₁ r₁ w₂ r₂ hc ht
        hfree hrec hdist hports hkind hw₁ hw₂ hw0 hmir hok hq
  | fusedH w₁ r₁ w₂ r₂ hc ht hfree hpfree hrec hdist hports hkind hw₁ hw₂ _ _ _ hw0 hmir =>
      intro vctx env hA _ _ _ hok hq _ _
      exact simK_fusedH E vcall qcall callOK qcallOK hM hchecks hR hA _ w₁ r₁ w₂ r₂ hc ht
        hfree hpfree hrec hdist hports hkind hw₁ hw₂ hw0 hmir hok hq
  | fusedPair w₁ r₁ w₂ r₂ hc ht hu hfree hpfree hrec hdist hkind hw₁ hw₂ _ _ _ hw0 hmir =>
      intro vctx env hA _ _ _ hok hq _ _
      exact simK_fusedPair E vcall qcall callOK qcallOK hM hchecks hR hA _ w₁ r₁ w₂ r₂ hc ht hu
        hfree hpfree hrec hdist hkind hw₁ hw₂ hw0 hmir hok hq
  | ccz wd ha hb hc hfree hpfree hrec hdist hkind hlen hwd hres hwx hwz hwx0 hwz0 hmir =>
      intro vctx env hA _ _ _ hok hq _ _
      exact simK_ccz E vcall qcall callOK qcallOK hM hchecks hR hk hA _ wd ha hb hc hfree hpfree hrec
        hdist hkind hlen hwd hres hwx hwz hwx0 hwz0 hmir hok hq
  | hadamard w₁ r₁ w₂ r₂ w₃ r₃ hq hfree hpfree hrec hdist hports hkind hw₁ hw₂ hw₃ _ _ _ _ hw0
      hmir =>
      intro vctx env hA _ _ _ hok hqok _ _
      exact simK_had E vcall qcall callOK qcallOK hM hchecks hR hA _ w₁ r₁ w₂ r₂ w₃ r₃ hq hfree
        hpfree hrec hdist hports hkind hw₁ hw₂ hw₃ hw0 hmir hok hqok
  | frame ht hfree =>
      intro vctx env hA _ _ _ hok hq _ _
      exact simK_frame E vcall qcall callOK qcallOK hA _ ht hfree hok hq
  | condFrame ht hfree hs hread =>
      intro vctx env hA _ _ _ hok hq hF _
      exact simK_condFrame E vcall qcall callOK qcallOK hA _ ht hfree hs hread hF hok hq
  | condFrameSrc ht hfree hs hmir =>
      intro vctx env hA _ _ _ hok hq _ _
      exact simK_condFrameSrc E vcall qcall callOK qcallOK hA _ ht hfree hs hmir hok hq
  | toffoli ha hb ht hfree hpfree hrec hdist hkind hlen hmir hbody ih =>
      intro vctx env hA hvis hglob hbind hok hq hF hC
      obtain ⟨Kb, hKb⟩ := ih vctx env hA
        (fun x hx ↦ by simp [vbelow, Readout.toffVR, vcalls_leavesV] at hx) hglob
        (fun x hx ↦ by simp [Readout.toffVR, vbinders_leavesV] at hx)
        (leavesOK_toffVR _ hkind.2.2 hok) hq hF hC
      exact ⟨_, simK_toffoli E vcall qcall callOK hA hpfree hrec hdist hkind hlen hmir hbody hok hKb⟩
  | guard hs hread hbody ih =>
      intro vctx env hA hvis hglob hbind hok hq hF hC
      obtain ⟨Kb, hb⟩ := ih vctx env hA hvis hglob hbind hok hq hF hC
      exact ⟨_, simK_guard E vcall qcall hA hs hread hF hbody hb⟩
  | guardSrc hs hmir hbody ih =>
      intro vctx env hA hvis hglob hbind hok hq hF hC
      obtain ⟨Kb, hb⟩ := ih vctx env hA hvis hglob hbind hok hq hF hC
      exact ⟨_, simK_guardSrc E vcall qcall hA hs hmir hbody hb⟩
  | ite g gv ev hg hgfree hgv hev hgvΓ hevΓ hgvF hevF hgvC hevC ha hb hgv₁ hev₂ iha ihb =>
      exact simulates_ite E vcall qcall R P callOK qcallOK hg hgfree hgv hev hgvΓ hevΓ hgvF hevF
        hgvC hevC ha hb hgv₁ hev₂ iha ihb
  | iteTrue hp _ ih => exact simulates_iteTrue E vcall qcall R P callOK qcallOK hp ih
  | iteFalse hp _ ih => exact simulates_iteFalse E vcall qcall R P callOK qcallOK hp ih
  | forRange W ex hvd hlo hhi hvΓ hvlo hvhi hvW hvF hvC hbody hex hexn hpitch last hlast ih =>
      exact simulates_forRange E vcall qcall R P callOK qcallOK hvd hlo hhi hvΓ hvlo hvhi hvW
        hvF hvC hbody hex hexn hpitch last hlast ih
  | forDown W hvd hk' hhi hkhi hvhi hvk hvΓ hkΓ hvW hkW hvF hkF hvC hkC hbody hpitch last hlast
      ih =>
      exact simulates_forDown E vcall qcall R P callOK qcallOK hvd hk' hhi hkhi hvhi hvk hvΓ hkΓ
        hvW hkW hvF hkF hvC hkC hbody hpitch last hlast ih
  | @call F Γ g args δ sg hfind hlen hargs hδ hrank hmir =>
      intro vctx env hA hvis hglob hbind hok hq hF hC
      exact hcalls g sg hfind Γ args δ hlen hargs hδ hmir vctx env hA hvis hglob hbind hok hq
        (fun _ h ↦ absurd h List.not_mem_nil)
        (by have := hrank env hF; rw [Env.eval_add, Env.eval_lit]; omega)
  | prepare hslot =>
      intro vctx env hA _ _ _ hok hq _ _
      exact simK_prepare E vcall qcall callOK qcallOK hk hA _ hslot hok hq
  | rotate ht hfree hexp =>
      intro vctx env hA _ _ _ hok hq _ _
      exact simK_rotate E vcall qcall callOK qcallOK hA _ ht hfree hexp hok hq
  | @selfCall F Γ g args δ sg ri hfind hrec hlen hargs hδ hrank hpos hmir =>
      intro vctx env hA hvis hglob hbind hok hq hF hC
      exact hself g sg ri hfind hrec Γ args δ hlen hargs hδ hmir vctx env hA hvis hglob hbind hok
        hq
        (fun f hf ↦ by
          rcases List.mem_singleton.mp hf with rfl
          exact hpos env hF)
        (by have := hrank env hF; rw [Env.eval_add, Env.eval_lit]; omega)
  | conv _ hc ih =>
      intro vctx env hA hvis hglob hbind hok hq hF hC
      obtain ⟨K, hK⟩ := ih vctx env hA hvis hglob hbind hok hq hF hC
      exact ⟨K, simKR_mono hK (fun _ _ h ↦ h) (fun _ _ h ↦ Rel.conv (hc env) h)⟩

/-- **The layout theorem.**  From related branches, the VQEC run and the emitted QEC run both
succeed, and the QEC branches have the mixture of branches related to the VQEC ones. -/
theorem layout_sound (hM : M.Laws) (hchecks : ∀ b, (M.checks b).length = nchecks)
    (hR : 0 < π.rounds) (hk : 0 < k) {bound : Nat}
    (hcalls : CallsOK E vcall qcall R P callOK qcallOK (sums := sums) (fam := fam) bound)
    (hself : SelfCallsOK E vcall qcall R P callOK qcallOK (sums := sums) (fam := fam) bound)
    {C : IdxExpr} {F : List Fact} {Γ Γ' : LState} {v : VProg} {q : Prog}
    (h : Lays fam π nchecks sums C F Γ v q Γ')
    (vctx : VContext) (env : Env) (hA : Agrees fam vctx env) (hvis : Visible (vbelow R v) P vctx)
    (hglob : env.globals = P) (hbind : ∀ x ∈ vbinders v, x ∉ vbelow R v)
    (hok : LeavesOK dc lw k callOK vctx v) (hq : QOK M qcallOK env q)
    (hF : FactsHold env F) (hC : env.eval C ≤ bound) (s : SState lw)
    (t : TState width) (hr : Rel E env Γ s t) :
    ∃ S' T', vevalBody (vLeaf dc lw k) vcall vctx v s = .ok S' ∧
      runBody M qcall env q t = .ok T' ∧ Sim E env Γ' S' T' := by
  obtain ⟨K, ⟨_, himp, _⟩, hpt⟩ := lays_simK E vcall qcall R P callOK qcallOK hM hchecks hR hk
    hcalls hself h vctx env hA hvis hglob hbind hok hq hF hC
  obtain ⟨S', hS', hsim⟩ := hpt s t hr
  exact ⟨S', K.apply t, hS', himp t hr.seam, hsim⟩

/-- The wiring before any preparation: every data wire carries itself, and nothing else is live. -/
def dataWiring (dc lw : Nat) : Wiring lw lw :=
  ⟨fun e ↦ if e.val < dc then some e else none, by
    intro e f w h1 h2
    simp only at h1 h2
    split at h1 <;> split at h2 <;> simp_all⟩

/-- With no source ports, the view before any preparation is the identity. -/
theorem dataWiring_full (R : Density lw) : (dataWiring lw lw).view R = R := by
  have : dataWiring lw lw = Wiring.id lw :=
    Wiring.ext (funext fun e ↦ by simp [dataWiring, Wiring.id])
  rw [this, Wiring.id_view]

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

end FormalRV.Compile.Passes.Layout
