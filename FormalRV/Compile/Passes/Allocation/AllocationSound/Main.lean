import FormalRV.Compile.Passes.Allocation.AllocationSound.Rules

/-!
# The layout rules allocate soundly: the main theorem

Conversion keeps the allocation walk (`allocBody_conv`); the layout rules allocate soundly,
given the calls they make (`lays_alloc`); self-calls allocate as ordinary calls
(`allocSelfCallsOK_of_callsOK`) and the call walk allocates soundly at every call whose rank is
below the budget (`allocCallsOK_fuel`); the printed program allocates soundly, at every
parameter point and every budget above its rank (`ledger_sound`).
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Layout

open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Symbolic (ScalarEnv NExpr)
open FormalRV.Shor.Program.GateLang (GPred VarEnv ArrEnv)
open FormalRV.Compile.Passes.Select
  (TUnit Quart cczPorts cczRecords VProg VLeaf Operand VContext VGadget rvDatabase Visible vbinders
  vbelow vcalls visible_bind staticCtx static_visible)
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.Compile.Passes.Allocation

/-! ## §8. Conversion keeps the walk -/

/-- A call walk that reads its arguments only through their values. -/
def ACallRespects (call : ACall) : Prop :=
  ∀ env name (args args' : List IdxExpr), args.map env.eval = args'.map env.eval →
    call env name args = call env name args'

theorem physIv_c (env : Env) (b : Band) : physIv env (Conv.cBand b) = physIv env b := by
  simp only [physIv, Conv.cBand, Conv.physAt_ce]

theorem logIv_c (env : Env) (b : Band) : logIv env (Conv.cBand b) = logIv env b := by
  simp only [logIv, Conv.cBand, Conv.eval_ce]

theorem width_c (env : Env) (b : Band) : width env (Conv.cBand b) = width env b := by
  simp only [width, Conv.cBand, Conv.eval_ce]

theorem useTarget_c (w : String) (env : Env) (t : LTarget) (L : Ledger) :
    useTarget w env (Conv.cTarget t) L = useTarget w env t L := by
  simp only [useTarget, Conv.target_c]

theorem allocStmt_c (env : Env) (i : Stmt) (L : Ledger) :
    allocStmt env (Conv.cStmt i) L = allocStmt env i L := by
  cases i with
  | alloc r b => cases r <;> simp only [Conv.cStmt, allocStmt, physIv_c, logIv_c]
  | prepPlus b => simp only [Conv.cStmt, allocStmt, physIv_c, width_c]
  | mergeOp t m =>
      cases m with
      | none => rfl
      | some m => simp only [Conv.cStmt, Option.map, Conv.cMerged, allocStmt, physIv_c, width_c,
          useTarget_c]
  | extract r s =>
      cases s with
      | none => rfl
      | some s =>
          simp only [Conv.cStmt, Option.map, Conv.cExtract, allocStmt]
          cases h : s.eanc with
          | none => rfl
          | some a => simp only [physIv_c, width_c]
  | split s =>
      cases s with
      | none => rfl
      | some s => simp only [Conv.cStmt, Option.map, Conv.cSplit, allocStmt, useTarget_c]
  | decode r x => rfl
  | magic kind c d =>
      cases d with
      | none => rfl
      | some d => simp only [Conv.cStmt, Option.map, allocStmt, logIv_c]
  | prepState st b => simp only [Conv.cStmt, allocStmt, logIv_c]
  | frame t => simp only [Conv.cStmt, allocStmt, useTarget_c]
  | condFrame sels t => simp only [Conv.cStmt, allocStmt, useTarget_c]
  | ppmRot r => simp only [Conv.cStmt, allocStmt, useTarget_c, physIv_c]
  | request _ => rfl
  | condMerge _ _ _ => rfl
  | mergeBatch _ => rfl
  | release => rfl
  | measLogical f b =>
      have h := useTarget_c "measure: readout block" env [f] L
      simp only [Conv.cTarget, List.map_cons, List.map_nil] at h
      simp only [Conv.cStmt, allocStmt, h]
  | storeSrc _ _ _ => rfl
  | transversal _ _ => rfl

theorem allocBody_cProg {call : ACall} (hcall : ACallRespects call) :
    ∀ (q : Prog) (env : Env) (L : Ledger),
      allocBody call env (Conv.cProg q) L = allocBody call env q L
  | .skip, _, _ => rfl
  | .stmt i, env, L => allocStmt_c env i L
  | .seq a b, env, L => by
      simp only [Conv.cProg, allocBody, allocBody_cProg hcall a env L, allocBody_cProg hcall b]
  | .forRange v lo hi b, env, L => by
      have hf : (fun j ↦ allocBody call (env.bind v (env.eval lo + j)) (Conv.cProg b)) =
          (fun j ↦ allocBody call (env.bind v (env.eval lo + j)) b) := by
        funext j L'
        exact allocBody_cProg hcall b _ L'
      simp only [Conv.cProg, allocBody, Conv.eval_ce]
      rw [hf]
  | .call n args, env, L => by
      simp only [Conv.cProg, allocBody]
      rw [hcall env n (args.map Conv.ce) args
        (by simp only [List.map_map, Function.comp_def, Conv.eval_ce])]
  | .guard sels b, env, L => by
      simp only [Conv.cProg, allocBody, allocBody_cProg hcall b env L]

/-- A list of programs in sequence. -/
def seqAll : List Prog → Prog
  | [] => .skip
  | x :: xs => .seq x (seqAll xs)

theorem allocBody_ofItems (call : ACall) (env : Env) :
    ∀ (xs : List Prog) (L : Ledger),
      allocBody call env (Conv.ofItems xs) L = allocBody call env (seqAll xs) L
  | [], _ => rfl
  | [x], L => by
      simp only [Conv.ofItems, seqAll, allocBody]
      cases allocBody call env x L <;> rfl
  | x :: y :: ys, L => by
      show (match allocBody call env x L with
        | Except.error e => Except.error e
        | Except.ok L₁ => allocBody call env (Conv.ofItems (y :: ys)) L₁) =
        (match allocBody call env x L with
        | Except.error e => Except.error e
        | Except.ok L₁ => allocBody call env (seqAll (y :: ys)) L₁)
      cases allocBody call env x L with
      | error e => rfl
      | ok L₁ => exact allocBody_ofItems call env (y :: ys) L₁

theorem allocBody_seqAll_append (call : ACall) (env : Env) :
    ∀ (xs ys : List Prog) (L : Ledger), allocBody call env (seqAll (xs ++ ys)) L =
      match allocBody call env (seqAll xs) L with
      | .error e => .error e
      | .ok L₁ => allocBody call env (seqAll ys) L₁
  | [], ys, L => rfl
  | x :: xs, ys, L => by
      simp only [List.cons_append, seqAll, allocBody]
      cases allocBody call env x L with
      | error e => rfl
      | ok L₁ => exact allocBody_seqAll_append call env xs ys L₁

theorem allocBody_items (call : ACall) :
    ∀ (q : Prog) (env : Env) (L : Ledger),
      allocBody call env (seqAll (Conv.items q)) L = allocBody call env q L
  | .skip, _, _ => rfl
  | .stmt i, env, L => by
      simp only [Conv.items, seqAll, allocBody]
      cases allocStmt env i L <;> rfl
  | .call n args, env, L => by
      simp only [Conv.items, seqAll, allocBody]
      cases call env n args L <;> rfl
  | .seq a b, env, L => by
      simp only [Conv.items, allocBody_seqAll_append, allocBody_items call a env L, allocBody]
      cases allocBody call env a L with
      | error e => rfl
      | ok L₁ => exact allocBody_items call b env L₁
  | .forRange v lo hi b, env, L => by
      simp only [Conv.items, seqAll]
      have hb : ∀ env' L', allocBody call env' (Conv.ofItems (Conv.items b)) L' =
          allocBody call env' b L' := fun env' L' ↦
        (allocBody_ofItems call env' _ L').trans (allocBody_items call b env' L')
      show (match allocBody call env (.forRange v lo hi (Conv.ofItems (Conv.items b))) L with
        | Except.error e => Except.error e
        | Except.ok L₁ => allocBody call env .skip L₁) = _
      have hf : (fun j ↦ allocBody call (env.bind v (env.eval lo + j))
          (Conv.ofItems (Conv.items b))) =
          (fun j ↦ allocBody call (env.bind v (env.eval lo + j)) b) := by
        funext j L'
        exact hb _ L'
      simp only [allocBody]
      rw [hf]
      cases allocTrips (fun j ↦ allocBody call (env.bind v (env.eval lo + j)) b)
        (List.range (env.eval hi - env.eval lo)) L <;> rfl
  | .guard sels b, env, L => by
      simp only [Conv.items, seqAll]
      have hb : allocBody call env (Conv.ofItems (Conv.items b)) L = allocBody call env b L :=
        (allocBody_ofItems call env _ L).trans (allocBody_items call b env L)
      show (match allocBody call env (.guard sels (Conv.ofItems (Conv.items b))) L with
        | Except.error e => Except.error e
        | Except.ok L₁ => allocBody call env .skip L₁) = _
      simp only [allocBody, hb]
      cases allocBody call env b L <;> rfl

/-- **Conversion keeps the allocation walk**: a program that converts from the rules' output
allocates exactly as the output does. -/
theorem allocBody_conv {call : ACall} (hcall : ACallRespects call) {q q' : Prog}
    (h : Conv.conv q q' = true) (env : Env) (L : Ledger) :
    allocBody call env q' L = allocBody call env q L := by
  have hn : Conv.normal q = Conv.normal q' := by simpa [Conv.conv] using h
  have hnorm : ∀ x, allocBody call env (Conv.normal x) L = allocBody call env x L := fun x ↦ by
    simp only [Conv.normal]
    rw [allocBody_ofItems, allocBody_items, allocBody_cProg hcall]
  rw [← hnorm q', ← hn, hnorm q]

/-! ## §9. The main theorem -/

section main

variable {fam : String} {R : String → List String} {P : VarEnv} {π : Protocol} {nchecks : Nat}
  {sums : String → Option GSum}

variable (fam R P sums) in
/-- The call walk allocates soundly for every summarised gadget at every call site whose rank
lies below `bound`: from any state into the call rule's final state. -/
def AllocCallsOK (call : ACall) (bound : Nat) : Prop :=
  ∀ g sg, sums g = some sg → ∀ (Γ : LState) (args : List IdxExpr) (δ : IdxExpr),
    sg.params.length = args.length → args.all srcFree = true → srcFree δ = true →
      AllocSim fam R P call (.add (sg.callRank args δ) (.lit 1)) bound [] Γ
        (Γ.afterCall sg args δ) (.call g args δ) (.call g (callActuals fam args δ Γ.cur))

variable (fam R P sums) in
/-- The same for every self-call of a recursive gadget, wherever its rank formal is nonzero. -/
def AllocSelfCallsOK (call : ACall) (bound : Nat) : Prop :=
  ∀ g sg ri, sums g = some sg → sg.recur = some ri → ∀ (Γ : LState) (args : List IdxExpr)
    (δ : IdxExpr), sg.params.length = args.length → args.all srcFree = true → srcFree δ = true →
      AllocSim fam R P call (.add (sg.callRank args δ) (.lit 1)) bound [.nz (.var ri.rank)] Γ
        (Γ.afterSelfCall sg ri args δ) (.call g args δ) (.call g (callActuals fam args δ Γ.cur))

/-- **The layout rules allocate soundly**, given the calls they make. -/
theorem lays_alloc {call : ACall} {bound : Nat}
    (hcalls : AllocCallsOK fam R P sums call bound)
    (hself : AllocSelfCallsOK fam R P sums call bound)
    {C : IdxExpr} {F : List Fact} {Γ Γ' : LState} {v : VProg} {q : Prog}
    (h : Lays fam π nchecks sums C F Γ v q Γ') : AllocSim fam R P call C bound F Γ Γ' v q := by
  induction h with
  | skip => intro _ _ _ _ _ _ _ _ L hgood; exact ⟨L, rfl, hgood, Grows.refl L⟩
  | seq _ _ iha ihb =>
      intro vctx env hA hvis hglob hbind hF hC L hgood
      obtain ⟨L₁, h1, g1, r1⟩ := iha vctx env hA (hvis.mono fun x hx ↦ vbelow_append_left hx)
        hglob (fun x hx hx' ↦ hbind x (List.mem_append_left _ hx) (vbelow_append_left hx'))
        hF hC L hgood
      obtain ⟨L₂, h2, g2, r2⟩ := ihb vctx env hA (hvis.mono fun x hx ↦ vbelow_append_right hx)
        hglob (fun x hx hx' ↦ hbind x (List.mem_append_right _ hx) (vbelow_append_right hx'))
        hF hC L₁ g1
      exact ⟨L₂, allocBody_seq h1 h2, g2, r1.trans r2⟩
  | measure width reserve ht _ _ _ hres => exact allocSim_measure width reserve ht hres
  | measureStore width reserve ht _ _ _ hres => exact allocSim_measureStore width reserve ht hres
  | readout ht _ _ _ _ _ => exact allocSim_readout ht
  | readoutStore ht _ _ _ _ _ => exact allocSim_readoutStore ht
  | fused w₁ r₁ w₂ r₂ hc ht _ _ _ _ _ _ _ hr₁ hr₂ _ _ _ =>
      exact allocSim_fused w₁ r₁ w₂ r₂ hc (fun f hf ↦ by rw [List.mem_singleton.mp hf]; exact ht)
        hr₁ hr₂
  | fusedH w₁ r₁ w₂ r₂ hc ht _ _ _ _ _ _ _ _ hr₁ hr₂ _ _ _ =>
      exact allocSim_fused w₁ r₁ w₂ r₂ hc (fun f hf ↦ by rw [List.mem_singleton.mp hf]; exact ht)
        hr₁ hr₂
  | fusedPair w₁ r₁ w₂ r₂ hc ht hu _ _ _ _ _ _ _ hr₁ hr₂ _ _ _ =>
      exact allocSim_fused w₁ r₁ w₂ r₂ hc (fun f hf ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · exact ht
        · exact hu) hr₁ hr₂
  | hadamard w₁ r₁ w₂ r₂ w₃ r₃ hq _ _ _ _ _ _ _ _ _ hr₁ hr₂ hr₃ _ _ _ =>
      exact allocSim_had w₁ r₁ w₂ r₂ w₃ r₃ hq hr₁ hr₂ hr₃
  | ccz wd ha hb hc _ _ _ _ _ _ _ hres _ _ _ _ _ =>
      exact allocSim_ccz wd ha hb hc hres
  | toffoli _ _ _ _ _ _ _ _ _ _ hbody ih => exact allocSim_toff (lays_pmasks hbody) ih
  | frame ht _ => exact allocSim_frame ht
  | condFrame ht _ _ _ => exact allocSim_condFrame ht
  | condFrameSrc ht _ _ _ => exact allocSim_condFrame ht
  | guard _ _ _ ih => exact allocSim_guard ih
  | guardSrc _ _ _ ih => exact allocSim_guard ih
  | ite g gv ev hg hgfree hgv hev hgvΓ hevΓ hgvF hevF hgvC hevC ha hb hgv₁ hev₂ iha ihb =>
      exact allocSim_ite hg hgfree hgv hev hgvΓ hevΓ hgvF hevF hgvC hevC ha hb hgv₁ hev₂ iha ihb
  | iteTrue _ _ ih =>
      intro vctx env hA hvis hglob hbind
      exact ih vctx env hA (hvis.mono fun x hx ↦ vbelow_ite_left hx) hglob
        (fun x hx hx' ↦ hbind x (List.mem_append_left _ hx) (vbelow_ite_left hx'))
  | iteFalse _ _ ih =>
      intro vctx env hA hvis hglob hbind
      exact ih vctx env hA (hvis.mono fun x hx ↦ vbelow_ite_right hx) hglob
        (fun x hx hx' ↦ hbind x (List.mem_append_right _ hx) (vbelow_ite_right hx'))
  | forRange W ex hvd hlo hhi hvΓ hvlo hvhi hvW hvF hvC _ _ _ hpitch _ _ ih =>
      exact allocSim_forRange hvd hlo hhi hvΓ hvlo hvhi hvW hvF hvC hpitch ih
  | forDown W hvd hk hhi hkhi hvhi hvk hvΓ hkΓ hvW hkW hvF hkF hvC hkC _ hpitch _ _ ih =>
      exact allocSim_forDown hvd hk hhi hkhi hvhi hvk hvΓ hkΓ hvW hkW hvF hkF hvC hkC hpitch ih
  | @call F Γ g args δ sg hfind hlen hargs hδ hrank =>
      intro vctx env hA hvis hglob hbind hF hC
      exact hcalls g sg hfind Γ args δ hlen hargs hδ vctx env hA hvis hglob hbind
        (fun _ h ↦ absurd h List.not_mem_nil)
        (by have := hrank env hF; rw [Env.eval_add, Env.eval_lit]; omega)
  | prepare _ => exact allocSim_prepare
  | rotate ht _ _ => exact allocSim_rotate ht
  | @selfCall F Γ g args δ sg ri hfind hrec hlen hargs hδ hrank hpos =>
      intro vctx env hA hvis hglob hbind hF hC
      exact hself g sg ri hfind hrec Γ args δ hlen hargs hδ vctx env hA hvis hglob hbind
        (fun f hf ↦ by
          rcases List.mem_singleton.mp hf with rfl
          exact hpos env hF)
        (by have := hrank env hF; rw [Env.eval_add, Env.eval_lit]; omega)
  | conv _ hc ih =>
      intro vctx env hA hvis hglob hbind hF hC L hgood
      obtain ⟨L', h1, h2, h3⟩ := ih vctx env hA hvis hglob hbind hF hC L hgood
      exact ⟨L', h1, Good.conv (hc env) h2, h3⟩


/-! ## §10. Calls -/

/-- The call walk `allocRun` uses at budget `n`. -/
def allocCall (gadgets : List Gadget) : Nat → ACall
  | 0 => fun _ name _ _ ↦ .error (.callFuel name)
  | n + 1 => fun caller name args L ↦
      match gadgets.find? (fun g ↦ g.gname == name) with
      | none => .error (.missingGadget name)
      | some g => match enter caller g args with
        | none => .error (.callArity name)
        | some callee => allocRun gadgets n callee g.gbody L

theorem allocRun_eq (gadgets : List Gadget) (n : Nat) (env : Env) (p : Prog) :
    allocRun gadgets n env p = allocBody (allocCall gadgets n) env p := by
  cases n <;> rfl

theorem allocCall_respects (gadgets : List Gadget) : ∀ n, ACallRespects (allocCall gadgets n)
  | 0 => fun _ _ _ _ _ ↦ rfl
  | n + 1 => fun env name args args2 h ↦ by
      funext L
      simp only [allocCall, enter_congr env _ args args2 h]

/-- **Self-calls allocate as ordinary calls**: at nonzero rank the solved recurrence reserves
exactly the callee's footprint, and the self-call leaves no port of the callee bound. -/
theorem allocSelfCallsOK_of_callsOK {vgs : List VGadget} {qgs : List Gadget}
    (hlaid : GadgetsLaid fam π nchecks sums R vgs qgs)
    (hRg : ∀ g, ∀ x ∈ R g, reserved x = false ∧ x ≠ rvDatabase) {call : ACall} {n : Nat}
    (hcalls : AllocCallsOK fam R P sums call n) : AllocSelfCallsOK fam R P sums call n := by
  intro g sg ri hfind hrec Γ args δ hlen hargs hδ vctx env hA hvis hglob hbind hF hC L hgood
  obtain ⟨L2, hrun, hgood2, hgrow⟩ := hcalls g sg hfind Γ args δ hlen hargs hδ vctx env hA hvis
    hglob hbind (fun _ h ↦ absurd h List.not_mem_nil) hC L hgood
  obtain ⟨_, _, _, _, _, _, _, hpar, _, _, hfv, _, hrc⟩ := hlaid g sg hfind
  have hvis' : Visible (R g) P vctx := hvis.mono fun x hx ↦ by simp [vbelow, vcalls, hx]
  obtain ⟨hcert, hsfv, _⟩ := hrc ri hrec
  have hr0 : env.eval (.var ri.rank) ≠ 0 := hF _ (List.mem_singleton_self _)
  have hce := hcert (calleeEnv env sg.params args δ Γ.cur)
  have hcl := fun e (he : ∀ x ∈ e.freeVars [], x ∈ sg.params ∨ x = rvDatabase ∨ x ∈ R g) ↦
    callee_eval hA hvis' hglob (hRg g) sg.params args δ Γ.cur hlen (fun x hx ↦ (hpar x hx).1)
      (fun x hx ↦ (hpar x hx).2) e he
  have hres : ∀ w : IdxExpr, env.eval (selfReserve ri.rank w) = env.eval w := by
    intro w
    simp only [selfReserve, Env.eval_mul, Env.eval_sub, Env.eval_lit]
    have : 1 - (1 - (env.eval (.var ri.rank) - 0)) = 1 := by omega
    rw [this, Nat.one_mul]
  have hFv : ∀ x ∈ sg.finish.cur.freeVars, x ∈ sg.params ∨ x = rvDatabase ∨ x ∈ R g :=
    fun x hx ↦ hfv x (by simp only [LState.freeVars, List.mem_append]; exact .inl (.inl hx))
  have hphys : env.eval (Γ.afterSelfCall sg ri args δ).cur.phys =
      env.eval (Γ.afterCall sg args δ).cur.phys := by
    simp only [LState.afterSelfCall, LState.afterCall, Cursors.plus, RecInfo.reservation,
      Cursors.inst, Env.eval_add, hres]
    rw [← hcl _ (fun x hx ↦ hsfv x (by simp [Cursors.freeVars, hx])),
      ← hcl _ (fun x hx ↦ hFv x (by simp [Cursors.freeVars, hx])), hce.2.1]
  have hlogs : env.eval (Γ.afterSelfCall sg ri args δ).cur.logical =
      env.eval (Γ.afterCall sg args δ).cur.logical := by
    simp only [LState.afterSelfCall, LState.afterCall, Cursors.plus, RecInfo.reservation,
      Cursors.inst, Env.eval_add, hres]
    rw [← hcl _ (fun x hx ↦ hsfv x (by simp [Cursors.freeVars, hx])),
      ← hcl _ (fun x hx ↦ hFv x (by simp [Cursors.freeVars, hx])), hce.2.2.1]
  refine ⟨L2, hrun, hgood2.moveTo hgood hgrow ?_ ?_ ?_, hgrow⟩
  · exact le_of_eq (by simp only [Env.physAt, hphys])
  · exact le_of_eq (by rw [hlogs])
  · intro s q hs
    rcases List.mem_append.mp hs with h | hs
    · exact absurd h (not_bound_barriers _ s q)
    · exact ⟨hs, rfl⟩


/-- **The call walk allocates soundly** at every call whose rank is below the budget. -/
theorem allocCallsOK_fuel {vgs : List VGadget} {qgs : List Gadget}
    (hlaid : GadgetsLaid fam π nchecks sums R vgs qgs)
    (hRg : ∀ g, ∀ x ∈ R g, reserved x = false ∧ x ≠ rvDatabase) :
    ∀ n, AllocCallsOK fam R P sums (allocCall qgs n) n := by
  intro n
  induction n with
  | zero =>
      intro g sg _ Γ args δ _ _ _ vctx env _ _ _ _ _ hC
      rw [Env.eval_add, Env.eval_lit] at hC
      omega
  | succ n ih =>
      intro g sg hfind Γ args δ hlen hargs hδ vctx env hA hvis hglob _ _ hC L hgood
      obtain ⟨vg, qg, hvf, hqf, hparams, hform, ⟨qb, hlays, hconv⟩, hpar, hbinders, hnb, hfv, hdep,
        _⟩ := hlaid g sg hfind
      have hvis' : Visible (R g) P vctx := hvis.mono fun x hx ↦ by simp [vbelow, vcalls, hx]
      have hnb' : ∀ x ∈ vg.params, x ∉ vbelow R vg.body := fun x hx ↦ hnb x (hparams ▸ hx)
      have hlen2 : vg.params.length = args.length := hparams ▸ hlen
      have hbase : ∀ x ∈ vg.params, x ∉ baseNames := fun x hx ↦ (hpar x (hparams ▸ hx)).1
      have hAc := agrees_callee hA hglob vg args δ Γ.cur hargs hδ hlen2 hbase
      rw [hparams] at hAc
      have hcl := fun e (he : ∀ x ∈ e.freeVars [], x ∈ sg.params ∨ x = rvDatabase ∨ x ∈ R g) ↦
        callee_eval hA hvis' hglob (hRg g) sg.params args δ Γ.cur hlen (fun x hx ↦ (hpar x hx).1)
          (fun x hx ↦ (hpar x hx).2) e he
      have hceil : (calleeEnv env sg.params args δ Γ.cur).eval sg.ceiling ≤ n := by
        rw [hcl sg.ceiling (fun x hx ↦ by
          simp only [GSum.ceiling, NExpr.freeVars, List.nil_append] at hx
          exact hdep x hx)]
        rw [Env.eval_add, Env.eval_lit] at hC
        show env.eval (sg.callRank args δ) ≤ n
        omega
      have hstart : Good (calleeEnv env sg.params args δ Γ.cur)
          ⟨zeroCursors, [], [], 0, sg.finish.mirror⟩ L := by
        refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun s q hs ↦ absurd hs List.not_mem_nil⟩
        · have := hgood.phys i hi
          simpa [Env.physAt, calleeEnv, zeroCursors, Env.eval_lit] using this
        · have := hgood.log i hi
          simpa [calleeEnv, zeroCursors, Env.eval_lit] using this
      obtain ⟨L2, hrun, hgood2, hgrow⟩ := lays_alloc ih (allocSelfCallsOK_of_callsOK hlaid hRg ih)
        hlays (staticCtx P vctx vg args δ) (calleeEnv env sg.params args δ Γ.cur) hAc
        (static_visible R P vctx vg args δ hlen2 hnb') (by simp [calleeEnv, hglob]) hbinders
        (fun _ h ↦ absurd h List.not_mem_nil) hceil L hstart
      refine ⟨L2, ?_, ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun s q hs ↦ ?_⟩, hgrow⟩
      · show allocCall qgs (n + 1) env g (callActuals fam args δ Γ.cur) L = _
        simp only [allocCall, hqf,
          enter_eq env qg fam sg.params args δ Γ.cur hform hlen (fun x hx ↦ (hpar x hx).1)]
        rw [allocRun_eq, allocBody_conv (allocCall_respects qgs n) hconv]
        exact hrun
      · have hp : (calleeEnv env sg.params args δ Γ.cur).physAt sg.finish.cur.phys =
            env.physAt (Γ.afterCall sg args δ).cur.phys := by
          simp only [Env.physAt]
          rw [hcl sg.finish.cur.phys (fun x hx ↦ hfv x (phys_mem_freeVars hx))]
          simp only [calleeEnv, LState.afterCall, Cursors.plus, Cursors.inst, Env.eval_add]
          omega
        rw [← hp]
        exact hgood2.phys i hi
      · have hl : (calleeEnv env sg.params args δ Γ.cur).frame.logical +
            (calleeEnv env sg.params args δ Γ.cur).eval sg.finish.cur.logical =
            env.frame.logical + env.eval (Γ.afterCall sg args δ).cur.logical := by
          rw [hcl sg.finish.cur.logical (fun x hx ↦ hfv x (logical_mem_freeVars hx))]
          simp only [calleeEnv, LState.afterCall, Cursors.plus, Cursors.inst, Env.eval_add]
          omega
        rw [← hl]
        exact hgood2.log i hi
      · simp only [LState.afterCall, List.mem_append] at hs
        rcases hs with hs | hs
        · obtain ⟨e, he, hinst⟩ := List.mem_map.mp hs
          cases e with
          | barrier _ => cases hinst
          | frozen _ _ => cases hinst
          | mask _ => cases hinst
          | bound s0 p0 =>
              simp only [PEntry.inst, PEntry.bound.injEq] at hinst
              obtain ⟨_, rfl⟩ := hinst
              have hlive := hgood2.ports s0 p0 he
              have hq : (calleeEnv env sg.params args δ Γ.cur).frame.logical +
                  (calleeEnv env sg.params args δ Γ.cur).eval p0 =
                  env.frame.logical + env.eval (.add Γ.cur.logical
                    (p0.subst (callSubst sg.params args δ))) := by
                rw [hcl p0 (fun x hx ↦ hfv x (ports_mem_freeVars
                  (List.mem_flatMap.mpr ⟨_, he, by simp [PEntry.freeVars, hx]⟩)))]
                simp only [calleeEnv, Env.eval_add]
                omega
              rw [← hq]
              exact hlive
        · exact (hgood.ports s q hs).mono hgrow

/-! ## §11. Programs -/

/-- **The printed program allocates soundly**, at every parameter point and every budget above
its rank ceiling: the allocation walk of the printed body, calls included, succeeds from the
empty ledger, so every allocation site takes a fresh band and every ancilla a statement names
was allocated before it, is in scope, and is sized to its measurements; and every band lies
below the layout's final cursors. -/
theorem ledger_sound (hfam : fam ≠ "LogicalAncilla") {vgs : List VGadget} {qgs : List Gadget}
    (hlaid : GadgetsLaid fam π nchecks sums R vgs qgs)
    (hRg : ∀ g, ∀ x ∈ R g, reserved x = false ∧ x ≠ rvDatabase) (fuel : Nat)
    {v : VProg} {q q2 : Prog} {C : IdxExpr} {Γ2 : LState} {mir : List FormalRV.QParamPPM.CReg}
    (hlays : Lays fam π nchecks sums C [] ⟨zeroCursors, [], [], 0, mir⟩ v q Γ2)
    (hconv : Conv.conv q q2 = true) (hbind : ∀ x ∈ vbinders v, x ∉ vbelow R v)
    (env : VarEnv) (aenv : ArrEnv)
    (hC : (qenv { env := env, aenv := aenv, base := 0 }).eval C ≤ fuel) :
    ∃ L, allocRun qgs fuel (qenv { env := env, aenv := aenv, base := 0 }) q2 {} = .ok L ∧
      Good (qenv { env := env, aenv := aenv, base := 0 }) Γ2 L := by
  have hcalls := allocCallsOK_fuel (P := env) hlaid hRg fuel
  obtain ⟨L, hrun, hgood, _⟩ := lays_alloc hcalls (allocSelfCallsOK_of_callsOK hlaid hRg hcalls)
    hlays { env := env, aenv := aenv, base := 0 } _ (agrees_qenv _ hfam) (fun _ _ _ ↦ rfl) rfl
    hbind (fun _ h ↦ absurd h List.not_mem_nil) hC {}
    ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil,
      fun _ _ h ↦ absurd h List.not_mem_nil⟩
  refine ⟨L, ?_, hgood⟩
  rw [allocRun_eq, allocBody_conv (allocCall_respects qgs fuel) hconv]
  exact hrun

end main

end FormalRV.Compile.Passes.Layout
