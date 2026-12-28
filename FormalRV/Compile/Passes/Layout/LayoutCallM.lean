import FormalRV.Compile.Passes.Layout.LayoutCall
import FormalRV.Compile.Passes.Layout.LayoutMainM
import FormalRV.Compile.Passes.CallScopeM

/-!
# L5 over a family table: the call rule

The call algebras, the callee's names and the caller's state after a call are those of `LayoutCall`.

A laid-out gadget takes one family formal per data family: the first and the logical-ancilla
family in the old two positions, the others after them (`GoodFormals`, `enter_eq`), as
`Lower_passes.assemble` prints them under a layout.  `run_sound`: the layout theorem for whole
runs, calls included, fused leaves included.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.LayoutM

open FormalRV.Core
open Matrix Classical
open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Core.Symbolic (ScalarEnv NExpr)
open FormalRV.QParam.GateLang (GPred VarEnv ArrEnv)
open FormalRV.Compile.Passes.Select
  (TUnit Quart cczPorts cczRecords VProg VLeaf Operand VContext VGadget vLeafL veval vevalBody
  PLayout PFam
  VCallAlgebra rvDatabase Visible vbinders vcalls vfv VClosed vbelow find_name staticCtx
  static_visible get_append_key get_append_notKey)
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.Passes.Layout

variable {N : PLayout} {dc lw k : Nat}

/-- The call algebra `veval` uses at budget `n`. -/
noncomputable def vcallAlg (vgs : List VGadget) : Nat → VCallAlgebra (Density lw)
  | 0 => fun _ name _ _ _ ↦ .error (.callFuel name)
  | n + 1 => fun caller name args base s ↦
      match vgs.find? (fun g ↦ g.name == name) with
      | none => .error (.missingGadget name)
      | some g =>
          if g.params.length = args.length then
            veval (vLeafL N dc lw) vgs n (caller.called g args base) g.body s
          else .error (.callArity name g.params.length args.length)

theorem veval_eq (vgs : List VGadget) (n : Nat) (vctx : VContext) (v : VProg) :
    veval (vLeafL N dc lw) vgs n vctx v =
      vevalBody (vLeafL N dc lw) (vcallAlg (N := N) (dc := dc) (lw := lw) vgs n) vctx v := by
  cases n <;> rfl

/-! ## §2. Entering a callee -/

/-- The formals of a laid-out gadget: its source formals, the hidden bases, then one family
formal per data family and the logical-ancilla family's (the first data family, the
logical-ancilla family, the other data families). -/
def GoodFormals (fams : List String) (fs : List Formal) (params : List String) : Prop :=
  ∃ f₁ f₂ rest, isFamFormal f₁ = true ∧ isFamFormal f₂ = true ∧
    (∀ f ∈ rest, isFamFormal f = true) ∧ rest.length = fams.tail.length ∧
    fs = params.map Formal.idx ++ baseNames.map Formal.idx ++ ([f₁, f₂] ++ rest)

/-- Family formals bind no scalar. -/
theorem filterMap_fam_zip :
    ∀ (fs : List Formal) (vs : List Nat), (∀ f ∈ fs, isFamFormal f = true) →
      (fs.zip vs).filterMap scalarOf = []
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | f :: fs, v :: vs, h => by
      have hf := h f (List.mem_cons_self ..)
      have ih := filterMap_fam_zip fs vs (fun g hg ↦ h g (List.mem_cons_of_mem _ hg))
      cases f with
      | idx _ => simp [isFamFormal] at hf
      | fam _ _ _ =>
          rw [List.zip_cons_cons, List.filterMap_cons_none (by rfl)]
          exact ih

/-- **Entering a callee** with the call rule's actuals yields `calleeEnv`. -/
theorem enter_eq (env : Env) (qg : Gadget) (fams : List String) (params : List String)
    (args : List IdxExpr) (δ : IdxExpr) (c : Cursors)
    (hf : GoodFormals fams qg.gformals params)
    (hlen : params.length = args.length) (hbase : ∀ x ∈ params, x ∉ baseNames) :
    enter env qg (callActualsM fams args δ c) = some (calleeEnv env params args δ c) := by
  obtain ⟨f₁, f₂, rest, h₁, h₂, hrest, hrl, hfs⟩ := hf
  have hlen' : qg.gformals.length = (callActualsM fams args δ c).length := by
    simp [hfs, callActualsM, baseNames, hlen, hrl]
  rw [enter_unfold env qg _ hlen']
  have hsc : (qg.gformals.zip ((callActualsM fams args δ c).map env.eval)).filterMap scalarOf =
      params.zip (args.map env.eval) ++
        [(rvDatabase, env.eval δ), ("rv_ancillabase", env.eval c.phys),
          ("rv_logicalancillabase", env.eval c.logical), ("rv_synbase", env.eval c.syn),
          ("rv_recbase", env.eval c.records)] := by
    have hmap : (callActualsM fams args δ c).map env.eval = args.map env.eval ++
        [env.eval δ, env.eval c.phys, env.eval c.logical, env.eval c.syn, env.eval c.records] ++
        (env.eval (.var (fams.headD "")) :: env.eval (.var "LogicalAncilla") ::
          (fams.tail.map fun F ↦ (.var F : IdxExpr)).map env.eval) := by
      simp [callActualsM]
    have hz : (([f₁, f₂] ++ rest).zip
        (env.eval (.var (fams.headD "")) :: env.eval (.var "LogicalAncilla") ::
          (fams.tail.map fun F ↦ (.var F : IdxExpr)).map env.eval)).filterMap scalarOf = [] :=
      filterMap_fam_zip _ _ (by
        intro f hf
        rcases List.mem_append.mp hf with hf | hf
        · rcases List.mem_cons.mp hf with rfl | hf
          · exact h₁
          · rcases List.mem_cons.mp hf with rfl | hf
            · exact h₂
            · simp at hf
        · exact hrest f hf)
    rw [hfs, hmap, List.zip_append (by simp [baseNames, hlen]), List.filterMap_append,
      List.zip_append (by simp [hlen]), List.filterMap_append,
      filterMap_idx_zip params _ (by simp [hlen]), filterMap_idx_zip baseNames _
        (by simp [baseNames]),
      hz]
    simp [baseNames]
  rw [hsc]
  have hnk : ∀ b ∈ baseNames, b ∉ (params.zip (args.map env.eval)).map Prod.fst := by
    intro b hb hm
    rw [List.map_fst_zip (by simp [hlen])] at hm
    exact hbase b hm hb
  rw [lookup_append_notKey "rv_ancillabase" _ _ (hnk _ (by simp [baseNames])),
    lookup_append_notKey "rv_logicalancillabase" _ _ (hnk _ (by simp [baseNames])),
    lookup_append_notKey "rv_synbase" _ _ (hnk _ (by simp [baseNames])),
    lookup_append_notKey "rv_recbase" _ _ (hnk _ (by simp [baseNames]))]
  have hb : (("rv_ancillabase" == rvDatabase) = false ∧
      ("rv_logicalancillabase" == rvDatabase) = false ∧
      ("rv_logicalancillabase" == "rv_ancillabase") = false ∧
      ("rv_synbase" == rvDatabase) = false ∧ ("rv_synbase" == "rv_ancillabase") = false ∧
      ("rv_synbase" == "rv_logicalancillabase") = false ∧
      ("rv_recbase" == rvDatabase) = false ∧ ("rv_recbase" == "rv_ancillabase") = false ∧
      ("rv_recbase" == "rv_logicalancillabase") = false ∧
      ("rv_recbase" == "rv_synbase") = false) := by decide +kernel
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := hb
  simp only [List.lookup, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, beq_self_eq_true,
    Option.getD_some]
  rfl

/-! ## §3. The callee's names -/

section callee

variable {fams : List String} {vctx : VContext} {env : Env} {G : List String} {P : VarEnv}
  (hA : Agrees fams vctx env) (hvis : Visible G P vctx) (hglob : env.globals = P)
  (hG : ∀ x ∈ G, reserved x = false ∧ x ≠ rvDatabase)

include hA hvis hG in
/-- A name of `G` reads the program's globals in the QEC environment too. -/
theorem qenv_global {x : String} (hx : x ∈ G) :
    ScalarEnv.get (env.vars ++ env.globals) x = ScalarEnv.get P x := by
  rw [hA.scalars x (hG x hx).1]
  simp only [VContext.scope, Symbolic.ScalarEnv.get_cons, ite_eq_right (Ne.symm (hG x hx).2)]
  exact hvis x hx (hG x hx).2

include hA hvis hglob hG in
/-- **A callee name**, in the caller's terms: its actual, or the caller's value. -/
theorem callee_get (params : List String) (args : List IdxExpr) (δ : IdxExpr) (c : Cursors)
    (hlen : params.length = args.length) (hbase : ∀ x ∈ params, x ∉ baseNames)
    (hGp : ∀ x ∈ params, x ∉ G) {x : String} (hx : x ∈ params ∨ x = rvDatabase ∨ x ∈ G) :
    ScalarEnv.get ((calleeEnv env params args δ c).vars ++ (calleeEnv env params args δ c).globals)
      x = match (callSubst params args δ).find? (fun p ↦ p.1 == x) with
        | some p => p.2.eval (env.vars ++ env.globals) env.arrays
        | none => ScalarEnv.get (env.vars ++ env.globals) x := by
  have hkeys : (params.zip (args.map env.eval)).map Prod.fst = params :=
    List.map_fst_zip (by simp [hlen])
  have hdb : rvDatabase ∉ params := fun h ↦ hbase _ h (by simp [baseNames])
  simp only [calleeEnv]
  rcases hx with hp | hp | hp
  · obtain ⟨a, h1, h2⟩ := get_zip_map env.eval x params args _ [(rvDatabase, δ)] hlen hp
    rw [List.append_assoc, h1]
    simp only [callSubst, h2]
    rfl
  · subst hp
    have hnk : rvDatabase ∉ (params.zip (args.map env.eval)).map Prod.fst := by
      rw [hkeys]; exact hdb
    rw [List.append_assoc, get_append_notKey _ _ _ hnk]
    simp only [callSubst, List.find?_append, find_zip_none _ params args hdb, Option.none_or,
      List.find?_cons, beq_self_eq_true, List.cons_append, Symbolic.ScalarEnv.get_cons]
    rfl
  · have hxp : x ∉ params := fun h ↦ hGp x h hp
    have hnk : x ∉ (params.zip (args.map env.eval)).map Prod.fst := by rw [hkeys]; exact hxp
    have hxd : x ≠ rvDatabase := (hG x hp).2
    rw [List.append_assoc, get_append_notKey _ _ _ hnk,
      get_bases_other x (hG x hp).1 hxd, hglob]
    simp only [callSubst, List.find?_append, find_zip_none _ params args hxp, Option.none_or,
      List.find?_cons, List.find?_nil]
    have hb : (rvDatabase == x) = false := by simpa using fun hq ↦ hxd hq.symm
    simp only [hb]
    have hq := qenv_global hA hvis hG hp
    rw [hglob] at hq
    exact hq.symm

include hA hvis hglob hG in
/-- **The callee's names**, in the caller's terms. -/
theorem callee_eval (params : List String) (args : List IdxExpr) (δ : IdxExpr) (c : Cursors)
    (hlen : params.length = args.length) (hbase : ∀ x ∈ params, x ∉ baseNames)
    (hGp : ∀ x ∈ params, x ∉ G) (e : IdxExpr)
    (he : ∀ x ∈ e.freeVars [], x ∈ params ∨ x = rvDatabase ∨ x ∈ G) :
    (calleeEnv env params args δ c).eval e = env.eval (e.subst (callSubst params args δ)) :=
  (eval_subst _ _ _ _ e (fun x hx ↦
    callee_get hA hvis hglob hG params args δ c hlen hbase hGp (he x hx))).symm

include hA hvis hglob hG in
/-- The callee's names under a binding of a name the call substitution neither binds nor
mentions (a family's trip variable). -/
theorem callee_eval_bind (params : List String) (args : List IdxExpr) (δ : IdxExpr) (c : Cursors)
    (hlen : params.length = args.length) (hbase : ∀ x ∈ params, x ∉ baseNames)
    (hGp : ∀ x ∈ params, x ∉ G) {x : String} (n : Nat)
    (hσ : ∀ p ∈ callSubst params args δ, p.1 ≠ x ∧ x ∉ p.2.freeVars []) (e : IdxExpr)
    (he : ∀ y ∈ e.freeVars [], y ≠ x → y ∈ params ∨ y = rvDatabase ∨ y ∈ G) :
    ((calleeEnv env params args δ c).bind x n).eval e =
      (env.bind x n).eval (e.subst (callSubst params args δ)) := by
  simp only [Env.eval, Env.bind_scope]
  refine (eval_subst _ _ _ _ e (fun y hy ↦ ?_)).symm
  rw [Symbolic.ScalarEnv.get_cons]
  by_cases hxy : x = y
  · subst hxy
    have hnone : (callSubst params args δ).find? (fun p ↦ p.1 == x) = none :=
      List.find?_eq_none.mpr (fun p hp h ↦ (hσ p hp).1 (by simpa using h))
    rw [hnone, ite_eq_left rfl, Symbolic.ScalarEnv.get_cons, ite_eq_left rfl]
  · rw [ite_eq_right hxy, callee_get hA hvis hglob hG params args δ c hlen hbase hGp
      (he y hy (Ne.symm hxy))]
    cases hf : (callSubst params args δ).find? (fun p ↦ p.1 == y) with
    | none => rw [Symbolic.ScalarEnv.get_cons, ite_eq_right hxy]
    | some p =>
        have hp := List.mem_of_find?_eq_some hf
        exact ((envAgreeOn_bind env (hσ p hp).2 n).eval (fun _ h ↦ h)).symm

include hA hvis hglob hG in
theorem callee_recAt_bind (params : List String) (args : List IdxExpr) (δ : IdxExpr)
    (c : Cursors) (hlen : params.length = args.length) (hbase : ∀ x ∈ params, x ∉ baseNames)
    (hGp : ∀ x ∈ params, x ∉ G) {x : String} (n : Nat)
    (hσ : ∀ p ∈ callSubst params args δ, p.1 ≠ x ∧ x ∉ p.2.freeVars [])
    (hc : x ∉ c.records.freeVars []) (e : IdxExpr)
    (he : ∀ y ∈ e.freeVars [], y ≠ x → y ∈ params ∨ y = rvDatabase ∨ y ∈ G) :
    ((calleeEnv env params args δ c).bind x n).recAt e =
      (env.bind x n).recAt (.add c.records (e.subst (callSubst params args δ))) := by
  simp only [Env.recAt]
  rw [callee_eval_bind hA hvis hglob hG params args δ c hlen hbase hGp n hσ e he, Env.eval_add,
    (envAgreeOn_bind env hc n).eval (fun _ h ↦ h)]
  simp only [calleeEnv, Env.bind]
  omega

include hA hvis hglob hG in
theorem callee_recAt (params : List String) (args : List IdxExpr) (δ : IdxExpr) (c : Cursors)
    (hlen : params.length = args.length) (hbase : ∀ x ∈ params, x ∉ baseNames)
    (hGp : ∀ x ∈ params, x ∉ G) (e : IdxExpr)
    (he : ∀ x ∈ e.freeVars [], x ∈ params ∨ x = rvDatabase ∨ x ∈ G) :
    (calleeEnv env params args δ c).recAt e =
      env.recAt (.add c.records (e.subst (callSubst params args δ))) := by
  simp only [Env.recAt]
  rw [callee_eval hA hvis hglob hG params args δ c hlen hbase hGp e he, Env.eval_add]
  simp only [calleeEnv]
  omega

include hA hglob in
/-- **The QEC callee environment agrees with the static VQEC callee context.** -/
theorem agrees_callee (vg : VGadget) (args : List IdxExpr) (δ : IdxExpr) (c : Cursors)
    (hargs : args.all srcFree = true) (hδ : srcFree δ = true)
    (hlen : vg.params.length = args.length) (hbase : ∀ x ∈ vg.params, x ∉ baseNames) :
    Agrees fams (staticCtx P vctx vg args δ) (calleeEnv env vg.params args δ c) := by
  have hmap : args.map env.eval = args.map vctx.eval := by
    apply List.map_congr_left
    intro e he
    exact hA.eval (List.all_eq_true.mp hargs e he)
  have hkeys : (vg.params.zip (args.map env.eval)).map Prod.fst = vg.params :=
    List.map_fst_zip (by simp [hlen])
  have hdb : rvDatabase ∉ vg.params := fun h ↦ hbase _ h (by simp [baseNames])
  refine ⟨hA.arrays, hA.family, hA.lfam, fun x hx ↦ ?_⟩
  simp only [calleeEnv, staticCtx, VContext.scope, hglob]
  by_cases hp : x ∈ vg.params
  · have hne : rvDatabase ≠ x := fun h ↦ hdb (h ▸ hp)
    rw [Symbolic.ScalarEnv.get_cons, ite_eq_right hne, List.append_assoc,
      get_append_key x _ _ P (by rw [hkeys]; exact hp), hmap]
  · have hnk : x ∉ (vg.params.zip (args.map env.eval)).map Prod.fst := by rw [hkeys]; exact hp
    rw [List.append_assoc, get_append_notKey _ _ _ hnk]
    by_cases hd : x = rvDatabase
    · subst hd
      simp only [List.cons_append, Symbolic.ScalarEnv.get_cons, ite_true, hA.eval hδ]
    · have hnk' : x ∉ (vg.params.zip (args.map vctx.eval)).map Prod.fst := by
        rw [← hmap, hkeys]; exact hp
      rw [get_bases_other x hx hd, Symbolic.ScalarEnv.get_cons, ite_eq_right (Ne.symm hd),
        get_append_notKey _ _ _ hnk']

end callee

/-! ## §4c. The model obligations of a converted program -/

section qok

variable {width : Nat} {M : Model (Fin (2 ^ width))}

end qok

/-- The callee starts where the caller stands: its logical-ancilla frame at the caller's cursor,
over the caller's record and port bindings, frozen. -/
theorem rel_callee {width : Nat} {M : Model (Fin (2 ^ width))}
    (E : Encoding M N dc lw k) {env : Env} {Γ : LState} {params : List String}
    {args : List IdxExpr} {δ : IdxExpr} {mir : List FormalRV.QParamPPM.CReg}
    (hmir : Γ.mirror = mir) {s : SState lw} {t : TState width}
    (hr : Rel E env Γ s t) :
    Rel E (calleeEnv env params args δ Γ.cur)
      (((⟨zeroCursors, [], [], 0, mir⟩ : LState).addRecs (Γ.recs.map (Entry.freeze env))).addPorts
        (Γ.ports.map (PEntry.freeze env))) s t := by
  obtain ⟨ω, R, hPo, hq, hs⟩ := hr.quantum
  refine ⟨⟨ω, R, ⟨hPo.lfam, hPo.data, ?_, ?_⟩, hq, hs⟩, hr.seam, ?_, ?_,
    fun r hr' ↦ hr.mirror r (by rw [hmir]; exact hr')⟩
  · show PHolds _ dc k ω _ ([] ++ Γ.ports.map (PEntry.freeze env))
    rw [List.nil_append]
    exact (pholds_freeze env _ dc k ω Γ.ports _).mpr hPo.holds
  · show LiveBelow dc k ω ((calleeEnv env params args δ Γ.cur).frame.logical +
      (calleeEnv env params args δ Γ.cur).eval (.lit 0))
    simp only [calleeEnv, Env.eval_lit, Nat.add_zero]
    exact hPo.below
  · exact (holds_freeze env _ _ _ Γ.recs _).mpr hr.holds
  · have hc : (calleeEnv env params args δ Γ.cur).recAt (.lit 0) = env.recAt Γ.cur.records := by
      simp only [Env.recAt, calleeEnv, Env.eval_lit, Nat.add_zero]
    show Fresh _ ((calleeEnv env params args δ Γ.cur).recAt (.lit 0)) _
    rw [hc]
    exact (fresh_freeze env _ _ Γ.recs).mpr hr.fresh

/-! ## §5. The call rule is sound -/

variable {width : Nat} {M : Model (Fin (2 ^ width))} {fams : List String} {π : Protocol}
  {ck : String → Nat} {πm : ProtocolM} {sums : String → Option GSum}

/-- **The caller's state after a call**: the callee's final bindings, instantiated at the
actuals, hold in the caller over the caller's own: the callee's run, laid out over the caller's
bindings frozen, kept each of them except where its own entries hide it. -/
theorem rel_afterCall (E : Encoding M N dc lw k) {vctx : VContext} {env : Env}
    {G : List String} {P : VarEnv} (hA : Agrees fams vctx env) (hvis : Visible G P vctx)
    (hglob : env.globals = P) (hG : ∀ x ∈ G, reserved x = false ∧ x ≠ rvDatabase)
    {Γ : LState} {sg : GSum} {args : List IdxExpr} {δ : IdxExpr}
    (hlen : sg.params.length = args.length) (hbase : ∀ x ∈ sg.params, x ∉ baseNames)
    (hGp : ∀ x ∈ sg.params, x ∉ G)
    (hfv : ∀ x ∈ sg.finish.freeVars, x ∈ sg.params ∨ x = rvDatabase ∨ x ∈ G)
    (hfresh : Fresh env (env.recAt Γ.cur.records) Γ.recs) (hmir : sg.finish.mirror = Γ.mirror)
    {s : SState lw} {t : TState width}
    (hr : Rel E (calleeEnv env sg.params args δ Γ.cur)
      ((sg.finish.addRecs (Γ.recs.map (Entry.freeze env))).addPorts
        (Γ.ports.map (PEntry.freeze env))) s t) :
    Rel E env (Γ.afterCall sg args δ) s t := by
  set ce := calleeEnv env sg.params args δ Γ.cur
  set σ := callSubst sg.params args δ
  have hrecs : ∀ x ∈ sg.finish.recs.flatMap Entry.freeVars, x ∈ sg.finish.freeVars :=
    fun x hx ↦ List.mem_append_left _ (List.mem_append_right _ hx)
  have hevalE : ∀ e : IdxExpr, (∀ x ∈ e.freeVars [], x ∈ sg.finish.freeVars) →
      ce.eval e = env.eval (e.subst σ) := fun e he ↦
    callee_eval hA hvis hglob hG sg.params args δ Γ.cur hlen hbase hGp e
      (fun x hx ↦ hfv x (he x hx))
  have hrecE : ∀ e : IdxExpr, (∀ x ∈ e.freeVars [], x ∈ sg.finish.freeVars) →
      ce.recAt e = env.recAt (.add Γ.cur.records (e.subst σ)) := fun e he ↦
    callee_recAt hA hvis hglob hG sg.params args δ Γ.cur hlen hbase hGp e
      (fun x hx ↦ hfv x (he x hx))
  have hinst : ∀ e ∈ sg.finish.recs, InstOK env ce σ Γ.cur.records e := by
    intro e he
    cases e with
    | barrier _ => trivial
    | frozen _ _ => trivial
    | family s x lo hi b =>
        intro hc
        simp only [Bool.or_eq_false_iff, List.any_eq_false, Bool.or_eq_true, beq_iff_eq,
          List.contains_iff_mem, not_or] at hc
        obtain ⟨hσ, hcr⟩ := hc
        have hσ' : ∀ p ∈ σ, p.1 ≠ x ∧ x ∉ p.2.freeVars [] := fun p hp ↦ by
          obtain ⟨h1, h2⟩ := hσ p hp
          exact ⟨h1, fun h ↦ h2 h⟩
        have hcr' : x ∉ Γ.cur.records.freeVars [] := fun h ↦ by simp [h] at hcr
        have hmem : ∀ y ∈ (Entry.family s x lo hi b).freeVars, y ∈ sg.finish.freeVars :=
          fun y hy ↦ hrecs y (List.mem_flatMap.mpr ⟨_, he, hy⟩)
        have hin : ∀ y ∈ s.idx.freeVars [] ++ b.lo.freeVars [] ++ b.hi.freeVars [], y ≠ x →
            y ∈ sg.params ∨ y = rvDatabase ∨ y ∈ G := fun y hy hyx ↦
          hfv y (hmem y (List.mem_append_right _ (List.mem_filter.mpr ⟨hy, bne_iff_ne.mpr hyx⟩)))
        refine ⟨(hevalE _ (fun y hy ↦ hmem y (by simp [Entry.freeVars, hy]))).symm,
          (hevalE _ (fun y hy ↦ hmem y (by simp [Entry.freeVars, hy]))).symm, fun n ↦ ⟨?_, ?_, ?_⟩⟩
        · exact (callee_eval_bind hA hvis hglob hG sg.params args δ Γ.cur hlen hbase hGp n hσ'
            s.idx (fun y hy hyx ↦ hin y (by simp [hy]) hyx)).symm
        · exact (callee_recAt_bind hA hvis hglob hG sg.params args δ Γ.cur hlen hbase hGp n hσ'
            hcr' b.lo (fun y hy hyx ↦ hin y (by simp [hy]) hyx)).symm
        · exact (callee_recAt_bind hA hvis hglob hG sg.params args δ Γ.cur hlen hbase hGp n hσ'
            hcr' b.hi (fun y hy hyx ↦ hin y (by simp [hy]) hyx)).symm
    | bound s b =>
        have hmem : ∀ x ∈ (Entry.bound s b).freeVars, x ∈ sg.finish.freeVars := fun x hx ↦
          hrecs x (List.mem_flatMap.mpr ⟨_, he, hx⟩)
        refine ⟨(hevalE _ (fun x hx ↦ hmem x (by simp [Entry.freeVars, hx]))).symm,
          (hrecE _ (fun x hx ↦ hmem x (by simp [Entry.freeVars, hx]))).symm,
          (hrecE _ (fun x hx ↦ hmem x (by simp [Entry.freeVars, hx]))).symm⟩
  have hcur : ce.recAt sg.finish.cur.records = env.recAt (Γ.afterCall sg args δ).cur.records :=
    hrecE _ (fun x hx ↦ by
      simp only [LState.freeVars, Cursors.freeVars, List.mem_append]
      exact Or.inl (Or.inl (Or.inr hx)))
  have hports : ∀ x ∈ sg.finish.ports.flatMap PEntry.freeVars, x ∈ sg.finish.freeVars :=
    fun x hx ↦ by simp only [LState.freeVars, List.mem_append]; exact Or.inr hx
  have hpinst : ∀ e ∈ sg.finish.ports, PInstOK env ce σ Γ.cur.logical e := by
    intro e he
    cases e with
    | barrier _ => trivial
    | bound sl pa =>
        have hmem : ∀ x ∈ (PEntry.bound sl pa).freeVars, x ∈ sg.finish.freeVars := fun x hx ↦
          hports x (List.mem_flatMap.mpr ⟨_, he, hx⟩)
        refine ⟨(hevalE _ (fun x hx ↦ hmem x (by simp [PEntry.freeVars, hx]))).symm, ?_⟩
        rw [hevalE _ (fun x hx ↦ hmem x (by simp [PEntry.freeVars, hx]))]
        simp only [ce, calleeEnv, Env.eval_add]
        omega
    | frozen _ _ => trivial
    | mask sl =>
        have hmem : ∀ x ∈ (PEntry.mask sl).freeVars, x ∈ sg.finish.freeVars := fun x hx ↦
          hports x (List.mem_flatMap.mpr ⟨_, he, hx⟩)
        exact (hevalE _ (fun x hx ↦ hmem x (by simpa [PEntry.freeVars] using hx))).symm
  have hlogc : ce.frame.logical + ce.eval sg.finish.cur.logical =
      env.frame.logical + env.eval (Γ.afterCall sg args δ).cur.logical := by
    rw [hevalE _ (fun x hx ↦ by simp [LState.freeVars, Cursors.freeVars, hx])]
    simp only [ce, σ, calleeEnv, LState.afterCall, Cursors.plus, Cursors.inst, Env.eval_add]
    omega
  obtain ⟨ω, R, hPo, hq, hs⟩ := hr.quantum
  refine ⟨⟨ω, R, ⟨hPo.lfam, hPo.data, ?_, ?_⟩, hq, hs⟩, hr.seam, ?_, ?_,
    fun r hr' ↦ hr.mirror r (show r ∈ sg.finish.mirror by rw [hmir]; exact hr')⟩
  · show PHolds env dc k ω _ (sg.finish.ports.map (PEntry.inst σ Γ.cur.logical) ++ Γ.ports)
    have h0 := hPo.holds
    simp only [LState.addPorts, LState.addRecs] at h0
    refine pholds_append_intro env dc k ω _ _ _ (pholds_inst σ Γ.cur.logical dc k ω _ _ hpinst
      (pholds_prefix _ _ _ _ _ _ _ h0)) ?_
    have h2 := pholds_append ce dc k ω _ _ _ h0
    rw [pholds_freeze] at h2
    refine pholds_weaken env dc k ω Γ.ports _ _ (fun i hi ↦ ?_) h2
    rcases hi with hF | ⟨e, he, hh⟩
    · exact Or.inl hF
    · exact Or.inr ⟨_, List.mem_map_of_mem he, phides_inst (hpinst e he) hh⟩
  · show LiveBelow dc k ω (env.frame.logical + env.eval (Γ.afterCall sg args δ).cur.logical)
    rw [← hlogc]; exact hPo.below
  · show Holds env s.records t.records _ (sg.finish.recs.map (Entry.inst σ Γ.cur.records) ++
      Γ.recs)
    have h1 := hr.holds
    simp only [LState.addRecs] at h1
    refine holds_append_intro env _ _ _ _ _
      (holds_inst σ Γ.cur.records _ _ _ _ hinst (holds_prefix _ _ _ _ _ _ h1)) ?_
    have h2 := holds_append ce _ _ _ _ _ h1
    rw [holds_freeze] at h2
    refine holds_weaken env _ _ Γ.recs _ _ (fun r i hri ↦ ?_) h2
    rcases hri with hF | ⟨e, he, hh⟩
    · exact Or.inl hF
    · exact Or.inr ⟨_, List.mem_map_of_mem he, hides_inst_sub (hinst e he) hh⟩
  · show Fresh env _ (sg.finish.recs.map (Entry.inst σ Γ.cur.records) ++ Γ.recs)
    refine fresh_append_intro env _ _ _ (fresh_inst σ Γ.cur.records _ _ hinst ?_)
      (fresh_mono _ ?_ _ hfresh)
    · rw [← hcur]
      exact fresh_prefix _ _ _ _ hr.fresh
    · simp only [LState.afterCall, Cursors.plus, Env.recAt, Env.eval_add]
      omega

/-- A simulation of the rules' output is one of every program that converts from it. -/
theorem simK_conv (E : Encoding M N dc lw k) {env : Env} {Γ Γ' : LState}
    {f : FormalRV.QParamPPM.Instrument.Step (Density lw)} {call : CallAlgebra (Fin (2 ^ width))}
    (hcall : Conv.CallRespects call)
    {q q' : Prog} {K : Kernel (Fin (2 ^ width))} (h : SimK E env Γ Γ' f (runBody M call env q) K)
    (hc : Conv.conv q q' = true) : SimK E env Γ Γ' f (runBody M call env q') K :=
  ⟨⟨h.1.1, fun t ht ↦ Conv.conv_sound M call hcall hc env t _ (h.1.2.1 t ht), h.1.2.2⟩, h.2⟩

/-- The gadget layouts the summaries describe: each summarised gadget's VQEC body is laid out
from zero cursors to its summary's state, under its own rank ceiling, into a program the QEC
gadget's body converts from, with the calling convention's formals and names that respect the
globals each gadget's cone reads (`R`): no formal or loop binder of a gadget is a name its
calls read.  The call rule orders the ranks. -/
def GadgetsLaid (fams : List String) (πm : ProtocolM) (ck : String → Nat)
    (sums : String → Option GSum)
    (R : String → List String) (vgs : List VGadget) (qgs : List Gadget) : Prop :=
  ∀ g sg, sums g = some sg → ∃ vg qg, vgs.find? (fun h ↦ h.name == g) = some vg ∧
    qgs.find? (fun h ↦ h.gname == g) = some qg ∧ vg.params = sg.params ∧
    GoodFormals fams qg.gformals sg.params ∧
    (∃ q, Lays fams πm ck sums sg.ceiling [] ⟨zeroCursors, [], [], 0, sg.finish.mirror⟩
      vg.body q sg.finish ∧
      Conv.conv q qg.gbody = true) ∧
    (∀ x ∈ sg.params, x ∉ baseNames ∧ x ∉ R g) ∧ (∀ x ∈ vbinders vg.body, x ∉ vbelow R vg.body) ∧
    (∀ x ∈ sg.params, x ∉ vbelow R vg.body) ∧
    (∀ x ∈ sg.finish.freeVars, x ∈ sg.params ∨ x = rvDatabase ∨ x ∈ R g) ∧
    (∀ x ∈ sg.depth.freeVars [], x ∈ sg.params ∨ x = rvDatabase ∨ x ∈ R g) ∧
    (∀ ri, sg.recur = some ri → (∀ env : Env, Cursors.EvalEq env sg.finish.cur ri.solved) ∧
      (∀ x ∈ ri.solved.freeVars, x ∈ sg.params ∨ x = rvDatabase ∨ x ∈ R g) ∧
      pbarOK ri.pbar sg.finish.ports = true)

/-- The operand obligation of a call at budget `n`: the callee's operands, in its static
context. -/
def CallOK (N : PLayout) (dc lw : Nat) (P : VarEnv) (vgs : List VGadget) :
    Nat → VContext → String → List IdxExpr → IdxExpr → Prop
  | 0 => fun _ _ _ _ ↦ True
  | n + 1 => fun vctx g args δ ↦ ∀ vg, vgs.find? (fun h ↦ h.name == g) = some vg →
      LeavesOK N dc lw (CallOK N dc lw P vgs n) (staticCtx P vctx vg args δ) vg.body

/-- After a self-call only barriers are left over the callee's writes: at cursors that evaluate
as the ordinary call's, its final state is a weakening of the ordinary call's. -/
theorem rel_selfWeaken (E : Encoding M N dc lw k) {env : Env} {Γ : LState} {sg : GSum}
    {ri : RecInfo} {args : List IdxExpr} {δ : IdxExpr} {s : SState lw} {t : TState width}
    (hpb : pbarOK ri.pbar sg.finish.ports = true)
    (hrec : env.recAt (Γ.afterSelfCall sg ri args δ).cur.records =
      env.recAt (Γ.afterCall sg args δ).cur.records)
    (hlog : env.eval (Γ.afterSelfCall sg ri args δ).cur.logical =
      env.eval (Γ.afterCall sg args δ).cur.logical)
    (h : Rel E env (Γ.afterCall sg args δ) s t) : Rel E env (Γ.afterSelfCall sg ri args δ) s t := by
  obtain ⟨ω, R, hPo, hqt, hs⟩ := h.quantum
  refine ⟨⟨ω, R, ⟨hPo.lfam, hPo.data, ?_, ?_⟩, hqt, hs⟩, h.seam,
    holds_callWrites env s.records t.records Γ.recs _, ?_, h.mirror⟩
  · have h2 := pholds_append env dc k ω Γ.ports _ _ hPo.holds
    refine pholds_barriers env dc k ω Γ.ports ri.pbar _ _ (fun i hi ↦ ?_) h2
    rcases hi with hF | ⟨e, he, hh⟩
    · exact Or.inl hF
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
      exact Or.inr (pbar_pcovers hpb _ _ x hx i (PEntry.hides_covers env hh))
  · rw [hlog]; exact hPo.below
  · rw [hrec]
    have hf := h.fresh
    simp only [LState.afterCall] at hf
    exact fresh_append_intro env _ Γ.recs _ (by simp [callWrites, Fresh])
      (fresh_append env _ Γ.recs _ hf)

/-- **Self-calls are ordinary calls, weakened**: where a recursive gadget's summary is its
solved recurrence, a call of it at nonzero rank reserves exactly its footprint. -/
theorem selfCallsOK_of_callsOK (E : Encoding M N dc lw k) {R : String → List String} {P : VarEnv}
    {vgs : List VGadget} {qgs : List Gadget}
    {vcall : VCallAlgebra (Density lw)} {qcall : CallAlgebra (Fin (2 ^ width))}
    {callOK : VContext → String → List IdxExpr → IdxExpr → Prop}
    {qcallOK : Env → String → List IdxExpr → Prop} {fcallOK : Env → String → List IdxExpr → Prop}
    (hlaid : GadgetsLaid fams πm ck sums R vgs qgs)
    (hRg : ∀ g, ∀ x ∈ R g, reserved x = false ∧ x ≠ rvDatabase) {n : Nat}
    (hcalls : CallsOK E vcall qcall R P callOK qcallOK fcallOK (sums := sums) (fams := fams) n) :
    SelfCallsOK E vcall qcall R P callOK qcallOK fcallOK (sums := sums) (fams := fams) n := by
  intro g sg ri hfind hrec Γ args δ hlen hargs hδ hmir vctx env hA hvis hglob hbind hok hq hfan hF
    hC
  obtain ⟨K, hK⟩ := hcalls g sg hfind Γ args δ hlen hargs hδ hmir vctx env hA hvis hglob hbind
    hok hq hfan
    (fun _ h ↦ absurd h List.not_mem_nil) hC
  obtain ⟨_, _, _, _, _, _, _, hpar, _, _, hfv, _, hrc⟩ := hlaid g sg hfind
  have hvis' : Visible (R g) P vctx := hvis.mono fun x hx ↦ by simp [vbelow, vcalls, hx]
  obtain ⟨hcert, hsfv, hpb⟩ := hrc ri hrec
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
  have hrecs : env.recAt (Γ.afterSelfCall sg ri args δ).cur.records =
      env.recAt (Γ.afterCall sg args δ).cur.records := by
    simp only [LState.afterSelfCall, LState.afterCall, Cursors.plus, RecInfo.reservation,
      Cursors.inst, Env.recAt, Env.eval_add, hres]
    rw [← hcl _ (fun x hx ↦ hsfv x (by simp [Cursors.freeVars, hx])),
      ← hcl _ (fun x hx ↦ hFv x (by simp [Cursors.freeVars, hx])), hce.2.2.2]
  have hlogs : env.eval (Γ.afterSelfCall sg ri args δ).cur.logical =
      env.eval (Γ.afterCall sg args δ).cur.logical := by
    simp only [LState.afterSelfCall, LState.afterCall, Cursors.plus, RecInfo.reservation,
      Cursors.inst, Env.eval_add, hres]
    rw [← hcl _ (fun x hx ↦ hsfv x (by simp [Cursors.freeVars, hx])),
      ← hcl _ (fun x hx ↦ hFv x (by simp [Cursors.freeVars, hx])), hce.2.2.1]
  exact ⟨K, simKR_mono hK (fun _ _ h ↦ h) (fun _ _ h ↦ rel_selfWeaken E hpb hrecs hlogs h)⟩

/-- **The call algebras of the two semantics implement every summarised gadget** at every call
whose rank is below the budget. -/
theorem callsOK_fuel (hM : M.Laws) (hchecks : ∀ b, (M.checks b).length = ck b.1)
    (hR : 0 < πm.floor) (hk : 0 < k) (E : Encoding M N dc lw k) {R : String → List String}
    {P : VarEnv} {vgs : List VGadget} {qgs : List Gadget}
    (hlaid : GadgetsLaid fams πm ck sums R vgs qgs) (hclosed : VClosed R vgs)
    (hRg : ∀ g, ∀ x ∈ R g, reserved x = false ∧ x ≠ rvDatabase) :
    ∀ n, CallsOK E (vcallAlg (N := N) (dc := dc) (lw := lw) vgs n) (qcallAlg M qgs n) R P
      (CallOK N dc lw P vgs n) (QCallOK M qgs n) (FCallOK M (wireOf N dc lw k) qgs n)
      (sums := sums) (fams := fams) n := by
  intro n
  induction n with
  | zero =>
      intro g sg _ Γ args δ _ _ _ _ vctx env _ _ _ _ _ _ _ _ hC
      rw [Env.eval_add, Env.eval_lit] at hC
      omega
  | succ n ih =>
      intro g sg hfind Γ args δ hlen hargs hδ hmir vctx env hA hvis hglob _ hok hqok hfok _ hC
      obtain ⟨vg, qg, hvf, hqf, hparams, hform, ⟨qb, hlays, hconv⟩, hpar, hbinders, hnb, hfv, hdep,
        _⟩ := hlaid g sg hfind
      have hvis' : Visible (R g) P vctx := hvis.mono fun x hx ↦ by simp [vbelow, vcalls, hx]
      have hnb' : ∀ x ∈ vg.params, x ∉ vbelow R vg.body := fun x hx ↦ hnb x (hparams ▸ hx)
      have hlen' : vg.params.length = args.length := hparams ▸ hlen
      have hbase : ∀ x ∈ vg.params, x ∉ baseNames := fun x hx ↦ (hpar x (hparams ▸ hx)).1
      have hok' : LeavesOK N dc lw (CallOK N dc lw P vgs n)
          (staticCtx P vctx vg args δ) vg.body := hok vg hvf
      have hqb : QOK M (QCallOK M qgs n) (calleeEnv env sg.params args δ Γ.cur) qb :=
        qok_conv (qcallOK_respects M qgs n) hconv (hqok qg hqf _
          (enter_eq env qg fams sg.params args δ Γ.cur hform hlen (fun x hx ↦ (hpar x hx).1)))
      have hfb : FanOK M (wireOf N dc lw k) (FCallOK M (wireOf N dc lw k) qgs n)
          (calleeEnv env sg.params args δ Γ.cur) qb :=
        fanOK_conv M _ (fcallOK_respects M _ qgs n) hconv (hfok qg hqf _
          (enter_eq env qg fams sg.params args δ Γ.cur hform hlen (fun x hx ↦ (hpar x hx).1)))
      -- the callee body, simulated one budget lower
      have hAc := agrees_callee hA hglob vg args δ Γ.cur hargs hδ hlen' hbase
      rw [hparams] at hAc
      -- the callee's ceiling, in the callee's frame, is the call's rank
      have hceil : (calleeEnv env sg.params args δ Γ.cur).eval sg.ceiling ≤ n := by
        rw [callee_eval hA hvis' hglob (hRg g) sg.params args δ Γ.cur hlen
          (fun x hx ↦ (hpar x hx).1) (fun x hx ↦ (hpar x hx).2) sg.ceiling (fun x hx ↦ by
            simp only [GSum.ceiling, NExpr.freeVars, List.nil_append] at hx
            exact hdep x hx)]
        rw [Env.eval_add, Env.eval_lit] at hC
        show env.eval (sg.callRank args δ) ≤ n
        omega
      obtain ⟨Kc, hKc₀⟩ := lays_simK E (vcallAlg (N := N) (dc := dc) (lw := lw) vgs n)
        (qcallAlg M qgs n) R P (CallOK N dc lw P vgs n) (QCallOK M qgs n)
        (FCallOK M (wireOf N dc lw k) qgs n) hM hchecks hR hk ih
        (selfCallsOK_of_callsOK E hlaid hRg ih) (lays_addPorts (pfreeze_freeVars env Γ.ports)
          (lays_addRecs (freeze_freeVars env Γ.recs) hlays))
        _ _ hAc (static_visible R P vctx vg args δ hlen' hnb') (by simp [calleeEnv, hglob])
        hbinders hok' hqb hfb (fun _ h ↦ absurd h List.not_mem_nil) hceil
      have hKc := simK_conv E (qcallAlg_respects M qgs n) hKc₀ hconv
      -- the two call steps are the callee's
      have hv : vevalBody (vLeafL N dc lw) (vcallAlg (N := N) (dc := dc) (lw := lw) vgs (n + 1))
          vctx (.call g args δ) =
          vevalBody (vLeafL N dc lw) (vcallAlg (N := N) (dc := dc) (lw := lw) vgs n)
            (staticCtx P vctx vg args δ) vg.body := by
        funext s
        show vcallAlg (N := N) (dc := dc) (lw := lw) vgs (n + 1) vctx g args δ s = _
        simp only [vcallAlg, hvf, ite_eq_left hlen']
        rw [called_static R hclosed (List.mem_of_find?_eq_some hvf)
            (by rw [find_name hvf]; exact hvis') args δ hlen' n,
          veval_eq]
        rfl
      have hq : runBody M (qcallAlg M qgs (n + 1)) env (.call g (callActualsM fams args δ Γ.cur)) =
          runBody M (qcallAlg M qgs n) (calleeEnv env sg.params args δ Γ.cur) qg.gbody := by
        funext t
        show qcallAlg M qgs (n + 1) env g (callActualsM fams args δ Γ.cur) t = _
        simp only [qcallAlg, hqf,
          enter_eq env qg fams sg.params args δ Γ.cur hform hlen (fun x hx ↦ (hpar x hx).1)]
        rw [run_eq]
        rfl
      refine ⟨Kc, simKR_congr ⟨hKc.1, fun s t hr ↦ ?_⟩ hv hq⟩
      obtain ⟨S', hS', hsim⟩ := hKc.2 s t (rel_callee E hmir.symm hr)
      exact ⟨S', hS', simR_mono (fun s' t' hr' ↦ rel_afterCall E hA hvis' hglob (hRg g) hlen
        (fun x hx ↦ (hpar x hx).1) (fun x hx ↦ (hpar x hx).2) hfv hr.fresh hmir hr') hsim⟩

/-- **The layout theorem for whole runs, calls included**: at a budget above the rank ceiling
of the program. -/
theorem run_sound (hM : M.Laws) (hchecks : ∀ b, (M.checks b).length = ck b.1)
    (hR : 0 < πm.floor) (hk : 0 < k) (E : Encoding M N dc lw k) {R : String → List String}
    {P : VarEnv} {vgs : List VGadget} {qgs : List Gadget}
    (hlaid : GadgetsLaid fams πm ck sums R vgs qgs) (hclosed : VClosed R vgs)
    (hRg : ∀ g, ∀ x ∈ R g, reserved x = false ∧ x ≠ rvDatabase) {n : Nat}
    {C : IdxExpr} {Γ Γ' : LState} {v : VProg} {q : Prog} (h : Lays fams πm ck sums C [] Γ v q Γ')
    (vctx : VContext) (env : Env) (hA : Agrees fams vctx env) (hvis : Visible (vbelow R v) P vctx)
    (hglob : env.globals = P) (hbind : ∀ x ∈ vbinders v, x ∉ vbelow R v)
    (hok : LeavesOK N dc lw (CallOK N dc lw P vgs n) vctx v) (hq : QOK M (QCallOK M qgs n) env q)
    (hfan : FanOK M (wireOf N dc lw k) (FCallOK M (wireOf N dc lw k) qgs n) env q)
    (hC : env.eval C ≤ n) (s : SState lw) (t : TState width) (hr : Rel E env Γ s t) :
    ∃ S' T', veval (vLeafL N dc lw) vgs n vctx v s = .ok S' ∧ run M qgs n env q t = .ok T' ∧
      Sim E env Γ' S' T' := by
  rw [veval_eq, run_eq]
  exact layout_sound E _ _ R P _ _ _ hM hchecks hR hk
    (callsOK_fuel hM hchecks hR hk E hlaid hclosed hRg n)
    (selfCallsOK_of_callsOK E hlaid hRg (callsOK_fuel hM hchecks hR hk E hlaid hclosed hRg n)) h
      vctx env hA hvis hglob hbind hok
    hq hfan (fun _ h ↦ absurd h List.not_mem_nil) hC s t hr

end FormalRV.Compile.Passes.LayoutM

open FormalRV.Compile.Passes.LayoutM in
#verify_clean enter_eq
open FormalRV.Compile.Passes.LayoutM in
#verify_clean agrees_callee
open FormalRV.Compile.Passes.LayoutM in
#verify_clean rel_callee
open FormalRV.Compile.Passes.LayoutM in
#verify_clean rel_afterCall
open FormalRV.Compile.Passes.LayoutM in
#verify_clean selfCallsOK_of_callsOK
open FormalRV.Compile.Passes.LayoutM in
#verify_clean callsOK_fuel
open FormalRV.Compile.Passes.LayoutM in
#verify_clean run_sound
