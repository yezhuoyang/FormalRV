import FormalRV.Compile.Passes.Layout.LayoutMain
import FormalRV.Compile.Passes.Layout.LayoutConv

/-!
# L5 calls are sound

`LayoutSound.lays_simK` proves every rule but the call rule, whose simulation it takes as a
hypothesis on the call algebras (`CallsOK`).  This module discharges that hypothesis for the
algebras of the two semantics, `veval` and `run`, by induction on the call budget:

* the gadget layouts are summarised (`GadgetsLaid`): each callee body is laid out by the rules
  from zero cursors, its summary records the state it ends in, and its callees rank lower;
* a call enters the callee with the actuals `callActuals` (`enter_eq`): the callee's frame is
  the caller's cursors, its scalars the actuals;
* the VQEC callee, entered with the source's dynamic scope, runs as in the static context
  (`Select.called_static`), which agrees with the QEC callee environment (`agrees_callee`);
* the callee's final bindings, record and port, instantiated at the actuals, hold in the caller
  (`rel_afterCall`); older bindings are barred;
* the callee starts with no port bindings, and its logical-ancilla frame is the caller's cursor,
  so every block it prepares is fresh for the caller too;
* the model obligations of the printed program transfer to the rules' output (`qok_conv`).
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Layout

open Matrix Classical
open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Symbolic (ScalarEnv NExpr)
open FormalRV.Shor.Program.GateLang (GPred VarEnv ArrEnv)
open FormalRV.Compile.Passes.Select (TUnit Quart cczPorts cczRecords VProg VLeaf Operand VContext VGadget vLeaf veval vevalBody
  VCallAlgebra rvDatabase Visible vbinders vcalls vfv VClosed vbelow find_name staticCtx called_static
  static_visible get_append_key get_append_notKey)
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.Compile.AddressedPauliMatrix (Density)

/-! ## §1. The call algebras of the two semantics -/

section algebras

variable {d : Type*} [Fintype d] [DecidableEq d] (M : Model d) (qgs : List Gadget)

/-- The call algebra `run` uses at budget `n`. -/
noncomputable def qcallAlg : Nat → CallAlgebra d
  | 0 => fun _ name _ _ ↦ .error (.callFuel name)
  | n + 1 => fun caller name args s ↦
      match qgs.find? (fun g ↦ g.gname == name) with
      | none => .error (.missingGadget name)
      | some g => match enter caller g args with
        | none => .error (.callArity name)
        | some callee => run M qgs n callee g.gbody s

theorem run_eq (n : Nat) (env : Env) (p : Prog) :
    run M qgs n env p = runBody M (qcallAlg M qgs n) env p := by
  cases n <;> rfl

omit [Fintype d] [DecidableEq d] in
theorem enter_congr (env : Env) (g : Gadget) (args args' : List IdxExpr)
    (h : args.map env.eval = args'.map env.eval) : enter env g args = enter env g args' := by
  have hl : args.length = args'.length := by simpa using congrArg List.length h
  unfold enter
  simp only [hl, h]

/-- `run`'s call algebra reads its arguments only through their values. -/
theorem qcallAlg_respects : ∀ n, Conv.CallRespects (qcallAlg M qgs n)
  | 0 => fun _ _ _ _ _ ↦ rfl
  | n + 1 => fun env name args args' h ↦ by
      funext s
      simp only [qcallAlg, enter_congr env _ args args' h]

end algebras

variable {dc lw k : Nat}

/-- The call algebra `veval` uses at budget `n`. -/
noncomputable def vcallAlg (vgs : List VGadget) : Nat → VCallAlgebra (Density lw)
  | 0 => fun _ name _ _ _ ↦ .error (.callFuel name)
  | n + 1 => fun caller name args base s ↦
      match vgs.find? (fun g ↦ g.name == name) with
      | none => .error (.missingGadget name)
      | some g =>
          if g.params.length = args.length then
            veval (vLeaf dc lw k) vgs n (caller.called g args base) g.body s
          else .error (.callArity name g.params.length args.length)

theorem veval_eq (vgs : List VGadget) (n : Nat) (vctx : VContext) (v : VProg) :
    veval (vLeaf dc lw k) vgs n vctx v =
      vevalBody (vLeaf dc lw k) (vcallAlg (dc := dc) (lw := lw) (k := k) vgs n) vctx v := by
  cases n <;> rfl

/-! ## §2. Entering a callee -/

/-- The QEC environment a call enters: the source formals and the hidden bases bound to the
actuals, the frame offset by the caller's cursors. -/
def calleeEnv (env : Env) (params : List String) (args : List IdxExpr) (δ : IdxExpr)
    (c : Cursors) : Env :=
  { env with
    vars := params.zip (args.map env.eval) ++
      [(rvDatabase, env.eval δ), ("rv_ancillabase", env.eval c.phys),
        ("rv_logicalancillabase", env.eval c.logical), ("rv_synbase", env.eval c.syn),
        ("rv_recbase", env.eval c.records)]
    frame := { physical := env.frame.physical + env.eval c.phys
               logical := env.frame.logical + env.eval c.logical
               syndrome := env.frame.syndrome + env.eval c.syn
               record := env.frame.record + env.eval c.records } }

def isFamFormal : Formal → Bool
  | .fam _ _ _ => true
  | .idx _ => false

/-- The formals of a laid-out gadget: its source formals, the hidden bases, two families. -/
def GoodFormals (fs : List Formal) (params : List String) : Prop :=
  ∃ f₁ f₂, isFamFormal f₁ = true ∧ isFamFormal f₂ = true ∧
    fs = params.map Formal.idx ++ baseNames.map Formal.idx ++ [f₁, f₂]

theorem enter_unfold (env : Env) (g : Gadget) (args : List IdxExpr)
    (h : g.gformals.length = args.length) :
    enter env g args = some { env with
      vars := (g.gformals.zip (args.map env.eval)).filterMap scalarOf
      frame := { physical := env.frame.physical +
                   (((g.gformals.zip (args.map env.eval)).filterMap scalarOf).lookup
                     "rv_ancillabase").getD 0
                 logical := env.frame.logical +
                   (((g.gformals.zip (args.map env.eval)).filterMap scalarOf).lookup
                     "rv_logicalancillabase").getD 0
                 syndrome := env.frame.syndrome +
                   (((g.gformals.zip (args.map env.eval)).filterMap scalarOf).lookup
                     "rv_synbase").getD 0
                 record := env.frame.record +
                   (((g.gformals.zip (args.map env.eval)).filterMap scalarOf).lookup
                     "rv_recbase").getD 0 } } := by
  unfold enter
  rw [if_pos h]

theorem scalarOf_idx (name : String) (v : Nat) : scalarOf (.idx name, v) = some (name, v) := rfl

theorem filterMap_idx_zip :
    ∀ (params : List String) (vals : List Nat), params.length = vals.length →
      ((params.map Formal.idx).zip vals).filterMap scalarOf = params.zip vals
  | [], [], _ => rfl
  | p :: ps, v :: vs, h => by
      have ih := filterMap_idx_zip ps vs (by simpa using h)
      simp only [List.map_cons, List.zip_cons_cons, List.filterMap_cons, scalarOf_idx, ih]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem lookup_append_notKey {α β : Type*} [BEq α] [LawfulBEq α] (a : α) :
    ∀ (l r : List (α × β)), a ∉ l.map Prod.fst → (l ++ r).lookup a = r.lookup a
  | [], _, _ => rfl
  | (x, y) :: l, r, h => by
      simp only [List.map_cons, List.mem_cons, not_or] at h
      have hne : (a == x) = false := by simpa using h.1
      simp only [List.cons_append, List.lookup, hne]
      exact lookup_append_notKey a l r h.2

/-- **Entering a callee** with the call rule's actuals yields `calleeEnv`. -/
theorem enter_eq (env : Env) (qg : Gadget) (fam : String) (params : List String)
    (args : List IdxExpr) (δ : IdxExpr) (c : Cursors) (hf : GoodFormals qg.gformals params)
    (hlen : params.length = args.length) (hbase : ∀ x ∈ params, x ∉ baseNames) :
    enter env qg (callActuals fam args δ c) = some (calleeEnv env params args δ c) := by
  obtain ⟨f₁, f₂, h₁, h₂, hfs⟩ := hf
  have hlen' : qg.gformals.length = (callActuals fam args δ c).length := by
    simp [hfs, callActuals, baseNames, hlen]
  rw [enter_unfold env qg _ hlen']
  have hsc : (qg.gformals.zip ((callActuals fam args δ c).map env.eval)).filterMap scalarOf =
      params.zip (args.map env.eval) ++
        [(rvDatabase, env.eval δ), ("rv_ancillabase", env.eval c.phys),
          ("rv_logicalancillabase", env.eval c.logical), ("rv_synbase", env.eval c.syn),
          ("rv_recbase", env.eval c.records)] := by
    rw [hfs, callActuals, List.map_append, List.append_assoc, List.zip_append (by simp [hlen]),
      List.filterMap_append, filterMap_idx_zip params _ (by simp [hlen])]
    congr 1
    cases f₁ <;> cases f₂ <;> simp_all [isFamFormal, baseNames, scalarOf]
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

theorem reserved_bases : reserved "rv_ancillabase" = true ∧
    reserved "rv_logicalancillabase" = true ∧ reserved "rv_synbase" = true ∧
    reserved "rv_recbase" = true := by decide +kernel

/-- Past the hidden bases, a source name reads the rest of the scope. -/
theorem get_bases_other (x : String) (hx : reserved x = false) (hd : x ≠ rvDatabase)
    (r : VarEnv) (a b c d e : Nat) :
    ScalarEnv.get ([(rvDatabase, a), ("rv_ancillabase", b), ("rv_logicalancillabase", c),
      ("rv_synbase", d), ("rv_recbase", e)] ++ r) x = ScalarEnv.get r x := by
  obtain ⟨h1, h2, h3, h4⟩ := reserved_bases
  have n1 : "rv_ancillabase" ≠ x := fun h ↦ by rw [← h, h1] at hx; cases hx
  have n2 : "rv_logicalancillabase" ≠ x := fun h ↦ by rw [← h, h2] at hx; cases hx
  have n3 : "rv_synbase" ≠ x := fun h ↦ by rw [← h, h3] at hx; cases hx
  have n4 : "rv_recbase" ≠ x := fun h ↦ by rw [← h, h4] at hx; cases hx
  simp only [List.cons_append, List.nil_append, Symbolic.ScalarEnv.get_cons, if_neg (Ne.symm hd), if_neg n1,
    if_neg n2, if_neg n3, if_neg n4]

theorem get_zip_map (f : IdxExpr → Nat) (x : String) :
    ∀ (params : List String) (args : List IdxExpr) (r : VarEnv) (σr : List (String × IdxExpr)),
      params.length = args.length → x ∈ params →
        ∃ a, ScalarEnv.get (params.zip (args.map f) ++ r) x = f a ∧
          (params.zip args ++ σr).find? (fun p ↦ p.1 == x) = some (x, a)
  | [], _, _, _, _, h => by simp at h
  | p :: ps, a :: as, r, σr, hl, h => by
      by_cases hp : p = x
      · subst hp
        refine ⟨a, ?_, ?_⟩
        · simp
        · simp
      · have hx : x ∈ ps := by
          rcases List.mem_cons.mp h with h | h
          · exact absurd h.symm hp
          · exact h
        obtain ⟨a₁, h1, h2⟩ := get_zip_map f x ps as r σr (by simpa using hl) hx
        refine ⟨a₁, ?_, ?_⟩
        · simp only [List.map_cons, List.zip_cons_cons, List.cons_append, Symbolic.ScalarEnv.get_cons, if_neg hp]
          exact h1
        · have hb : (p == x) = false := by simpa using hp
          simp only [List.zip_cons_cons, List.cons_append, List.find?_cons, hb]
          exact h2
  | _ :: _, [], _, _, hl, _ => by simp at hl

theorem find_zip_none (x : String) :
    ∀ (params : List String) (args : List IdxExpr), x ∉ params →
      (params.zip args).find? (fun p ↦ p.1 == x) = none
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | p :: ps, a :: as, h => by
      simp only [List.mem_cons, not_or] at h
      have hb : (p == x) = false := by simpa using fun hq ↦ h.1 hq.symm
      simp only [List.zip_cons_cons, List.find?_cons, hb]
      exact find_zip_none x ps as h.2

section callee

variable {fam : String} {vctx : VContext} {env : Env} {G : List String} {P : VarEnv}
  (hA : Agrees fam vctx env) (hvis : Visible G P vctx) (hglob : env.globals = P)
  (hG : ∀ x ∈ G, reserved x = false ∧ x ≠ rvDatabase)

include hA hvis hG in
/-- A name of `G` reads the program's globals in the QEC environment too. -/
theorem qenv_global {x : String} (hx : x ∈ G) :
    ScalarEnv.get (env.vars ++ env.globals) x = ScalarEnv.get P x := by
  rw [hA.scalars x (hG x hx).1]
  simp only [VContext.scope, Symbolic.ScalarEnv.get_cons, if_neg (Ne.symm (hG x hx).2)]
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
    rw [hnone, if_pos rfl, Symbolic.ScalarEnv.get_cons, if_pos rfl]
  · rw [if_neg hxy, callee_get hA hvis hglob hG params args δ c hlen hbase hGp
      (he y hy (Ne.symm hxy))]
    cases hf : (callSubst params args δ).find? (fun p ↦ p.1 == y) with
    | none => rw [Symbolic.ScalarEnv.get_cons, if_neg hxy]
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
    Agrees fam (staticCtx P vctx vg args δ) (calleeEnv env vg.params args δ c) := by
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
    rw [Symbolic.ScalarEnv.get_cons, if_neg hne, List.append_assoc,
      get_append_key x _ _ P (by rw [hkeys]; exact hp), hmap]
  · have hnk : x ∉ (vg.params.zip (args.map env.eval)).map Prod.fst := by rw [hkeys]; exact hp
    rw [List.append_assoc, get_append_notKey _ _ _ hnk]
    by_cases hd : x = rvDatabase
    · subst hd
      simp only [List.cons_append, Symbolic.ScalarEnv.get_cons, if_true, hA.eval hδ]
    · have hnk' : x ∉ (vg.params.zip (args.map vctx.eval)).map Prod.fst := by
        rw [← hmap, hkeys]; exact hp
      rw [get_bases_other x hx hd, Symbolic.ScalarEnv.get_cons, if_neg (Ne.symm hd), get_append_notKey _ _ _ hnk']

end callee

/-! ## §4. The caller's state after a call -/

/-- What an instantiated binding needs: the same slot and bands in both environments. -/
def InstOK (env env₁ : Env) (σ : List (String × IdxExpr)) (cr : IdxExpr) : Entry → Prop
  | .bound s b => env.eval (s.idx.subst σ) = env₁.eval s.idx ∧
      env.recAt (.add cr (b.lo.subst σ)) = env₁.recAt b.lo ∧
      env.recAt (.add cr (b.hi.subst σ)) = env₁.recAt b.hi
  | .barrier _ => True
  | .family s x lo hi b =>
      (σ.any (fun p ↦ p.1 == x || (p.2.freeVars []).contains x) ||
        (cr.freeVars []).contains x) = false →
      env.eval (lo.subst σ) = env₁.eval lo ∧ env.eval (hi.subst σ) = env₁.eval hi ∧
      ∀ n, (env.bind x n).eval (s.idx.subst σ) = (env₁.bind x n).eval s.idx ∧
        (env.bind x n).recAt (.add cr (b.lo.subst σ)) = (env₁.bind x n).recAt b.lo ∧
        (env.bind x n).recAt (.add cr (b.hi.subst σ)) = (env₁.bind x n).recAt b.hi
  | .frozen _ _ => True

theorem holds_inst {env env₁ : Env} (σ : List (String × IdxExpr)) (cr : IdxExpr)
    (src : FormalRV.QParamPPM.CReg → Nat → Bool) (tgt : Nat → Bool) :
    ∀ (recs : List Entry) (H : FormalRV.QParamPPM.CReg → Nat → Prop),
      (∀ e ∈ recs, InstOK env env₁ σ cr e) → Holds env₁ src tgt H recs →
        Holds env src tgt H (recs.map (Entry.inst σ cr))
  | [], _, _, _ => trivial
  | .bound s b :: rest, H, hok, ⟨h1, h2⟩ => by
      obtain ⟨e1, e2, e3⟩ := hok _ (List.mem_cons_self ..)
      have hh : (Entry.inst σ cr (.bound s b)).hides env = (Entry.bound s b).hides env₁ := by
        funext r i
        simp only [Entry.inst, Entry.hides, e1]
      refine ⟨?_, ?_⟩
      · show ¬ H s.reg (env.eval (s.idx.subst σ)) → _
        rw [e1, e2, e3]
        exact h1
      · rw [hh]
        exact holds_inst σ cr src tgt rest _ (fun e he ↦ hok e (List.mem_cons_of_mem _ he)) h2
  | .barrier s :: rest, H, hok, ⟨_, h2⟩ =>
      ⟨trivial, holds_inst σ cr src tgt rest _ (fun e he ↦ hok e (List.mem_cons_of_mem _ he)) h2⟩
  | .family s x lo hi b :: rest, H, hok, ⟨h1, h2⟩ => by
      have hok1 := hok _ (List.mem_cons_self ..)
      have hrest := fun e he ↦ hok e (List.mem_cons_of_mem _ he)
      simp only [List.map_cons]
      cases hc : (σ.any (fun p ↦ p.1 == x || (p.2.freeVars []).contains x) ||
          (cr.freeVars []).contains x) with
      | true =>
          simp only [Entry.inst, hc, ↓reduceIte]
          refine ⟨trivial, holds_inst σ cr src tgt rest _ hrest
            (holds_weaken env₁ src tgt rest _ _ (fun r i hri ↦ ?_) h2)⟩
          rcases hri with hH | hh
          · exact Or.inl hH
          · exact Or.inr (hides_covers env₁ hh)
      | false =>
          simp only [Entry.inst, hc, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨elo, ehi, ein⟩ := hok1 hc
          have e1 : ∀ n, (env.bind x n).eval (s.idx.subst σ) = (env₁.bind x n).eval s.idx :=
            fun n ↦ (ein n).1
          have hh : (Entry.family ⟨s.idx.subst σ, s.reg⟩ x (lo.subst σ) (hi.subst σ)
              ⟨.add cr (b.lo.subst σ), .add cr (b.hi.subst σ)⟩).hides env =
              (Entry.family s x lo hi b).hides env₁ := by
            funext r i
            simp only [Entry.hides, elo, ehi, e1]
          refine ⟨?_, ?_⟩
          · intro n a b' hn
            simp only at a b' hn ⊢
            rw [elo] at a
            rw [ehi] at b'
            rw [(ein n).1] at hn ⊢
            rw [(ein n).2.1, (ein n).2.2]
            exact h1 n a b' hn
          · rw [hh]
            exact holds_inst σ cr src tgt rest _ hrest h2
  | .frozen r cells :: rest, H, hok, ⟨h1, h2⟩ =>
      ⟨h1, holds_inst σ cr src tgt rest _ (fun e he ↦ hok e (List.mem_cons_of_mem _ he)) h2⟩

/-- What an instantiated entry hides covers what the callee's entry hid. -/
theorem hides_inst_sub {env env₁ : Env} {σ : List (String × IdxExpr)} {cr : IdxExpr} {e : Entry}
    (hok : InstOK env env₁ σ cr e) {r : FormalRV.QParamPPM.CReg} {i : Nat}
    (h : e.hides env₁ r i) : (e.inst σ cr).hides env r i := by
  cases e with
  | bound s b =>
      obtain ⟨e1, -, -⟩ := hok
      simp only [Entry.inst, Entry.hides] at h ⊢
      rw [e1]; exact h
  | barrier s => exact h
  | frozen _ _ => exact h
  | family s x lo hi b =>
      cases hc : (σ.any (fun p ↦ p.1 == x || (p.2.freeVars []).contains x) ||
          (cr.freeVars []).contains x) with
      | true =>
          simp only [Entry.inst, hc, ↓reduceIte]
          exact hides_covers env₁ h
      | false =>
          simp only [Entry.inst, hc, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨elo, ehi, ein⟩ := hok hc
          have e1 : ∀ n, (env.bind x n).eval (s.idx.subst σ) = (env₁.bind x n).eval s.idx :=
            fun n ↦ (ein n).1
          simp only [Entry.hides, elo, ehi, e1]
          exact h

theorem fresh_inst {env env₁ : Env} (σ : List (String × IdxExpr)) (cr : IdxExpr) (c : Nat) :
    ∀ recs : List Entry, (∀ e ∈ recs, InstOK env env₁ σ cr e) → Fresh env₁ c recs →
      Fresh env c (recs.map (Entry.inst σ cr))
  | [], _, _ => trivial
  | .bound s b :: rest, hok, ⟨h1, h2⟩ => by
      obtain ⟨_, _, e3⟩ := hok _ (List.mem_cons_self ..)
      exact ⟨by rw [e3]; exact h1,
        fresh_inst σ cr c rest (fun e he ↦ hok e (List.mem_cons_of_mem _ he)) h2⟩
  | .barrier _ :: rest, hok, h =>
      fresh_inst σ cr c rest (fun e he ↦ hok e (List.mem_cons_of_mem _ he)) h
  | .family s x lo hi b :: rest, hok, ⟨h1, h2⟩ => by
      have hok1 := hok _ (List.mem_cons_self ..)
      have hrest := fresh_inst σ cr c rest (fun e he ↦ hok e (List.mem_cons_of_mem _ he)) h2
      simp only [List.map_cons]
      cases hc : (σ.any (fun p ↦ p.1 == x || (p.2.freeVars []).contains x) ||
          (cr.freeVars []).contains x) with
      | true =>
          simp only [Entry.inst, hc, ↓reduceIte]
          exact hrest
      | false =>
          simp only [Entry.inst, hc, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨elo, ehi, ein⟩ := hok1 hc
          refine ⟨fun n a b' ↦ ?_, hrest⟩
          rw [elo] at a
          rw [ehi] at b'
          rw [(ein n).2.2]
          exact h1 n a b'
  | .frozen _ _ :: rest, hok, ⟨h1, h2⟩ =>
      ⟨h1, fresh_inst σ cr c rest (fun e he ↦ hok e (List.mem_cons_of_mem _ he)) h2⟩

theorem holds_all (env : Env) (src : FormalRV.QParamPPM.CReg → Nat → Bool) (tgt : Nat → Bool) :
    ∀ (recs : List Entry) (H : FormalRV.QParamPPM.CReg → Nat → Prop), (∀ r i, H r i) →
      Holds env src tgt H recs
  | [], _, _ => trivial
  | .bound _ _ :: rest, _, hH =>
      ⟨fun hn ↦ absurd (hH _ _) hn, holds_all env src tgt rest _ (fun r i ↦ Or.inl (hH r i))⟩
  | .barrier _ :: rest, _, hH =>
      ⟨trivial, holds_all env src tgt rest _ (fun r i ↦ Or.inl (hH r i))⟩
  | .family _ _ _ _ _ :: rest, _, hH =>
      ⟨fun _ _ _ hn ↦ absurd (hH _ _) hn,
        holds_all env src tgt rest _ (fun r i ↦ Or.inl (hH r i))⟩
  | .frozen _ _ :: rest, _, hH =>
      ⟨fun _ _ hn ↦ absurd (hH _ _) hn,
        holds_all env src tgt rest _ (fun r i ↦ Or.inl (hH r i))⟩

/-- Past the call barriers, every older binding is hidden. -/
theorem holds_callWrites (env : Env) (src : FormalRV.QParamPPM.CReg → Nat → Bool)
    (tgt : Nat → Bool) (rest : List Entry) (H : FormalRV.QParamPPM.CReg → Nat → Prop) :
    Holds env src tgt H (callWrites.map .barrier ++ rest) := by
  refine ⟨trivial, trivial, holds_all env src tgt rest _ (fun r i ↦ ?_)⟩
  cases r with
  | c => exact Or.inl (Or.inr ⟨rfl, env.bind "*" i, (Env.eval_bind_self env "*" i).symm⟩)
  | m => exact Or.inr ⟨rfl, env.bind "*" i, (Env.eval_bind_self env "*" i).symm⟩

/-! ## §4b. Port bindings after a call -/

/-- What an instantiated port binding needs: the same slot and block in both environments. -/
def PInstOK (env env₁ : Env) (σ : List (String × IdxExpr)) (lab : IdxExpr) : PEntry → Prop
  | .bound s p => env.eval (s.subst σ) = env₁.eval s ∧
      env.frame.logical + env.eval (.add lab (p.subst σ)) = env₁.frame.logical + env₁.eval p
  | .barrier _ => True
  | .frozen _ _ => True
  | .mask s => env.eval (s.subst σ) = env₁.eval s

theorem pholds_inst {env env₁ : Env} (σ : List (String × IdxExpr)) (lab : IdxExpr) (dc k : Nat)
    (ω : WireView.Wiring lw lw) :
    ∀ (ports : List PEntry) (H : Nat → Prop), (∀ e ∈ ports, PInstOK env env₁ σ lab e) →
      PHolds env₁ dc k ω H ports → PHolds env dc k ω H (ports.map (PEntry.inst σ lab))
  | [], _, _, _ => trivial
  | .bound s pa :: rest, H, hok, ⟨h1, h2⟩ => by
      obtain ⟨e1, e2⟩ := hok _ (List.mem_cons_self ..)
      have hh : (PEntry.inst σ lab (.bound s pa)).hides env = (PEntry.bound s pa).hides env₁ := by
        funext i
        simp only [PEntry.inst, PEntry.hides, e1]
      refine ⟨?_, ?_⟩
      · show ¬ H (env.eval (s.subst σ)) → ∃ (he : ancWire dc k (env.frame.logical +
          env.eval (.add lab (pa.subst σ))) 0 < lw) (hw : dc + env.eval (s.subst σ) < lw), _
        rw [e1, e2]
        exact h1
      · rw [hh]
        exact pholds_inst σ lab dc k ω rest _ (fun e he ↦ hok e (List.mem_cons_of_mem _ he)) h2
  | .barrier s :: rest, H, hok, ⟨_, h2⟩ =>
      ⟨trivial, pholds_inst σ lab dc k ω rest _ (fun e he ↦ hok e (List.mem_cons_of_mem _ he)) h2⟩
  | .frozen s b :: rest, H, hok, ⟨h1, h2⟩ =>
      ⟨h1, pholds_inst σ lab dc k ω rest _ (fun e he ↦ hok e (List.mem_cons_of_mem _ he)) h2⟩
  | .mask s :: rest, H, hok, ⟨_, h2⟩ => by
      have e1 : env.eval (s.subst σ) = env₁.eval s := hok _ (List.mem_cons_self ..)
      have hh : (PEntry.inst σ lab (.mask s)).hides env = (PEntry.mask s).hides env₁ := by
        funext i
        simp only [PEntry.inst, PEntry.hides, e1]
      refine ⟨trivial, ?_⟩
      rw [hh]
      exact pholds_inst σ lab dc k ω rest _ (fun e he ↦ hok e (List.mem_cons_of_mem _ he)) h2

/-- An instantiated port entry hides in the caller what it hid in the callee. -/
theorem phides_inst {env env₁ : Env} {σ : List (String × IdxExpr)} {lab : IdxExpr} {e : PEntry}
    (h : PInstOK env env₁ σ lab e) {i : Nat} (hh : e.hides env₁ i) : (e.inst σ lab).hides env i := by
  cases e with
  | bound s p => show i = env.eval (s.subst σ); rw [h.1]; exact hh
  | barrier s => exact hh
  | frozen s b => exact hh
  | mask s => show i = env.eval (s.subst σ); rw [h]; exact hh

/-- A port-binding list holds on any prefix. -/
theorem pholds_prefix (env : Env) (dc k : Nat) (ω : WireView.Wiring lw lw) (rest : List PEntry) :
    ∀ (pre : List PEntry) (H : Nat → Prop), PHolds env dc k ω H (pre ++ rest) →
      PHolds env dc k ω H pre
  | [], _, _ => trivial
  | _ :: pre, _, ⟨h1, h2⟩ => ⟨h1, pholds_prefix env dc k ω rest pre _ h2⟩

theorem pholds_append_intro (env : Env) (dc k : Nat) (ω : WireView.Wiring lw lw)
    (rest : List PEntry) :
    ∀ (pre : List PEntry) (H : Nat → Prop), PHolds env dc k ω H pre →
      PHolds env dc k ω (fun i ↦ H i ∨ ∃ e ∈ pre, e.hides env i) rest →
        PHolds env dc k ω H (pre ++ rest)
  | [], H, _, h => pholds_weaken env dc k ω rest _ H (fun i hi ↦ by
      rcases hi with hq | ⟨_, he, _⟩
      · exact hq
      · cases he) h
  | e :: pre, H, ⟨h1, h2⟩, h => ⟨h1, pholds_append_intro env dc k ω rest pre _ h2
      (pholds_weaken env dc k ω rest _ _ (fun i hi ↦ by
        rcases hi with hq | ⟨e₁, he₁, hh⟩
        · exact Or.inl (Or.inl hq)
        · rcases List.mem_cons.mp he₁ with rfl | he₁
          · exact Or.inl (Or.inr hh)
          · exact Or.inr ⟨e₁, he₁, hh⟩) h)⟩

theorem pholds_all (env : Env) (dc k : Nat) (ω : WireView.Wiring lw lw) :
    ∀ (ports : List PEntry) (H : Nat → Prop), (∀ i, H i) → PHolds env dc k ω H ports
  | [], _, _ => trivial
  | .bound _ _ :: rest, _, hH =>
      ⟨fun hn ↦ absurd (hH _) hn, pholds_all env dc k ω rest _ (fun i ↦ Or.inl (hH i))⟩
  | .barrier _ :: rest, _, hH =>
      ⟨trivial, pholds_all env dc k ω rest _ (fun i ↦ Or.inl (hH i))⟩
  | .frozen _ _ :: rest, _, hH =>
      ⟨fun hn ↦ absurd (hH _) hn, pholds_all env dc k ω rest _ (fun i ↦ Or.inl (hH i))⟩
  | .mask _ :: rest, _, hH =>
      ⟨trivial, pholds_all env dc k ω rest _ (fun i ↦ Or.inl (hH i))⟩

/-- Past the whole-port barrier, every older port binding is hidden. -/
theorem pholds_star (env : Env) (dc k : Nat) (ω : WireView.Wiring lw lw) (rest : List PEntry)
    (H : Nat → Prop) : PHolds env dc k ω H (.barrier (.var "*") :: rest) :=
  ⟨trivial, pholds_all env dc k ω rest _ (fun i ↦ Or.inr (fun n hn ↦ by cases hn))⟩

/-! ## §4c. The model obligations of a converted program -/

section qok

variable {width : Nat} {M : Model (Fin (2 ^ width))}

/-- A call obligation that reads its arguments only through their values. -/
def QCallRespects (qcallOK : Env → String → List IdxExpr → Prop) : Prop :=
  ∀ env name (args args' : List IdxExpr), args.map env.eval = args'.map env.eval →
    (qcallOK env name args ↔ qcallOK env name args')

theorem stmtOK_c (env : Env) (i : Stmt) : StmtOK M env (Conv.cStmt i) ↔ StmtOK M env i := by
  cases i with
  | frame t => simp only [Conv.cStmt, StmtOK, Conv.target_c]
  | condFrame sels t => simp only [Conv.cStmt, StmtOK, Conv.target_c]
  | mergeOp t m =>
      cases m <;> simp only [Conv.cStmt, StmtOK, Option.map_none, Option.map_some,
        Option.bind_none, Option.bind_some, Conv.cMerged, Env.mergedTarget, Conv.target_c]
  | magic kind c d =>
      cases d with
      | none => simp only [Conv.cStmt, Option.map_none, StmtOK]
      | some b => simp only [Conv.cStmt, Option.map_some, Conv.cBand, StmtOK, Conv.eval_ce]
  | prepState st b => simp only [Conv.cStmt, Conv.cBand, StmtOK, Conv.eval_ce]
  | alloc r b => simp only [Conv.cStmt, StmtOK]
  | prepPlus b => simp only [Conv.cStmt, StmtOK]
  | extract r x =>
      cases x with
      | none => simp only [Conv.cStmt, Option.map_none, StmtOK]
      | some x =>
          obtain ⟨eblk, edst, eblocks, eanc, eparents, efan⟩ := x
          cases efan <;> simp only [Conv.cStmt, Option.map_some, Conv.cExtract, StmtOK]
  | split x => cases x <;> simp only [Conv.cStmt, Option.map_none, Option.map_some, StmtOK]
  | decode r x => simp only [Conv.cStmt, StmtOK]
  | ppmRot r => simp only [Conv.cStmt, StmtOK, Conv.target_c]
  | measLogical f b =>
      have h := Conv.target_c env [f]
      simp only [Conv.cTarget, List.map_cons, List.map_nil] at h
      simp only [Conv.cStmt, StmtOK, h]
  | request _ | condMerge _ _ _ | mergeBatch _ | release | storeSrc _ _ _ | transversal _ _ =>
      simp only [Conv.cStmt, StmtOK]

theorem qok_c {qcallOK : Env → String → List IdxExpr → Prop} (hq : QCallRespects qcallOK) :
    ∀ (q : Prog) (env : Env), QOK M qcallOK env (Conv.cProg q) ↔ QOK M qcallOK env q
  | .skip, _ => Iff.rfl
  | .stmt i, env => stmtOK_c env i
  | .seq a b, env => by
      simp only [Conv.cProg, QOK, qok_c hq a env, qok_c hq b env]
  | .forRange v lo hi b, env => by
      simp only [Conv.cProg, QOK, Conv.eval_ce]
      exact forall_congr' fun j ↦ imp_congr_right fun _ ↦ qok_c hq b _
  | .call n args, env => by
      simp only [Conv.cProg, QOK]
      exact hq env n _ _ (by simp [List.map_map, Function.comp_def, Conv.eval_ce])
  | .guard sels b, env => by
      simp only [Conv.cProg, QOK, qok_c hq b env]

theorem qok_ofItems {qcallOK : Env → String → List IdxExpr → Prop} (env : Env) :
    ∀ xs : List Prog, QOK M qcallOK env (Conv.ofItems xs) ↔ ∀ x ∈ xs, QOK M qcallOK env x
  | [] => by simp [Conv.ofItems, QOK]
  | [x] => by simp [Conv.ofItems]
  | x :: y :: ys => by
      rw [show Conv.ofItems (x :: y :: ys) = .seq x (Conv.ofItems (y :: ys)) from rfl]
      simp only [QOK, qok_ofItems env (y :: ys), List.forall_mem_cons]

theorem qok_items {qcallOK : Env → String → List IdxExpr → Prop} :
    ∀ (q : Prog) (env : Env),
      QOK M qcallOK env (Conv.ofItems (Conv.items q)) ↔ QOK M qcallOK env q
  | .skip, env => by simp [Conv.items, Conv.ofItems, QOK]
  | .stmt i, env => by simp [Conv.items, Conv.ofItems]
  | .call n args, env => by simp [Conv.items, Conv.ofItems]
  | .seq a b, env => by
      rw [Conv.items, qok_ofItems, List.forall_mem_append, ← qok_ofItems, ← qok_ofItems,
        qok_items a env, qok_items b env]
      rfl
  | .forRange v lo hi b, env => by
      simp only [Conv.items, Conv.ofItems, QOK]
      exact forall_congr' fun j ↦ imp_congr_right fun _ ↦ qok_items b _
  | .guard sels b, env => by
      simp only [Conv.items, Conv.ofItems, QOK]
      exact qok_items b env

/-- **The printed program's model obligations are the rules' output's.** -/
theorem qok_conv {qcallOK : Env → String → List IdxExpr → Prop} (hq : QCallRespects qcallOK)
    {q q' : Prog} (hc : Conv.conv q q' = true) {env : Env}
    (h : QOK M qcallOK env q') : QOK M qcallOK env q := by
  have hn : Conv.normal q = Conv.normal q' := by simpa [Conv.conv] using hc
  rw [← qok_c hq q, ← qok_items]
  show QOK M qcallOK env (Conv.normal q)
  rw [hn]
  show QOK M qcallOK env (Conv.ofItems (Conv.items (Conv.cProg q')))
  rw [qok_items, qok_c hq]
  exact h

end qok

/-- The callee starts where the caller stands: its logical-ancilla frame at the caller's cursor,
over the caller's record and port bindings, frozen. -/
theorem rel_callee {width : Nat} {M : Model (Fin (2 ^ width))} {fam : String}
    (E : Encoding M fam dc lw k) {env : Env} {Γ : LState} {params : List String}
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

variable {width : Nat} {M : Model (Fin (2 ^ width))} {fam : String} {π : Protocol}
  {nchecks : Nat} {sums : String → Option GSum}

/-- **The caller's state after a call**: the callee's final bindings, instantiated at the
actuals, hold in the caller over the caller's own: the callee's run, laid out over the caller's
bindings frozen, kept each of them except where its own entries hide it. -/
theorem rel_afterCall (E : Encoding M fam dc lw k) {vctx : VContext} {env : Env}
    {G : List String} {P : VarEnv} (hA : Agrees fam vctx env) (hvis : Visible G P vctx)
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
theorem simK_conv (E : Encoding M fam dc lw k) {env : Env} {Γ Γ' : LState}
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
def GadgetsLaid (fam : String) (π : Protocol) (nchecks : Nat) (sums : String → Option GSum)
    (R : String → List String) (vgs : List VGadget) (qgs : List Gadget) : Prop :=
  ∀ g sg, sums g = some sg → ∃ vg qg, vgs.find? (fun h ↦ h.name == g) = some vg ∧
    qgs.find? (fun h ↦ h.gname == g) = some qg ∧ vg.params = sg.params ∧
    GoodFormals qg.gformals sg.params ∧
    (∃ q, Lays fam π nchecks sums sg.ceiling [] ⟨zeroCursors, [], [], 0, sg.finish.mirror⟩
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
def CallOK (dc lw k : Nat) (P : VarEnv) (vgs : List VGadget) :
    Nat → VContext → String → List IdxExpr → IdxExpr → Prop
  | 0 => fun _ _ _ _ ↦ True
  | n + 1 => fun vctx g args δ ↦ ∀ vg, vgs.find? (fun h ↦ h.name == g) = some vg →
      LeavesOK dc lw k (CallOK dc lw k P vgs n) (staticCtx P vctx vg args δ) vg.body

/-- The model obligation of a call at budget `n`: the callee body's, in the callee's
environment. -/
def QCallOK (M : Model (Fin (2 ^ width))) (qgs : List Gadget) :
    Nat → Env → String → List IdxExpr → Prop
  | 0 => fun _ _ _ ↦ True
  | n + 1 => fun env g args ↦ ∀ qg, qgs.find? (fun h ↦ h.gname == g) = some qg →
      ∀ callee, enter env qg args = some callee → QOK M (QCallOK M qgs n) callee qg.gbody

theorem qcallOK_respects (M : Model (Fin (2 ^ width))) (qgs : List Gadget) :
    ∀ n, QCallRespects (QCallOK M qgs n)
  | 0 => fun _ _ _ _ _ ↦ Iff.rfl
  | n + 1 => fun env g args args' h ↦ by
      simp only [QCallOK, enter_congr env _ args args' h]

/-- After a self-call only barriers are left over the callee's writes: at cursors that evaluate
as the ordinary call's, its final state is a weakening of the ordinary call's. -/
theorem rel_selfWeaken (E : Encoding M fam dc lw k) {env : Env} {Γ : LState} {sg : GSum}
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
theorem selfCallsOK_of_callsOK (E : Encoding M fam dc lw k) {R : String → List String} {P : VarEnv}
    {vgs : List VGadget} {qgs : List Gadget}
    {vcall : VCallAlgebra (Density lw)} {qcall : CallAlgebra (Fin (2 ^ width))}
    {callOK : VContext → String → List IdxExpr → IdxExpr → Prop}
    {qcallOK : Env → String → List IdxExpr → Prop}
    (hlaid : GadgetsLaid fam π nchecks sums R vgs qgs)
    (hRg : ∀ g, ∀ x ∈ R g, reserved x = false ∧ x ≠ rvDatabase) {n : Nat}
    (hcalls : CallsOK E vcall qcall R P callOK qcallOK (sums := sums) (fam := fam) n) :
    SelfCallsOK E vcall qcall R P callOK qcallOK (sums := sums) (fam := fam) n := by
  intro g sg ri hfind hrec Γ args δ hlen hargs hδ hmir vctx env hA hvis hglob hbind hok hq hF hC
  obtain ⟨K, hK⟩ := hcalls g sg hfind Γ args δ hlen hargs hδ hmir vctx env hA hvis hglob hbind
    hok hq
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
theorem callsOK_fuel (hM : M.Laws) (hchecks : ∀ b, (M.checks b).length = nchecks)
    (hR : 0 < π.rounds) (hk : 0 < k) (E : Encoding M fam dc lw k) {R : String → List String}
    {P : VarEnv} {vgs : List VGadget} {qgs : List Gadget}
    (hlaid : GadgetsLaid fam π nchecks sums R vgs qgs) (hclosed : VClosed R vgs)
    (hRg : ∀ g, ∀ x ∈ R g, reserved x = false ∧ x ≠ rvDatabase) :
    ∀ n, CallsOK E (vcallAlg (dc := dc) (lw := lw) (k := k) vgs n) (qcallAlg M qgs n) R P
      (CallOK dc lw k P vgs n) (QCallOK M qgs n) (sums := sums) (fam := fam) n := by
  intro n
  induction n with
  | zero =>
      intro g sg _ Γ args δ _ _ _ _ vctx env _ _ _ _ _ _ _ hC
      rw [Env.eval_add, Env.eval_lit] at hC
      omega
  | succ n ih =>
      intro g sg hfind Γ args δ hlen hargs hδ hmir vctx env hA hvis hglob _ hok hqok _ hC
      obtain ⟨vg, qg, hvf, hqf, hparams, hform, ⟨qb, hlays, hconv⟩, hpar, hbinders, hnb, hfv, hdep,
        _⟩ := hlaid g sg hfind
      have hvis' : Visible (R g) P vctx := hvis.mono fun x hx ↦ by simp [vbelow, vcalls, hx]
      have hnb' : ∀ x ∈ vg.params, x ∉ vbelow R vg.body := fun x hx ↦ hnb x (hparams ▸ hx)
      have hlen' : vg.params.length = args.length := hparams ▸ hlen
      have hbase : ∀ x ∈ vg.params, x ∉ baseNames := fun x hx ↦ (hpar x (hparams ▸ hx)).1
      have hok' : LeavesOK dc lw k (CallOK dc lw k P vgs n)
          (staticCtx P vctx vg args δ) vg.body := hok vg hvf
      have hqb : QOK M (QCallOK M qgs n) (calleeEnv env sg.params args δ Γ.cur) qb :=
        qok_conv (qcallOK_respects M qgs n) hconv (hqok qg hqf _
          (enter_eq env qg fam sg.params args δ Γ.cur hform hlen (fun x hx ↦ (hpar x hx).1)))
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
      obtain ⟨Kc, hKc₀⟩ := lays_simK E (vcallAlg (dc := dc) (lw := lw) (k := k) vgs n)
        (qcallAlg M qgs n) R P (CallOK dc lw k P vgs n) (QCallOK M qgs n) hM hchecks hR hk ih
        (selfCallsOK_of_callsOK E hlaid hRg ih) (lays_addPorts (pfreeze_freeVars env Γ.ports)
          (lays_addRecs (freeze_freeVars env Γ.recs) hlays))
        _ _ hAc (static_visible R P vctx vg args δ hlen' hnb') (by simp [calleeEnv, hglob])
        hbinders hok' hqb (fun _ h ↦ absurd h List.not_mem_nil) hceil
      have hKc := simK_conv E (qcallAlg_respects M qgs n) hKc₀ hconv
      -- the two call steps are the callee's
      have hv : vevalBody (vLeaf dc lw k) (vcallAlg (dc := dc) (lw := lw) (k := k) vgs (n + 1))
          vctx (.call g args δ) =
          vevalBody (vLeaf dc lw k) (vcallAlg (dc := dc) (lw := lw) (k := k) vgs n)
            (staticCtx P vctx vg args δ) vg.body := by
        funext s
        show vcallAlg (dc := dc) (lw := lw) (k := k) vgs (n + 1) vctx g args δ s = _
        simp only [vcallAlg, hvf, if_pos hlen']
        rw [called_static R hclosed (List.mem_of_find?_eq_some hvf)
            (by rw [find_name hvf]; exact hvis') args δ hlen' n,
          veval_eq]
        rfl
      have hq : runBody M (qcallAlg M qgs (n + 1)) env (.call g (callActuals fam args δ Γ.cur)) =
          runBody M (qcallAlg M qgs n) (calleeEnv env sg.params args δ Γ.cur) qg.gbody := by
        funext t
        show qcallAlg M qgs (n + 1) env g (callActuals fam args δ Γ.cur) t = _
        simp only [qcallAlg, hqf,
          enter_eq env qg fam sg.params args δ Γ.cur hform hlen (fun x hx ↦ (hpar x hx).1)]
        rw [run_eq]
        rfl
      refine ⟨Kc, simKR_congr ⟨hKc.1, fun s t hr ↦ ?_⟩ hv hq⟩
      obtain ⟨S', hS', hsim⟩ := hKc.2 s t (rel_callee E hmir.symm hr)
      exact ⟨S', hS', simR_mono (fun s' t' hr' ↦ rel_afterCall E hA hvis' hglob (hRg g) hlen
        (fun x hx ↦ (hpar x hx).1) (fun x hx ↦ (hpar x hx).2) hfv hr.fresh hmir hr') hsim⟩

/-- **The layout theorem for whole runs, calls included**: at a budget above the rank ceiling
of the program. -/
theorem run_sound (hM : M.Laws) (hchecks : ∀ b, (M.checks b).length = nchecks)
    (hR : 0 < π.rounds) (hk : 0 < k) (E : Encoding M fam dc lw k) {R : String → List String}
    {P : VarEnv} {vgs : List VGadget} {qgs : List Gadget}
    (hlaid : GadgetsLaid fam π nchecks sums R vgs qgs) (hclosed : VClosed R vgs)
    (hRg : ∀ g, ∀ x ∈ R g, reserved x = false ∧ x ≠ rvDatabase) {n : Nat}
    {C : IdxExpr} {Γ Γ' : LState} {v : VProg} {q : Prog} (h : Lays fam π nchecks sums C [] Γ v q Γ')
    (vctx : VContext) (env : Env) (hA : Agrees fam vctx env) (hvis : Visible (vbelow R v) P vctx)
    (hglob : env.globals = P) (hbind : ∀ x ∈ vbinders v, x ∉ vbelow R v)
    (hok : LeavesOK dc lw k (CallOK dc lw k P vgs n) vctx v) (hq : QOK M (QCallOK M qgs n) env q)
    (hC : env.eval C ≤ n) (s : SState lw) (t : TState width) (hr : Rel E env Γ s t) :
    ∃ S' T', veval (vLeaf dc lw k) vgs n vctx v s = .ok S' ∧ run M qgs n env q t = .ok T' ∧
      Sim E env Γ' S' T' := by
  rw [veval_eq, run_eq]
  exact layout_sound E _ _ R P _ _ hM hchecks hR hk
    (callsOK_fuel hM hchecks hR hk E hlaid hclosed hRg n)
    (selfCallsOK_of_callsOK E hlaid hRg (callsOK_fuel hM hchecks hR hk E hlaid hclosed hRg n)) h vctx env hA hvis hglob hbind hok
    hq (fun _ h ↦ absurd h List.not_mem_nil) hC s t hr

end FormalRV.Compile.Passes.Layout
