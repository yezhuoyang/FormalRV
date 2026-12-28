import FormalRV.Compile.Passes.Layout.LayoutMain
import FormalRV.Compile.Passes.Layout.LayoutConv

/-!
# L5 calls: the call algebras, the callee's names and the caller's state

What the call rule of L5 needs about the two semantics, `veval` and `run`, and the calling
convention; the call rule itself is proved over a family table (`LayoutCallM.callsOKs_fuel`,
`LayoutCallM.run_sound`):

* the call algebras of the two semantics (`qcallAlg`, `vcallAlg`, `run_eq`, `qcallAlg_respects`);
* a call enters the callee with the actuals `callActuals` (`enter_eq`): the callee's frame is
  the caller's cursors, its scalars the actuals; the callee's names (`callee_get`, `callee_eval`)
  and its agreement with the static context (`agrees_callee`);
* the callee's final bindings, record and port, instantiated at the actuals (`holds_inst`,
  `fresh_inst`, `pholds_inst`);
* the model obligations of the printed program transfer to the rules' output (`qok_conv`);
* the gadget layouts the summaries describe (`GadgetsLaid`) and the operand and model obligations
  of a call (`CallOK`, `QCallOK`).
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Layout

open FormalRV.Core
open Matrix Classical
open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Core.Symbolic (ScalarEnv NExpr)
open FormalRV.QParam.GateLang (GPred VarEnv ArrEnv)
open FormalRV.Compile.Passes.Select
  (TUnit Quart cczPorts cczRecords VProg VLeaf Operand VContext VGadget vLeaf veval vevalBody
  VCallAlgebra rvDatabase Visible vbinders vcalls vfv VClosed vbelow find_name staticCtx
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
  rw [ite_eq_left h]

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
  simp only [List.cons_append, List.nil_append, Symbolic.ScalarEnv.get_cons,
    ite_eq_right (Ne.symm hd), ite_eq_right n1, ite_eq_right n2, ite_eq_right n3, ite_eq_right n4]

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
        · simp only [List.map_cons, List.zip_cons_cons, List.cons_append, Symbolic.ScalarEnv.get_cons, ite_eq_right hp]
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
    (h : PInstOK env env₁ σ lab e) {i : Nat} (hh : e.hides env₁ i) :
    (e.inst σ lab).hides env i := by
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

variable {width : Nat} {M : Model (Fin (2 ^ width))} {fam : String} {π : Protocol}
  {nchecks : Nat} {sums : String → Option GSum}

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

end FormalRV.Compile.Passes.Layout
