import FormalRV.Descent.Passes.Ground.GroundSource

/-!
# A source call means its body with the parameters bound

The source elaborator inlines a call by substituting LITERAL arguments into the callee body
(`At.call_id`); the per-parameter semantics of a `.qppm` program binds the parameters in the
environment instead (`inst`).  The two agree when no gadget captures a global — no callee reads,
as a global, a name its caller binds as a formal (`NoCapture`) — and every call is a forward,
identity-placed call with the right arity: then

    elabAt env (c.substE (litSub β)) = elabAt (β ++ env) c        (`elab_subst`)

and a call executes exactly as its body at the bound environment (`GAt.call_iff`).  Both side
conditions are syntactic checks over the gadget library (`GadgetsOK`, `callOK`).  A library
closed over its formals meets `NoCapture` trivially; `Gidney2025.prog`, whose gadgets read
program parameters as globals, meets it with a table of transitive globals.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang FormalRV.QParam
open FormalRV.QParamSpecPPM.SourceExecution (At)

/-! ## Agreement on free variables -/

/-- Two environments agree on the names `xs`. -/
def Agrees (xs : List String) (e₁ e₂ : VarEnv) : Prop :=
  ∀ x ∈ xs, (GExpr.var x).eval e₁ [] = (GExpr.var x).eval e₂ []

theorem Agrees.append_left {xs ys : List String} {e₁ e₂ : VarEnv} (h : Agrees (xs ++ ys) e₁ e₂) :
    Agrees xs e₁ e₂ := fun x hx ↦ h x (List.mem_append_left _ hx)

theorem Agrees.append_right {xs ys : List String} {e₁ e₂ : VarEnv}
    (h : Agrees (xs ++ ys) e₁ e₂) : Agrees ys e₁ e₂ := fun x hx ↦ h x (List.mem_append_right _ hx)

theorem eval_agree (ae : ArrEnv) :
    ∀ (e : GExpr) (e₁ e₂ : VarEnv), Agrees (e.freeVars []) e₁ e₂ → e.eval e₁ ae = e.eval e₂ ae := by
  intro e
  induction e with
  | var s =>
      intro e₁ e₂ h
      have := h s (by simp [FormalRV.Symbolic.NExpr.freeVars])
      simpa [nexpr_eval] using this
  | lit n => intro _ _ _; rfl
  | add a b iha ihb =>
      intro e₁ e₂ h
      simp only [FormalRV.Symbolic.NExpr.freeVars] at h
      simp only [nexpr_eval, iha e₁ e₂ h.append_left, ihb e₁ e₂ h.append_right]
  | sub a b iha ihb =>
      intro e₁ e₂ h
      simp only [FormalRV.Symbolic.NExpr.freeVars] at h
      simp only [nexpr_eval, iha e₁ e₂ h.append_left, ihb e₁ e₂ h.append_right]
  | mul a b iha ihb =>
      intro e₁ e₂ h
      simp only [FormalRV.Symbolic.NExpr.freeVars] at h
      simp only [nexpr_eval, iha e₁ e₂ h.append_left, ihb e₁ e₂ h.append_right]
  | div a b iha ihb =>
      intro e₁ e₂ h
      simp only [FormalRV.Symbolic.NExpr.freeVars] at h
      simp only [nexpr_eval, iha e₁ e₂ h.append_left, ihb e₁ e₂ h.append_right]
  | pow a b iha ihb =>
      intro e₁ e₂ h
      simp only [FormalRV.Symbolic.NExpr.freeVars] at h
      simp only [nexpr_eval, iha e₁ e₂ h.append_left, ihb e₁ e₂ h.append_right]
  | mod a b iha ihb =>
      intro e₁ e₂ h
      simp only [FormalRV.Symbolic.NExpr.freeVars] at h
      simp only [nexpr_eval, iha e₁ e₂ h.append_left, ihb e₁ e₂ h.append_right]
  | idx n i ih =>
      intro e₁ e₂ h
      simp only [FormalRV.Symbolic.NExpr.freeVars] at h
      simp only [nexpr_eval, ih e₁ e₂ h]
  | ifLt x y a b ihx ihy iha ihb =>
      intro e₁ e₂ h
      simp only [FormalRV.Symbolic.NExpr.freeVars] at h
      simp only [nexpr_eval, ihx e₁ e₂ h.append_left.append_left.append_left,
        ihy e₁ e₂ h.append_left.append_left.append_right, iha e₁ e₂ h.append_left.append_right,
        ihb e₁ e₂ h.append_right]
  | tableMax n b ih =>
      intro e₁ e₂ h
      simp only [FormalRV.Symbolic.NExpr.freeVars] at h
      simp only [nexpr_eval, ih e₁ e₂ h]
  | recBand lo hi st ihlo ihhi ihst =>
      intro e₁ e₂ h
      simp only [FormalRV.Symbolic.NExpr.freeVars] at h
      simp only [nexpr_eval, ihlo e₁ e₂ h.append_left.append_left,
        ihhi e₁ e₂ h.append_left.append_right, ihst e₁ e₂ h.append_right]

theorem pred_agree (ae : ArrEnv) (p : GPred) (e₁ e₂ : VarEnv) (h : Agrees (p.freeVars []) e₁ e₂) :
    p.eval e₁ ae = p.eval e₂ ae := by
  cases p with
  | testBit c n =>
      simp only [GPred.freeVars] at h
      simp only [GPred.eval, eval_agree ae c e₁ e₂ h.append_left,
        eval_agree ae n e₁ e₂ h.append_right]
  | isZero e => simp only [GPred.freeVars] at h; simp only [GPred.eval, eval_agree ae e e₁ e₂ h]
  | nonzero e => simp only [GPred.freeVars] at h; simp only [GPred.eval, eval_agree ae e e₁ e₂ h]

/-! ## Literal substitution is binding -/

/-- A substitution by literals. -/
def litSub (β : List (String × Nat)) : List (String × GExpr) := β.map fun p ↦ (p.1, .lit p.2)

theorem find_litSub (β : List (String × Nat)) (s : String) :
    (litSub β).find? (fun p ↦ p.1 == s) =
      (β.find? (fun p ↦ p.1 == s)).map (fun p ↦ (p.1, GExpr.lit p.2)) := by
  simp only [litSub, List.find?_map]
  rfl

theorem litSub_filter (v : String) (β : List (String × Nat)) :
    (litSub β).filter (fun p ↦ p.1 != v) = litSub (β.filter (fun p ↦ p.1 != v)) := by
  simp only [litSub, List.filter_map]
  rfl

theorem get_append (β env : VarEnv) (s : String) :
    (GExpr.var s).eval (β ++ env) [] =
      match β.find? (fun p ↦ p.1 == s) with
      | some p => p.2
      | none => (GExpr.var s).eval env [] := by
  simp only [nexpr_eval, List.find?_append]
  cases β.find? (fun p ↦ p.1 == s) <;> rfl

theorem eval_var_any (e : VarEnv) (ae ae' : ArrEnv) (s : String) :
    (GExpr.var s).eval e ae = (GExpr.var s).eval e ae' := by simp [nexpr_eval]

/-- ★ Substituting literals is extending the environment. -/
theorem eval_subst_lit (β : List (String × Nat)) (env : VarEnv) (ae : ArrEnv) :
    ∀ e : GExpr, (e.subst (litSub β)).eval env ae = e.eval (β ++ env) ae := by
  intro e
  induction e with
  | var s =>
      simp only [FormalRV.Symbolic.NExpr.subst, find_litSub]
      rw [eval_var_any (β ++ env) ae [] s, get_append]
      cases β.find? (fun p ↦ p.1 == s) with
      | none => simp [nexpr_eval]
      | some p => simp [nexpr_eval]
  | lit n => rfl
  | add a b iha ihb => simp only [FormalRV.Symbolic.NExpr.subst, nexpr_eval, iha, ihb]
  | sub a b iha ihb => simp only [FormalRV.Symbolic.NExpr.subst, nexpr_eval, iha, ihb]
  | mul a b iha ihb => simp only [FormalRV.Symbolic.NExpr.subst, nexpr_eval, iha, ihb]
  | div a b iha ihb => simp only [FormalRV.Symbolic.NExpr.subst, nexpr_eval, iha, ihb]
  | pow a b iha ihb => simp only [FormalRV.Symbolic.NExpr.subst, nexpr_eval, iha, ihb]
  | mod a b iha ihb => simp only [FormalRV.Symbolic.NExpr.subst, nexpr_eval, iha, ihb]
  | idx n i ih => simp only [FormalRV.Symbolic.NExpr.subst, nexpr_eval, ih]
  | ifLt x y a b ihx ihy iha ihb =>
      simp only [FormalRV.Symbolic.NExpr.subst, nexpr_eval, ihx, ihy, iha, ihb]
  | tableMax n b ih => simp only [FormalRV.Symbolic.NExpr.subst, nexpr_eval, ih]
  | recBand lo hi st ihlo ihhi ihst =>
      simp only [FormalRV.Symbolic.NExpr.subst, nexpr_eval, ihlo, ihhi, ihst]

theorem pred_subst_lit (β : List (String × Nat)) (env : VarEnv) (ae : ArrEnv) (p : GPred) :
    (p.subst (litSub β)).eval env ae = p.eval (β ++ env) ae := by
  cases p <;> simp [GPred.subst, GPred.eval, eval_subst_lit]

theorem zip_litSub (env : VarEnv) (ae : ArrEnv) : ∀ (params : List String) (args : List GExpr),
    params.zip (args.map (fun e ↦ GExpr.lit (e.eval env ae))) =
      litSub (params.zip (args.map (fun e ↦ e.eval env ae)))
  | [], _ => rfl
  | _ :: _, [] => rfl
  | p :: ps, a :: as => by
      simp only [List.map_cons, List.zip_cons_cons, litSub, List.map_cons]
      congr 1
      exact zip_litSub env ae ps as

/-! ## Free variables of a source circuit -/

/-- The free scalar names of a source circuit (loop binders removed). -/
def fvC : Circ → List String
  | .skip => []
  | .X q => q.freeVars []
  | .H q => q.freeVars []
  | .CX a b => a.freeVars [] ++ b.freeVars []
  | .CCX a b c => a.freeVars [] ++ b.freeVars [] ++ c.freeVars []
  | .Rz q k => q.freeVars [] ++ k.freeVars []
  | .measure q k => q.freeVars [] ++ k.freeVars []
  | .cif c b => c.freeVars [] ++ fvC b
  | .ctrl c b => c.freeVars [] ++ fvC b
  | .embed c b => c.freeVars [] ++ fvC b
  | .prim _ args => args.flatMap (fun e ↦ e.freeVars [])
  | .call _ args m => args.flatMap (fun e ↦ e.freeVars []) ++ m.freeVars []
  | .ite p a b => p.freeVars [] ++ fvC a ++ fvC b
  | .seq a b => fvC a ++ fvC b
  | .forRange v lo hi b => lo.freeVars [] ++ hi.freeVars [] ++ (fvC b).filter (fun x ↦ x != v)
  | .forRangeH v lo hi b => lo.freeVars [] ++ hi.freeVars [] ++ (fvC b).filter (fun x ↦ x != v)
  | .forRangeDown v hi b => hi.freeVars [] ++ (fvC b).filter (fun x ↦ x != v)
  | .cifPar v n c q b =>
      n.freeVars [] ++ (c.freeVars [] ++ q.freeVars [] ++ fvC b).filter (fun x ↦ x != v)

/-- Every call is a forward, identity-placed call of a gadget of the library, at its arity. -/
def callOK (gs : GadgetEnv) : Circ → Bool
  | .call n args m =>
      match gs.find n with
      | some d => !isRev n && m.isId && d.params.length == args.length
      | none => false
  | .seq a b => callOK gs a && callOK gs b
  | .ite _ a b => callOK gs a && callOK gs b
  | .cif _ b => callOK gs b
  | .ctrl _ b => callOK gs b
  | .embed _ b => callOK gs b
  | .forRange _ _ _ b => callOK gs b
  | .forRangeH _ _ _ b => callOK gs b
  | .forRangeDown _ _ b => callOK gs b
  | .cifPar _ _ _ _ b => callOK gs b
  | _ => true

/-- The gadgets a source circuit calls directly. -/
def calleesC : Circ → List String
  | .call n _ _ => [n]
  | .seq a b => calleesC a ++ calleesC b
  | .ite _ a b => calleesC a ++ calleesC b
  | .cif _ b => calleesC b
  | .ctrl _ b => calleesC b
  | .embed _ b => calleesC b
  | .forRange _ _ _ b => calleesC b
  | .forRangeH _ _ _ b => calleesC b
  | .forRangeDown _ _ b => calleesC b
  | .cifPar _ _ _ _ b => calleesC b
  | _ => []

/-- ★ **No gadget captures a global.**  `S n` over-approximates the names gadget `n` reads without
binding them, in its own body and through its callees; none of these is a formal of a caller.
The source elaborator substitutes a caller's formals away before it elaborates a callee, while
`inst` binds them in the environment, so a callee's global of the same name as a caller's formal
would be read differently.  A library closed over its formals meets this with `S = fun _ ↦ []`. -/
def NoCapture (gs : GadgetEnv) (S : String → List String) : Prop :=
  ∀ n d, gs.find n = some d →
    (∀ x ∈ fvC d.body, x ∉ d.params → x ∈ S n) ∧
      (∀ m ∈ calleesC d.body, ∀ x ∈ S m, x ∈ S n ∧ x ∉ d.params)

/-- A library whose calls are `callOK` and whose gadgets capture no global. -/
def GadgetsOK (gs : GadgetEnv) : Prop :=
  (∀ n d, gs.find n = some d → callOK gs d.body = true) ∧ ∃ S, NoCapture gs S

/-! ## Free variables under literal substitution -/

theorem isId_eq {m : MapExpr} (h : m.isId = true) : m = MapExpr.idM := by
  cases m with
  | gen e =>
      cases e with
      | var s => simp only [MapExpr.isId, beq_iff_eq] at h; subst h; rfl
      | _ => simp [MapExpr.isId] at h
  | table es => simp [MapExpr.isId] at h

theorem find_none_iff (β : List (String × Nat)) (s : String) :
    β.find? (fun p ↦ p.1 == s) = none ↔ s ∉ β.map Prod.fst := by
  simp only [List.find?_eq_none, beq_iff_eq, List.mem_map, not_exists, not_and]

theorem fv_subst_lit (β : List (String × Nat)) :
    ∀ (e : GExpr) (x : String), x ∈ (e.subst (litSub β)).freeVars [] →
      x ∈ e.freeVars [] ∧ x ∉ β.map Prod.fst := by
  intro e
  induction e with
  | var s =>
      intro x hx
      simp only [FormalRV.Symbolic.NExpr.subst, find_litSub] at hx
      cases hf : β.find? (fun p ↦ p.1 == s) with
      | none =>
          simp only [hf, Option.map_none] at hx
          simp only [FormalRV.Symbolic.NExpr.freeVars, List.contains_nil, Bool.false_eq_true,
            if_false, List.mem_singleton] at hx ⊢
          subst hx
          exact ⟨rfl, (find_none_iff β x).mp hf⟩
      | some p => simp [hf, FormalRV.Symbolic.NExpr.freeVars] at hx
  | lit n =>
      intro x hx
      simp [FormalRV.Symbolic.NExpr.subst, FormalRV.Symbolic.NExpr.freeVars] at hx
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb | pow a b iha ihb
  | mod a b iha ihb =>
      intro x hx
      simp only [FormalRV.Symbolic.NExpr.subst, FormalRV.Symbolic.NExpr.freeVars,
        List.mem_append] at hx ⊢
      rcases hx with hx | hx
      · exact ⟨Or.inl (iha x hx).1, (iha x hx).2⟩
      · exact ⟨Or.inr (ihb x hx).1, (ihb x hx).2⟩
  | idx n i ih =>
      intro x hx
      simp only [FormalRV.Symbolic.NExpr.subst, FormalRV.Symbolic.NExpr.freeVars] at hx ⊢
      exact ih x hx
  | tableMax n b ih =>
      intro x hx
      simp only [FormalRV.Symbolic.NExpr.subst, FormalRV.Symbolic.NExpr.freeVars] at hx ⊢
      exact ih x hx
  | ifLt p q a b ihp ihq iha ihb =>
      intro x hx
      simp only [FormalRV.Symbolic.NExpr.subst, FormalRV.Symbolic.NExpr.freeVars,
        List.mem_append] at hx ⊢
      rcases hx with ((hx | hx) | hx) | hx
      · exact ⟨Or.inl (Or.inl (Or.inl (ihp x hx).1)), (ihp x hx).2⟩
      · exact ⟨Or.inl (Or.inl (Or.inr (ihq x hx).1)), (ihq x hx).2⟩
      · exact ⟨Or.inl (Or.inr (iha x hx).1), (iha x hx).2⟩
      · exact ⟨Or.inr (ihb x hx).1, (ihb x hx).2⟩
  | recBand lo hi st ihlo ihhi ihst =>
      intro x hx
      simp only [FormalRV.Symbolic.NExpr.subst, FormalRV.Symbolic.NExpr.freeVars,
        List.mem_append] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact ⟨Or.inl (Or.inl (ihlo x hx).1), (ihlo x hx).2⟩
      · exact ⟨Or.inl (Or.inr (ihhi x hx).1), (ihhi x hx).2⟩
      · exact ⟨Or.inr (ihst x hx).1, (ihst x hx).2⟩

theorem fvp_subst_lit (β : List (String × Nat)) (p : GPred) (x : String)
    (hx : x ∈ (p.subst (litSub β)).freeVars []) : x ∈ p.freeVars [] ∧ x ∉ β.map Prod.fst := by
  cases p with
  | testBit c n =>
      simp only [GPred.subst, GPred.freeVars, List.mem_append] at hx ⊢
      rcases hx with hx | hx
      · exact ⟨Or.inl (fv_subst_lit β c x hx).1, (fv_subst_lit β c x hx).2⟩
      · exact ⟨Or.inr (fv_subst_lit β n x hx).1, (fv_subst_lit β n x hx).2⟩
  | isZero e => simp only [GPred.subst, GPred.freeVars] at hx ⊢; exact fv_subst_lit β e x hx
  | nonzero e => simp only [GPred.subst, GPred.freeVars] at hx ⊢; exact fv_subst_lit β e x hx

theorem fvs_subst_lit (β : List (String × Nat)) (args : List GExpr) (x : String)
    (hx : x ∈ (args.map (fun e ↦ e.subst (litSub β))).flatMap (fun e ↦ e.freeVars [])) :
    x ∈ args.flatMap (fun e ↦ e.freeVars []) ∧ x ∉ β.map Prod.fst := by
  simp only [List.flatMap_map, List.mem_flatMap] at hx ⊢
  obtain ⟨e, he, hx⟩ := hx
  exact ⟨⟨e, he, (fv_subst_lit β e x hx).1⟩, (fv_subst_lit β e x hx).2⟩

theorem idM_subst (σ : List (String × GExpr)) : MapExpr.idM.subst σ = MapExpr.idM := by
  simp only [MapExpr.idM, MapExpr.subst, FormalRV.Symbolic.NExpr.subst]
  have : (σ.filter (fun p ↦ p.1 != idxVar)).find? (fun p ↦ p.1 == idxVar) = none := by
    rw [List.find?_eq_none]
    intro p hp
    simp only [List.mem_filter, bne_iff_ne, ne_eq] at hp
    simpa using hp.2
  rw [this]

theorem filter_mem (v : String) (β : List (String × Nat)) (x : String)
    (hm : x ∈ β.map Prod.fst) (hv : x ≠ v) : x ∈ (β.filter (fun p ↦ p.1 != v)).map Prod.fst := by
  simp only [List.mem_map, List.mem_filter, bne_iff_ne, ne_eq] at hm ⊢
  obtain ⟨p, hp, rfl⟩ := hm
  exact ⟨p, ⟨hp, hv⟩, rfl⟩

theorem fvC_subst_lit (gs : GadgetEnv) : ∀ (c : Circ) (β : List (String × Nat)) (x : String),
    callOK gs c = true → x ∈ fvC (c.substE (litSub β)) → x ∈ fvC c ∧ x ∉ β.map Prod.fst := by
  intro c
  induction c with
  | skip => intro β x _ hx; simp [Circ.substE, fvC] at hx
  | X q | H q => intro β x _ hx; simp only [Circ.substE, fvC] at hx ⊢; exact fv_subst_lit β q x hx
  | CX a b | Rz a b | measure a b =>
      intro β x _ hx
      simp only [Circ.substE, fvC, List.mem_append] at hx ⊢
      rcases hx with hx | hx
      · exact ⟨Or.inl (fv_subst_lit β a x hx).1, (fv_subst_lit β a x hx).2⟩
      · exact ⟨Or.inr (fv_subst_lit β b x hx).1, (fv_subst_lit β b x hx).2⟩
  | CCX a b c =>
      intro β x _ hx
      simp only [Circ.substE, fvC, List.mem_append] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact ⟨Or.inl (Or.inl (fv_subst_lit β a x hx).1), (fv_subst_lit β a x hx).2⟩
      · exact ⟨Or.inl (Or.inr (fv_subst_lit β b x hx).1), (fv_subst_lit β b x hx).2⟩
      · exact ⟨Or.inr (fv_subst_lit β c x hx).1, (fv_subst_lit β c x hx).2⟩
  | cif q b ih | ctrl q b ih | embed q b ih =>
      intro β x hc hx
      simp only [callOK] at hc
      simp only [Circ.substE, fvC, List.mem_append] at hx ⊢
      rcases hx with hx | hx
      · exact ⟨Or.inl (fv_subst_lit β q x hx).1, (fv_subst_lit β q x hx).2⟩
      · exact ⟨Or.inr (ih β x hc hx).1, (ih β x hc hx).2⟩
  | prim n args =>
      intro β x _ hx
      simp only [Circ.substE, fvC] at hx ⊢
      exact fvs_subst_lit β args x hx
  | call n args m =>
      intro β x hc hx
      simp only [callOK] at hc
      cases hd : gs.find n with
      | none => simp [hd] at hc
      | some d =>
        simp only [hd, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
        have hm := isId_eq hc.1.2
        subst hm
        simp only [Circ.substE, fvC, idM_subst, List.mem_append] at hx ⊢
        rcases hx with hx | hx
        · exact ⟨Or.inl (fvs_subst_lit β args x hx).1, (fvs_subst_lit β args x hx).2⟩
        · exact absurd hx (by
            simp [MapExpr.idM, MapExpr.freeVars, FormalRV.Symbolic.NExpr.freeVars])
  | ite p a b iha ihb =>
      intro β x hc hx
      simp only [callOK, Bool.and_eq_true] at hc
      simp only [Circ.substE, fvC, List.mem_append] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact ⟨Or.inl (Or.inl (fvp_subst_lit β p x hx).1), (fvp_subst_lit β p x hx).2⟩
      · exact ⟨Or.inl (Or.inr (iha β x hc.1 hx).1), (iha β x hc.1 hx).2⟩
      · exact ⟨Or.inr (ihb β x hc.2 hx).1, (ihb β x hc.2 hx).2⟩
  | seq a b iha ihb =>
      intro β x hc hx
      simp only [callOK, Bool.and_eq_true] at hc
      simp only [Circ.substE, fvC, List.mem_append] at hx ⊢
      rcases hx with hx | hx
      · exact ⟨Or.inl (iha β x hc.1 hx).1, (iha β x hc.1 hx).2⟩
      · exact ⟨Or.inr (ihb β x hc.2 hx).1, (ihb β x hc.2 hx).2⟩
  | forRange v lo hi b ih | forRangeH v lo hi b ih =>
      intro β x hc hx
      simp only [callOK] at hc
      simp only [Circ.substE, fvC, litSub_filter, List.mem_append, List.mem_filter,
        bne_iff_ne, ne_eq] at hx ⊢
      rcases hx with (hx | hx) | ⟨hx, hv⟩
      · exact ⟨Or.inl (Or.inl (fv_subst_lit β lo x hx).1), (fv_subst_lit β lo x hx).2⟩
      · exact ⟨Or.inl (Or.inr (fv_subst_lit β hi x hx).1), (fv_subst_lit β hi x hx).2⟩
      · obtain ⟨h1, h2⟩ := ih _ x hc hx
        refine ⟨Or.inr ⟨h1, hv⟩, fun hm ↦ h2 ?_⟩
        simp only [List.mem_map, List.mem_filter, bne_iff_ne, ne_eq] at hm ⊢
        obtain ⟨p, hp, rfl⟩ := hm
        exact ⟨p, ⟨hp, hv⟩, rfl⟩
  | forRangeDown v hi b ih =>
      intro β x hc hx
      simp only [callOK] at hc
      simp only [Circ.substE, fvC, litSub_filter, List.mem_append, List.mem_filter,
        bne_iff_ne, ne_eq] at hx ⊢
      rcases hx with hx | ⟨hx, hv⟩
      · exact ⟨Or.inl (fv_subst_lit β hi x hx).1, (fv_subst_lit β hi x hx).2⟩
      · obtain ⟨h1, h2⟩ := ih _ x hc hx
        refine ⟨Or.inr ⟨h1, hv⟩, fun hm ↦ h2 ?_⟩
        simp only [List.mem_map, List.mem_filter, bne_iff_ne, ne_eq] at hm ⊢
        obtain ⟨p, hp, rfl⟩ := hm
        exact ⟨p, ⟨hp, hv⟩, rfl⟩
  | cifPar v n c q b ih =>
      intro β x hc hx
      simp only [callOK] at hc
      simp only [Circ.substE, fvC, litSub_filter, List.mem_append, List.mem_filter,
        bne_iff_ne, ne_eq] at hx ⊢
      rcases hx with hx | ⟨(hx | hx) | hx, hv⟩
      · exact ⟨Or.inl (fv_subst_lit β n x hx).1, (fv_subst_lit β n x hx).2⟩
      · obtain ⟨h1, h2⟩ := fv_subst_lit _ c x hx
        exact ⟨Or.inr ⟨Or.inl (Or.inl h1), hv⟩, fun hm ↦ h2 (filter_mem v β x hm hv)⟩
      · obtain ⟨h1, h2⟩ := fvp_subst_lit _ q x hx
        exact ⟨Or.inr ⟨Or.inl (Or.inr h1), hv⟩, fun hm ↦ h2 (filter_mem v β x hm hv)⟩
      · obtain ⟨h1, h2⟩ := ih _ x hc hx
        exact ⟨Or.inr ⟨Or.inr h1, hv⟩, fun hm ↦ h2 (filter_mem v β x hm hv)⟩

theorem callOK_subst_lit (gs : GadgetEnv) : ∀ (c : Circ) (β : List (String × Nat)),
    callOK gs c = true → callOK gs (c.substE (litSub β)) = true := by
  intro c
  induction c with
  | call n args m =>
      intro β hc
      simp only [callOK] at hc ⊢
      cases hd : gs.find n with
      | none => simp [hd] at hc
      | some d =>
        simp only [hd, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
        have hm := isId_eq hc.1.2
        subst hm
        show callOK gs (Circ.call n (args.map _) (MapExpr.idM.subst _)) = true
        rw [idM_subst]
        simp only [callOK, hd, hc.1.1, List.length_map, hc.2]
        simp [MapExpr.idM, MapExpr.isId]
  | cif q b ih | ctrl q b ih | embed q b ih => intro β hc; simpa [Circ.substE, callOK] using ih β hc
  | ite p a b iha ihb =>
      intro β hc
      simp only [callOK, Bool.and_eq_true] at hc
      simp [Circ.substE, callOK, iha β hc.1, ihb β hc.2]
  | seq a b iha ihb =>
      intro β hc
      simp only [callOK, Bool.and_eq_true] at hc
      simp [Circ.substE, callOK, iha β hc.1, ihb β hc.2]
  | forRange v lo hi b ih | forRangeH v lo hi b ih | forRangeDown v hi b ih =>
      intro β hc
      simp only [Circ.substE, callOK, litSub_filter] at hc ⊢
      exact ih _ hc
  | cifPar v n c q b ih =>
      intro β hc
      simp only [Circ.substE, callOK, litSub_filter] at hc ⊢
      exact ih _ hc
  | _ => intro _ _; rfl

theorem calleesC_substE :
    ∀ (c : Circ) (σ : List (String × GExpr)), calleesC (c.substE σ) = calleesC c := by
  intro c
  induction c with
  | seq a b iha ihb => intro σ; simp [Circ.substE, calleesC, iha, ihb]
  | ite p a b iha ihb => intro σ; simp [Circ.substE, calleesC, iha, ihb]
  | cif q b ih | ctrl q b ih | embed q b ih => intro σ; simp [Circ.substE, calleesC, ih]
  | forRange v lo hi b ih | forRangeH v lo hi b ih | forRangeDown v hi b ih =>
      intro σ; simp [Circ.substE, calleesC, ih]
  | cifPar v n c q b ih => intro σ; simp [Circ.substE, calleesC, ih]
  | _ => intro σ; rfl

/-! ## Elaboration reads only the free variables and the callees' globals -/

theorem Agrees.cons {xs : List String} {e₁ e₂ : VarEnv} (v : String) (k : Nat)
    (h : Agrees (xs.filter (fun x ↦ x != v)) e₁ e₂) : Agrees xs ((v, k) :: e₁) ((v, k) :: e₂) := by
  intro x hx
  by_cases hxv : x = v
  · subst hxv; simp [nexpr_eval]
  · have := h x (by simp [hx, hxv])
    have hb : (v == x) = false := by simpa using Ne.symm hxv
    simpa [nexpr_eval, List.find?, hb] using this

theorem Agrees.of_all {xs : List String} {e₁ e₂ : VarEnv}
    (h : ∀ x, (GExpr.var x).eval e₁ [] = (GExpr.var x).eval e₂ []) : Agrees xs e₁ e₂ :=
  fun x _ ↦ h x

theorem Agrees.mono {xs ys : List String} {e₁ e₂ : VarEnv} (h : Agrees ys e₁ e₂)
    (hsub : ∀ x ∈ xs, x ∈ ys) : Agrees xs e₁ e₂ := fun x hx ↦ h x (hsub x hx)

theorem agrees_flatMap {args : List GExpr} {e₁ e₂ : VarEnv}
    (h : Agrees (args.flatMap (fun e ↦ e.freeVars [])) e₁ e₂) :
    ∀ e ∈ args, Agrees (e.freeVars []) e₁ e₂ :=
  fun e he x hx ↦ h x (List.mem_flatMap.mpr ⟨e, he, hx⟩)

theorem map_fst_zip_of_len {params : List String} {vals : List Nat}
    (h : params.length = vals.length) : (params.zip vals).map Prod.fst = params :=
  List.map_fst_zip (le_of_eq h)

/-- The names a circuit's elaboration reads: its free names, and the globals of its callees. -/
def readsC (S : String → List String) (c : Circ) : List String :=
  fvC c ++ (calleesC c).flatMap S

variable (S : String → List String)

/-- ★ **Elaboration reads only the free variables and the callees' globals.** -/
theorem elab_agree (gs : GadgetEnv) (ae : ArrEnv)
    (hok : ∀ n d, gs.find n = some d → callOK gs d.body = true) (hS : NoCapture gs S) :
    ∀ (f : Nat) (c : Circ) (e₁ e₂ : VarEnv), callOK gs c = true → Agrees (readsC S c) e₁ e₂ →
      elabAt gs ae f e₁ c = elabAt gs ae f e₂ c := by
  intro f
  induction f with
  | zero => intro c e₁ e₂ _ _; rfl
  | succ f ih =>
    intro c e₁ e₂ hc hr
    have h : Agrees (fvC c) e₁ e₂ := hr.append_left
    cases c with
    | skip => rfl
    | X q => simp only [fvC] at h; simp only [elab_X, eval_agree ae q e₁ e₂ h]
    | H q => simp only [fvC] at h; simp only [elab_H, eval_agree ae q e₁ e₂ h]
    | CX a b =>
        simp only [fvC] at h
        simp only [elab_CX, eval_agree ae a e₁ e₂ h.append_left,
          eval_agree ae b e₁ e₂ h.append_right]
    | CCX a b c =>
        simp only [fvC] at h
        simp only [elab_CCX, eval_agree ae a e₁ e₂ h.append_left.append_left,
          eval_agree ae b e₁ e₂ h.append_left.append_right, eval_agree ae c e₁ e₂ h.append_right]
    | Rz q k =>
        simp only [fvC] at h
        simp only [elab_Rz, eval_agree ae q e₁ e₂ h.append_left,
          eval_agree ae k e₁ e₂ h.append_right]
    | measure q k =>
        simp only [fvC] at h
        simp only [elab_measure, eval_agree ae q e₁ e₂ h.append_left,
          eval_agree ae k e₁ e₂ h.append_right]
    | prim n args =>
        simp only [fvC] at h
        rw [elab_prim, elab_prim]
        congr 1
        exact List.map_congr_left (fun e he ↦ by rw [eval_agree ae e e₁ e₂ (agrees_flatMap h e he)])
    | cif q b =>
        simp only [fvC] at h
        simp only [callOK] at hc
        rw [elab_cif, elab_cif, eval_agree ae q e₁ e₂ h.append_left, ih b e₁ e₂ hc (hr.mono (by
          intro x hx
          simp only [readsC, fvC, calleesC, List.mem_append, List.mem_flatMap] at hx ⊢
          tauto))]
    | ctrl q b =>
        simp only [fvC] at h
        simp only [callOK] at hc
        rw [elab_ctrl, elab_ctrl, eval_agree ae q e₁ e₂ h.append_left, ih b e₁ e₂ hc (hr.mono (by
          intro x hx
          simp only [readsC, fvC, calleesC, List.mem_append, List.mem_flatMap] at hx ⊢
          tauto))]
    | embed q b =>
        simp only [fvC] at h
        simp only [callOK] at hc
        rw [elab_embed, elab_embed, eval_agree ae q e₁ e₂ h.append_left,
          ih b e₁ e₂ hc (hr.mono (by
            intro x hx
            simp only [readsC, fvC, calleesC, List.mem_append, List.mem_flatMap] at hx ⊢
            tauto))]
    | ite p a b =>
        simp only [fvC] at h
        simp only [callOK, Bool.and_eq_true] at hc
        rw [elab_ite, elab_ite, pred_agree ae p e₁ e₂ h.append_left.append_left,
          ih a e₁ e₂ hc.1 (hr.mono (by
            intro x hx
            simp only [readsC, fvC, calleesC, List.mem_append, List.mem_flatMap] at hx ⊢
            aesop)),
          ih b e₁ e₂ hc.2 (hr.mono (by
            intro x hx
            simp only [readsC, fvC, calleesC, List.mem_append, List.mem_flatMap] at hx ⊢
            aesop))]
    | seq a b =>
        simp only [callOK, Bool.and_eq_true] at hc
        rw [elab_seq, elab_seq,
          ih a e₁ e₂ hc.1 (hr.mono (by
            intro x hx
            simp only [readsC, fvC, calleesC, List.mem_append, List.mem_flatMap] at hx ⊢
            aesop)),
          ih b e₁ e₂ hc.2 (hr.mono (by
            intro x hx
            simp only [readsC, fvC, calleesC, List.mem_append, List.mem_flatMap] at hx ⊢
            aesop))]
    | forRange v lo hi b =>
        simp only [fvC] at h
        simp only [callOK] at hc
        rw [elab_forRange, elab_forRange, eval_agree ae lo e₁ e₂ h.append_left.append_left,
          eval_agree ae hi e₁ e₂ h.append_left.append_right]
        congr 1
        funext k
        exact ih b _ _ hc (Agrees.cons v _ (hr.mono (by
          intro x hx
          simp only [readsC, fvC, calleesC, List.mem_append, List.mem_flatMap,
            List.mem_filter] at hx ⊢
          tauto)))
    | forRangeH v lo hi b =>
        simp only [fvC] at h
        simp only [callOK] at hc
        rw [elab_forRangeH, elab_forRangeH, eval_agree ae lo e₁ e₂ h.append_left.append_left,
          eval_agree ae hi e₁ e₂ h.append_left.append_right]
        congr 1
        funext k
        exact ih b _ _ hc (Agrees.cons v _ (hr.mono (by
          intro x hx
          simp only [readsC, fvC, calleesC, List.mem_append, List.mem_flatMap,
            List.mem_filter] at hx ⊢
          tauto)))
    | forRangeDown v hi b =>
        simp only [fvC] at h
        simp only [callOK] at hc
        rw [elab_forRangeDown, elab_forRangeDown, eval_agree ae hi e₁ e₂ h.append_left]
        congr 1
        funext k
        exact ih b _ _ hc (Agrees.cons v _ (hr.mono (by
          intro x hx
          simp only [readsC, fvC, calleesC, List.mem_append, List.mem_flatMap,
            List.mem_filter] at hx ⊢
          tauto)))
    | cifPar v n cc q b =>
        simp only [fvC] at h
        simp only [callOK] at hc
        rw [elab_cifPar, elab_cifPar, eval_agree ae n e₁ e₂ h.append_left]
        have hk : ∀ (k : Nat) (ys : List String),
            (∀ x ∈ ys, x ≠ v → x ∈ readsC S (.cifPar v n cc q b)) →
            Agrees ys ((v, k) :: e₁) ((v, k) :: e₂) := fun k ys hys ↦
          Agrees.cons v k (hr.mono (fun x hx ↦ by
            simp only [List.mem_filter, bne_iff_ne, ne_eq] at hx
            exact hys x hx.1 hx.2))
        have hqk : ∀ k : Nat, q.eval ((v, k) :: e₁) ae = q.eval ((v, k) :: e₂) ae := fun k ↦
          pred_agree ae q _ _ (hk k _ (fun x hx hv ↦ by
              simp only [readsC, fvC, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq]
              exact Or.inl (Or.inr ⟨Or.inl (Or.inr hx), hv⟩)))
        have hck : ∀ k : Nat, cc.eval ((v, k) :: e₁) ae = cc.eval ((v, k) :: e₂) ae := fun k ↦
          eval_agree ae cc _ _ (hk k _ (fun x hx hv ↦ by
              simp only [readsC, fvC, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq]
              exact Or.inl (Or.inr ⟨Or.inl (Or.inl hx), hv⟩)))
        have hbk : ∀ k : Nat, elabAt gs ae f ((v, k) :: e₁) b = elabAt gs ae f ((v, k) :: e₂) b :=
          fun k ↦ ih b _ _ hc (hk k _ (fun x hx hv ↦ by
              simp only [readsC, fvC, calleesC, List.mem_append, List.mem_filter, bne_iff_ne,
                ne_eq, List.mem_flatMap] at hx ⊢
              rcases hx with hx | hx
              · exact Or.inl (Or.inr ⟨Or.inr hx, hv⟩)
              · exact Or.inr hx))
        by_cases hkp : parKeeps v b = true
        · rw [if_pos hkp, if_pos hkp, ← parLeaf_elab_cons v 0 f e₁ b hkp,
            ← parLeaf_elab_cons v 0 f e₂ b hkp, hbk 0]
          simp only [hqk, hck]
        · rw [if_neg hkp, if_neg hkp]
          congr 1
          funext k
          rw [hqk k, hck k, hbk k]
    | call n args m =>
        simp only [callOK] at hc
        cases hd : gs.find n with
        | none => simp [hd] at hc
        | some d =>
          simp only [hd, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
          obtain ⟨⟨hr', hm⟩, har⟩ := hc
          simp only [fvC] at h
          rw [elab_call_idM (h := hd) (args := args) (hm := hm) (hr := hr'),
            elab_call_idM (h := hd) (args := args) (hm := hm) (hr := hr')]
          have hargs : args.map (fun e ↦ GExpr.lit (e.eval e₁ ae)) =
              args.map (fun e ↦ GExpr.lit (e.eval e₂ ae)) :=
            List.map_congr_left (fun e he ↦ by
              rw [eval_agree ae e e₁ e₂ (agrees_flatMap h.append_left e he)])
          rw [hargs, zip_litSub]
          obtain ⟨hglob, hcall⟩ := hS n d hd
          refine ih _ e₁ e₂ (callOK_subst_lit gs _ _ (hok n d hd)) (fun x hx ↦ ?_)
          have hxS : x ∈ S n := by
            simp only [readsC, List.mem_append, List.mem_flatMap, calleesC_substE] at hx
            rcases hx with hx | ⟨m', hm', hx⟩
            · obtain ⟨hx1, hx2⟩ := fvC_subst_lit gs _ _ x (hok n d hd) hx
              rw [map_fst_zip_of_len (by simpa using har)] at hx2
              exact hglob x hx1 hx2
            · exact (hcall m' hm' x hx).1
          exact hr x (by simp [readsC, calleesC, hxS])

theorem envs_agree_bind (v : String) (k : Nat) (env : VarEnv) (β : List (String × Nat))
    (x : String) :
    (GExpr.var x).eval (β.filter (fun p ↦ p.1 != v) ++ (v, k) :: env) [] =
      (GExpr.var x).eval ((v, k) :: (β ++ env)) [] := by
  simp only [nexpr_eval, List.find?_append, List.find?_cons]
  by_cases hxv : v = x
  · subst hxv
    have : (β.filter (fun p ↦ p.1 != v)).find? (fun p ↦ p.1 == v) = none := by
      rw [List.find?_eq_none]
      intro p hp
      simp only [List.mem_filter, bne_iff_ne, ne_eq] at hp
      simpa using hp.2
    simp [this]
  · have hb : (v == x) = false := by simpa using hxv
    simp only [hb]
    have : (β.filter (fun p ↦ p.1 != v)).find? (fun p ↦ p.1 == x) = β.find? (fun p ↦ p.1 == x) := by
      induction β with
      | nil => rfl
      | cons p t ih =>
        by_cases hp : p.1 = v
        · have : (p.1 != v) = false := by simpa using hp
          have hpx : (p.1 == x) = false := by rw [hp]; exact hb
          simp [List.filter, this, List.find?, hpx, ih]
        · have : (p.1 != v) = true := by simpa using hp
          simp only [List.filter, this, List.find?]
          cases p.1 == x <;> simp [ih]
    rw [this]

theorem filter_keys (v : String) (β : List (String × Nat)) (x : String)
    (h : x ∈ (β.filter (fun p ↦ p.1 != v)).map Prod.fst) : x ∈ β.map Prod.fst := by
  simp only [List.mem_map, List.mem_filter] at h ⊢
  obtain ⟨p, ⟨hp, _⟩, rfl⟩ := h
  exact ⟨p, hp, rfl⟩

/-- ★★ **Substituting literals, then elaborating, is elaborating with the parameters bound**, when
no callee reads, as a global, a name the substitution binds. -/
theorem elab_subst (gs : GadgetEnv) (ae : ArrEnv)
    (hok : ∀ n d, gs.find n = some d → callOK gs d.body = true) (hS : NoCapture gs S) :
    ∀ (f : Nat) (c : Circ) (β : List (String × Nat)) (env : VarEnv), depth c ≤ f →
      callOK gs c = true → (∀ m ∈ calleesC c, ∀ x ∈ S m, x ∉ β.map Prod.fst) →
      elabAt gs ae f env (c.substE (litSub β)) = elabAt gs ae f (β ++ env) c := by
  intro f
  induction f with
  | zero => intro c β env hd _; exact absurd hd (by have := depth_pos c; omega)
  | succ f ih =>
    intro c β env hd hc hβ
    cases c with
    | skip => rfl
    | X q => simp only [Circ.substE, elab_X, eval_subst_lit]
    | H q => simp only [Circ.substE, elab_H, eval_subst_lit]
    | CX a b => simp only [Circ.substE, elab_CX, eval_subst_lit]
    | CCX a b c => simp only [Circ.substE, elab_CCX, eval_subst_lit]
    | Rz q k => simp only [Circ.substE, elab_Rz, eval_subst_lit]
    | measure q k => simp only [Circ.substE, elab_measure, eval_subst_lit]
    | prim n args => simp only [Circ.substE, elab_prim, List.map_map, Function.comp_def,
        eval_subst_lit]
    | cif q b =>
        simp only [depth] at hd
        simp only [callOK] at hc
        rw [Circ.substE, elab_cif, elab_cif, eval_subst_lit,
          ih b β env (by omega) hc (fun m hm ↦ hβ m (by simpa [calleesC] using hm))]
    | ctrl q b =>
        simp only [depth] at hd
        simp only [callOK] at hc
        rw [Circ.substE, elab_ctrl, elab_ctrl, eval_subst_lit,
          ih b β env (by omega) hc (fun m hm ↦ hβ m (by simpa [calleesC] using hm))]
    | embed q b =>
        simp only [depth] at hd
        simp only [callOK] at hc
        rw [Circ.substE, elab_embed, elab_embed, eval_subst_lit,
          ih b β env (by omega) hc (fun m hm ↦ hβ m (by simpa [calleesC] using hm))]
    | ite p a b =>
        simp only [depth] at hd
        simp only [callOK, Bool.and_eq_true] at hc
        rw [Circ.substE, elab_ite, elab_ite, pred_subst_lit,
          ih a β env (by omega) hc.1 (fun m hm ↦ hβ m (by simp [calleesC, hm])),
          ih b β env (by omega) hc.2 (fun m hm ↦ hβ m (by simp [calleesC, hm]))]
    | seq a b =>
        simp only [depth] at hd
        simp only [callOK, Bool.and_eq_true] at hc
        rw [Circ.substE, elab_seq, elab_seq,
          ih a β env (by omega) hc.1 (fun m hm ↦ hβ m (by simp [calleesC, hm])),
          ih b β env (by omega) hc.2 (fun m hm ↦ hβ m (by simp [calleesC, hm]))]
    | forRange v lo hi b =>
        simp only [depth] at hd
        simp only [callOK] at hc
        rw [Circ.substE, litSub_filter, elab_forRange, elab_forRange, eval_subst_lit,
          eval_subst_lit]
        congr 1
        funext k
        rw [ih b _ _ (by omega) hc (fun m hm x hx hk ↦
          hβ m (by simpa [calleesC] using hm) x hx (filter_keys v β x hk))]
        exact elab_agree S gs ae hok hS f b _ _ hc (Agrees.of_all (envs_agree_bind v _ env β))
    | forRangeH v lo hi b =>
        simp only [depth] at hd
        simp only [callOK] at hc
        rw [Circ.substE, litSub_filter, elab_forRangeH, elab_forRangeH, eval_subst_lit,
          eval_subst_lit]
        congr 1
        funext k
        rw [ih b _ _ (by omega) hc (fun m hm x hx hk ↦
          hβ m (by simpa [calleesC] using hm) x hx (filter_keys v β x hk))]
        exact elab_agree S gs ae hok hS f b _ _ hc (Agrees.of_all (envs_agree_bind v _ env β))
    | forRangeDown v hi b =>
        simp only [depth] at hd
        simp only [callOK] at hc
        rw [Circ.substE, litSub_filter, elab_forRangeDown, elab_forRangeDown, eval_subst_lit]
        congr 1
        funext k
        rw [ih b _ _ (by omega) hc (fun m hm x hx hk ↦
          hβ m (by simpa [calleesC] using hm) x hx (filter_keys v β x hk))]
        exact elab_agree S gs ae hok hS f b _ _ hc (Agrees.of_all (envs_agree_bind v _ env β))
    | cifPar v n cc q b =>
        simp only [depth] at hd
        simp only [callOK] at hc
        have hag : ∀ (k : Nat) (xs : List String),
            Agrees xs (β.filter (fun p ↦ p.1 != v) ++ (v, k) :: env) ((v, k) :: (β ++ env)) :=
          fun k _ ↦ Agrees.of_all (envs_agree_bind v k env β)
        have hck : ∀ k : Nat, (cc.subst (litSub (β.filter (fun p ↦ p.1 != v)))).eval
            ((v, k) :: env) ae = cc.eval ((v, k) :: (β ++ env)) ae := fun k ↦ by
          rw [eval_subst_lit, eval_agree ae cc _ _ (hag k _)]
        have hqk : ∀ k : Nat, (q.subst (litSub (β.filter (fun p ↦ p.1 != v)))).eval
            ((v, k) :: env) ae = q.eval ((v, k) :: (β ++ env)) ae := fun k ↦ by
          rw [pred_subst_lit, pred_agree ae q _ _ (hag k _)]
        have hbk : ∀ k : Nat,
            elabAt gs ae f ((v, k) :: env) (b.substE (litSub (β.filter (fun p ↦ p.1 != v))))
              = elabAt gs ae f ((v, k) :: (β ++ env)) b := fun k ↦ by
          rw [ih b _ _ (by omega) hc (fun m hm x hx hk ↦
              hβ m (by simpa [calleesC] using hm) x hx (filter_keys v β x hk)),
            elab_agree S gs ae hok hS f b _ _ hc (hag k _)]
        have hkS : ∀ p ∈ litSub (β.filter (fun p ↦ p.1 != v)), p.1 ≠ v := by
          intro p hp
          simp only [litSub, List.mem_map, List.mem_filter, bne_iff_ne, ne_eq] at hp
          obtain ⟨p', ⟨_, hp'⟩, rfl⟩ := hp
          exact hp'
        have hvS : ∀ p ∈ litSub (β.filter (fun p ↦ p.1 != v)), v ∉ p.2.freeVars [] := by
          intro p hp
          simp only [litSub, List.mem_map] at hp
          obtain ⟨p', _, rfl⟩ := hp
          simp [FormalRV.Symbolic.NExpr.freeVars]
        have hkeq := parKeeps_substE v _ hkS hvS b
        rw [Circ.substE, litSub_filter, elab_cifPar, elab_cifPar, eval_subst_lit, hkeq]
        by_cases hkp : parKeeps v b = true
        · rw [if_pos hkp, if_pos hkp, ← parLeaf_elab_cons v 0 f env _ (hkeq.trans hkp), hbk 0,
            parLeaf_elab_cons v 0 f _ b hkp]
          simp only [hck, hqk]
        · rw [if_neg hkp, if_neg hkp]
          congr 1
          funext k
          rw [hqk k, hck k, hbk k]
    | call n args m =>
        have hc' := hc
        simp only [callOK] at hc
        cases hd' : gs.find n with
        | none => simp [hd'] at hc
        | some d =>
          simp only [hd', Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
          obtain ⟨⟨hr, hm⟩, har⟩ := hc
          have hm' := isId_eq hm
          subst hm'
          show elabAt gs ae (f + 1) env (.call n (args.map _) (MapExpr.idM.subst _)) = _
          rw [idM_subst, elab_call_idM (h := hd') (hm := hm) (hr := hr),
            elab_call_idM (h := hd') (args := args) (hm := hm) (hr := hr)]
          simp only [List.map_map, Function.comp_def, eval_subst_lit]
          rw [zip_litSub]
          obtain ⟨hglob, hcall⟩ := hS n d hd'
          refine elab_agree S gs ae hok hS f _ env (β ++ env)
            (callOK_subst_lit gs _ _ (hok n d hd'))
            (fun x hx ↦ ?_)
          have hxS : x ∈ S n := by
            simp only [readsC, List.mem_append, List.mem_flatMap, calleesC_substE] at hx
            rcases hx with hx | ⟨m', hm'', hx⟩
            · obtain ⟨hx1, hx2⟩ := fvC_subst_lit gs _ _ x (hok n d hd') hx
              rw [map_fst_zip_of_len (by simpa using har)] at hx2
              exact hglob x hx1 hx2
            · exact (hcall m' hm'' x hx).1
          have hxβ : x ∉ β.map Prod.fst := hβ n (by simp [calleesC]) x hxS
          rw [get_append, (find_none_iff β x).mpr hxβ]

/-! ## Source execution of a call -/

open FormalRV.QParamSpecPPM.SourceExecution (At)

theorem GAt.subst_iff (gs : GadgetEnv) (ae : ArrEnv) (dim : Nat)
    (hok : ∀ n d, gs.find n = some d → callOK gs d.body = true) (hS : NoCapture gs S)
    (c : Circ) (β : List (String × Nat)) (env : VarEnv) (off : Nat)
    (C : FormalRV.Framework.BaseCom dim)
    (hc : callOK gs c = true) (hβ : ∀ m ∈ calleesC c, ∀ x ∈ S m, x ∉ β.map Prod.fst) :
    GAt gs ae dim env off (c.substE (litSub β)) C ↔ GAt gs ae dim (β ++ env) off c C := by
  have key : ∀ g, depth c ≤ g →
      (At gs g ae dim env off (c.substE (litSub β)) C ↔ At gs g ae dim (β ++ env) off c C) := by
    intro g hg
    unfold At
    rw [elab_subst S gs ae hok hS g c β env hg hc hβ]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨max f (depth c), fun g hg ↦
      (key g (le_of_max_le_right hg)).mp (hf g (le_of_max_le_left hg))⟩
  · rintro ⟨f, hf⟩
    exact ⟨max f (depth c), fun g hg ↦
      (key g (le_of_max_le_right hg)).mpr (hf g (le_of_max_le_left hg))⟩

omit S in
/-- ★★★ **A call executes as its body with the parameters bound**, for a `GadgetsOK` library. -/
theorem GAt.call_iff (gs : GadgetEnv) (ae : ArrEnv) (dim : Nat) (hgs : GadgetsOK gs)
    {n : String} {args : List GExpr} {d : GadgetDef} (hd : gs.find n = some d)
    (hr : isRev n = false) (env : VarEnv) (off : Nat) (C : FormalRV.Framework.BaseCom dim) :
    GAt gs ae dim env off (.call n args MapExpr.idM) C ↔
      GAt gs ae dim (d.params.zip (args.map (fun e ↦ e.eval env ae)) ++ env) off d.body C := by
  obtain ⟨hok, S, hS⟩ := hgs
  have hm : MapExpr.idM.isId = true := by simp [MapExpr.idM, MapExpr.isId]
  have key : ∀ g, (At gs (g + 1) ae dim env off (.call n args MapExpr.idM) C ↔
      At gs g ae dim env off (d.body.substE (litSub (d.params.zip
        (args.map (fun e ↦ e.eval env ae))))) C) := by
    intro g
    unfold At
    rw [elab_call_idM (h := hd) (args := args) (hm := hm) (hr := hr), zip_litSub]
  have hβ : ∀ m ∈ calleesC d.body, ∀ x ∈ S m,
      x ∉ (d.params.zip (args.map (fun e ↦ e.eval env ae))).map Prod.fst := by
    intro m hm x hx hk
    simp only [List.mem_map] at hk
    obtain ⟨p, hp, rfl⟩ := hk
    exact ((hS n d hd).2 m hm p.1 hx).2 (List.of_mem_zip hp).1
  rw [← GAt.subst_iff S gs ae dim hok hS d.body _ env off C (hok n d hd) hβ]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f, fun g hg ↦ (key g).mp (hf (g + 1) (by omega))⟩
  · rintro ⟨f, hf⟩
    refine ⟨f + 1, fun g hg ↦ ?_⟩
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    exact (key g).mpr (hf g (by omega))

#verify_clean elab_agree
#verify_clean elab_subst
#verify_clean GAt.call_iff

end FormalRV.Descent.Passes
