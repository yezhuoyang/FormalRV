import FormalRV.Descent.Passes.Budget.RequestCount

/-!
# The synthesis budget, weighted by depth

`RequestCount` counts a body's synthesis requests before instantiation.  This module weights each
request by its depth: `ReqE` is a symbolic sum whose leaves are requests `req d` of depth `d`,
bound by loops and calls exactly as `inst` binds them.  `reqOf_sound`: whenever a body
instantiates and every request of depth `e` costs at most `w e`, the budget of its ground program
is at most the `ReqE` read with the weight `w`.  A per-depth weight is what a certified synthesis
policy provides, so the bound follows the depths the program actually requests.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM

/-- A synthesis budget, symbolic in the parameter point: each request weighted by its depth. -/
inductive ReqE
  | zero
  /-- one request of depth `d` -/
  | req (d : GExpr)
  | add (a b : ReqE)
  | loop (v : String) (lo hi : GExpr) (b : ReqE)
  | loopDown (v : String) (hi : GExpr) (b : ReqE)
  | branch (c : GPred) (a b : ReqE)
  | call (params : List String) (args : List GExpr) (b : ReqE)
  deriving Repr

/-- The budget at a parameter point, each request of depth `e` costing `w e`. -/
noncomputable def ReqE.eval (w : Nat → ℝ) (ae : ArrEnv) : ReqE → VarEnv → ℝ
  | .zero, _ => 0
  | .req d, env => w (d.eval env ae)
  | .add a b, env => a.eval w ae env + b.eval w ae env
  | .loop v lo hi b, env =>
      ((List.range (hi.eval env ae - lo.eval env ae)).map
        (fun k ↦ b.eval w ae ((v, lo.eval env ae + k) :: env))).sum
  | .loopDown v hi b, env =>
      ((List.range (hi.eval env ae)).map (fun k ↦ b.eval w ae ((v, k) :: env))).sum
  | .branch c a b, env => if c.eval env ae then a.eval w ae env else b.eval w ae env
  | .call ps as b, env => b.eval w ae (ps.zip (as.map (fun e ↦ e.eval env ae)) ++ env)

/-- The symbolic budget of a body, at fuel `k`; a call into `S` costs `0`. -/
def reqOf (genv : PPMGadgetEnv) (S : List String) : Nat → QParamPPMAST → Option ReqE
  | 0, _ => none
  | k + 1, p =>
    match p with
    | .ppmRot _ _ e .. => some (.req e)
    | .app a b => do pure (.add (← reqOf genv S k a) (← reqOf genv S k b))
    | .cond _ b => reqOf genv S k b
    | .condNot _ b => reqOf genv S k b
    | .embed _ b => reqOf genv S k b
    | .ite c a b => do pure (.branch c (← reqOf genv S k a) (← reqOf genv S k b))
    | .forRange v lo hi b => (reqOf genv S k b).map (.loop v lo hi)
    | .forRangeH v lo hi b => (reqOf genv S k b).map (.loop v lo hi)
    | .forRangeDown v hi b => (reqOf genv S k b).map (.loopDown v hi)
    | .call n args _ =>
        if S.contains n then some .zero else do
          let g ← genv.find? (fun g ↦ g.name == n)
          pure (.call g.params args (← reqOf genv S k g.body))
    | _ => some .zero

/-! ## Budget lemmas -/

variable (eps : Synthesis.Request → ℝ)

theorem budget_placed (x : List QParamPPMAST) (s : Option GExpr) :
    budget eps (match s with
      | none => x
      | some o => [.embed o (QParamPPMAST.seqAll x)]) = budget eps x := by
  cases s with
  | none => rfl
  | some o => simp [budget, reqBudget, reqBudget_seqAll]

/-- A ground instruction with no request costs nothing. -/
theorem reqBudget_of_count : ∀ x : QParamPPMAST, reqCount x = 0 → reqBudget eps x = 0
  | .ppmRot .., h => by simp [reqCount] at h
  | .app a b, h => by
      simp only [reqCount, Nat.add_eq_zero_iff] at h
      simp [reqBudget, reqBudget_of_count a h.1, reqBudget_of_count b h.2]
  | .cond _ b, h => by simpa [reqBudget] using! reqBudget_of_count b (by simpa [reqCount] using! h)
  | .condNot _ b, h => by simpa [reqBudget] using! reqBudget_of_count b (by simpa [reqCount] using! h)
  | .embed _ b, h => by simpa [reqBudget] using! reqBudget_of_count b (by simpa [reqCount] using! h)
  | .nop, _ | .gate _, _ | .rot _, _ | .meas _ _, _ | .measP _ _, _ | .frameP _, _
  | .frameC _, _ | .prepMagic _ _, _ | .ite _ _ _, _ | .forRange _ _ _ _, _
  | .forRangeH _ _ _ _, _ | .forRangeDown _ _ _, _ | .call _ _ _, _
  | .parityC _ _ _ _ _, _ | .prepAutoCcz _, _ => by simp [reqBudget]

theorem budget_of_count {L : List QParamPPMAST} (h : countAll L = 0) : budget eps L = 0 := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [countAll, List.map_cons, List.sum_cons, Nat.add_eq_zero_iff] at h
    rw [budget_cons, reqBudget_of_count eps x h.1, ih h.2, add_zero]

theorem budget_instOver (ks : List Nat) (g : Nat → Option (List QParamPPMAST)) (n : Nat → ℝ)
    (h : ∀ k ∈ ks, ∀ Lk, g k = some Lk → budget eps Lk ≤ n k) :
    ∀ L, instOver ks g = some L → budget eps L ≤ (ks.map n).sum := by
  induction ks with
  | nil => intro L hL; simp only [instOver, Option.some.injEq] at hL; subst hL; simp
  | cons k ks ih =>
    intro L hL
    simp only [instOver, Option.bind_eq_bind, Option.pure_def] at hL
    cases hx : g k with
    | none => simp [hx] at hL
    | some x =>
      cases hy : instOver ks g with
      | none => simp [hx, hy] at hL
      | some y =>
        simp only [hx, hy, Option.bind_some, Option.some.injEq] at hL
        subst hL
        rw [budget_append, List.map_cons, List.sum_cons]
        exact add_le_add (h k (by simp) x hx) (ih (fun j hj ↦ h j (List.mem_cons_of_mem k hj)) y hy)

/-- **The budget is at most the weighted symbolic sum.**  Whenever a body instantiates and
each request of literal depth `e` costs at most `w e`, the budget of its ground program is at most
its `reqOf` read with the weight `w`. -/
theorem reqOf_sound {genv : PPMGadgetEnv} {S : List String} (ae : ArrEnv)
    (hS : LibRotFree genv S = true) (w : Nat → ℝ)
    (hw : ∀ q : Synthesis.Request, ∀ e, q.exp = .lit e → eps q ≤ w e) :
    ∀ f k env p L re, inst genv ae f env p = some L → reqOf genv S k p = some re →
      budget eps L ≤ re.eval w ae env := by
  intro f
  induction f with
  | zero => intro k env p L re h; simp [inst] at h
  | succ f ih =>
    intro k env p L re h hc
    cases k with
    | zero => simp [reqOf] at hc
    | succ k =>
    cases p with
    | ppmRot neg P e m al ah cl ch =>
      simp only [inst, Option.some.injEq] at h
      simp only [reqOf, Option.some.injEq] at hc
      subst h hc
      simp only [budget, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        reqBudget, ReqE.eval]
      exact hw _ _ rfl
    | app a b =>
      simp only [inst, Option.bind_eq_bind, Option.pure_def] at h
      simp only [reqOf, Option.bind_eq_bind, Option.pure_def] at hc
      cases ha : inst genv ae f env a with
      | none => simp [ha] at h
      | some x =>
        cases hb : inst genv ae f env b with
        | none => simp [ha, hb] at h
        | some y =>
          cases ca : reqOf genv S k a with
          | none => simp [ca] at hc
          | some ea =>
            cases cb : reqOf genv S k b with
            | none => simp [ca, cb] at hc
            | some eb =>
              simp only [ha, hb, Option.bind_some, Option.some.injEq] at h
              simp only [ca, cb, Option.bind_some, Option.some.injEq] at hc
              subst h hc
              rw [budget_append]
              exact add_le_add (ih k env a x ea ha ca) (ih k env b y eb hb cb)
    | cond c b =>
      simp only [inst, Option.bind_eq_bind, Option.pure_def] at h
      simp only [reqOf] at hc
      cases hb : inst genv ae f env b with
      | none => simp [hb] at h
      | some x =>
        simp only [hb, Option.bind_some, Option.some.injEq] at h
        subst h
        simp only [budget, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          reqBudget, reqBudget_seqAll]
        exact ih k env b x re hb hc
    | condNot c b =>
      simp only [inst, Option.bind_eq_bind, Option.pure_def] at h
      simp only [reqOf] at hc
      cases hb : inst genv ae f env b with
      | none => simp [hb] at h
      | some x =>
        simp only [hb, Option.bind_some, Option.some.injEq] at h
        subst h
        simp only [budget, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          reqBudget, reqBudget_seqAll]
        exact ih k env b x re hb hc
    | embed o b =>
      simp only [inst, Option.bind_eq_bind, Option.pure_def] at h
      simp only [reqOf] at hc
      cases hb : inst genv ae f env b with
      | none => simp [hb] at h
      | some x =>
        simp only [hb, Option.bind_some, Option.some.injEq] at h
        subst h
        simp only [budget, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          reqBudget, reqBudget_seqAll]
        exact ih k env b x re hb hc
    | ite c a b =>
      simp only [reqOf, Option.bind_eq_bind, Option.pure_def] at hc
      cases ca : reqOf genv S k a with
      | none => simp [ca] at hc
      | some ea =>
        cases cb : reqOf genv S k b with
        | none => simp [ca, cb] at hc
        | some eb =>
          simp only [ca, cb, Option.bind_some, Option.some.injEq] at hc
          subst hc
          simp only [inst] at h
          simp only [ReqE.eval]
          split at h
          · rename_i hcond; rw [ite_eq_left hcond]; exact ih k env a L ea h ca
          · rename_i hcond; rw [ite_eq_right hcond]; exact ih k env b L eb h cb
    | forRange v lo hi b =>
      simp only [inst] at h
      simp only [reqOf] at hc
      cases cb : reqOf genv S k b with
      | none => simp [cb] at hc
      | some eb =>
        simp only [cb, Option.map_some, Option.some.injEq] at hc
        subst hc
        exact budget_instOver eps _ _ _ (fun j _ Lk hk ↦ ih k _ b Lk eb hk cb) L h
    | forRangeH v lo hi b =>
      simp only [inst] at h
      simp only [reqOf] at hc
      cases cb : reqOf genv S k b with
      | none => simp [cb] at hc
      | some eb =>
        simp only [cb, Option.map_some, Option.some.injEq] at hc
        subst hc
        exact budget_instOver eps _ _ _ (fun j _ Lk hk ↦ ih k _ b Lk eb hk cb) L h
    | forRangeDown v hi b =>
      simp only [inst] at h
      simp only [reqOf] at hc
      cases cb : reqOf genv S k b with
      | none => simp [cb] at hc
      | some eb =>
        simp only [cb, Option.map_some, Option.some.injEq] at hc
        subst hc
        have := budget_instOver eps _ _ (fun j ↦ eb.eval w ae ((v, j) :: env))
          (fun j _ Lk hk ↦ ih k _ b Lk eb hk cb) L h
        simpa only [ReqE.eval, List.map_reverse, List.sum_reverse] using! this
    | call n args pl =>
      obtain ⟨g, x, hg, hx, hL⟩ := inst_call h
      have hbx : budget eps L = budget eps x := by
        simp only [inst, Option.bind_eq_bind, hg, Option.bind_some] at h
        split at h
        · simp at h
        · cases hs : groundPlace env ae pl with
          | none => simp [hs] at h
          | some s =>
            simp only [hs, hx, Option.bind_some] at h
            cases s with
            | none =>
              simp only [Option.pure_def, Option.some.injEq] at h
              rw [← h]
            | some o =>
              simp only [Option.pure_def, Option.some.injEq] at h
              rw [← h]
              simp [budget, reqBudget, reqBudget_seqAll]
      simp only [reqOf] at hc
      split at hc
      · rename_i hn
        simp only [Option.some.injEq] at hc
        subst hc
        obtain ⟨hmem, hname⟩ := find_mem hg
        have hbody : rotFree S g.body = true := by
          have := List.all_eq_true.mp hS g hmem
          simp only [hname, hn, Bool.not_true, Bool.false_or] at this
          exact this
        rw [hbx, budget_of_count eps (countAll_rotFree ae hS f _ _ x hbody hx)]
        simp [ReqE.eval]
      · simp only [hg, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hc
        cases cb : reqOf genv S k g.body with
        | none => simp [cb] at hc
        | some eb =>
          simp only [cb, Option.bind_some, Option.some.injEq] at hc
          subst hc
          rw [hbx]
          exact ih k _ _ x eb hx cb
    | nop =>
      simp only [inst, Option.some.injEq] at h; simp only [reqOf, Option.some.injEq] at hc
      subst h hc; simp [budget, reqBudget, ReqE.eval]
    | meas q c =>
      simp only [inst, Option.some.injEq] at h; simp only [reqOf, Option.some.injEq] at hc
      subst h hc; simp [budget, reqBudget, ReqE.eval]
    | measP P d =>
      simp only [inst, Option.some.injEq] at h; simp only [reqOf, Option.some.injEq] at hc
      subst h hc; simp [budget, reqBudget, ReqE.eval]
    | frameP P =>
      simp only [inst, Option.some.injEq] at h; simp only [reqOf, Option.some.injEq] at hc
      subst h hc; simp [budget, reqBudget, ReqE.eval]
    | prepMagic sp a =>
      simp only [inst, Option.some.injEq] at h; simp only [reqOf, Option.some.injEq] at hc
      subst h hc; simp [budget, reqBudget, ReqE.eval]
    | prepAutoCcz a =>
      simp only [inst, Option.some.injEq] at h; simp only [reqOf, Option.some.injEq] at hc
      subst h hc; simp [budget, reqBudget, ReqE.eval]
    | parityC v n s q d =>
      simp only [inst, Option.some.injEq] at h; simp only [reqOf, Option.some.injEq] at hc
      subst h hc; simp [budget, reqBudget, ReqE.eval]
    | gate => simp [inst] at h
    | rot => simp [inst] at h
    | frameC => simp [inst] at h

/-! ## Dropping the zero parts -/

def ReqE.addN : ReqE → ReqE → ReqE
  | .zero, y => y
  | x, .zero => x
  | x, y => .add x y

/-- The symbolic budget with every part that is empty at every parameter point removed. -/
def ReqE.norm : ReqE → ReqE
  | .zero => .zero
  | .req d => .req d
  | .add a b => ReqE.addN a.norm b.norm
  | .loop v lo hi b => match b.norm with
    | .zero => .zero
    | b' => .loop v lo hi b'
  | .loopDown v hi b => match b.norm with
    | .zero => .zero
    | b' => .loopDown v hi b'
  | .branch c a b => .branch c a.norm b.norm
  | .call ps as b => match b.norm with
    | .zero => .zero
    | b' => .call ps as b'

theorem ReqE.eval_addN (w : Nat → ℝ) (ae : ArrEnv) (x y : ReqE) (env : VarEnv) :
    (ReqE.addN x y).eval w ae env = x.eval w ae env + y.eval w ae env := by
  unfold ReqE.addN
  split <;> simp_all [ReqE.eval]

theorem ReqE.eval_norm (w : Nat → ℝ) (ae : ArrEnv) : ∀ (e : ReqE) (env : VarEnv),
    e.norm.eval w ae env = e.eval w ae env
  | .zero, _ => rfl
  | .req _, _ => rfl
  | .add a b, env => by
      simp only [ReqE.norm, ReqE.eval_addN, ReqE.eval, eval_norm w ae a, eval_norm w ae b]
  | .loop v lo hi b, env => by
      have ih := eval_norm w ae b
      simp only [ReqE.norm]
      split
      · rename_i h
        simp only [ReqE.eval]
        have : ∀ env', b.eval w ae env' = 0 := fun env' ↦ by rw [← ih, h]; rfl
        simp [this]
      · simp only [ReqE.eval, ih]
  | .loopDown v hi b, env => by
      have ih := eval_norm w ae b
      simp only [ReqE.norm]
      split
      · rename_i h
        simp only [ReqE.eval]
        have : ∀ env', b.eval w ae env' = 0 := fun env' ↦ by rw [← ih, h]; rfl
        simp [this]
      · simp only [ReqE.eval, ih]
  | .branch c a b, env => by
      simp only [ReqE.norm, ReqE.eval, eval_norm w ae a, eval_norm w ae b]
  | .call ps as b, env => by
      have ih := eval_norm w ae b
      simp only [ReqE.norm]
      split
      · rename_i h
        simp only [ReqE.eval]
        rw [← ih, h]
        rfl
      · simp only [ReqE.eval, ih]

/-- **The budget of an instantiated body, from its normalised symbolic budget.** -/
theorem budget_of_reqOf {genv : PPMGadgetEnv} {S : List String} {ae : ArrEnv}
    (hS : LibRotFree genv S = true) (w : Nat → ℝ)
    (hw : ∀ q : Synthesis.Request, ∀ e, q.exp = .lit e → eps q ≤ w e) {f k : Nat} {env : VarEnv}
    {p : QParamPPMAST} {L : List QParamPPMAST} {re : ReqE} (h : inst genv ae f env p = some L)
    (hc : (reqOf genv S k p).map ReqE.norm = some re) : budget eps L ≤ re.eval w ae env := by
  obtain ⟨re0, hc0, rfl⟩ := Option.map_eq_some_iff.mp hc
  rw [ReqE.eval_norm]
  exact reqOf_sound eps ae hS w hw f k env p L re0 h hc0

#verify_clean reqOf_sound
#verify_clean budget_of_reqOf

end FormalRV.Descent.Passes
