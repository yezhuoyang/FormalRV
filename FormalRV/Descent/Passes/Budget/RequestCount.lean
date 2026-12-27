import FormalRV.Descent.Passes.Budget.BudgetCount

/-!
# Counting the synthesis requests of an instantiated body

`countAll` counts the synthesis requests of a ground program (`BudgetCount`).  This module computes
that count symbolically, before instantiation, as a `CountE`: a sum whose loops and calls bind the
environment exactly as `inst` binds it.  `countOf_sound`: whenever the body instantiates, the count
of its ground program is the `CountE` read at the parameter point.

A library part known to request nothing is cut off: a gadget named in `S`, when every gadget in `S`
has no request and calls only into `S` (`LibRotFree`, a computable check), counts `0` without being
entered.  So the symbolic count of a whole program has the size of its synthesising part, and the
kernel computes it.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM

/-- A request count, symbolic in the parameter point. -/
inductive CountE
  | lit (n : Nat)
  | add (a b : CountE)
  /-- `forRange v lo hi`: the body at `v = lo + k` for `k < hi - lo` -/
  | loop (v : String) (lo hi : GExpr) (b : CountE)
  /-- `forRangeDown v hi`: the body at `v = k` for `k < hi` -/
  | loopDown (v : String) (hi : GExpr) (b : CountE)
  | branch (c : GPred) (a b : CountE)
  /-- a call: the callee's count with its formals bound to the evaluated arguments -/
  | call (params : List String) (args : List GExpr) (b : CountE)
  deriving Repr

/-- The count at a parameter point. -/
def CountE.eval (ae : ArrEnv) : CountE → VarEnv → Nat
  | .lit n, _ => n
  | .add a b, env => a.eval ae env + b.eval ae env
  | .loop v lo hi b, env =>
      ((List.range (hi.eval env ae - lo.eval env ae)).map
        (fun k ↦ b.eval ae ((v, lo.eval env ae + k) :: env))).sum
  | .loopDown v hi b, env =>
      ((List.range (hi.eval env ae)).map (fun k ↦ b.eval ae ((v, k) :: env))).sum
  | .branch c a b, env => if c.eval env ae then a.eval ae env else b.eval ae env
  | .call ps as b, env => b.eval ae (ps.zip (as.map (fun e ↦ e.eval env ae)) ++ env)

/-- No synthesis request, and calls only into `S`. -/
def rotFree (S : List String) : QParamPPMAST → Bool
  | .ppmRot .. => false
  | .app a b => rotFree S a && rotFree S b
  | .cond _ b => rotFree S b
  | .condNot _ b => rotFree S b
  | .embed _ b => rotFree S b
  | .ite _ a b => rotFree S a && rotFree S b
  | .forRange _ _ _ b => rotFree S b
  | .forRangeH _ _ _ b => rotFree S b
  | .forRangeDown _ _ b => rotFree S b
  | .call n _ _ => S.contains n
  | _ => true

/-- Every gadget named in `S` requests nothing and calls only into `S`. -/
def LibRotFree (genv : PPMGadgetEnv) (S : List String) : Bool :=
  genv.all (fun g ↦ !(S.contains g.name) || rotFree S g.body)

/-- The symbolic count of a body, at fuel `k`; a call into `S` counts `0`. -/
def countOf (genv : PPMGadgetEnv) (S : List String) : Nat → QParamPPMAST → Option CountE
  | 0, _ => none
  | k + 1, p =>
    match p with
    | .ppmRot .. => some (.lit 1)
    | .app a b => do pure (.add (← countOf genv S k a) (← countOf genv S k b))
    | .cond _ b => countOf genv S k b
    | .condNot _ b => countOf genv S k b
    | .embed _ b => countOf genv S k b
    | .ite c a b => do pure (.branch c (← countOf genv S k a) (← countOf genv S k b))
    | .forRange v lo hi b => (countOf genv S k b).map (.loop v lo hi)
    | .forRangeH v lo hi b => (countOf genv S k b).map (.loop v lo hi)
    | .forRangeDown v hi b => (countOf genv S k b).map (.loopDown v hi)
    | .call n args _ =>
        if S.contains n then some (.lit 0) else do
          let g ← genv.find? (fun g ↦ g.name == n)
          pure (.call g.params args (← countOf genv S k g.body))
    | _ => some (.lit 0)

/-! ## Counting lemmas -/

theorem countAll_append (x y : List QParamPPMAST) :
    countAll (x ++ y) = countAll x + countAll y := by
  simp [countAll, List.map_append, List.sum_append]

theorem reqCount_seqAll : ∀ L : List QParamPPMAST, reqCount (QParamPPMAST.seqAll L) = countAll L
  | [] => by simp [QParamPPMAST.seqAll, reqCount, countAll]
  | [p] => by simp [QParamPPMAST.seqAll, countAll]
  | p :: q :: rest => by
      rw [show QParamPPMAST.seqAll (p :: q :: rest) = .app p (QParamPPMAST.seqAll (q :: rest))
        from rfl, reqCount, reqCount_seqAll (q :: rest)]
      simp [countAll]

theorem countAll_instOver (ks : List Nat) (g : Nat → Option (List QParamPPMAST)) (n : Nat → Nat)
    (h : ∀ k ∈ ks, ∀ Lk, g k = some Lk → countAll Lk = n k) :
    ∀ L, instOver ks g = some L → countAll L = (ks.map n).sum := by
  induction ks with
  | nil => intro L hL; simp only [instOver, Option.some.injEq] at hL; subst hL; simp [countAll]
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
        rw [countAll_append, h k (by simp) x hx,
          ih (fun j hj ↦ h j (List.mem_cons_of_mem k hj)) y hy]
        simp

theorem find_mem {genv : PPMGadgetEnv} {n : String} {g : PPMGadget}
    (h : genv.find? (fun g ↦ g.name == n) = some g) : g ∈ genv ∧ g.name = n :=
  ⟨List.mem_of_find?_eq_some h, by simpa using! List.find?_some h⟩

/-- A call's ground program counts as its callee's: the placement wraps it at most once. -/
theorem countAll_placed (x : List QParamPPMAST) (s : Option GExpr) :
    countAll (match s with
      | none => x
      | some o => [.embed o (QParamPPMAST.seqAll x)]) = countAll x := by
  cases s with
  | none => rfl
  | some o => simp [countAll, reqCount, reqCount_seqAll]

/-- The call arm of `inst`, taken apart. -/
theorem inst_call {genv : PPMGadgetEnv} {ae : ArrEnv} {f : Nat} {env : VarEnv} {n : String}
    {args : List GExpr} {pl : MapExpr} {L : List QParamPPMAST}
    (h : inst genv ae (f + 1) env (.call n args pl) = some L) :
    ∃ g x, genv.find? (fun g ↦ g.name == n) = some g ∧
      inst genv ae f (g.params.zip (args.map (fun e ↦ e.eval env ae)) ++ env) g.body = some x ∧
      countAll L = countAll x := by
  simp only [inst, Option.bind_eq_bind] at h
  cases hg : genv.find? (fun g ↦ g.name == n) with
  | none => simp [hg] at h
  | some g =>
    simp only [hg, Option.bind_some] at h
    split at h
    · simp at h
    · cases hs : groundPlace env ae pl with
      | none => simp [hs] at h
      | some s =>
        cases hx : inst genv ae f (g.params.zip (args.map (fun e ↦ e.eval env ae)) ++ env)
            g.body with
        | none => simp [hs, hx] at h
        | some x =>
          simp only [hs, hx, Option.bind_some] at h
          refine ⟨g, x, rfl, hx, ?_⟩
          rw [← countAll_placed x s]
          cases s <;> simp_all

/-- **A part that requests nothing counts `0`.** -/
theorem countAll_rotFree {genv : PPMGadgetEnv} {S : List String} (ae : ArrEnv)
    (hS : LibRotFree genv S = true) :
    ∀ f env p L, rotFree S p = true → inst genv ae f env p = some L → countAll L = 0 := by
  intro f
  induction f with
  | zero => intro env p L _ h; simp [inst] at h
  | succ f ih =>
    intro env p L hp h
    cases p with
    | ppmRot => simp [rotFree] at hp
    | app a b =>
      simp only [rotFree, Bool.and_eq_true] at hp
      simp only [inst, Option.bind_eq_bind, Option.pure_def] at h
      cases ha : inst genv ae f env a with
      | none => simp [ha] at h
      | some x =>
        cases hb : inst genv ae f env b with
        | none => simp [ha, hb] at h
        | some y =>
          simp only [ha, hb, Option.bind_some, Option.some.injEq] at h
          subst h
          rw [countAll_append, ih env a x hp.1 ha, ih env b y hp.2 hb]
    | cond c b =>
      simp only [inst, Option.bind_eq_bind, Option.pure_def] at h
      cases hb : inst genv ae f env b with
      | none => simp [hb] at h
      | some x =>
        simp only [hb, Option.bind_some, Option.some.injEq] at h
        subst h
        simp only [countAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, reqCount,
          reqCount_seqAll, add_zero]
        exact ih env b x hp hb
    | condNot c b =>
      simp only [inst, Option.bind_eq_bind, Option.pure_def] at h
      cases hb : inst genv ae f env b with
      | none => simp [hb] at h
      | some x =>
        simp only [hb, Option.bind_some, Option.some.injEq] at h
        subst h
        simp only [countAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, reqCount,
          reqCount_seqAll, add_zero]
        exact ih env b x hp hb
    | embed o b =>
      simp only [inst, Option.bind_eq_bind, Option.pure_def] at h
      cases hb : inst genv ae f env b with
      | none => simp [hb] at h
      | some x =>
        simp only [hb, Option.bind_some, Option.some.injEq] at h
        subst h
        simp only [countAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, reqCount,
          reqCount_seqAll, add_zero]
        exact ih env b x hp hb
    | ite c a b =>
      simp only [rotFree, Bool.and_eq_true] at hp
      simp only [inst] at h
      split at h
      · exact ih env a L hp.1 h
      · exact ih env b L hp.2 h
    | forRange v lo hi b =>
      simp only [inst] at h
      rw [countAll_instOver _ _ (fun _ ↦ 0) (fun k _ Lk hk ↦ ih _ b Lk hp hk) L h]
      simp
    | forRangeH v lo hi b =>
      simp only [inst] at h
      rw [countAll_instOver _ _ (fun _ ↦ 0) (fun k _ Lk hk ↦ ih _ b Lk hp hk) L h]
      simp
    | forRangeDown v hi b =>
      simp only [inst] at h
      rw [countAll_instOver _ _ (fun _ ↦ 0) (fun k _ Lk hk ↦ ih _ b Lk hp hk) L h]
      simp
    | call n args pl =>
      obtain ⟨g, x, hg, hx, hL⟩ := inst_call h
      obtain ⟨hmem, hname⟩ := find_mem hg
      have hbody : rotFree S g.body = true := by
        have := List.all_eq_true.mp hS g hmem
        simp only [rotFree] at hp
        simp only [hname, hp, Bool.not_true, Bool.false_or] at this
        exact this
      rw [hL, ih _ _ x hbody hx]
    | nop => simp only [inst, Option.some.injEq] at h; subst h; rfl
    | meas q c => simp only [inst, Option.some.injEq] at h; subst h; rfl
    | measP P d => simp only [inst, Option.some.injEq] at h; subst h; rfl
    | frameP P => simp only [inst, Option.some.injEq] at h; subst h; rfl
    | prepMagic sp a => simp only [inst, Option.some.injEq] at h; subst h; rfl
    | prepAutoCcz a => simp only [inst, Option.some.injEq] at h; subst h; rfl
    | parityC v n s q d =>
      simp only [inst, Option.some.injEq] at h; subst h; simp [countAll, reqCount]
    | gate => simp [inst] at h
    | rot => simp [inst] at h
    | frameC => simp [inst] at h

/-- **The symbolic count is the count.**  Whenever a body instantiates, its ground program has
exactly as many synthesis requests as its `countOf` reads at the parameter point. -/
theorem countOf_sound {genv : PPMGadgetEnv} {S : List String} (ae : ArrEnv)
    (hS : LibRotFree genv S = true) :
    ∀ f k env p L ce, inst genv ae f env p = some L → countOf genv S k p = some ce →
      countAll L = ce.eval ae env := by
  intro f
  induction f with
  | zero => intro k env p L ce h; simp [inst] at h
  | succ f ih =>
    intro k env p L ce h hc
    cases k with
    | zero => simp [countOf] at hc
    | succ k =>
    cases p with
    | ppmRot neg P e m al ah cl ch =>
      simp only [inst, Option.some.injEq] at h
      simp only [countOf, Option.some.injEq] at hc
      subst h hc
      simp [countAll, reqCount, CountE.eval]
    | app a b =>
      simp only [inst, Option.bind_eq_bind, Option.pure_def] at h
      simp only [countOf, Option.bind_eq_bind, Option.pure_def] at hc
      cases ha : inst genv ae f env a with
      | none => simp [ha] at h
      | some x =>
        cases hb : inst genv ae f env b with
        | none => simp [ha, hb] at h
        | some y =>
          cases ca : countOf genv S k a with
          | none => simp [ca] at hc
          | some ea =>
            cases cb : countOf genv S k b with
            | none => simp [ca, cb] at hc
            | some eb =>
              simp only [ha, hb, Option.bind_some, Option.some.injEq] at h
              simp only [ca, cb, Option.bind_some, Option.some.injEq] at hc
              subst h hc
              rw [countAll_append, ih k env a x ea ha ca, ih k env b y eb hb cb]
              rfl
    | cond c b =>
      simp only [inst, Option.bind_eq_bind, Option.pure_def] at h
      simp only [countOf] at hc
      cases hb : inst genv ae f env b with
      | none => simp [hb] at h
      | some x =>
        simp only [hb, Option.bind_some, Option.some.injEq] at h
        subst h
        simp only [countAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, reqCount,
          reqCount_seqAll, add_zero]
        exact ih k env b x ce hb hc
    | condNot c b =>
      simp only [inst, Option.bind_eq_bind, Option.pure_def] at h
      simp only [countOf] at hc
      cases hb : inst genv ae f env b with
      | none => simp [hb] at h
      | some x =>
        simp only [hb, Option.bind_some, Option.some.injEq] at h
        subst h
        simp only [countAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, reqCount,
          reqCount_seqAll, add_zero]
        exact ih k env b x ce hb hc
    | embed o b =>
      simp only [inst, Option.bind_eq_bind, Option.pure_def] at h
      simp only [countOf] at hc
      cases hb : inst genv ae f env b with
      | none => simp [hb] at h
      | some x =>
        simp only [hb, Option.bind_some, Option.some.injEq] at h
        subst h
        simp only [countAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, reqCount,
          reqCount_seqAll, add_zero]
        exact ih k env b x ce hb hc
    | ite c a b =>
      simp only [countOf, Option.bind_eq_bind, Option.pure_def] at hc
      cases ca : countOf genv S k a with
      | none => simp [ca] at hc
      | some ea =>
        cases cb : countOf genv S k b with
        | none => simp [ca, cb] at hc
        | some eb =>
          simp only [ca, cb, Option.bind_some, Option.some.injEq] at hc
          subst hc
          simp only [inst] at h
          simp only [CountE.eval]
          split at h
          · rename_i hcond; rw [ite_eq_left hcond]; exact ih k env a L ea h ca
          · rename_i hcond; rw [ite_eq_right hcond]; exact ih k env b L eb h cb
    | forRange v lo hi b =>
      simp only [inst] at h
      simp only [countOf] at hc
      cases cb : countOf genv S k b with
      | none => simp [cb] at hc
      | some eb =>
        simp only [cb, Option.map_some, Option.some.injEq] at hc
        subst hc
        exact countAll_instOver _ _ _ (fun j _ Lk hk ↦ ih k _ b Lk eb hk cb) L h
    | forRangeH v lo hi b =>
      simp only [inst] at h
      simp only [countOf] at hc
      cases cb : countOf genv S k b with
      | none => simp [cb] at hc
      | some eb =>
        simp only [cb, Option.map_some, Option.some.injEq] at hc
        subst hc
        exact countAll_instOver _ _ _ (fun j _ Lk hk ↦ ih k _ b Lk eb hk cb) L h
    | forRangeDown v hi b =>
      simp only [inst] at h
      simp only [countOf] at hc
      cases cb : countOf genv S k b with
      | none => simp [cb] at hc
      | some eb =>
        simp only [cb, Option.map_some, Option.some.injEq] at hc
        subst hc
        rw [countAll_instOver _ _ (fun j ↦ eb.eval ae ((v, j) :: env))
          (fun j _ Lk hk ↦ ih k _ b Lk eb hk cb) L h]
        simp only [CountE.eval, List.map_reverse, List.sum_reverse]
    | call n args pl =>
      obtain ⟨g, x, hg, hx, hL⟩ := inst_call h
      simp only [countOf] at hc
      split at hc
      · rename_i hn
        simp only [Option.some.injEq] at hc
        subst hc
        obtain ⟨hmem, hname⟩ := find_mem hg
        have hbody : rotFree S g.body = true := by
          have := List.all_eq_true.mp hS g hmem
          simp only [hname, hn, Bool.not_true, Bool.false_or] at this
          exact this
        rw [hL, countAll_rotFree ae hS f _ _ x hbody hx]
        rfl
      · simp only [hg, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hc
        cases cb : countOf genv S k g.body with
        | none => simp [cb] at hc
        | some eb =>
          simp only [cb, Option.bind_some, Option.some.injEq] at hc
          subst hc
          rw [hL, ih k _ _ x eb hx cb]
          rfl
    | nop =>
      simp only [inst, Option.some.injEq] at h; simp only [countOf, Option.some.injEq] at hc
      subst h hc; rfl
    | meas q c =>
      simp only [inst, Option.some.injEq] at h; simp only [countOf, Option.some.injEq] at hc
      subst h hc; rfl
    | measP P d =>
      simp only [inst, Option.some.injEq] at h; simp only [countOf, Option.some.injEq] at hc
      subst h hc; rfl
    | frameP P =>
      simp only [inst, Option.some.injEq] at h; simp only [countOf, Option.some.injEq] at hc
      subst h hc; rfl
    | prepMagic sp a =>
      simp only [inst, Option.some.injEq] at h; simp only [countOf, Option.some.injEq] at hc
      subst h hc; rfl
    | prepAutoCcz a =>
      simp only [inst, Option.some.injEq] at h; simp only [countOf, Option.some.injEq] at hc
      subst h hc; rfl
    | parityC v n s q d =>
      simp only [inst, Option.some.injEq] at h; simp only [countOf, Option.some.injEq] at hc
      subst h hc; simp [countAll, reqCount, CountE.eval]
    | gate => simp [inst] at h
    | rot => simp [inst] at h
    | frameC => simp [inst] at h

/-! ## Dropping the zero parts -/

def CountE.addN : CountE → CountE → CountE
  | .lit 0, y => y
  | x, .lit 0 => x
  | .lit x, .lit y => .lit (x + y)
  | x, y => .add x y

/-- The count with every part that is `0` at every parameter point removed. -/
def CountE.norm : CountE → CountE
  | .lit n => .lit n
  | .add a b => CountE.addN a.norm b.norm
  | .loop v lo hi b => match b.norm with
    | .lit 0 => .lit 0
    | b' => .loop v lo hi b'
  | .loopDown v hi b => match b.norm with
    | .lit 0 => .lit 0
    | b' => .loopDown v hi b'
  | .branch c a b => .branch c a.norm b.norm
  | .call ps as b => match b.norm with
    | .lit 0 => .lit 0
    | b' => .call ps as b'

theorem CountE.eval_addN (ae : ArrEnv) (x y : CountE) (env : VarEnv) :
    (CountE.addN x y).eval ae env = x.eval ae env + y.eval ae env := by
  unfold CountE.addN
  split <;> simp_all [CountE.eval]

theorem CountE.eval_norm (ae : ArrEnv) : ∀ (e : CountE) (env : VarEnv),
    e.norm.eval ae env = e.eval ae env
  | .lit n, _ => rfl
  | .add a b, env => by
      simp only [CountE.norm, CountE.eval_addN, CountE.eval, eval_norm ae a, eval_norm ae b]
  | .loop v lo hi b, env => by
      have ih := eval_norm ae b
      simp only [CountE.norm]
      split
      · rename_i h
        simp only [CountE.eval]
        have : ∀ env', b.eval ae env' = 0 := fun env' ↦ by rw [← ih, h]; rfl
        simp [this]
      · simp only [CountE.eval, ih]
  | .loopDown v hi b, env => by
      have ih := eval_norm ae b
      simp only [CountE.norm]
      split
      · rename_i h
        simp only [CountE.eval]
        have : ∀ env', b.eval ae env' = 0 := fun env' ↦ by rw [← ih, h]; rfl
        simp [this]
      · simp only [CountE.eval, ih]
  | .branch c a b, env => by
      simp only [CountE.norm, CountE.eval, eval_norm ae a, eval_norm ae b]
  | .call ps as b, env => by
      have ih := eval_norm ae b
      simp only [CountE.norm]
      split
      · rename_i h
        simp only [CountE.eval]
        rw [← ih, h]
        rfl
      · simp only [CountE.eval, ih]

/-- **The count of an instantiated body, from its normalised symbolic count.** -/
theorem countAll_of_countOf {genv : PPMGadgetEnv} {S : List String} {ae : ArrEnv}
    (hS : LibRotFree genv S = true) {f k : Nat} {env : VarEnv} {p : QParamPPMAST}
    {L : List QParamPPMAST} {ce : CountE} (h : inst genv ae f env p = some L)
    (hc : (countOf genv S k p).map CountE.norm = some ce) : countAll L = ce.eval ae env := by
  obtain ⟨ce0, hc0, rfl⟩ := Option.map_eq_some_iff.mp hc
  rw [countOf_sound ae hS f k env p L ce0 h hc0, CountE.eval_norm]

end FormalRV.Descent.Passes
