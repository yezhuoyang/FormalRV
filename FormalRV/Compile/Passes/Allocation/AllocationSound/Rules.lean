import FormalRV.Compile.Passes.Allocation.AllocationSound.Walk

/-!
# The layout rules allocate soundly: the rules

`AllocSim`, the statement proved for every derivation: at every parameter point agreeing with a
source context, the allocation walk of the emitted program succeeds from any ledger whose bands
lie below the cursors, and ends with its bands below the final cursors and its live blocks kept.
Its proof for the rules: loops (`allocSim_forDown`), A-Toffoli (`allocSim_toff`), the store
after a measurement and the readout, surgery and fused blocks between earlier bands
(`alloc_surgery'`, `alloc_fused'`), A-Ccz (`allocSim_ccz`), the fused gates (`allocSim_fused`)
and the `H` gadget (`allocSim_had`).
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

/-! ## §7. The rules allocate soundly -/

section rules

variable (fam : String) (R : String → List String) (P : VarEnv)

/-- The statement proved for every derivation: at every parameter point agreeing with a source
context, where the facts hold and the rank ceiling is within the call budget, the allocation
walk of the emitted program succeeds from any ledger whose bands lie below the cursors, and
ends with its bands below the final cursors and its live blocks kept. -/
def AllocSim (call : ACall) (C : IdxExpr) (bound : Nat) (F : List Fact) (Γ Γ' : LState)
    (v : VProg) (q : Prog) : Prop :=
  ∀ vctx env, Agrees fam vctx env → Visible (vbelow R v) P vctx → env.globals = P →
    (∀ x ∈ vbinders v, x ∉ vbelow R v) → FactsHold env F → env.eval C ≤ bound →
    ∀ L, Good env Γ L → ∃ L', allocBody call env q L = .ok L' ∧ Good env Γ' L' ∧ Grows L L'

variable {fam R P} {π : Protocol} {nchecks : Nat} {sums : String → Option GSum}
  {call : ACall} {C : IdxExpr} {bound : Nat} {F : List Fact}

theorem allocSim_forRange {Γ Γb : LState} {v : String} {lo hi : IdxExpr} {b : VProg}
    {qb : Prog} {W : Cursors} {X X' : List Entry} {blk : Nat} (hvd : v ≠ rvDatabase)
    (hlo : srcFree lo = true) (hhi : srcFree hi = true) (hvΓ : v ∉ Γ.freeVars)
    (hvlo : v ∉ lo.freeVars []) (hvhi : v ∉ hi.freeVars []) (hvW : v ∉ W.freeVars)
    (hvF : v ∉ factsFV F) (hvC : v ∉ C.freeVars [])
    (hpitch : ∀ env : Env, env.eval lo ≤ env.eval (.var v) → env.eval (.var v) < env.eval hi →
      Cursors.Within env (Γ.trip sums b (.sub (.var v) lo) W).cur Γb.cur W)
    (ih : AllocSim fam R P call C bound (.range v lo hi :: F)
      (Γ.tripX sums b (.sub (.var v) lo) W X) Γb b qb) :
    AllocSim fam R P call C bound F Γ (Γ.afterLoopX sums b (.sub hi lo) W blk X')
      (.forRange v lo hi b) (.forRange v lo hi qb) := by
  intro vctx env hA hvis hglob hbind hF hC L₀ hgood
  set elo := vctx.eval lo with helo
  have hlo' : env.eval lo = elo := hA.eval hlo
  have hhi' : env.eval hi = vctx.eval hi := hA.eval hhi
  have hlo'' : ∀ m, (env.bind v m).eval lo = elo := fun m ↦
    ((envAgreeOn_bind env hvlo m).eval (fun x hx ↦ hx)).trans hlo'
  have hhi'' : ∀ m, (env.bind v m).eval hi = vctx.eval hi := fun m ↦
    ((envAgreeOn_bind env hvhi m).eval (fun x hx ↦ hx)).trans hhi'
  have hWp : ∀ m, (env.bind v m).eval W.phys = env.eval W.phys := fun m ↦
    (envAgreeOn_bind env hvW m).eval (fun x hx ↦ by simp [Cursors.freeVars, hx])
  have hWl : ∀ m, (env.bind v m).eval W.logical = env.eval W.logical := fun m ↦
    (envAgreeOn_bind env hvW m).eval (fun x hx ↦ by simp [Cursors.freeVars, hx])
  have hoff : ∀ j, (env.bind v (elo + j)).eval (.sub (.var v) lo) = j := by
    intro j
    rw [Env.eval_sub, Env.eval_bind_self, hlo'']
    omega
  rw [allocBody_forRange, hlo', hhi']
  refine alloc_trips env Γ (Γ.tripX sums b (.sub (.var v) lo) W X) Γb _
    (fun j ↦ env.bind v (elo + j)) _ (vctx.eval hi - elo) (env.eval W.phys) (env.eval W.logical)
    (fun _ ↦ rfl) (fun j ↦ ?_) (fun j ↦ ?_) (fun j hj ↦ ?_) (fun j hj ↦ ?_) ?_ ?_ ?_ ?_ ?_ L₀ hgood
  · show (env.bind v (elo + j)).eval (Γ.cur.shift _ W).phys = _
    rw [shift_phys, hoff, hWp, (envAgreeOn_bind env hvΓ _).eval (fun x hx ↦ phys_mem_freeVars hx)]
  · show (env.bind v (elo + j)).eval (Γ.cur.shift _ W).logical = _
    rw [shift_logical, hoff, hWl,
      (envAgreeOn_bind env hvΓ _).eval (fun x hx ↦ logical_mem_freeVars hx)]
  · have hpit := (hpitch (env.bind v (elo + j)) (by rw [Env.eval_bind_self, hlo'']; omega)
      (by rw [Env.eval_bind_self, hhi'']; omega)).2.1
    rw [hWp] at hpit
    exact hpit
  · have hpit := (hpitch (env.bind v (elo + j)) (by rw [Env.eval_bind_self, hlo'']; omega)
      (by rw [Env.eval_bind_self, hhi'']; omega)).2.2.1
    rw [hWl] at hpit
    exact hpit
  · show env.eval (Γ.cur.shift _ W).phys = _
    rw [shift_phys, Env.eval_sub, hlo', hhi']
  · show env.eval (Γ.cur.shift _ W).logical = _
    rw [shift_logical, Env.eval_sub, hlo', hhi']
  · intro j s p hs
    rcases List.mem_append.mp hs with hs | hs
    · exact absurd hs (not_bound_barriers _ s p)
    · exact ⟨hs, (envAgreeOn_bind env hvΓ _).eval (fun x hx ↦ ports_mem_freeVars
        (List.mem_flatMap.mpr ⟨_, hs, by simp [PEntry.freeVars, hx]⟩))⟩
  · intro s p hs
    rcases List.mem_append.mp hs with hs | hs
    · exact absurd hs (not_bound_barriers _ s p)
    · exact hs
  · intro j hj L hL
    exact ih _ _ (agrees_bind_source hA hvd _)
      (visible_bind hvis (hbind v (List.mem_cons_self ..)) _) hglob
      (fun x hx ↦ hbind x (List.mem_cons_of_mem _ hx))
      (fun f hf ↦ by
        rcases List.mem_cons.mp hf with rfl | hf
        · show _ ∧ _
          rw [Env.eval_bind_self, hlo'', hhi'']; omega
        · exact factsHold_bind hvF _ hF f hf)
      (by rw [(envAgreeOn_bind env hvC _).eval (fun x hx ↦ hx)]; exact hC) L hL

end rules

/-- The invariant carried from the end of a body to a later state, the live ports coming from
an earlier state. -/
theorem Good.moveTo {env env' env₀ : Env} {Γ Γ' Γ₀ : LState} {L₀ L : Ledger} (h : Good env Γ L)
    (h₀ : Good env₀ Γ₀ L₀) (hg : Grows L₀ L)
    (hp : env.physAt Γ.cur.phys ≤ env'.physAt Γ'.cur.phys)
    (hl : env.frame.logical + env.eval Γ.cur.logical ≤ env'.frame.logical +
    env'.eval Γ'.cur.logical) (hports : ∀ s q, PEntry.bound s q ∈ Γ'.ports →
      PEntry.bound s q ∈ Γ₀.ports ∧ env'.frame.logical + env'.eval q = env₀.frame.logical +
      env₀.eval q) :
    Good env' Γ' L :=
  h.weaken hp hl (fun s q hs ↦ by
    obtain ⟨hs', he⟩ := hports s q hs
    rw [he]
    exact (h₀.ports s q hs').mono hg)

section rules2

variable {fam : String} {R : String → List String} {P : VarEnv} {π : Protocol} {nchecks : Nat}
  {sums : String → Option GSum} {call : ACall} {C : IdxExpr} {bound : Nat} {F : List Fact}

theorem allocSim_forDown {Γ Γb : LState} {v kv : String} {hi : IdxExpr} {b : VProg}
    {qb : Prog} {W : Cursors} {X' : List Entry} {blk : Nat} (hvd : v ≠ rvDatabase)
    (hk : reserved kv = true)
    (hhi : srcFree hi = true) (hkhi : kv ∉ hi.freeVars []) (hvhi : v ∉ hi.freeVars [])
    (hvk : v ≠ kv) (hvΓ : v ∉ Γ.freeVars) (hkΓ : kv ∉ Γ.freeVars) (hvW : v ∉ W.freeVars)
    (hkW : kv ∉ W.freeVars) (hvF : v ∉ factsFV F) (hkF : kv ∉ factsFV F)
    (hvC : v ∉ C.freeVars []) (hkC : kv ∉ C.freeVars [])
    (hpitch : ∀ env : Env, env.eval (.var kv) < env.eval hi →
      env.eval (.var v) + env.eval (.var kv) + 1 = env.eval hi →
      Cursors.Within env (Γ.trip sums b (.var kv) W).cur Γb.cur W)
    (ih : AllocSim fam R P call C bound (.range kv (.lit 0) hi :: .range v (.lit 0) hi :: F)
      (Γ.trip sums b (.var kv) W) Γb b qb) :
    AllocSim fam R P call C bound F Γ (Γ.afterLoopX sums b hi W blk X') (.forDown v hi b)
      (.forRange kv (.lit 0) hi (.forRange v (.sub (.sub hi (.lit 1)) (.var kv))
        (.add (.sub (.sub hi (.lit 1)) (.var kv)) (.lit 1)) qb)) := by
  intro vctx env hA hvis hglob hbind hF hC L₀ hgood
  set n := vctx.eval hi with hn
  have hhi' : env.eval hi = n := hA.eval hhi
  let envj : Nat → Env := fun j ↦ (env.bind kv j).bind v (n - 1 - j)
  have hagj : ∀ j, EnvAgreeOn Γ.freeVars env (envj j) := fun j ↦
    (envAgreeOn_bind env hkΓ j).trans (envAgreeOn_bind _ hvΓ _)
  have hagWj : ∀ j, EnvAgreeOn W.freeVars env (envj j) := fun j ↦
    (envAgreeOn_bind env hkW j).trans (envAgreeOn_bind _ hvW _)
  have hhij : ∀ j, (env.bind kv j).eval hi = n := fun j ↦
    ((envAgreeOn_bind env hkhi j).eval (fun x hx ↦ hx)).trans hhi'
  have hhijj : ∀ j, (envj j).eval hi = n := fun j ↦
    ((envAgreeOn_bind (env.bind kv j) hvhi _).eval (fun x hx ↦ hx)).trans (hhij j)
  have hkv : ∀ j, (envj j).eval (.var kv) = j := by
    intro j
    have hne : v ≠ kv := hvk
    show ScalarEnv.get ((envj j).vars ++ (envj j).globals) kv = j
    simp only [envj]
    rw [Env.bind_scope, Symbolic.ScalarEnv.get_cons, ite_eq_right hne]
    exact Env.eval_bind_self env kv j
  have hWp : ∀ j, (envj j).eval W.phys = env.eval W.phys := fun j ↦
    (hagWj j).eval (fun x hx ↦ by simp [Cursors.freeVars, hx])
  have hWl : ∀ j, (envj j).eval W.logical = env.eval W.logical := fun j ↦
    (hagWj j).eval (fun x hx ↦ by simp [Cursors.freeVars, hx])
  have hone : ∀ (e : Env) (x : IdxExpr), e.eval (.add x (.lit 1)) - e.eval x = 1 := by
    intro e x
    rw [Env.eval_add, Env.eval_lit]
    omega
  have hinner : ∀ j L, allocBody call (env.bind kv (0 + j))
      (.forRange v (.sub (.sub hi (.lit 1)) (.var kv))
        (.add (.sub (.sub hi (.lit 1)) (.var kv)) (.lit 1)) qb) L =
        allocBody call (envj j) qb L := by
    intro j L
    rw [allocBody_forRange, hone, show List.range 1 = [0] from rfl, allocTrips_singleton]
    simp only [envj, Env.eval_sub, Env.eval_lit, Nat.zero_add, Nat.add_zero, hhij,
      Env.eval_bind_self]
  rw [allocBody_forRange, hhi', Env.eval_lit, Nat.sub_zero]
  refine alloc_trips env Γ (Γ.trip sums b (.var kv) W) Γb _ envj _ n (env.eval W.phys)
    (env.eval W.logical) (fun _ ↦ rfl) (fun j ↦ ?_) (fun j ↦ ?_) (fun j hj ↦ ?_) (fun j hj ↦ ?_)
    ?_ ?_ ?_ ?_ ?_ L₀ hgood
  · show (envj j).eval (Γ.cur.shift _ W).phys = _
    rw [shift_phys, hkv, hWp, (hagj j).eval (fun x hx ↦ phys_mem_freeVars hx)]
  · show (envj j).eval (Γ.cur.shift _ W).logical = _
    rw [shift_logical, hkv, hWl, (hagj j).eval (fun x hx ↦ logical_mem_freeVars hx)]
  · have hvj : (envj j).eval (.var v) = n - 1 - j := Env.eval_bind_self _ v _
    have hpit := (hpitch (envj j) (by rw [hkv, hhijj]; exact hj)
      (by rw [hkv, hhijj, hvj]; omega)).2.1
    rw [hWp] at hpit
    exact hpit
  · have hvj : (envj j).eval (.var v) = n - 1 - j := Env.eval_bind_self _ v _
    have hpit := (hpitch (envj j) (by rw [hkv, hhijj]; exact hj)
      (by rw [hkv, hhijj, hvj]; omega)).2.2.1
    rw [hWl] at hpit
    exact hpit
  · show env.eval (Γ.cur.shift _ W).phys = _
    rw [shift_phys, hhi']
  · show env.eval (Γ.cur.shift _ W).logical = _
    rw [shift_logical, hhi']
  · intro j s p hs
    rcases List.mem_append.mp hs with hs | hs
    · exact absurd hs (not_bound_barriers _ s p)
    · exact ⟨hs, (hagj j).eval (fun x hx ↦ ports_mem_freeVars
        (List.mem_flatMap.mpr ⟨_, hs, by simp [PEntry.freeVars, hx]⟩))⟩
  · intro s p hs
    rcases List.mem_append.mp hs with hs | hs
    · exact absurd hs (not_bound_barriers _ s p)
    · exact hs
  · intro j hj L hL
    have hvj : (envj j).eval (.var v) = n - 1 - j := Env.eval_bind_self _ v _
    obtain ⟨L', h1, h2, h3⟩ := ih _ (envj j)
      (agrees_bind_source (agrees_bind_reserved hA hk j) hvd _)
      (visible_bind hvis (hbind v (List.mem_cons_self ..)) _) hglob
      (fun x hx ↦ hbind x (List.mem_cons_of_mem _ hx))
      (fun f hf ↦ by
        rcases List.mem_cons.mp hf with rfl | hf
        · show _ ∧ _
          rw [hkv, hhijj, Env.eval_lit]; omega
        rcases List.mem_cons.mp hf with rfl | hf
        · show _ ∧ _
          rw [hvj, hhijj, Env.eval_lit]; omega
        · exact factsHold_bind hvF _ (factsHold_bind hkF j hF) f hf)
      (by
        rw [(envAgreeOn_bind (env.bind kv j) hvC _).eval (fun x hx ↦ hx),
          (envAgreeOn_bind env hkC j).eval (fun x hx ↦ hx)]
        exact hC) L hL
    exact ⟨L', (hinner j L).trans h1, h2, h3⟩

end rules2

section rules3

variable {fam : String} {R : String → List String} {P : VarEnv} {π : Protocol} {nchecks : Nat}
  {sums : String → Option GSum} {call : ACall} {C : IdxExpr} {bound : Nat} {F : List Fact}

theorem allocSim_ite {Γ Γ₁ Γ₂ : LState} {p : GPred} {a b : VProg} {qa qb : Prog}
    {g : IdxExpr} {gv ev : String}
    (hg : ∀ (σ : VarEnv) (aenv : ArrEnv), g.eval σ aenv = if p.eval σ aenv then 1 else 0)
    (hgfree : srcFree g = true) (hgv : reserved gv = true) (hev : reserved ev = true)
    (hgvΓ : gv ∉ Γ.freeVars)
    (hevΓ : ev ∉ (⟨Γ₁.cur, Γ.recs, Γ.ports, Γ₁.blk, Γ.mirror⟩ : LState).freeVars)
    (hgvF : gv ∉ factsFV F) (hevF : ev ∉ factsFV F)
    (hgvC : gv ∉ C.freeVars []) (hevC : ev ∉ C.freeVars [])
    (ha : Lays fam π nchecks sums C (.nz g :: F) Γ a qa Γ₁)
    (hb : Lays fam π nchecks sums C (.nz (.sub (.lit 1) g) :: F)
    ⟨Γ₁.cur, Γ.recs, Γ.ports, Γ₁.blk, Γ.mirror⟩ b qb Γ₂)
    (hgv₁ : gv ∉ Γ₁.cur.freeVars) (hev₂ : ev ∉ Γ₂.cur.freeVars)
    (iha : AllocSim fam R P call C bound (.nz g :: F) Γ Γ₁ a qa)
    (ihb : AllocSim fam R P call C bound (.nz (.sub (.lit 1) g) :: F)
      ⟨Γ₁.cur, Γ.recs, Γ.ports, Γ₁.blk, Γ.mirror⟩ Γ₂ b qb) :
    AllocSim fam R P call C bound F Γ
      { Γ₂ with recs := (written sums a ++ written sums b).map .barrier ++ Γ.recs
                ports := (pmasks sums a ++ pmasks sums b) ++ Γ.ports }
      (.ite p a b)
      (.seq (.forRange gv (.lit 0) g qa) (.forRange ev (.lit 0) (.sub (.lit 1) g) qb)) := by
  intro vctx env hA hvis hglob hbind hF hC L₀ hgood
  have hgeval : env.eval g = if p.eval vctx.scope vctx.aenv then 1 else 0 := by
    rw [hA.eval hgfree]; exact hg _ _
  have hcurP : ∀ (x : String) (m : Nat) (c : Cursors), x ∉ c.freeVars →
      (env.bind x m).eval c.phys = env.eval c.phys := fun x m c hx ↦
    (envAgreeOn_bind env hx m).eval (fun y hy ↦ by simp [Cursors.freeVars, hy])
  have hcurL : ∀ (x : String) (m : Nat) (c : Cursors), x ∉ c.freeVars →
      (env.bind x m).eval c.logical = env.eval c.logical := fun x m c hx ↦
    (envAgreeOn_bind env hx m).eval (fun y hy ↦ by simp [Cursors.freeVars, hy])
  have hfinal : ∀ s q, PEntry.bound s q ∈ (pmasks sums a ++ pmasks sums b) ++ Γ.ports →
      PEntry.bound s q ∈ Γ.ports ∧
        env.frame.logical + env.eval q = env.frame.logical + env.eval q := by
    intro s q hs
    rcases List.mem_append.mp hs with hs | hs
    · rcases List.mem_append.mp hs with hs | hs
      · exact (show False from pmasks_inert _ a _ hs).elim
      · exact (show False from pmasks_inert _ b _ hs).elim
    · exact ⟨hs, rfl⟩
  by_cases hp : p.eval vctx.scope vctx.aenv = true
  · rw [hp, ite_eq_left rfl] at hgeval
    have hgb : (env.bind gv 0).eval g = env.eval g :=
      (envAgreeOn_bind env (not_mem_of_srcFree hgfree hgv) 0).eval (fun x hx ↦ hx)
    have hCb : (env.bind gv 0).eval C = env.eval C :=
      (envAgreeOn_bind env hgvC 0).eval (fun x hx ↦ hx)
    obtain ⟨L₁, h1, hg1, hr1⟩ := iha vctx (env.bind gv 0) (agrees_bind_reserved hA hgv 0)
      (hvis.mono fun x hx ↦ vbelow_ite_left hx)
      hglob (fun x hx hx' ↦ hbind x (List.mem_append_left _ hx) (vbelow_ite_left hx'))
      (fun f hf ↦ by
        rcases List.mem_cons.mp hf with rfl | hf
        · show (env.bind gv 0).eval g ≠ 0
          rw [hgb, hgeval]; exact one_ne_zero
        · exact factsHold_bind hgvF 0 hF f hf)
      (by rw [hCb]; exact hC) L₀ (hgood.congr (envAgreeOn_bind env hgvΓ 0))
    refine ⟨L₁, allocBody_seq (L₁ := L₁) ?_ ?_, hg1.moveTo hgood hr1 ?_ ?_ hfinal, hr1⟩
    · rw [allocBody_forRange, hgeval, Env.eval_lit, show List.range (1 - 0) = [0] from rfl,
        allocTrips_singleton]
      exact h1
    · simp only [allocBody_forRange, Env.eval_sub, Env.eval_lit, hgeval]
      rfl
    · simp only [Env.physAt]
      rw [hcurP gv 0 Γ₁.cur hgv₁]
      exact Nat.add_le_add_left (lays_phys env hb) _
    · rw [hcurL gv 0 Γ₁.cur hgv₁]
      exact Nat.add_le_add_left (lays_logical env hb) _
  · rw [ite_eq_right hp] at hgeval
    have hgb : (env.bind ev 0).eval g = env.eval g :=
      (envAgreeOn_bind env (not_mem_of_srcFree hgfree hev) 0).eval (fun x hx ↦ hx)
    have hCb : (env.bind ev 0).eval C = env.eval C :=
      (envAgreeOn_bind env hevC 0).eval (fun x hx ↦ hx)
    have hstart : Good env ⟨Γ₁.cur, Γ.recs, Γ.ports, Γ₁.blk, Γ.mirror⟩ L₀ :=
      hgood.moveTo hgood (Grows.refl _)
        (Nat.add_le_add_left (lays_phys env ha) _)
        (Nat.add_le_add_left (lays_logical env ha) _) (fun s q hs ↦ ⟨hs, rfl⟩)
    obtain ⟨L₂, h2, hg2, hr2⟩ := ihb vctx (env.bind ev 0) (agrees_bind_reserved hA hev 0)
      (hvis.mono fun x hx ↦ vbelow_ite_right hx)
      hglob (fun x hx hx' ↦ hbind x (List.mem_append_right _ hx) (vbelow_ite_right hx'))
      (fun f hf ↦ by
        rcases List.mem_cons.mp hf with rfl | hf
        · show (env.bind ev 0).eval (.sub (.lit 1) g) ≠ 0
          rw [Env.eval_sub, Env.eval_lit, hgb, hgeval]; exact one_ne_zero
        · exact factsHold_bind hevF 0 hF f hf)
      (by rw [hCb]; exact hC) L₀ (hstart.congr (envAgreeOn_bind env hevΓ 0))
    refine ⟨L₂, allocBody_seq (L₁ := L₀) ?_ ?_, hg2.moveTo hgood hr2 ?_ ?_ hfinal, hr2⟩
    · simp only [allocBody_forRange, Env.eval_lit, hgeval]
      rfl
    · rw [allocBody_forRange, Env.eval_sub, Env.eval_lit, Env.eval_lit, hgeval,
        show List.range (1 - 0 - 0) = [0] from rfl, allocTrips_singleton]
      exact h2
    · simp only [Env.physAt]
      rw [hcurP ev 0 Γ₂.cur hev₂]
      exact le_refl _
    · rw [hcurL ev 0 Γ₂.cur hev₂]
      exact le_refl _

theorem allocSim_guard {Γ Γ₁ : LState} {s : CSite} {b : VProg} {q : Prog} {sels : List CSel}
    (ih : AllocSim fam R P call C bound F Γ Γ₁ b q) :
    AllocSim fam R P call C bound F Γ
      { Γ₁ with recs := (written sums b).map .barrier ++ Γ.recs
                ports := pmasks sums b ++ Γ.ports } (.guard s b) (.guard sels q) := by
  intro vctx env hA hvis hglob hbind hF hC L₀ hgood
  obtain ⟨L₁, h1, hg1, _⟩ := ih vctx env hA hvis hglob hbind hF hC L₀ hgood
  refine ⟨{ L₁ with physLive := L₀.physLive, logLive := L₀.logLive }, by simp only [allocBody, h1],
    ⟨hg1.phys, hg1.log, fun s2 q hs ↦ ?_⟩, fun j hj ↦ hj⟩
  rcases List.mem_append.mp hs with hs | hs
  · exact (show False from pmasks_inert _ b _ hs).elim
  · exact hgood.ports s2 q hs


/-- A-Toffoli allocates as its program does: its port masks name no block. -/
theorem allocSim_toff {Γ Γ₁ : LState} {a b t : FormalRV.QParamQEC.Syntax.LFactor}
    {pre : Option FormalRV.Compile.Passes.Select.Quart} {x₁ : FormalRV.Compile.Passes.Select.Quart}
    {us : List FormalRV.Compile.Passes.Select.TUnit}
    {ns : List FormalRV.Compile.Passes.Select.Quart}
    {x₂ : FormalRV.Compile.Passes.Select.Quart} {post : Option FormalRV.Compile.Passes.Select.Quart}
    {q : Prog} {rd : FormalRV.PPM.Prog.PKind → Bool} (hports : ∃ ppre, Γ₁.ports = ppre ++ Γ.ports ∧
      ∀ env, PMaskedBy env ppre
      (pmasks sums (FormalRV.Compile.Passes.Readout.toffVR rd a b t pre x₁ us ns x₂ post)))
    (ih : AllocSim fam R P call C bound F Γ Γ₁
      (FormalRV.Compile.Passes.Readout.toffVR rd a b t pre x₁ us ns x₂ post) q) :
    AllocSim fam R P call C bound F Γ
      { Γ₁ with recs := (FormalRV.Compile.Passes.Select.toffRecords pre x₁ us ns x₂ post).map .barrier ++ Γ.recs
                ports := (FormalRV.Compile.Passes.Select.toffPorts pre x₁ us ns x₂ post).map .mask ++
                  Γ.ports }
      (.leaf (.toffoli a b t pre x₁ us ns x₂ post)) q := by
  intro vctx env hA _ hglob _ hF hC L₀ hgood
  obtain ⟨ppre, hppre, -⟩ := hports
  obtain ⟨L₁, h1, hg1, hgr⟩ := ih vctx env hA
    (fun x hx ↦ by
      simp [FormalRV.Compile.Passes.Select.vbelow, FormalRV.Compile.Passes.Readout.toffVR,
        vcalls_leavesV] at hx) hglob
    (fun x hx ↦ by simp [FormalRV.Compile.Passes.Readout.toffVR, vbinders_leavesV] at hx) hF hC L₀
    hgood
  refine ⟨L₁, h1, ⟨hg1.phys, hg1.log, fun s2 q₂ hs ↦ ?_⟩, hgr⟩
  rcases List.mem_append.mp hs with hs | hs
  · obtain ⟨a₀, -, h⟩ := List.mem_map.mp hs
    cases h
  · exact hg1.ports s2 q₂ (by rw [hppre]; exact List.mem_append_right _ hs)

theorem allocSim_measure {Γ : LState} {ops : List Operand} {dst : CSite} {target : LTarget}
    (wd reserve : IdxExpr) (htarget : portTarget fam Γ.ports ops = some target)
    (hreserve : ∀ env : Env, env.eval wd ≤ env.eval reserve) :
    AllocSim fam R P call C bound F Γ
      { cur := Γ.cur.advance π reserve, recs := .bound dst (Γ.cur.selector π) :: Γ.recs
        ports := Γ.ports, blk := Γ.blk + 1, mirror := Γ.mirror } (.leaf (.measure ops dst))
      (surgeryBlock target (Γ.cur.merged π target Γ.blk) (.lit π.rounds)
        (Γ.cur.syndrome wd) (Γ.cur.parent π wd)) :=
  fun _ env hA _ _ _ _ _ L hgood ↦ alloc_surgery call env Γ L π target wd reserve dst
    (hreserve env) hgood (portTarget_live hA.family hA.lfam hgood htarget)

/-- The store after a measurement allocates nothing and names no qubit. -/
theorem allocSim_measureStore {Γ : LState} {ops : List Operand} {dst : CSite} {target : LTarget}
    (wd reserve : IdxExpr) (htarget : portTarget fam Γ.ports ops = some target)
    (hreserve : ∀ env : Env, env.eval wd ≤ env.eval reserve) :
    AllocSim fam R P call C bound F Γ
      { cur := Γ.cur.advance π reserve, recs := .bound dst (Γ.cur.selector π) :: Γ.recs
        ports := Γ.ports, blk := Γ.blk + 1, mirror := Γ.mirror } (.leaf (.measure ops dst))
      (.seq (surgeryBlock target (Γ.cur.merged π target Γ.blk) (.lit π.rounds)
          (Γ.cur.syndrome wd) (Γ.cur.parent π wd))
        (.stmt (.storeSrc dst.reg dst.idx (.bits .cRec (Γ.cur.selector π) 0)))) := by
  have hm : AllocSim fam R P call C bound F Γ
      { cur := Γ.cur.advance π reserve, recs := .bound dst (Γ.cur.selector π) :: Γ.recs
        ports := Γ.ports, blk := Γ.blk + 1, mirror := Γ.mirror } (.leaf (.measure ops dst))
      (surgeryBlock target (Γ.cur.merged π target Γ.blk) (.lit π.rounds)
        (Γ.cur.syndrome wd) (Γ.cur.parent π wd)) := allocSim_measure wd reserve htarget hreserve
  intro vctx env hA hvis hglob hbind hF hC L hgood
  obtain ⟨L', h1, hg, hgr⟩ := hm vctx env hA hvis hglob hbind hF hC L hgood
  exact ⟨L', allocBody_seq h1 rfl, hg, hgr⟩

/-- The readout allocates nothing: it names the port's block, which is live, and hides the
port. -/
theorem allocSim_readout {Γ : LState} {e : IdxExpr} {kind : FormalRV.PPM.Prog.PKind} {dst : CSite}
    {f : LFactor} {w : Nat} (htarget : portTarget fam Γ.ports [.port e kind] = some [f]) :
    AllocSim fam R P call C bound F Γ (Γ.afterReadout dst e w) (.leaf (.readout e kind dst))
      (readoutBlock f (Γ.cur.readoutBand w)) := by
  intro _ env hA _ _ _ _ _ L hgood
  refine ⟨L, allocBody_seq (useTarget_ok (portTarget_live hA.family hA.lfam hgood htarget)) rfl,
    ⟨hgood.phys, hgood.log, fun s p hs ↦ ?_⟩, Grows.refl L⟩
  simp only [LState.afterReadout, List.mem_cons] at hs
  rcases hs with h | h
  · cases h
  · exact hgood.ports s p h

theorem allocSim_readoutStore {Γ : LState} {e : IdxExpr} {kind : FormalRV.PPM.Prog.PKind}
    {dst : CSite} {f : LFactor} {w : Nat}
    (htarget : portTarget fam Γ.ports [.port e kind] = some [f]) :
    AllocSim fam R P call C bound F Γ (Γ.afterReadout dst e w) (.leaf (.readout e kind dst))
      (.seq (readoutBlock f (Γ.cur.readoutBand w))
        (.stmt (.storeSrc dst.reg dst.idx (.bits .cRec (Γ.cur.readoutBand w) 0)))) := by
  intro vctx env hA hvis hglob hbind hF hC L hgood
  obtain ⟨L', h1, hg, hgr⟩ := allocSim_readout (dst := dst) (w := w) (call := call) (C := C)
    (bound := bound) (F := F) (R := R) (P := P) htarget vctx env hA hvis hglob hbind hF hC L hgood
  exact ⟨L', allocBody_seq h1 rfl, hg, hgr⟩

theorem allocSim_frame {Γ : LState} {ops : List Operand} {target : LTarget}
    (htarget : portTarget fam Γ.ports ops = some target) :
    AllocSim fam R P call C bound F Γ Γ (.leaf (.frame ops)) (.stmt (.frame target)) :=
  fun _ _ hA _ _ _ _ _ L hgood ↦
    ⟨L, useTarget_ok (portTarget_live hA.family hA.lfam hgood htarget), hgood, Grows.refl L⟩

theorem allocSim_condFrame {Γ : LState} {s : CSite} {ops : List Operand} {target : LTarget}
    {sels : List CSel} (htarget : portTarget fam Γ.ports ops = some target) :
    AllocSim fam R P call C bound F Γ Γ (.leaf (.condFrame s ops))
      (.stmt (.condFrame sels target)) :=
  fun _ _ hA _ _ _ _ _ L hgood ↦
    ⟨L, useTarget_ok (portTarget_live hA.family hA.lfam hgood htarget), hgood, Grows.refl L⟩

theorem allocSim_rotate {Γ : LState} {ng : Bool} {ops : List Operand}
    {exp magic al ah cl ch : IdxExpr} {target : LTarget}
    (htarget : portTarget fam Γ.ports ops = some target) :
    AllocSim fam R P call C bound F Γ (Γ.afterRot ah ch)
    (.leaf (.rotate ng ops exp magic al ah cl ch))
      (.stmt (.ppmRot (Γ.cur.rotSpec π ng target exp magic al ah cl ch))) := by
  intro _ env hA _ _ _ _ _ L hgood
  have hbelow : ∀ j ∈ L.phys, j.empty = true ∨ j.2 ≤ env.physAt Γ.cur.phys := hgood.phys
  have hfresh : ∀ j ∈ L.phys, j.empty = true ∨
      j.2 ≤ (physIv env ⟨.add Γ.cur.phys al, .add Γ.cur.phys ah⟩).1 := fun j hj ↦
    (hbelow j hj).imp id (fun h ↦ by
      simp only [physIv, Env.physAt, Env.eval_add] at h ⊢; omega)
  have hr : (Γ.cur.rotSpec π ng target exp magic al ah cl ch).ranc =
      ⟨.add Γ.cur.phys al, .add Γ.cur.phys ah⟩ := rfl
  refine ⟨{ L with phys := physIv env ⟨.add Γ.cur.phys al, .add Γ.cur.phys ah⟩ :: L.phys
                   physLive := physIv env ⟨.add Γ.cur.phys al, .add Γ.cur.phys ah⟩ :: L.physLive },
    ?_, ⟨fun i hi ↦ ?_, hgood.log, hgood.ports⟩, fun j hj ↦ hj⟩
  · show (useTarget _ env target L >>= fun L ↦ allocPhys _ _ L) = _
    rw [useTarget_ok (portTarget_live hA.family hA.lfam hgood htarget), ok_bind, hr,
      allocPhys_ok hfresh]
  · rcases List.mem_cons.mp hi with rfl | hi
    · exact Or.inr (le_refl _)
    · exact (hbelow i hi).imp id (fun h ↦ by
        simp only [LState.afterRot, Env.physAt, Env.eval_add] at h ⊢; omega)

theorem allocSim_prepare {Γ : LState} {sp : FormalRV.QParamPPM.MagicSpecies} {slot : IdxExpr} :
    AllocSim fam R P call C bound F Γ (Γ.afterPrep sp slot) (.leaf (.prepare sp slot))
      (.seq (.stmt (.alloc .logical (Γ.cur.prepBand sp)))
      (.stmt (prepStmt sp (Γ.cur.prepBand sp)))) := by
  intro _ env _ _ _ _ _ _ L hgood
  set l := env.frame.logical + env.eval Γ.cur.logical with hl
  set ar := FormalRV.Compile.PreparationExecution.arity sp with har
  have hiv : logIv env (Γ.cur.prepBand sp) = (l, l + ar) := by
    simp only [logIv, Cursors.prepBand, Env.eval_add, Env.eval_lit, hl, har, Nat.add_assoc]
  let L1 : Ledger := { L with log := (l, l + ar) :: L.log, logLive := (l, l + ar) :: L.logLive }
  have hlive : ∃ j ∈ L1.logLive, Iv.inside (l, l + ar) j = true :=
    ⟨(l, l + ar), List.mem_cons_self .., Iv.inside_self _⟩
  have e1 : allocBody call env (.stmt (.alloc .logical (Γ.cur.prepBand sp))) L = .ok L1 := by
    show allocLog _ (logIv env (Γ.cur.prepBand sp)) L = _
    rw [hiv]
    exact allocLog_ok hgood.log
  have e2 : allocBody call env (.stmt (prepStmt sp (Γ.cur.prepBand sp))) L1 = .ok L1 := by
    cases sp <;>
    · show useLog _ (logIv env (Γ.cur.prepBand _)) L1 = _
      rw [hiv]
      exact useLog_ok hlive
  have hg : Grows L L1 := fun j hj ↦ List.mem_cons_of_mem _ hj
  refine ⟨L1, allocBody_seq e1 e2, ⟨hgood.phys, fun i hi ↦ ?_, fun s q hs ↦ ?_⟩, hg⟩
  · have hle : l + ar ≤ env.frame.logical + env.eval (Γ.afterPrep sp slot).cur.logical := by
      simp only [LState.afterPrep, Env.eval_add, Env.eval_lit, hl, har]
      omega
    rcases List.mem_cons.mp hi with rfl | hi
    · exact Or.inr hle
    · exact (hgood.log i hi).imp id (fun h ↦ by omega)
  · rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨i, hi, he⟩ := List.mem_map.mp hs
      simp only [PEntry.bound.injEq] at he
      obtain ⟨_, rfl⟩ := he
      have hi2 : i < ar := List.mem_range.mp hi
      refine ⟨(l, l + ar), List.mem_cons_self .., ?_⟩
      simp only [Iv.inside, Env.eval_add, Env.eval_lit, hl, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq]
      right
      omega
    · exact (hgood.ports s q hs).mono hg

/-! ### Blocks between earlier bands

R1 prints a teleported `CCZ`'s fix-ups in the reverse of the order it lays them out, so a fix-up's
walk finds bands above its own region as well as below it.  The walks below only need every earlier
band to lie outside the region they allocate in. -/

theorem allocPhys_ok' {w : String} {i : Iv} {L : Ledger}
    (h : ∀ j ∈ L.phys, j.empty = true ∨ j.2 ≤ i.1 ∨ i.2 ≤ j.1) :
    allocPhys w i L = .ok { L with phys := i :: L.phys, physLive := i :: L.physLive } := by
  unfold allocPhys
  rw [ite_eq_left]
  refine List.all_eq_true.mpr fun j hj ↦ ?_
  rcases h j hj with h1 | h1 | h1 <;> simp [Iv.apart, h1]

theorem allocLog_ok' {w : String} {i : Iv} {L : Ledger}
    (h : ∀ j ∈ L.log, j.empty = true ∨ j.2 ≤ i.1 ∨ i.2 ≤ j.1) :
    allocLog w i L = .ok { L with log := i :: L.log, logLive := i :: L.logLive } := by
  unfold allocLog
  rw [ite_eq_left]
  refine List.all_eq_true.mpr fun j hj ↦ ?_
  rcases h j hj with h1 | h1 | h1 <;> simp [Iv.apart, h1]

theorem allocStmt_extract' {env : Env} {r : IdxExpr} {site : ExtractSite} {a : Band} {L : Ledger}
    (ha : site.eanc = some a) (hw : width env a = width env site.edst)
    (hfresh : ∀ j ∈ L.phys, j.empty = true ∨ j.2 ≤ (physIv env a).1 ∨ (physIv env a).2 ≤ j.1) :
    allocStmt env (.extract r (some site)) L =
      .ok { L with phys := physIv env a :: L.phys, physLive := physIv env a :: L.physLive } := by
  simp only [allocStmt, ha]
  rw [sized_ok (by simp [hw]), ok_bind, allocPhys_ok' hfresh]

/-- **A surgery block between earlier bands**: every earlier physical band lies below its cursor
or above its reservation; it allocates inside, and leaves the logical ledger alone. -/
theorem alloc_surgery' (call : ACall) (env : Env) (cur : Cursors) (blk : Nat) (L : Ledger)
    (π : Protocol) (target : LTarget) (wd reserve : IdxExpr) (hres : env.eval wd ≤ env.eval reserve)
    (hphys : ∀ j ∈ L.phys, j.empty = true ∨ j.2 ≤ env.physAt cur.phys ∨
      env.physAt (cur.advance π reserve).phys ≤ j.1)
    (ht : TargetLive env target L) :
    ∃ L', allocBody call env (surgeryBlock target (cur.merged π target blk) (.lit π.rounds)
        (cur.syndrome wd) (cur.parent π wd)) L = .ok L' ∧
      L'.log = L.log ∧ L'.logLive = L.logLive ∧
      ∀ j ∈ L'.phys, j ∈ L.phys ∨
        (env.physAt cur.phys ≤ j.1 ∧ j.2 ≤ env.physAt (cur.advance π reserve).phys) := by
  set m := cur.merged π target blk with hm
  set p := env.physAt cur.phys with hp
  set R := 2 * π.rounds with hR
  set w := env.eval wd with hw
  have hadv : env.physAt (cur.advance π reserve).phys = p + 1 + R + env.eval reserve := by
    simp [Env.physAt, Cursors.advance, Env.eval_add, hp, hR]; omega
  rw [hadv] at hphys ⊢
  have eh : physIv env m.manc = (p, p + 1) := by
    simp [physIv, hm, Cursors.merged, Cursors.helper, Env.physAt, Env.eval_add, hp]; omega
  have ec : physIv env m.mcheckAnc = (p + 1, p + 1 + R) := by
    simp [physIv, hm, Cursors.merged, Cursors.checks, Env.physAt, Env.eval_add, hp, hR]; omega
  have ew : physIv env (cur.parent π wd) = (p + 1 + R, p + 1 + R + w) := by
    simp [physIv, Cursors.parent, Cursors.checks, Env.physAt, Env.eval_add, hp, hR, hw]; omega
  let L1 : Ledger := { L with phys := (p, p + 1) :: L.phys, physLive := (p, p + 1) :: L.physLive }
  let L2 : Ledger := { L1 with phys := (p + 1, p + 1 + R) :: L1.phys
                               physLive := (p + 1, p + 1 + R) :: L1.physLive }
  let L3 : Ledger := { L2 with phys := (p + 1 + R, p + 1 + R + w) :: L2.phys
                               physLive := (p + 1 + R, p + 1 + R + w) :: L2.physLive }
  have e1 : allocBody call env (.stmt (.alloc .phys m.manc)) L = .ok L1 := by
    simp only [allocBody, allocStmt]
    rw [eh]
    exact allocPhys_ok' fun j hj ↦ (hphys j hj).imp id (Or.imp id (fun h ↦ by omega))
  have e2 : allocBody call env (.stmt (.prepPlus m.manc)) L1 = .ok L1 := by
    simp only [allocBody]
    refine allocStmt_prepPlus (by simp [hm, Cursors.merged, Cursors.helper, width_add_lit]) ?_
    rw [eh]; exact List.mem_cons_self ..
  have e3 : allocBody call env (.stmt (.alloc .phys m.mcheckAnc)) L1 = .ok L2 := by
    simp only [allocBody, allocStmt]
    rw [ec]
    refine allocPhys_ok' fun j hj ↦ ?_
    rcases List.mem_cons.mp hj with rfl | hj
    · exact Or.inr (Or.inl (le_refl _))
    · exact (hphys j hj).imp id (Or.imp (fun h ↦ by omega) (fun h ↦ by omega))
  have htL2 : TargetLive env target L2 := ht
  have e4 : allocBody call env (.stmt (.mergeOp target (some m))) L2 = .ok L2 := by
    simp only [allocBody]
    refine allocStmt_merge ?_ ?_ ?_ ?_ htL2
    · simp [hm, Cursors.merged, Cursors.helper, width_add_lit]
    · simp only [hm, Cursors.merged, Cursors.checks, Cursors.outcome]
      simp [width, Env.eval_add]
    · rw [eh]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    · rw [ec]; exact List.mem_cons_self ..
  have e5 : allocBody call env (.stmt (.extract (.lit π.rounds)
      (some (extractionSite target m.mname (cur.syndrome wd) (cur.parent π wd))))) L2 =
      .ok L3 := by
    simp only [allocBody]
    rw [allocStmt_extract' (a := cur.parent π wd) rfl ?_ ?_, ew]
    · simp [width, extractionSite, Cursors.parent, Cursors.syndrome, Env.eval_add]
    · rw [ew]
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact Or.inr (Or.inl (le_refl _))
      rcases List.mem_cons.mp hj with rfl | hj
      · exact Or.inr (Or.inl (by show p + 1 ≤ p + 1 + R; omega))
      · exact (hphys j hj).imp id (Or.imp (fun h ↦ by show j.2 ≤ p + 1 + R; omega)
          (fun h ↦ by show p + 1 + R + w ≤ j.1; omega))
  have e6 : ∀ (r : IdxExpr) (x : Option (FormalRV.QParamQEC.Syntax.CReg × Band)),
      allocBody call env (.stmt (.decode r x)) L3 = .ok L3 := fun _ _ ↦ rfl
  have e8 : allocBody call env (.stmt (.split (some { sblk := m.mname, yields := target }))) L3 =
      .ok L3 := by
    simp only [allocBody, allocStmt]
    exact useTarget_ok ht
  refine ⟨L3, ?_, rfl, rfl, fun j hj ↦ ?_⟩
  · unfold surgeryBlock
    exact allocBody_seq (allocBody_seq (allocBody_seq e1 e2) e3)
      (allocBody_seq (allocBody_seq (allocBody_seq (allocBody_seq e4 e5) (e6 _ _)) (e6 _ _)) e8)
  · rcases List.mem_cons.mp hj with rfl | hj
    · exact Or.inr ⟨by show p ≤ p + 1 + R; omega, by show p + 1 + R + w ≤ _; omega⟩
    rcases List.mem_cons.mp hj with rfl | hj
    · exact Or.inr ⟨by show p ≤ p + 1; omega, by show p + 1 + R ≤ _; omega⟩
    rcases List.mem_cons.mp hj with rfl | hj
    · exact Or.inr ⟨le_refl _, by show p + 1 ≤ _; omega⟩
    · exact Or.inl hj

/-- **A fused block between earlier bands**: its ancilla block and its physical region are free
of earlier bands; it allocates the block and bands inside the region. -/
theorem alloc_fused' (call : ACall) (env : Env) (hlfam : env.logicalFamily = "LogicalAncilla")
    (cur : Cursors) (blk : Nat) (π : Protocol) (c : LFactor) (ts : LTarget)
    (width₁ reserve₁ width₂ reserve₂ : IdxExpr) (w : Nat) (L : Ledger)
    (hdata : ∀ f ∈ c :: ts, ¬ (env.ground f).1 = env.logicalFamily)
    (hreserve₁ : env.eval width₁ ≤ env.eval reserve₁)
    (hreserve₂ : env.eval width₂ ≤ env.eval reserve₂)
    (hlog : ∀ j ∈ L.log, j.empty = true ∨ j.2 ≤ env.frame.logical + env.eval cur.logical ∨
      env.frame.logical + env.eval cur.logical + 1 ≤ j.1)
    (hphys : ∀ j ∈ L.phys, j.empty = true ∨ j.2 ≤ env.physAt cur.phys ∨
      env.physAt (cur.fused₄ π reserve₁ reserve₂ w).phys ≤ j.1) :
    ∃ L', allocBody call env (fusedBlock π c ts cur blk width₁ reserve₁ width₂ reserve₂ w) L =
        .ok L' ∧
      L'.log = (env.frame.logical + env.eval cur.logical,
        env.frame.logical + env.eval cur.logical + 1) :: L.log ∧
      L'.logLive = (env.frame.logical + env.eval cur.logical,
        env.frame.logical + env.eval cur.logical + 1) :: L.logLive ∧
      ∀ j ∈ L'.phys, j ∈ L.phys ∨
        (env.physAt cur.phys ≤ j.1 ∧ j.2 ≤ env.physAt (cur.fused₄ π reserve₁ reserve₂ w).phys) := by
  set l := env.frame.logical + env.eval cur.logical with hl
  have hiv : logIv env ⟨cur.logical, .add cur.logical (.lit 1)⟩ = (l, l + 1) := by
    simp only [logIv, Env.eval_add, Env.eval_lit, hl, Nat.add_assoc]
  let L0 : Ledger := { L with log := (l, l + 1) :: L.log, logLive := (l, l + 1) :: L.logLive }
  have hlive : Live L0 l := ⟨(l, l + 1), List.mem_cons_self .., Iv.inside_self _⟩
  have e1 : allocBody call env
      (.stmt (.alloc .logical ⟨cur.logical, .add cur.logical (.lit 1)⟩)) L = .ok L0 := by
    show allocLog _ (logIv env _) L = _
    rw [hiv]
    exact allocLog_ok' hlog
  have e2 : allocBody call env
      (.stmt (.prepState .plus ⟨cur.logical, .add cur.logical (.lit 1)⟩)) L0 = .ok L0 := by
    show useLog _ (logIv env _) L0 = _
    rw [hiv]
    exact useLog_ok ⟨(l, l + 1), List.mem_cons_self .., Iv.inside_self _⟩
  have hancl : ∀ kind, (env.ground (ancillaFactor cur.logical kind)).2.1 = l := by
    intro kind
    simp [Env.ground, ancillaFactor, hlfam, hl, Env.eval_lit]
  have ht₁ : TargetLive env [c, ancillaFactor cur.logical .z] L0 := by
    intro f hf hfam
    simp only [Env.target, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hf
    rcases hf with rfl | rfl
    · exact absurd hfam (hdata c (List.mem_cons_self ..))
    · rw [hancl]; exact hlive
  have hp₁ : env.physAt cur.fused₁.phys = env.physAt cur.phys := rfl
  have hp₂ : env.physAt (cur.fused₁.advance π reserve₁).phys ≤
      env.physAt (cur.fused₄ π reserve₁ reserve₂ w).phys := by
    simp only [Env.physAt, Cursors.fused₄, Cursors.fused₃, Cursors.fused₂, Cursors.fused₁,
      Cursors.advance, Env.eval_add, Env.eval_lit]
    omega
  obtain ⟨L1, e3, hl1, hll1, hph1⟩ := alloc_surgery' call env cur.fused₁ blk L0 π
    [c, ancillaFactor cur.logical .z] width₁ reserve₁ hreserve₁
    (fun j hj ↦ (hphys j hj).imp id (Or.imp (fun h ↦ by rw [hp₁]; exact h)
      (fun h ↦ le_trans hp₂ h))) ht₁
  have hp₃ : env.physAt ((cur.fused₂ π reserve₁).advance π reserve₂).phys =
      env.physAt (cur.fused₄ π reserve₁ reserve₂ w).phys := rfl
  have ht₂ : TargetLive env (ancillaFactor cur.logical .x :: ts) L1 := by
    intro f hf hfam
    simp only [Env.target, List.map_cons, List.mem_cons, List.mem_map] at hf
    rcases hf with rfl | ⟨f', hf', rfl⟩
    · rw [hancl]
      obtain ⟨j, hj, hin⟩ := hlive
      exact ⟨j, by rw [hll1]; exact hj, hin⟩
    · exact absurd hfam (hdata f' (List.mem_cons_of_mem _ hf'))
  obtain ⟨L2, e4, hl2, hll2, hph2⟩ := alloc_surgery' call env (cur.fused₂ π reserve₁) (blk + 1) L1 π
    (ancillaFactor cur.logical .x :: ts) width₂ reserve₂ hreserve₂
    (fun j hj ↦ by
      rcases hph1 j hj with h | ⟨_, h⟩
      · exact (hphys j h).imp id (Or.imp (fun h' ↦ by
          simp only [Env.physAt, Cursors.fused₂, Cursors.fused₁, Cursors.advance,
            Env.eval_add, Env.eval_lit] at h' ⊢; omega) (fun h' ↦ by rw [hp₃]; exact h'))
      · exact Or.inr (Or.inl h)) ht₂
  have hliveL2 : Live L2 l := by
    obtain ⟨j, hj, hin⟩ := hlive
    exact ⟨j, by rw [hll2, hll1]; exact hj, hin⟩
  have e5 : ∀ band : Band,
      allocBody call env (readoutBlock (ancillaFactor cur.logical .z) band) L2 = .ok L2 := by
    intro band
    refine allocBody_seq (useTarget_ok fun f hf _ ↦ ?_) rfl
    simp only [Env.target, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hf
    subst hf
    rw [hancl]
    exact hliveL2
  have e6 : ∀ (sels : List CSel) (fs : LTarget), (∀ f ∈ fs, f ∈ c :: ts) →
      allocBody call env (.stmt (.condFrame sels fs)) L2 = .ok L2 := by
    intro sels fs hfs
    refine useTarget_ok fun f' hf' hfam ↦ ?_
    simp only [Env.target, List.mem_map] at hf'
    obtain ⟨f, hf, rfl⟩ := hf'
    exact absurd hfam (hdata f (hfs f hf))
  refine ⟨L2, ?_, by rw [hl2, hl1], by rw [hll2, hll1], fun j hj ↦ ?_⟩
  · exact allocBody_seq (allocBody_seq (allocBody_seq (allocBody_seq e1 e2)
      (allocBody_seq e3 e4)) (e5 _))
      (allocBody_seq (allocBody_seq (e6 _ [c] (fun f hf ↦ by
        rw [List.mem_singleton.mp hf]; exact List.mem_cons_self ..))
        (e6 _ ts (fun f hf ↦ List.mem_cons_of_mem _ hf)))
        (e6 _ ts (fun f hf ↦ List.mem_cons_of_mem _ hf)))
  · rcases hph2 j hj with h | ⟨h1, h2⟩
    · rcases hph1 j h with h' | ⟨h1', h2'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨by rw [← hp₁]; exact h1', le_trans h2' hp₂⟩
    · refine Or.inr ⟨?_, by rw [← hp₃]; exact h2⟩
      simp only [Env.physAt, Cursors.fused₂, Cursors.fused₁, Cursors.advance, Env.eval_add,
        Env.eval_lit] at h1 ⊢
      omega

/-- **A-Ccz allocates soundly**: the three blocks of the `CCZ` state are fresh at the logical
cursor and delivered after they are allocated; the surgeries allocate as surgeries do; the
readouts name the live blocks and the frames data blocks only; each fix-up allocates its block
and bands between the bands of the fix-ups printed before it, and leaves scope after its guard. -/
theorem allocSim_ccz {Γ : LState} {v : VProg} {a b c : LFactor} {ports : List IdxExpr}
    {recs : List CSite} {wx wz : Nat} (wd : LTarget → IdxExpr × IdxExpr) (ha : a.lfam = fam)
    (hb : b.lfam = fam) (hc : c.lfam = fam)
    (hres : ∀ (t : LTarget) (env : Env), env.eval (wd t).1 ≤ env.eval (wd t).2) :
    AllocSim fam R P call C bound F Γ (Γ.afterCcz π wd a b c wx wz ports recs) v
      (cczPlan π wd a b c Γ.cur Γ.blk wx wz).1 := by
  intro _ env hA _ _ _ _ _ L hgood
  set l := env.frame.logical + env.eval Γ.cur.logical with hl
  set band : Band := ⟨Γ.cur.logical, .add Γ.cur.logical (.lit 3)⟩ with hband
  set ta : LTarget := [a, ancillaFactor (.add Γ.cur.logical (.lit 0)) .z] with hta
  set tb : LTarget := [b, ancillaFactor (.add Γ.cur.logical (.lit 1)) .z] with htb
  set tc : LTarget := [c, ancillaFactor (.add Γ.cur.logical (.lit 2)) .z] with htc
  set c₁ : Cursors := { Γ.cur with logical := .add Γ.cur.logical (.lit 3) } with hc₁
  set c₂ := c₁.advance π (wd ta).2 with hc₂
  set c₃ := c₂.advance π (wd tb).2 with hc₃
  set c₄ := c₃.advance π (wd tc).2 with hc₄
  set c₅ : Cursors := { c₄ with records := .add c₄.records (.lit wx) } with hc₅
  set c₆ : Cursors := { c₅ with records := .add c₅.records (.lit wx) } with hc₆
  set c₇ : Cursors := { c₆ with records := .add c₆.records (.lit wx) } with hc₇
  set c₈ := c₇.fused₄ π (wd [a, ancillaFactor c₇.logical .z]).2
    (wd [ancillaFactor c₇.logical .x, b]).2 wz with hc₈
  set c₉ := c₈.fused₄ π (wd [a, ancillaFactor c₈.logical .z]).2
    (wd [ancillaFactor c₈.logical .x, c]).2 wz with hc₉
  set cF := c₉.fused₄ π (wd [b, ancillaFactor c₉.logical .z]).2
    (wd [ancillaFactor c₉.logical .x, c]).2 wz with hcF
  set fbbc := fusedBlock π b [c] c₉ (Γ.blk + 7) (wd [b, ancillaFactor c₉.logical .z]).1
    (wd [b, ancillaFactor c₉.logical .z]).2 (wd [ancillaFactor c₉.logical .x, c]).1
    (wd [ancillaFactor c₉.logical .x, c]).2 wz with hfbbc
  set fbac := fusedBlock π a [c] c₈ (Γ.blk + 5) (wd [a, ancillaFactor c₈.logical .z]).1
    (wd [a, ancillaFactor c₈.logical .z]).2 (wd [ancillaFactor c₈.logical .x, c]).1
    (wd [ancillaFactor c₈.logical .x, c]).2 wz with hfbac
  set fbab := fusedBlock π a [b] c₇ (Γ.blk + 3) (wd [a, ancillaFactor c₇.logical .z]).1
    (wd [a, ancillaFactor c₇.logical .z]).2 (wd [ancillaFactor c₇.logical .x, b]).1
    (wd [ancillaFactor c₇.logical .x, b]).2 wz with hfbab
  have hplan : (cczPlan π wd a b c Γ.cur Γ.blk wx wz).1 = seqList [.stmt (.alloc .logical band),
      .stmt (.magic .cczState (.lit 1) (some band)),
      surgeryBlock ta (c₁.merged π ta Γ.blk) (.lit π.rounds) (c₁.syndrome (wd ta).1)
        (c₁.parent π (wd ta).1),
      surgeryBlock tb (c₂.merged π tb (Γ.blk + 1)) (.lit π.rounds) (c₂.syndrome (wd tb).1)
        (c₂.parent π (wd tb).1),
      surgeryBlock tc (c₃.merged π tc (Γ.blk + 2)) (.lit π.rounds) (c₃.syndrome (wd tc).1)
        (c₃.parent π (wd tc).1),
      readoutBlock (ancillaFactor (.add Γ.cur.logical (.lit 0)) .x) (c₄.readoutBand wx),
      readoutBlock (ancillaFactor (.add Γ.cur.logical (.lit 1)) .x) (c₅.readoutBand wx),
      readoutBlock (ancillaFactor (.add Γ.cur.logical (.lit 2)) .x) (c₆.readoutBand wx),
      .stmt (.condFrame [.bits .cRec (c₄.readoutBand wx) 0] [a]),
      .stmt (.condFrame [.bits .cRec (c₅.readoutBand wx) 0] [b]),
      .stmt (.condFrame [.bits .cRec (c₆.readoutBand wx) 0] [c]),
      .guard [.bits .cRec (c₁.selector π) 0] fbbc,
      .guard [.bits .cRec (c₂.selector π) 0] fbac,
      .guard [.bits .cRec (c₃.selector π) 0] fbab,
      .guard [.bits .cRec (c₁.selector π) 0]
        (.stmt (.condFrame [.bits .cRec (c₂.selector π) 0] [c])),
      .guard [.bits .cRec (c₁.selector π) 0]
        (.stmt (.condFrame [.bits .cRec (c₃.selector π) 0] [b])),
      .guard [.bits .cRec (c₂.selector π) 0]
        (.stmt (.condFrame [.bits .cRec (c₃.selector π) 0] [a]))] := rfl
  rw [hplan]
  /- The logical cursors and the physical ones. -/
  have hlog : ∀ (cc : Cursors) (r₁ r₂ : IdxExpr) (w : Nat),
      env.eval (cc.fused₄ π r₁ r₂ w).logical = env.eval cc.logical + 1 := by
    intro cc r₁ r₂ w
    simp only [Cursors.fused₄, Cursors.fused₃, Cursors.fused₂, Cursors.fused₁, Cursors.advance,
      Env.eval_add, Env.eval_lit]
  have hphys : ∀ (cc : Cursors) (r₁ r₂ : IdxExpr) (w : Nat),
      env.physAt cc.phys ≤ env.physAt (cc.fused₄ π r₁ r₂ w).phys := by
    intro cc r₁ r₂ w
    simp only [Env.physAt, Cursors.fused₄, Cursors.fused₃, Cursors.fused₂, Cursors.fused₁,
      Cursors.advance, Env.eval_add, Env.eval_lit]
    omega
  have hl₇ : env.frame.logical + env.eval c₇.logical = l + 3 := by
    simp only [hc₇, hc₆, hc₅, hc₄, hc₃, hc₂, hc₁, Cursors.advance, Env.eval_add, Env.eval_lit, hl]
    omega
  have hl₈ : env.frame.logical + env.eval c₈.logical = l + 4 := by rw [hc₈, hlog]; omega
  have hl₉ : env.frame.logical + env.eval c₉.logical = l + 5 := by rw [hc₉, hlog]; omega
  have hlF : env.frame.logical + env.eval cF.logical = l + 6 := by rw [hcF, hlog]; omega
  have hp₄₇ : env.physAt c₄.phys = env.physAt c₇.phys := rfl
  have hp₇₈ : env.physAt c₇.phys ≤ env.physAt c₈.phys := hphys _ _ _ _
  have hp₈₉ : env.physAt c₈.phys ≤ env.physAt c₉.phys := hphys _ _ _ _
  have hp₉F : env.physAt c₉.phys ≤ env.physAt cF.phys := hphys _ _ _ _
  /- The `CCZ` state's blocks. -/
  have hiv : logIv env band = (l, l + 3) := by
    simp only [logIv, hband, Env.eval_add, Env.eval_lit, hl, Nat.add_assoc]
  let L1 : Ledger := { L with log := (l, l + 3) :: L.log, logLive := (l, l + 3) :: L.logLive }
  have hg1 : Grows L L1 := fun j hj ↦ List.mem_cons_of_mem _ hj
  have e1 : allocBody call env (.stmt (.alloc .logical band)) L = .ok L1 := by
    show allocLog _ (logIv env _) L = _
    rw [hiv]
    exact allocLog_ok hgood.log
  have e2 : allocBody call env (.stmt (.magic .cczState (.lit 1) (some band))) L1 = .ok L1 := by
    show useLog _ (logIv env _) L1 = _
    rw [hiv]
    exact useLog_ok ⟨(l, l + 3), List.mem_cons_self .., Iv.inside_self _⟩
  have hlive : ∀ j, j < 3 → Live L1 (l + j) := by
    intro j hj
    refine ⟨(l, l + 3), List.mem_cons_self .., ?_⟩
    simp only [Iv.inside, Iv.empty, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    right; omega
  have hancl : ∀ (j : Nat) (kind : FormalRV.PPM.Prog.PKind),
      (env.ground (ancillaFactor (.add Γ.cur.logical (.lit j)) kind)).2.1 = l + j := by
    intro j kind
    simp [Env.ground, ancillaFactor, hA.lfam, hl, Env.eval_lit, Env.eval_add, Nat.add_assoc]
  have hdata : ∀ f : LFactor, f.lfam = fam → ¬ (env.ground f).1 = env.logicalFamily :=
    fun f hf h ↦ hA.family (by rw [← hf]; exact h)
  have htS : ∀ (f : LFactor) (j : Nat) (L' : Ledger), f.lfam = fam → j < 3 → Grows L1 L' →
      TargetLive env [f, ancillaFactor (.add Γ.cur.logical (.lit j)) .z] L' := by
    intro f j L' hf hj hg
    intro g hg' hfam
    simp only [Env.target, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hg'
    rcases hg' with rfl | rfl
    · exact absurd hfam (hdata f hf)
    · rw [hancl]; exact (hlive j hj).mono hg
  /- The three surgeries. -/
  have hgood₁ : Good env { Γ with cur := c₁ } L1 := by
    refine ⟨hgood.phys, fun i hi ↦ ?_, fun s p hs ↦ (hgood.ports s p hs).mono hg1⟩
    show i.empty = true ∨ i.2 ≤ env.frame.logical + env.eval c₁.logical
    have hle : l + 3 ≤ env.frame.logical + env.eval c₁.logical := by
      simp only [hc₁, Env.eval_add, Env.eval_lit, hl]
      omega
    rcases List.mem_cons.mp hi with rfl | hi
    · exact Or.inr hle
    · exact (hgood.log i hi).imp id (fun h ↦ by omega)
  obtain ⟨L2, e3, hgood₂, hg2⟩ := alloc_surgery call env { Γ with cur := c₁ } L1 π ta (wd ta).1
    (wd ta).2 ⟨.lit 0, .c⟩ (hres ta env) hgood₁ (htS a 0 L1 ha (by norm_num) (Grows.refl _))
  obtain ⟨L3, e4, hgood₃, hg3⟩ := alloc_surgery call env _ L2 π tb (wd tb).1 (wd tb).2
    ⟨.lit 0, .c⟩ (hres tb env) hgood₂ (htS b 1 L2 hb (by norm_num) hg2)
  obtain ⟨L4, e5, hgood₄, hg4⟩ := alloc_surgery call env _ L3 π tc (wd tc).1 (wd tc).2
    ⟨.lit 0, .c⟩ (hres tc env) hgood₃ (htS c 2 L3 hc (by norm_num) (hg2.trans hg3))
  have hg14 : Grows L1 L4 := hg2.trans (hg3.trans hg4)
  /- The readouts and the frames. -/
  have eR : ∀ (j : Nat) (band' : Band), j < 3 →
      allocBody call env (readoutBlock (ancillaFactor (.add Γ.cur.logical (.lit j)) .x) band') L4 =
        .ok L4 := by
    intro j band' hj
    refine allocBody_seq (useTarget_ok fun f hf _ ↦ ?_) rfl
    simp only [Env.target, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hf
    subst hf
    rw [hancl]
    exact (hlive j hj).mono hg14
  have eF : ∀ (L' : Ledger) (sels : List CSel) (f : LFactor), f.lfam = fam →
      allocBody call env (.stmt (.condFrame sels [f])) L' = .ok L' := by
    intro L' sels f hf
    refine useTarget_ok fun f' hf' hfam ↦ ?_
    simp only [Env.target, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hf'
    subst hf'
    exact absurd hfam (hdata f hf)
  have hguard : ∀ {s : List CSel} {q : Prog} {L' L'' : Ledger}, allocBody call env q L' = .ok L'' →
      allocBody call env (.guard s q) L' =
        .ok { L'' with physLive := L'.physLive, logLive := L'.logLive } := by
    intro s q L' L'' h
    simp only [allocBody, h]
  have eG : ∀ (L' : Ledger) (s₁ : List CSel) (s₂ : List CSel) (f : LFactor), f.lfam = fam →
      allocBody call env (.guard s₁ (.stmt (.condFrame s₂ [f]))) L' = .ok L' := by
    intro L' s₁ s₂ f hf
    exact hguard (eF L' s₂ f hf)
  /- The fix-ups: `bc` at `c₉`, then `ac` at `c₈`, then `ab` at `c₇`. -/
  have hlog₄ : ∀ j ∈ L4.log, j.empty = true ∨ j.2 ≤ l + 3 := by
    intro j hj
    rcases hgood₄.log j hj with h | h
    · exact Or.inl h
    · right
      have e4 : env.eval c₄.logical = env.eval Γ.cur.logical + 3 := by
        simp only [hc₄, hc₃, hc₂, hc₁, Cursors.advance, Env.eval_add, Env.eval_lit]
      change j.2 ≤ env.frame.logical + env.eval c₄.logical at h
      rw [e4] at h
      omega
  have hphys₄ : ∀ j ∈ L4.phys, j.empty = true ∨ j.2 ≤ env.physAt c₄.phys := hgood₄.phys
  have hfd : ∀ (p q : LFactor), p.lfam = fam → q.lfam = fam →
      ∀ f ∈ p :: [q], ¬ (env.ground f).1 = env.logicalFamily := by
    intro p q hp hq f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact hdata _ hp
    · exact hdata _ hq
  obtain ⟨M5, e12, hl5, hll5, hph5⟩ := alloc_fused' call env hA.lfam c₉ (Γ.blk + 7) π b [c]
    (wd [b, ancillaFactor c₉.logical .z]).1 (wd [b, ancillaFactor c₉.logical .z]).2
    (wd [ancillaFactor c₉.logical .x, c]).1 (wd [ancillaFactor c₉.logical .x, c]).2 wz L4
      (hfd b c hb hc) (hres _ env) (hres _ env)
    (fun j hj ↦ (hlog₄ j hj).imp id (fun h ↦ Or.inl (by rw [hl₉]; omega)))
    (fun j hj ↦ (hphys₄ j hj).imp id (fun h ↦ Or.inl (by omega)))
  let L5 : Ledger := { M5 with physLive := L4.physLive, logLive := L4.logLive }
  have e12' : allocBody call env (.guard [.bits .cRec (c₁.selector π) 0] fbbc) L4 = .ok L5 :=
    hguard e12
  obtain ⟨M6, e13, hl6, hll6, hph6⟩ := alloc_fused' call env hA.lfam c₈ (Γ.blk + 5) π a [c]
    (wd [a, ancillaFactor c₈.logical .z]).1 (wd [a, ancillaFactor c₈.logical .z]).2
    (wd [ancillaFactor c₈.logical .x, c]).1 (wd [ancillaFactor c₈.logical .x, c]).2 wz L5
      (hfd a c ha hc) (hres _ env) (hres _ env)
    (fun j hj ↦ by
      change j ∈ M5.log at hj
      rw [hl5] at hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact Or.inr (Or.inr (by simp only [hl₈, hl₉]; omega))
      · exact (hlog₄ j hj).imp id (fun h ↦ Or.inl (by rw [hl₈]; omega)))
    (fun j hj ↦ by
      change j ∈ M5.phys at hj
      rcases hph5 j hj with hj | ⟨h1, -⟩
      · exact (hphys₄ j hj).imp id (fun h ↦ Or.inl (by omega))
      · exact Or.inr (Or.inr h1))
  let L6 : Ledger := { M6 with physLive := L5.physLive, logLive := L5.logLive }
  have e13' : allocBody call env (.guard [.bits .cRec (c₂.selector π) 0] fbac) L5 = .ok L6 :=
    hguard e13
  obtain ⟨M7, e14, hl7, hll7, hph7⟩ := alloc_fused' call env hA.lfam c₇ (Γ.blk + 3) π a [b]
    (wd [a, ancillaFactor c₇.logical .z]).1 (wd [a, ancillaFactor c₇.logical .z]).2
    (wd [ancillaFactor c₇.logical .x, b]).1 (wd [ancillaFactor c₇.logical .x, b]).2 wz L6
      (hfd a b ha hb) (hres _ env) (hres _ env)
    (fun j hj ↦ by
      change j ∈ M6.log at hj
      rw [hl6] at hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact Or.inr (Or.inr (by simp only [hl₇, hl₈]; omega))
      change j ∈ M5.log at hj
      rw [hl5] at hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact Or.inr (Or.inr (by simp only [hl₇, hl₉]; omega))
      · exact (hlog₄ j hj).imp id (fun h ↦ Or.inl (by rw [hl₇]; omega)))
    (fun j hj ↦ by
      change j ∈ M6.phys at hj
      rcases hph6 j hj with hj | ⟨h1, -⟩
      · change j ∈ M5.phys at hj
        rcases hph5 j hj with hj | ⟨h1', -⟩
        · exact (hphys₄ j hj).imp id (fun h ↦ Or.inl (by omega))
        · exact Or.inr (Or.inr (le_trans hp₈₉ h1'))
      · exact Or.inr (Or.inr h1))
  let L7 : Ledger := { M7 with physLive := L6.physLive, logLive := L6.logLive }
  have e14' : allocBody call env (.guard [.bits .cRec (c₃.selector π) 0] fbab) L6 = .ok L7 :=
    hguard e14
  /- The whole plan, and the invariant after it. -/
  have hg47 : Grows L4 L7 := fun j hj ↦ hj
  refine ⟨L7, ?_, ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun s p hs ↦ ?_⟩, hg1.trans (hg14.trans hg47)⟩
  · exact allocBody_seq e1 (allocBody_seq e2 (allocBody_seq e3 (allocBody_seq e4
      (allocBody_seq e5 (allocBody_seq (eR 0 _ (by norm_num)) (allocBody_seq (eR 1 _ (by norm_num))
      (allocBody_seq (eR 2 _ (by norm_num)) (allocBody_seq (eF _ _ a ha)
      (allocBody_seq (eF _ _ b hb) (allocBody_seq (eF _ _ c hc) (allocBody_seq e12'
      (allocBody_seq e13' (allocBody_seq e14' (allocBody_seq (eG _ _ _ c hc)
      (allocBody_seq (eG _ _ _ b hb) (eG _ _ _ a ha))))))))))))))))
  · show i.empty = true ∨ i.2 ≤ env.physAt cF.phys
    change i ∈ M7.phys at hi
    rcases hph7 i hi with hi | ⟨-, h2⟩
    · change i ∈ M6.phys at hi
      rcases hph6 i hi with hi | ⟨-, h2⟩
      · change i ∈ M5.phys at hi
        rcases hph5 i hi with hi | ⟨-, h2⟩
        · exact (hphys₄ i hi).imp id (fun h ↦ by omega)
        · exact Or.inr h2
      · exact Or.inr (le_trans h2 hp₉F)
    · exact Or.inr (le_trans h2 (le_trans hp₈₉ hp₉F))
  · show i.empty = true ∨ i.2 ≤ env.frame.logical + env.eval cF.logical
    rw [hlF]
    change i ∈ M7.log at hi
    rw [hl7] at hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact Or.inr (by simp only [hl₇]; omega)
    change i ∈ M6.log at hi
    rw [hl6] at hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact Or.inr (by simp only [hl₈]; omega)
    change i ∈ M5.log at hi
    rw [hl5] at hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact Or.inr (by simp only [hl₉]; omega)
    · exact (hlog₄ i hi).imp id (fun h ↦ by omega)
  · rcases List.mem_append.mp hs with h | h
    · obtain ⟨a, -, h⟩ := List.mem_map.mp h
      cases h
    · exact (hgood.ports s p h).mono (hg1.trans (hg14.trans hg47))

/-- **The fused gates allocate soundly**: the gate's ancilla block is fresh at the logical cursor
and prepared after it is allocated; the two surgeries allocate as surgeries do; the readout names
the ancilla block, which is live, and the frames name data blocks only.  Whatever source leaf it
lays out, and whatever ports and records it hides. -/
theorem allocSim_fused {Γ : LState} {v : VProg} {c : LFactor} {ts : LTarget}
    {ports : List IdxExpr} {recs : List CSite} {w : Nat}
    (width₁ reserve₁ width₂ reserve₂ : IdxExpr) (hc : c.lfam = fam)
    (hts : ∀ f ∈ ts, f.lfam = fam)
    (hreserve₁ : ∀ env : Env, env.eval width₁ ≤ env.eval reserve₁)
    (hreserve₂ : ∀ env : Env, env.eval width₂ ≤ env.eval reserve₂) :
    AllocSim fam R P call C bound F Γ (Γ.afterFused π reserve₁ reserve₂ w ports recs) v
      (fusedBlock π c ts Γ.cur Γ.blk width₁ reserve₁ width₂ reserve₂ w) := by
  intro _ env hA _ _ _ _ _ L hgood
  set l := env.frame.logical + env.eval Γ.cur.logical with hl
  have hiv : logIv env ⟨Γ.cur.logical, .add Γ.cur.logical (.lit 1)⟩ = (l, l + 1) := by
    simp only [logIv, Env.eval_add, Env.eval_lit, hl, Nat.add_assoc]
  let L0 : Ledger := { L with log := (l, l + 1) :: L.log, logLive := (l, l + 1) :: L.logLive }
  have hg0 : Grows L L0 := fun j hj ↦ List.mem_cons_of_mem _ hj
  have hlive : Live L0 l := ⟨(l, l + 1), List.mem_cons_self .., Iv.inside_self _⟩
  have e1 : allocBody call env
      (.stmt (.alloc .logical ⟨Γ.cur.logical, .add Γ.cur.logical (.lit 1)⟩)) L = .ok L0 := by
    show allocLog _ (logIv env _) L = _
    rw [hiv]
    exact allocLog_ok hgood.log
  have e2 : allocBody call env
      (.stmt (.prepState .plus ⟨Γ.cur.logical, .add Γ.cur.logical (.lit 1)⟩)) L0 = .ok L0 := by
    show useLog _ (logIv env _) L0 = _
    rw [hiv]
    exact useLog_ok ⟨(l, l + 1), List.mem_cons_self .., Iv.inside_self _⟩
  -- the ancilla block is the one at the cursor; the data factors name no logical-ancilla block
  have hancl : ∀ kind, (env.ground (ancillaFactor Γ.cur.logical kind)).2.1 = l := by
    intro kind
    simp [Env.ground, ancillaFactor, hA.lfam, hl, Env.eval_lit]
  have hdata : ∀ f : LFactor, f.lfam = fam → ¬ (env.ground f).1 = env.logicalFamily :=
    fun f hf h ↦ hA.family (by rw [← hf]; exact h)
  have ht₁ : TargetLive env [c, ancillaFactor Γ.cur.logical .z] L0 := by
    intro f hf hfam
    simp only [Env.target, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hf
    rcases hf with rfl | rfl
    · exact absurd hfam (hdata c hc)
    · rw [hancl]; exact hlive
  have ht₂ : TargetLive env (ancillaFactor Γ.cur.logical .x :: ts) L0 := by
    intro f hf hfam
    simp only [Env.target, List.map_cons, List.mem_cons, List.mem_map] at hf
    rcases hf with rfl | ⟨f', hf', rfl⟩
    · rw [hancl]; exact hlive
    · exact absurd hfam (hdata f' (hts f' hf'))
  -- the two surgeries, at the cursors past the ancilla block
  have hgood₁ : Good env { Γ with cur := Γ.cur.fused₁ } L0 := by
    refine ⟨hgood.phys, fun i hi ↦ ?_, fun s p hs ↦ (hgood.ports s p hs).mono hg0⟩
    show i.empty = true ∨ i.2 ≤ env.frame.logical + env.eval Γ.cur.fused₁.logical
    have hle : l + 1 ≤ env.frame.logical + env.eval Γ.cur.fused₁.logical := by
      simp only [Cursors.fused₁, Env.eval_add, Env.eval_lit, hl]
      omega
    rcases List.mem_cons.mp hi with rfl | hi
    · exact Or.inr hle
    · exact (hgood.log i hi).imp id (fun h ↦ by omega)
  obtain ⟨L1, e3, hgood₂, hg1⟩ := alloc_surgery call env { Γ with cur := Γ.cur.fused₁ } L0 π
    [c, ancillaFactor Γ.cur.logical .z] width₁ reserve₁ ⟨.lit 0, .c⟩ (hreserve₁ env) hgood₁ ht₁
  obtain ⟨L2, e4, hgood₃, hg2⟩ := alloc_surgery call env _ L1 π
    (ancillaFactor Γ.cur.logical .x :: ts) width₂ reserve₂ ⟨.lit 0, .c⟩ (hreserve₂ env) hgood₂
    (ht₂.mono hg1)
  have hg02 : Grows L L2 := hg0.trans (hg1.trans hg2)
  -- the readout names the live ancilla block, and the frames data blocks
  have e5 : ∀ band : Band,
      allocBody call env (readoutBlock (ancillaFactor Γ.cur.logical .z) band) L2 = .ok L2 := by
    intro band
    refine allocBody_seq (useTarget_ok fun f hf _ ↦ ?_) rfl
    simp only [Env.target, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hf
    subst hf
    rw [hancl]
    exact (hlive.mono hg1).mono hg2
  have e6 : ∀ (sels : List CSel) (fs : LTarget), (∀ f ∈ fs, f.lfam = fam) →
      allocBody call env (.stmt (.condFrame sels fs)) L2 = .ok L2 := by
    intro sels fs hfs
    refine useTarget_ok fun f' hf' hfam ↦ ?_
    simp only [Env.target, List.mem_map] at hf'
    obtain ⟨f, hf, rfl⟩ := hf'
    exact absurd hfam (hdata f (hfs f hf))
  refine ⟨L2, ?_, ⟨hgood₃.phys, hgood₃.log, fun s p hs ↦ ?_⟩, hg02⟩
  · exact allocBody_seq (allocBody_seq (allocBody_seq (allocBody_seq e1 e2)
      (allocBody_seq e3 e4)) (e5 _))
      (allocBody_seq (allocBody_seq (e6 _ [c] (fun f hf ↦ by
        rw [List.mem_singleton.mp hf]; exact hc)) (e6 _ ts hts)) (e6 _ ts hts))
  · rcases List.mem_append.mp hs with h | h
    · obtain ⟨a, -, h⟩ := List.mem_map.mp h
      cases h
    · exact (hgood.ports s p h).mono hg02

/-- **The `H` gadget allocates soundly**: its ancilla block is fresh at the logical cursor and
prepared after it is allocated; the three surgeries allocate as surgeries do; the readout names
the ancilla block, which is live, and the frames name the data block only. -/
theorem allocSim_had {Γ : LState} {v : VProg} {q : LFactor} {ports : List IdxExpr}
    {recs : List CSite} {w : Nat}
    (width₁ reserve₁ width₂ reserve₂ width₃ reserve₃ : IdxExpr) (hq : q.lfam = fam)
    (hreserve₁ : ∀ env : Env, env.eval width₁ ≤ env.eval reserve₁)
    (hreserve₂ : ∀ env : Env, env.eval width₂ ≤ env.eval reserve₂)
    (hreserve₃ : ∀ env : Env, env.eval width₃ ≤ env.eval reserve₃) :
    AllocSim fam R P call C bound F Γ (Γ.afterHad π reserve₁ reserve₂ reserve₃ w ports recs) v
      (hadBlock π q Γ.cur Γ.blk width₁ reserve₁ width₂ reserve₂ width₃ reserve₃ w) := by
  intro _ env hA _ _ _ _ _ L hgood
  set l := env.frame.logical + env.eval Γ.cur.logical with hl
  have hiv : logIv env ⟨Γ.cur.logical, .add Γ.cur.logical (.lit 1)⟩ = (l, l + 1) := by
    simp only [logIv, Env.eval_add, Env.eval_lit, hl, Nat.add_assoc]
  let L0 : Ledger := { L with log := (l, l + 1) :: L.log, logLive := (l, l + 1) :: L.logLive }
  have hg0 : Grows L L0 := fun j hj ↦ List.mem_cons_of_mem _ hj
  have hlive : Live L0 l := ⟨(l, l + 1), List.mem_cons_self .., Iv.inside_self _⟩
  have e1 : allocBody call env
      (.stmt (.alloc .logical ⟨Γ.cur.logical, .add Γ.cur.logical (.lit 1)⟩)) L = .ok L0 := by
    show allocLog _ (logIv env _) L = _
    rw [hiv]
    exact allocLog_ok hgood.log
  have e2 : allocBody call env
      (.stmt (.prepState .plus ⟨Γ.cur.logical, .add Γ.cur.logical (.lit 1)⟩)) L0 = .ok L0 := by
    show useLog _ (logIv env _) L0 = _
    rw [hiv]
    exact useLog_ok ⟨(l, l + 1), List.mem_cons_self .., Iv.inside_self _⟩
  have hancl : ∀ kind, (env.ground (ancillaFactor Γ.cur.logical kind)).2.1 = l := by
    intro kind
    simp [Env.ground, ancillaFactor, hA.lfam, hl, Env.eval_lit]
  have hdata : ∀ f : LFactor, f.lfam = fam → ¬ (env.ground f).1 = env.logicalFamily :=
    fun f hf h ↦ hA.family (by rw [← hf]; exact h)
  have hqX : q.asX.lfam = fam := hq
  have ht₁ : TargetLive env [q.asX, ancillaFactor Γ.cur.logical .z] L0 := by
    intro f hf hfam
    simp only [Env.target, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hf
    rcases hf with rfl | rfl
    · exact absurd hfam (hdata q.asX hqX)
    · rw [hancl]; exact hlive
  have hgood₁ : Good env { Γ with cur := Γ.cur.fused₁ } L0 := by
    refine ⟨hgood.phys, fun i hi ↦ ?_, fun s p hs ↦ (hgood.ports s p hs).mono hg0⟩
    show i.empty = true ∨ i.2 ≤ env.frame.logical + env.eval Γ.cur.fused₁.logical
    have hle : l + 1 ≤ env.frame.logical + env.eval Γ.cur.fused₁.logical := by
      simp only [Cursors.fused₁, Env.eval_add, Env.eval_lit, hl]
      omega
    rcases List.mem_cons.mp hi with rfl | hi
    · exact Or.inr hle
    · exact (hgood.log i hi).imp id (fun h ↦ by omega)
  obtain ⟨L1, e3, hgood₂, hg1⟩ := alloc_surgery call env { Γ with cur := Γ.cur.fused₁ } L0 π
    [q.asX, ancillaFactor Γ.cur.logical .z] width₁ reserve₁ ⟨.lit 0, .c⟩ (hreserve₁ env) hgood₁
    ht₁
  have ht₂ : TargetLive env [q] L1 := by
    intro f hf hfam
    simp only [Env.target, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hf
    subst hf
    exact absurd hfam (hdata q hq)
  obtain ⟨L2, e4, hgood₃, hg2⟩ := alloc_surgery call env _ L1 π [q] width₂ reserve₂ ⟨.lit 0, .c⟩
    (hreserve₂ env) hgood₂ ht₂
  have ht₃ : TargetLive env [ancillaFactor Γ.cur.logical .x, q.asX] L2 := by
    intro f hf hfam
    simp only [Env.target, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hf
    rcases hf with rfl | rfl
    · rw [hancl]; exact (hlive.mono hg1).mono hg2
    · exact absurd hfam (hdata q.asX hqX)
  obtain ⟨L3, e5, hgood₄, hg3⟩ := alloc_surgery call env _ L2 π
    [ancillaFactor Γ.cur.logical .x, q.asX] width₃ reserve₃ ⟨.lit 0, .c⟩ (hreserve₃ env) hgood₃ ht₃
  have hg03 : Grows L L3 := hg0.trans (hg1.trans (hg2.trans hg3))
  have eR : ∀ band : Band,
      allocBody call env (readoutBlock (ancillaFactor Γ.cur.logical .z) band) L3 = .ok L3 := by
    intro band
    refine allocBody_seq (useTarget_ok fun f hf _ ↦ ?_) rfl
    simp only [Env.target, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hf
    subst hf
    rw [hancl]
    exact ((hlive.mono hg1).mono hg2).mono hg3
  have eF : ∀ (L' : Ledger) (sels : List CSel) (f : LFactor), f.lfam = fam →
      allocBody call env (.stmt (.condFrame sels [f])) L' = .ok L' := by
    intro L' sels f hf
    refine useTarget_ok fun f' hf' hfam ↦ ?_
    simp only [Env.target, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hf'
    subst hf'
    exact absurd hfam (hdata f hf)
  refine ⟨L3, ?_, ⟨hgood₄.phys, hgood₄.log, fun s p hs ↦ ?_⟩, hg03⟩
  · exact allocBody_seq (allocBody_seq (allocBody_seq (allocBody_seq e1 e2)
      (allocBody_seq e3 (allocBody_seq e4 (eF _ _ q.asX hqX))))
      (allocBody_seq e5 (eR _)))
      (allocBody_seq (allocBody_seq (eF _ _ q.asX hqX) (eF _ _ q.asX hqX))
        (allocBody_seq (eF _ _ q hq) (eF _ _ q hq)))
  · rcases List.mem_append.mp hs with h | h
    · obtain ⟨a, -, h⟩ := List.mem_map.mp h
      cases h
    · exact (hgood.ports s p h).mono hg03

end rules3

end FormalRV.Compile.Passes.Layout
