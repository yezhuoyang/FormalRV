import FormalRV.Compile.Passes.Layout.LayoutSim.Ports

/-!
# L5 simulation: structural facts about derivations, record bindings

Every slot a derivation's new entries may hide is covered by its writes (`CoveredBy`,
`coveredBy_exports`, `covered_callWrites`); frozen bindings (`Entry.freeze`); the last trip's
bindings hold after the loop (`holds_last`); and weakening: bindings appended below every entry,
naming nothing, change no derivation (`lays_addRecs`).
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Layout

open Matrix Classical
open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Symbolic (ScalarEnv)
open FormalRV.Compile.Passes.Select (TUnit Quart cczPorts cczRecords VProg VLeaf Operand VContext vWord vWords rvDatabase)
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.Compile.CanonicalSourceExecution (Word product)
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.EncodingIsometry (encodeDensity)
open FormalRV.Compile.Passes.WireView (Wiring prepW bits)
open FormalRV.Compile.PreparationExecution (arity ket)
open scoped Kronecker

variable {fam : String}
variable {width : Nat}
variable {lw : Nat}

/-! ## §4. Structural facts about derivations -/

variable {π : Protocol} {nchecks : Nat} {sums : String → Option GSum} {C : IdxExpr} {F : List Fact}

/-- Every slot the new entries `pre` may hide is covered by the writes `W`. -/
def CoveredBy (pre : List Entry) (W : List CSite) : Prop :=
  ∀ e ∈ pre, ∀ r i, covers e.slot r i → Covered W r i

theorem coveredBy_barriers (W : List CSite) : CoveredBy (W.map Entry.barrier) W := by
  intro e he r i hc
  simp only [List.mem_map] at he
  obtain ⟨w, hw, rfl⟩ := he
  exact ⟨w, hw, hc⟩

theorem CoveredBy.mono {pre : List Entry} {W W' : List CSite} (h : CoveredBy pre W)
    (hW : ∀ w ∈ W, w ∈ W') : CoveredBy pre W' := by
  intro e he r i hc
  obtain ⟨w, hw, hcw⟩ := h e he r i hc
  exact ⟨w, hW w hw, hcw⟩

theorem CoveredBy.append {p₁ p₂ : List Entry} {W : List CSite} (h₁ : CoveredBy p₁ W)
    (h₂ : CoveredBy p₂ W) : CoveredBy (p₁ ++ p₂) W := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact h₁ e he
  · exact h₂ e he

/-- Rebinding a name to its own value changes nothing. -/
theorem Env.eval_bind_get (env : Env) (x : String) (e : IdxExpr) :
    (env.bind x (env.eval (.var x))).eval e = env.eval e := by
  have h : EnvAgreeOn (e.freeVars []) env (env.bind x (env.eval (.var x))) := by
    refine ⟨rfl, rfl, fun y _ ↦ ?_, rfl⟩
    rw [Env.bind_scope, Symbolic.ScalarEnv.get_cons]
    by_cases hxy : x = y
    · subst hxy; rw [if_pos rfl]; rfl
    · rw [if_neg hxy]
  exact h.eval (fun y hy ↦ hy)

/-- An exported family is covered by the loop body's writes. -/
theorem coveredBy_exports {b : VProg} {v : String} {start stop : LState} {ex : List Export}
    (lo hi : IdxExpr) (hex : ∀ e ∈ ex, exportOK sums b v start stop e = true) :
    CoveredBy (ex.map (·.entry lo hi)) (written sums b) := by
  intro e he r i hc
  simp only [List.mem_map] at he
  obtain ⟨x, hx, rfl⟩ := he
  have hok := hex x hx
  unfold exportOK at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hvs⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hw⟩ := hok
  have hvs : v ∉ x.site.idx.freeVars [] := by simpa using hvs
  obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hw
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hwc
  obtain ⟨hr, env', hi⟩ := hc
  refine ⟨w, hw, hr.trans hwc.1.symm, env'.bind v (env'.eval (.var x.x)), ?_⟩
  have e1 : (env'.bind v (env'.eval (.var x.x))).eval w.idx =
      (env'.bind v (env'.eval (.var x.x))).eval (x.site.idx.subst [(x.x, .var v)]) :=
    FormalRV.Symbolic.NExpr.eval_eq_of_norm_eq _ _ hwc.2 _ _
  rw [e1, Env.eval_subst1, Env.eval_bind_self, Env.eval_bind_other env' hvs, Env.eval_bind_get]
  exact hi

/-- What an instantiated callee entry's slot covers, its covering site covers. -/
theorem covers_coverSite {σ : List (String × IdxExpr)} {cr : IdxExpr} {e : Entry}
    {r : FormalRV.QParamPPM.CReg} {i : Nat} (h : covers (e.inst σ cr).slot r i) :
    covers (e.coverSite σ) r i := by
  cases e with
  | bound s b => exact h
  | barrier s => exact h
  | frozen _ _ => exact h
  | family s x lo hi b =>
      obtain ⟨hr, env', _⟩ := h
      refine ⟨?_, env'.bind "*" i, (Env.eval_bind_self env' "*" i).symm⟩
      simp only [Entry.inst] at hr
      split at hr <;> exact hr

/-- Every slot of every register is covered by the call barriers. -/
theorem covered_callWrites (r : FormalRV.QParamPPM.CReg) (i : Nat) : Covered callWrites r i := by
  cases r with
  | c => exact ⟨⟨.var "*", .c⟩, by simp [callWrites], rfl, ({} : Env).bind "*" i,
      (Env.eval_bind_self _ "*" i).symm⟩
  | m => exact ⟨⟨.var "*", .m⟩, by simp [callWrites], rfl, ({} : Env).bind "*" i,
      (Env.eval_bind_self _ "*" i).symm⟩

/-- What a last-trip binding's slot covers, the trip's binding's slot covers. -/
theorem coveredBy_last {pre : List Entry} {W : List CSite} (x : String) (a : IdxExpr)
    (h : CoveredBy pre W) : CoveredBy (pre.map (Entry.last x a)) W := by
  intro e he r i hc
  obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
  refine h e₀ he₀ r i ?_
  cases e₀ with
  | bound s b =>
      obtain ⟨hr, env', hi⟩ := hc
      exact ⟨hr, env'.bind x (env'.eval a), by rw [hi]; exact Env.eval_subst1 env' x a s.idx⟩
  | barrier s => exact hc
  | frozen _ _ => exact hc
  | family s y lo hi b =>
      simp only [Entry.last] at hc
      split at hc
      · exact hc
      · obtain ⟨hr, env', hi⟩ := hc
        exact ⟨hr, env'.bind x (env'.eval a), by rw [hi]; exact Env.eval_subst1 env' x a s.idx⟩

theorem tripAdds_eq {start stop : LState} {pre : List Entry} (h : stop.recs = pre ++ start.recs) :
    tripAdds start stop = pre := by
  simp [tripAdds, h]

theorem coveredBy_lastIf {start stop : LState} {pre : List Entry} {W : List CSite}
    (hpre : stop.recs = pre ++ start.recs) (h : CoveredBy pre W) {last : Bool} {x : String}
    {a : IdxExpr} : CoveredBy (lastIf last x a start stop) W := by
  cases last
  · intro e he
    simp [lastIf] at he
  · show CoveredBy ((tripAdds start stop).map (Entry.last x a)) W
    rw [tripAdds_eq hpre]
    exact coveredBy_last x a h

theorem lays_recs {Γ Γ' : LState} {v : VProg} {q : Prog} (h : Lays fam π nchecks sums C F Γ v q Γ') :
    ∃ pre, Γ'.recs = pre ++ Γ.recs ∧ CoveredBy pre (written sums v) := by
  induction h with
  | skip => exact ⟨[], rfl, by simp [CoveredBy]⟩
  | seq _ _ iha ihb =>
      obtain ⟨p1, h1, s1⟩ := iha
      obtain ⟨p2, h2, s2⟩ := ihb
      refine ⟨p2 ++ p1, by rw [h2, h1, List.append_assoc], ?_⟩
      exact (s2.mono (fun w hw ↦ by simp [written, writtenBy, hw])).append
        (s1.mono (fun w hw ↦ by simp [written, writtenBy, hw]))
  | measure | measureStore | readout | readoutStore =>
      refine ⟨[.bound _ _], rfl, fun e he r i hc ↦ ?_⟩
      simp only [List.mem_singleton] at he
      subst he
      exact ⟨_, by simp [written, writtenBy, Entry.slot], hc⟩
  | fused => exact ⟨_, rfl, coveredBy_barriers _⟩
  | fusedH => exact ⟨_, rfl, coveredBy_barriers _⟩
  | hadamard => exact ⟨_, rfl, coveredBy_barriers _⟩
  | fusedPair => exact ⟨_, rfl, coveredBy_barriers _⟩
  | ccz => exact ⟨_, rfl, coveredBy_barriers _⟩
  | toffoli => exact ⟨_, rfl, coveredBy_barriers _⟩
  | frame => exact ⟨[], rfl, by simp [CoveredBy]⟩
  | condFrame => exact ⟨[], rfl, by simp [CoveredBy]⟩
  | condFrameSrc => exact ⟨[], rfl, by simp [CoveredBy]⟩
  | @guard _ Γ Γ₁ s b q band _ _ _ _ => exact ⟨_, rfl, coveredBy_barriers (written sums b)⟩
  | @guardSrc _ Γ Γ₁ s b q _ _ _ _ => exact ⟨_, rfl, coveredBy_barriers (written sums b)⟩
  | @ite _ Γ Γ₁ Γ₂ p a b qa qb _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact ⟨_, rfl, coveredBy_barriers (written sums a ++ written sums b)⟩
  | iteTrue _ _ ih =>
      obtain ⟨pre, h1, s1⟩ := ih
      exact ⟨pre, h1, s1.mono (fun w hw ↦ by simp [written, writtenBy, hw])⟩
  | iteFalse _ _ ih =>
      obtain ⟨pre, h1, s1⟩ := ih
      exact ⟨pre, h1, s1.mono (fun w hw ↦ by simp [written, writtenBy, hw])⟩
  | @forRange _ Γ Γb v lo hi b qb W ex _ _ _ _ _ _ _ _ _ _ hex _ _ last _ ih =>
      obtain ⟨pre, hpre, hcov⟩ := ih
      exact ⟨ex.map (·.entry lo hi) ++ (lastIf last v (.sub hi (.lit 1))
          (Γ.tripX sums b (.sub (.var v) lo) W (ex.map (·.entry lo (.var v)))) Γb ++
          (written sums b).map .barrier),
        by simp only [LState.afterLoopX, LState.afterLoop, List.append_assoc],
        (coveredBy_exports lo hi hex).append ((coveredBy_lastIf hpre hcov).append
          (coveredBy_barriers (written sums b)))⟩
  | @forDown _ Γ Γb v kv hi b qb W _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ last _ ih =>
      obtain ⟨pre, hpre, hcov⟩ := ih
      exact ⟨(lastIf last v (.lit 0) (Γ.trip sums b (.var kv) W) Γb).map
          (Entry.last kv (.sub hi (.lit 1))) ++ (written sums b).map .barrier,
        by simp only [LState.afterLoopX, LState.afterLoop, List.append_assoc],
        (coveredBy_last _ _ (coveredBy_lastIf hpre hcov)).append
          (coveredBy_barriers (written sums b))⟩
  | @call _ Γ g args δ sg hfind _ _ _ _ =>
      refine ⟨sg.finish.recs.map (Entry.inst (callSubst sg.params args δ) Γ.cur.records),
        by simp only [LState.afterCall], ?_⟩
      intro e he r i hc
      show Covered (callSlots sums g args δ) r i
      simp only [callSlots, hfind]
      split
      · exact covered_callWrites r i
      · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
        exact ⟨_, List.mem_map_of_mem he₀, covers_coverSite hc⟩
  | prepare => exact ⟨[], rfl, by simp [CoveredBy]⟩
  | rotate => exact ⟨[], rfl, by simp [CoveredBy]⟩
  | selfCall hfind hrec =>
      refine ⟨callWrites.map Entry.barrier, rfl, ?_⟩
      intro e _ r i _
      show Covered (callSlots sums _ _ _) r i
      simp only [callSlots, hfind, hrec, Option.isSome_some, ↓reduceIte]
      exact covered_callWrites r i
  | conv _ _ ih => exact ih

/-! ### Frozen bindings -/

/-- A binding evaluated once in `env`, as frozen cells; a barrier stays. -/
def Entry.freeze (env : Env) : Entry → Entry
  | .bound s b => .frozen s.reg [(env.eval s.idx, env.recAt b.lo, env.recAt b.hi)]
  | .barrier s => .barrier s
  | .family s x lo hi b => .frozen s.reg ((List.range (env.eval hi - env.eval lo)).map fun k ↦
      ((env.bind x (env.eval lo + k)).eval s.idx, (env.bind x (env.eval lo + k)).recAt b.lo,
        (env.bind x (env.eval lo + k)).recAt b.hi))
  | .frozen r cells => .frozen r cells

theorem freeze_freeVars (env : Env) (recs : List Entry) :
    (recs.map (Entry.freeze env)).flatMap Entry.freeVars = [] := by
  induction recs with
  | nil => rfl
  | cons e rest ih => cases e <;> simp [Entry.freeze, Entry.freeVars, ih]

theorem hides_freeze (env env' : Env) (e : Entry) : (e.freeze env).hides env' = e.hides env := by
  funext r i
  cases e with
  | bound s b => simp [Entry.freeze, Entry.hides]
  | barrier s => rfl
  | frozen _ _ => rfl
  | family s x lo hi b =>
      simp only [Entry.freeze, Entry.hides, List.mem_map, List.mem_range]
      apply propext
      constructor
      · rintro ⟨hr, c, ⟨k, hk, rfl⟩, hi'⟩
        exact ⟨hr, env.eval lo + k, by omega, by omega, hi'⟩
      · rintro ⟨hr, n, h1, h2, hi'⟩
        refine ⟨hr, _, ⟨n - env.eval lo, by omega, rfl⟩, ?_⟩
        simp only [Nat.add_sub_cancel' h1]
        exact hi'

theorem asserts_freeze (env env' : Env) (src : FormalRV.QParamPPM.CReg → Nat → Bool)
    (tgt : Nat → Bool) (H : FormalRV.QParamPPM.CReg → Nat → Prop) (e : Entry) :
    (e.freeze env).Asserts env' src tgt H ↔ e.Asserts env src tgt H := by
  cases e with
  | bound s b => simp [Entry.freeze, Entry.Asserts, Env.recAt]
  | barrier s => exact Iff.rfl
  | frozen _ _ => exact Iff.rfl
  | family s x lo hi b =>
      simp only [Entry.freeze, Entry.Asserts, List.mem_map, List.mem_range,
        forall_exists_index, and_imp]
      constructor
      · intro h n h1 h2 hn
        have := h _ (n - env.eval lo) (by omega) rfl
        simp only [Nat.add_sub_cancel' h1] at this
        exact this hn
      · rintro h c k hk rfl
        exact h _ (by omega) (by omega)

theorem holds_freeze (env env' : Env) (src : FormalRV.QParamPPM.CReg → Nat → Bool)
    (tgt : Nat → Bool) :
    ∀ (recs : List Entry) (H : FormalRV.QParamPPM.CReg → Nat → Prop),
      Holds env' src tgt H (recs.map (Entry.freeze env)) ↔ Holds env src tgt H recs
  | [], _ => Iff.rfl
  | e :: rest, H => by
      show (_ ∧ _) ↔ (_ ∧ _)
      rw [asserts_freeze, hides_freeze, holds_freeze env env' src tgt rest]

theorem fresh_freeze (env env' : Env) (c : Nat) :
    ∀ recs : List Entry, Fresh env' c (recs.map (Entry.freeze env)) ↔ Fresh env c recs
  | [] => Iff.rfl
  | .bound s b :: rest => by
      simp only [List.map_cons, Entry.freeze, Fresh, List.mem_singleton, forall_eq]
      rw [fresh_freeze env env' c rest]
  | .barrier s :: rest => by
      simp only [List.map_cons, Entry.freeze, Fresh]
      exact fresh_freeze env env' c rest
  | .frozen r cells :: rest => by
      simp only [List.map_cons, Entry.freeze, Fresh]
      rw [fresh_freeze env env' c rest]
  | .family s x lo hi b :: rest => by
      simp only [List.map_cons, Entry.freeze, Fresh, List.mem_map, List.mem_range,
        forall_exists_index, and_imp]
      rw [fresh_freeze env env' c rest]
      constructor
      · rintro ⟨h, h'⟩
        refine ⟨fun n h1 h2 ↦ ?_, h'⟩
        have := h _ (n - env.eval lo) (by omega) rfl
        simpa only [Nat.add_sub_cancel' h1] using this
      · rintro ⟨h, h'⟩
        exact ⟨fun cell k hk hc ↦ by subst hc; exact h _ (by omega) (by omega), h'⟩

theorem holds_prefix (env : Env) (src : FormalRV.QParamPPM.CReg → Nat → Bool) (tgt : Nat → Bool)
    (B : List Entry) :
    ∀ (A : List Entry) (H : FormalRV.QParamPPM.CReg → Nat → Prop),
      Holds env src tgt H (A ++ B) → Holds env src tgt H A
  | [], _, _ => trivial
  | _ :: A, _, ⟨h1, h2⟩ => ⟨h1, holds_prefix env src tgt B A _ h2⟩

theorem fresh_prefix (env : Env) (c : Nat) (B : List Entry) :
    ∀ A : List Entry, Fresh env c (A ++ B) → Fresh env c A
  | [], _ => trivial
  | .bound _ _ :: A, ⟨h1, h2⟩ => ⟨h1, fresh_prefix env c B A h2⟩
  | .barrier _ :: A, h => fresh_prefix env c B A h
  | .family _ _ _ _ _ :: A, ⟨h1, h2⟩ => ⟨h1, fresh_prefix env c B A h2⟩
  | .frozen _ _ :: A, ⟨h1, h2⟩ => ⟨h1, fresh_prefix env c B A h2⟩

/-! ### The last trip's bindings after the loop -/

theorem Env.eval_bind_comm (env : Env) {x y : String} (hxy : x ≠ y) (a b : Nat) (e : IdxExpr) :
    ((env.bind x a).bind y b).eval e = ((env.bind y b).bind x a).eval e := by
  have h : EnvAgreeOn (e.freeVars []) ((env.bind y b).bind x a) ((env.bind x a).bind y b) := by
    refine ⟨rfl, rfl, fun z _ ↦ ?_, rfl⟩
    simp only [Env.bind_scope, Symbolic.ScalarEnv.get_cons]
    by_cases h1 : y = z <;> by_cases h2 : x = z <;> simp_all
  exact h.eval (fun z hz ↦ hz)

/-- A last-trip binding's expressions under a binding of a name the substitution neither binds
nor mentions (a family's trip variable). -/
theorem Env.eval_last_bind (env : Env) {x y : String} {a : IdxExpr} (hyx : y ≠ x)
    (hya : y ∉ a.freeVars []) (n : Nat) (e : IdxExpr) :
    (env.bind y n).eval (e.subst [(x, a)]) = ((env.bind x (env.eval a)).bind y n).eval e := by
  rw [Env.eval_subst1, (envAgreeOn_bind env hya n).eval (fun _ h ↦ h),
    Env.eval_bind_comm env hyx]

theorem Env.recAt_last_bind (env : Env) {x y : String} {a : IdxExpr} (hyx : y ≠ x)
    (hya : y ∉ a.freeVars []) (n : Nat) (e : IdxExpr) :
    (env.bind y n).recAt (e.subst [(x, a)]) = ((env.bind x (env.eval a)).bind y n).recAt e := by
  simp only [Env.recAt, Env.eval_last_bind env hyx hya]
  rfl

/-- **The last trip's bindings hold after the loop**: read with `x` at `a`, they hold where the
trip's environment bound `x` to `a`'s value. -/
theorem holds_last (env : Env) (x : String) (a : IdxExpr)
    (src : FormalRV.QParamPPM.CReg → Nat → Bool) (tgt : Nat → Bool) :
    ∀ (recs : List Entry) (H : FormalRV.QParamPPM.CReg → Nat → Prop),
      Holds (env.bind x (env.eval a)) src tgt H recs → Holds env src tgt H (recs.map (Entry.last x a))
  | [], _, _ => trivial
  | .bound s b :: rest, H, ⟨h1, h2⟩ => by
      have hh : (Entry.last x a (.bound s b)).hides env =
          (Entry.bound s b).hides (env.bind x (env.eval a)) := by
        funext r i
        simp only [Entry.last, Entry.hides, Env.eval_subst1]
      refine ⟨?_, ?_⟩
      · show ¬ H s.reg (env.eval (s.idx.subst [(x, a)])) → _
        rw [Env.eval_subst1, Env.recAt_subst1, Env.recAt_subst1]
        exact h1
      · rw [hh]
        exact holds_last env x a src tgt rest _ h2
  | .barrier s :: rest, H, ⟨_, h2⟩ => ⟨trivial, holds_last env x a src tgt rest _ h2⟩
  | .family s y lo hi b :: rest, H, ⟨h1, h2⟩ => by
      simp only [List.map_cons]
      cases hc : (y == x || (a.freeVars []).contains y) with
      | true =>
          simp only [Entry.last, hc, ↓reduceIte]
          refine ⟨trivial, holds_last env x a src tgt rest _
            (holds_weaken _ src tgt rest _ _ (fun r i hri ↦ ?_) h2)⟩
          rcases hri with hH | hh
          · exact Or.inl hH
          · exact Or.inr (hides_covers _ hh)
      | false =>
          simp only [Entry.last, hc, Bool.false_eq_true, ↓reduceIte]
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hc
          have hyx : y ≠ x := hc.1
          have hya : y ∉ a.freeVars [] := by simpa using hc.2
          have elo : env.eval (lo.subst [(x, a)]) = (env.bind x (env.eval a)).eval lo :=
            Env.eval_subst1 _ _ _ _
          have ehi : env.eval (hi.subst [(x, a)]) = (env.bind x (env.eval a)).eval hi :=
            Env.eval_subst1 _ _ _ _
          have e1 : ∀ n, (env.bind y n).eval (s.idx.subst [(x, a)]) =
              ((env.bind x (env.eval a)).bind y n).eval s.idx :=
            fun n ↦ Env.eval_last_bind env hyx hya n _
          have hh : (Entry.family ⟨s.idx.subst [(x, a)], s.reg⟩ y (lo.subst [(x, a)])
              (hi.subst [(x, a)]) ⟨b.lo.subst [(x, a)], b.hi.subst [(x, a)]⟩).hides env =
              (Entry.family s y lo hi b).hides (env.bind x (env.eval a)) := by
            funext r i
            simp only [Entry.hides, elo, ehi, e1]
          refine ⟨?_, ?_⟩
          · intro n hn1 hn2 hn
            simp only at hn1 hn2 hn ⊢
            rw [elo] at hn1
            rw [ehi] at hn2
            rw [e1] at hn ⊢
            rw [Env.recAt_last_bind env hyx hya, Env.recAt_last_bind env hyx hya]
            exact h1 n hn1 hn2 hn
          · rw [hh]
            exact holds_last env x a src tgt rest _ h2
  | .frozen r cells :: rest, H, ⟨h1, h2⟩ => ⟨h1, holds_last env x a src tgt rest _ h2⟩

theorem fresh_last (env : Env) (x : String) (a : IdxExpr) (c : Nat) :
    ∀ recs : List Entry, Fresh (env.bind x (env.eval a)) c recs →
      Fresh env c (recs.map (Entry.last x a))
  | [], _ => trivial
  | .bound s b :: rest, ⟨h1, h2⟩ =>
      ⟨by show env.recAt (b.hi.subst [(x, a)]) ≤ c; rw [Env.recAt_subst1]; exact h1,
        fresh_last env x a c rest h2⟩
  | .barrier _ :: rest, h => fresh_last env x a c rest h
  | .family s y lo hi b :: rest, ⟨h1, h2⟩ => by
      have hrest := fresh_last env x a c rest h2
      simp only [List.map_cons]
      cases hc : (y == x || (a.freeVars []).contains y) with
      | true =>
          simp only [Entry.last, hc, ↓reduceIte]
          exact hrest
      | false =>
          simp only [Entry.last, hc, Bool.false_eq_true, ↓reduceIte]
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hc
          have hyx : y ≠ x := hc.1
          have hya : y ∉ a.freeVars [] := by simpa using hc.2
          refine ⟨fun n hn1 hn2 ↦ ?_, hrest⟩
          simp only at hn1 hn2 ⊢
          rw [Env.eval_subst1] at hn1 hn2
          rw [Env.recAt_last_bind env hyx hya]
          exact h1 n hn1 hn2
  | .frozen _ _ :: rest, ⟨h1, h2⟩ => ⟨h1, fresh_last env x a c rest h2⟩

/-! ### Appending inert bindings -/

/-- The state with entries `X` appended below every binding. -/
def LState.addRecs (X : List Entry) (Γ : LState) : LState := { Γ with recs := Γ.recs ++ X }

theorem LState.freeVars_addRecs {X : List Entry} (hX : X.flatMap Entry.freeVars = [])
    (Γ : LState) : (Γ.addRecs X).freeVars = Γ.freeVars := by
  simp [LState.addRecs, LState.freeVars, List.flatMap_append, hX]

/-- A read `lookup` answers is answered alike below any appended entries. -/
theorem lookup_append (F : List Fact) (s : CSite) (X : List Entry) :
    ∀ (R : List Entry) (b : Band), lookup F s R = some b → lookup F s (R ++ X) = some b
  | [], _, h => by cases h
  | e :: R, b, h => by
      cases e with
      | bound s' b' =>
          simp only [lookup, List.cons_append] at h ⊢
          split at h
          · rename_i h1; rw [if_pos h1]; exact h
          · rename_i h1
            rw [if_neg h1]
            split at h
            · rename_i h2; rw [if_pos h2]; exact lookup_append F s X R b h
            · cases h
      | barrier s' =>
          simp only [lookup, List.cons_append] at h ⊢
          split at h
          · rename_i h1; rw [if_pos h1]; exact lookup_append F s X R b h
          · cases h
      | family s' x lo hi band =>
          simp only [lookup, List.cons_append] at h ⊢
          split at h
          · rename_i h1; rw [if_pos h1]; exact lookup_append F s X R b h
          · rename_i h1
            rw [if_neg h1]
            split at h
            · exact h
            · split at h
              · rename_i ha; rw [if_pos ha]; exact lookup_append F s X R b h
              · cases h
      | frozen _ _ => simp [lookup] at h

theorem trip_addRecs (X : List Entry) (Γ : LState) (b : VProg) (off : IdxExpr) (W : Cursors) :
    (Γ.addRecs X).trip sums b off W = (Γ.trip sums b off W).addRecs X := by
  simp [LState.addRecs, LState.trip, List.append_assoc]

theorem tripX_addRecs (X : List Entry) (Γ : LState) (b : VProg) (off : IdxExpr) (W : Cursors)
    (Xf : List Entry) : (Γ.addRecs X).tripX sums b off W Xf = (Γ.tripX sums b off W Xf).addRecs X := by
  simp [LState.addRecs, LState.tripX, LState.trip, List.append_assoc]

theorem afterLoop_addRecs (X : List Entry) (Γ : LState) (b : VProg) (n : IdxExpr) (W : Cursors)
    (blk : Nat) : (Γ.addRecs X).afterLoop sums b n W blk = (Γ.afterLoop sums b n W blk).addRecs X := by
  simp [LState.addRecs, LState.afterLoop, List.append_assoc]

theorem afterLoopX_addRecs (X : List Entry) (Γ : LState) (b : VProg) (n : IdxExpr)
    (W : Cursors) (blk : Nat) (Xf : List Entry) :
    (Γ.addRecs X).afterLoopX sums b n W blk Xf = (Γ.afterLoopX sums b n W blk Xf).addRecs X := by
  simp [LState.addRecs, LState.afterLoopX, LState.afterLoop, List.append_assoc]

theorem afterCall_addRecs (X : List Entry) (Γ : LState) (sg : GSum) (args : List IdxExpr)
    (δ : IdxExpr) : (Γ.addRecs X).afterCall sg args δ = (Γ.afterCall sg args δ).addRecs X := by
  simp [LState.addRecs, LState.afterCall, List.append_assoc]

theorem afterSelfCall_addRecs (X : List Entry) (Γ : LState) (sg : GSum) (ri : RecInfo)
    (args : List IdxExpr) (δ : IdxExpr) :
    (Γ.addRecs X).afterSelfCall sg ri args δ = (Γ.afterSelfCall sg ri args δ).addRecs X := by
  simp [LState.addRecs, LState.afterSelfCall, List.append_assoc]

/-- An export stays admissible below appended entries. -/
theorem exportOK_addRecs {b : VProg} {v : String} {start stop : LState} {e : Export}
    (X : List Entry) {pre : List Entry} (hpre : stop.recs = pre ++ start.recs)
    (h : exportOK sums b v start stop e = true) :
    exportOK sums b v (start.addRecs X) (stop.addRecs X) e = true := by
  have ht : ∀ (A B : List Entry), (A ++ B).take ((A ++ B).length - B.length) = A := fun A B ↦ by
    simp
  have htake : (stop.addRecs X).recs.take ((stop.addRecs X).recs.length -
      (start.addRecs X).recs.length) = stop.recs.take (stop.recs.length - start.recs.length) := by
    have h1 : (stop.addRecs X).recs = pre ++ (start.addRecs X).recs := by
      simp [LState.addRecs, hpre, List.append_assoc]
    rw [h1, ht, hpre, ht]
  unfold exportOK at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  refine ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, ?_⟩, ?_⟩, h9⟩
  · split at h7
    · rename_i band hb
      rw [show lookup [] _ (stop.addRecs X).recs = some band from lookup_append _ _ X _ _ hb]
      exact h7
    · cases h7
  · rw [htake]; exact h8

theorem tripAdds_addRecs {start stop : LState} {pre : List Entry} (X : List Entry)
    (hpre : stop.recs = pre ++ start.recs) :
    tripAdds (start.addRecs X) (stop.addRecs X) = tripAdds start stop := by
  rw [tripAdds_eq hpre, tripAdds_eq (pre := pre)]
  simp [LState.addRecs, hpre, List.append_assoc]

theorem lastIf_addRecs {start stop : LState} {pre : List Entry} (X : List Entry)
    (hpre : stop.recs = pre ++ start.recs) (last : Bool) (x : String) (a : IdxExpr) :
    lastIf last x a (start.addRecs X) (stop.addRecs X) = lastIf last x a start stop := by
  simp only [lastIf, lastOf, tripAdds_addRecs X hpre]

theorem Lays.out_eq {F : List Fact} {Γ Γ₁ Γ₂ : LState} {v : VProg} {q : Prog}
    (h : Lays fam π nchecks sums C F Γ v q Γ₁) (e : Γ₁ = Γ₂) : Lays fam π nchecks sums C F Γ v q Γ₂ :=
  e ▸ h

theorem Lays.in_eq {F : List Fact} {Γ Γ' Γ₁ : LState} {v : VProg} {q : Prog}
    (h : Lays fam π nchecks sums C F Γ v q Γ₁) (e : Γ = Γ') : Lays fam π nchecks sums C F Γ' v q Γ₁ :=
  e ▸ h

/-- **Weakening**: bindings appended below every entry, naming nothing, change no derivation:
every rule prepends, and every read a derivation makes is answered above them. -/
theorem lays_addRecs {X : List Entry} (hX : X.flatMap Entry.freeVars = []) {F : List Fact}
    {Γ Γ' : LState} {v : VProg} {q : Prog} (h : Lays fam π nchecks sums C F Γ v q Γ') :
    Lays fam π nchecks sums C F (Γ.addRecs X) v q (Γ'.addRecs X) := by
  have hfv := LState.freeVars_addRecs hX
  induction h with
  | skip => exact .skip
  | seq _ _ iha ihb => exact .seq iha ihb
  | measure width reserve ht hfree hdst hwidth hreserve hmir =>
      exact .measure width reserve ht hfree hdst hwidth hreserve (by exact hmir)
  | measureStore width reserve ht hfree hdst hwidth hreserve hmir =>
      exact .measureStore width reserve ht hfree hdst hwidth hreserve (by exact hmir)
  | readout ht hfree hdst hw hw0 hmir => exact .readout ht hfree hdst hw hw0 (by exact hmir)
  | readoutStore ht hfree hdst hw hw0 hmir =>
      exact .readoutStore ht hfree hdst hw hw0 (by exact hmir)
  | @fused F Γ g c t a₀ a₁ a₂ s₀ s₁ s₂ s₃ s₄ s₅ w w₁ r₁ w₂ r₂ hc ht hfree hrec hdist hports hkind
      hw₁ hw₂ hr₁ hr₂ hw hw0 hmir =>
      exact (Lays.fused (Γ := Γ.addRecs X) w₁ r₁ w₂ r₂ hc ht hfree hrec hdist hports hkind hw₁ hw₂
        hr₁ hr₂ hw hw0 (by exact hmir)).out_eq (by simp [LState.addRecs, LState.afterFused])
  | @fusedH F Γ c t h₁ p h₂ w w₁ r₁ w₂ r₂ hc ht hfree hpfree hrec hdist hports hkind hw₁ hw₂ hr₁
      hr₂ hw hw0 hmir =>
      exact (Lays.fusedH (Γ := Γ.addRecs X) w₁ r₁ w₂ r₂ hc ht hfree hpfree hrec hdist hports hkind
        hw₁ hw₂ hr₁ hr₂ hw hw0 (by exact hmir)).out_eq (by simp [LState.addRecs, LState.afterFused])
  | @hadamard F Γ q xFirst h w w₁ r₁ w₂ r₂ w₃ r₃ hq hfree hpfree hrec hdist hports hkind hw₁ hw₂ hw₃
      hr₁ hr₂ hr₃ hw hw0 hmir =>
      exact (Lays.hadamard (Γ := Γ.addRecs X) (xFirst := xFirst) w₁ r₁ w₂ r₂ w₃ r₃ hq hfree hpfree
        hrec hdist hports hkind hw₁ hw₂ hw₃ hr₁ hr₂ hr₃ hw hw0 (by exact hmir)).out_eq
        (by simp [LState.addRecs, LState.afterHad])
  | @fusedPair F Γ c t u p a₃ r₆ r₇ w w₁ r₁ w₂ r₂ hc ht hu hfree hpfree hrec hdist hkind hw₁ hw₂
      hr₁ hr₂ hw hw0 hmir =>
      exact (Lays.fusedPair (Γ := Γ.addRecs X) w₁ r₁ w₂ r₂ hc ht hu hfree hpfree hrec hdist hkind
        hw₁ hw₂ hr₁ hr₂ hw hw0 (by exact hmir)).out_eq (by simp [LState.addRecs, LState.afterFused])
  | @ccz F Γ a b c us ns wx wz wd ha hb hc hfree hpfree hrec hdist hkind hlen hwd hres hwx hwz hwx0
      hwz0 hmir =>
      exact (Lays.ccz (Γ := Γ.addRecs X) wd ha hb hc hfree hpfree hrec hdist hkind hlen hwd hres
        hwx hwz hwx0 hwz0 (by exact hmir)).out_eq (by simp [LState.addRecs, LState.afterCcz])
  | toffoli ha hb ht hfree hpfree hrec hdist hkind hlen hmir _ ih =>
      exact (Lays.toffoli ha hb ht hfree hpfree hrec hdist hkind hlen (by exact hmir) ih).out_eq
        (by simp [LState.addRecs, List.append_assoc])
  | frame ht hfree => exact .frame ht hfree
  | condFrame ht hfree hs hread => exact .condFrame ht hfree hs (lookup_append _ _ X _ _ hread)
  | condFrameSrc ht hfree hs hmir => exact .condFrameSrc ht hfree hs (by exact hmir)
  | guard hs hread _ ih =>
      exact (Lays.guard hs (lookup_append _ _ X _ _ hread) ih).out_eq
        (by simp [LState.addRecs, List.append_assoc])
  | guardSrc hs hmir _ ih =>
      exact (Lays.guardSrc hs (by exact hmir) ih).out_eq (by simp [LState.addRecs, List.append_assoc])
  | @ite F Γ Γ₁ Γ₂ p a b qa qb g gv ev hg hgfree hgv hev hgvΓ hevΓ hgvF hevF hgvC hevC _ _ hgv₁
      hev₂ iha ihb =>
      have hev' : ev ∉ (⟨(Γ₁.addRecs X).cur, (Γ.addRecs X).recs, (Γ.addRecs X).ports,
          (Γ₁.addRecs X).blk, (Γ.addRecs X).mirror⟩ : LState).freeVars := by
        have := hfv ⟨Γ₁.cur, Γ.recs, Γ.ports, Γ₁.blk, Γ.mirror⟩
        simp only [LState.addRecs] at this ⊢
        rw [this]; exact hevΓ
      exact (Lays.ite g gv ev hg hgfree hgv hev (by rw [hfv]; exact hgvΓ) hev' hgvF hevF hgvC
        hevC iha ihb hgv₁ hev₂).out_eq (by simp [LState.addRecs, List.append_assoc])
  | iteTrue hp _ ih => exact .iteTrue hp ih
  | iteFalse hp _ ih => exact .iteFalse hp ih
  | @forRange F Γ Γb v lo hi b qb W ex hvd hlo hhi hvΓ hvlo hvhi hvW hvF hvC hbody hex hexn
      hpitch last hlast ih =>
      obtain ⟨pre, hpre, _⟩ := lays_recs hbody
      rw [← tripX_addRecs] at ih
      refine (Lays.forRange W ex hvd hlo hhi (by rw [hfv]; exact hvΓ) hvlo hvhi hvW hvF hvC ih
        (fun e he ↦ ?_) hexn hpitch last hlast).out_eq
        (by rw [tripX_addRecs, lastIf_addRecs X hpre]; exact afterLoopX_addRecs X Γ b _ W _ _)
      rw [tripX_addRecs]
      exact exportOK_addRecs X hpre (hex e he)
  | @forDown F Γ Γb v kv hi b qb W hvd hk hhi hkhi hvhi hvk hvΓ hkΓ hvW hkW hvF hkF hvC hkC
      hbody hpitch last hlast ih =>
      obtain ⟨pre, hpre, _⟩ := lays_recs hbody
      rw [← trip_addRecs] at ih
      exact (Lays.forDown W hvd hk hhi hkhi hvhi hvk (by rw [hfv]; exact hvΓ)
        (by rw [hfv]; exact hkΓ) hvW hkW hvF hkF hvC hkC ih hpitch last hlast).out_eq
        (by rw [trip_addRecs, lastIf_addRecs X hpre]; exact afterLoopX_addRecs X Γ b _ W _ _)
  | rotate ht hfree hexp => exact .rotate ht hfree hexp
  | prepare hslot => exact .prepare hslot
  | call hfind hlen hargs hδ hrank hmir =>
      exact (Lays.call hfind hlen hargs hδ hrank (by exact hmir)).out_eq (afterCall_addRecs X _ _ _ _)
  | selfCall hfind hrec hlen hargs hδ hrank hpos hmir =>
      exact (Lays.selfCall hfind hrec hlen hargs hδ hrank hpos (by exact hmir)).out_eq
        (afterSelfCall_addRecs X _ _ _ _ _)
  | conv _ hc ih => exact Lays.out_eq (.conv ih hc) rfl

end FormalRV.Compile.Passes.Layout
