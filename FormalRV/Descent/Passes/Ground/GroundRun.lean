import FormalRV.Descent.Passes.Ground.GroundExec

/-!
# Describing the runs of a source on words

The reference interpreter (`GroundExec.exec`) runs a source on a basis word.  This module is the
calculus in which a gadget's run is described and the descriptions compose.

* `sgn`: a sign as a coefficient; signs multiply as their bits add.
* `WRun.Is r s L c f n`: the run `r` from the state `s` is zero unless `L`, and when `L` it ends
  in the state with the coefficient multiplied by `c`, the word `f`, no Hadamard waiting, `n`
  positions on along the tape.  `Is.bind`: a run continued; `Is.congr`: the same description in
  other words.
* `exec_seq`, `exec_call`, `exec_forRange`, …: one step of the interpreter on each construct.
* `runList_word`: a loop whose steps only change the word; `runList_releases`: a loop of
  releases, each reading two positions of the tape.
* The gates on a state with no Hadamard waiting: a flip, a `CNOT`, a Toffoli change the word
  (`exec_X`, `exec_CX`, `exec_CCX`), a `Z` and a controlled `Z` its sign (`exec_Z`, `exec_CZ`).
* `exec_release`: **a wire released by measurement**.  A Hadamard on the wire, its measurement
  into a clear record, and under the record a correction followed by the wire's flip.  The tag of
  the control must be the outcome `o`; the wire is left clear and the record holds `o`; the
  coefficient is `(√2/2)·(−1)^(o ∧ wire)` times the correction's phase when `o` is set.  With a
  correction whose phase is the sign of the wire's value, the sign cancels: this is the
  uncomputation by measurement of every AND and carry of the arithmetic.  `exec_clear` is the
  cell with no correction, which leaves the sign; `exec_releaseBy` is the general form.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes.GroundExec

open FormalRV.Framework FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.Hoare (Word)

/-! ## Signs -/

/-- A sign as a coefficient. -/
def sgn (b : Bool) : ℂ := if b = true then -1 else 1

@[simp] theorem sgn_false : sgn false = 1 := rfl

@[simp] theorem sgn_true : sgn true = -1 := rfl

theorem sgn_mul (a b : Bool) : sgn a * sgn b = sgn (xor a b) := by
  cases a <;> cases b <;> simp [sgn]

theorem sgn_sq (a : Bool) : sgn a * sgn a = 1 := by
  cases a <;> simp [sgn]

/-- The phase of `Rz(q, 0)` on a set wire is `−1`: the gate is `Z`. -/
theorem rzPhase_zero : rzPhase 0 = -1 := by
  unfold rzPhase
  rw [pow_zero, div_one, Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

/-! ## A run described -/

/-- **A run described.**  From the state `s` the run is zero unless `L`; when `L` it ends in the
state with the coefficient multiplied by `c`, the word `f`, no Hadamard waiting, `n` positions on
along the tape. -/
structure WRun.Is (r : WRun) (s : WState) (L : Prop) (c : ℂ) (f : Word) (n : Nat) : Prop where
  dead : ¬ L → r = .zero
  live : L → r = .st ⟨s.coef * c, f, none, s.pos + n⟩

namespace WRun.Is

variable {r : WRun} {s : WState} {L : Prop} {c : ℂ} {f : Word} {n : Nat}

/-- The same run, described in other words. -/
theorem congr {L' : Prop} {c' : ℂ} {f' : Word} {n' : Nat} (h : r.Is s L c f n) (hL : L ↔ L')
    (hc : L → c = c') (hf : L → f = f') (hn : n = n') : r.Is s L' c' f' n' := by
  subst hn
  refine ⟨fun h' ↦ h.dead (fun hl ↦ h' (hL.mp hl)), fun h' ↦ ?_⟩
  rw [h.live (hL.mpr h'), hc (hL.mpr h'), hf (hL.mpr h')]

/-- The description of an equal run. -/
theorem of_eq {r' : WRun} (h : r' = r) (h' : r.Is s L c f n) : r'.Is s L c f n := h ▸ h'

/-- A description reads the coefficient and the position of the state it starts from, not its
word: the word may be another. -/
theorem rebase {s' : WState} (h : r.Is s L c f n) (hc : s'.coef = s.coef) (hp : s'.pos = s.pos) :
    r.Is s' L c f n :=
  ⟨h.dead, fun hl ↦ by rw [h.live hl, hc, hp]⟩

/-- **A run continued**: both must be live; the coefficients multiply, the positions add. -/
theorem bind {e : WState → WRun} {L₂ : Prop} {c₂ : ℂ} {f₂ : Word} {n₂ : Nat}
    (h₁ : r.Is s L c f n)
    (h₂ : L → (e ⟨s.coef * c, f, none, s.pos + n⟩).Is ⟨s.coef * c, f, none, s.pos + n⟩
      L₂ c₂ f₂ n₂) : (r.bind e).Is s (L ∧ L₂) (c * c₂) f₂ (n + n₂) := by
  constructor
  · intro hn
    by_cases hL : L
    · rw [h₁.live hL]
      exact (h₂ hL).dead (fun h' ↦ hn ⟨hL, h'⟩)
    · rw [h₁.dead hL]
      rfl
  · rintro ⟨hL, hL₂⟩
    rw [h₁.live hL]
    show e _ = _
    rw [(h₂ hL).live hL₂]
    simp only [mul_assoc, Nat.add_assoc]

/-- **A run that only changes the word, continued.** -/
theorem after_word {e : WState → WRun} {g : Word} (hr : r = .st (s.setWord g))
    (h : (e (s.setWord g)).Is (s.setWord g) L c f n) : (r.bind e).Is s L c f n := by
  rw [hr]
  exact h.rebase rfl rfl

/-- **A described run, then a step that only changes the word.** -/
theorem then_word {e : WState → WRun} {f' : Word} (h : r.Is s L c f n)
    (he : e ⟨s.coef * c, f, none, s.pos + n⟩ =
      .st (WState.setWord ⟨s.coef * c, f, none, s.pos + n⟩ f')) : (r.bind e).Is s L c f' n := by
  constructor
  · intro hL
    rw [h.dead hL]
    rfl
  · intro hL
    rw [h.live hL]
    exact he

/-- A state with no Hadamard waiting, left as it is. -/
theorem st (hs : s.pend = none) : (WRun.st s).Is s True 1 s.word 0 := by
  refine ⟨fun h ↦ absurd trivial h, fun _ ↦ ?_⟩
  obtain ⟨c, f, p, n⟩ := s
  cases hs
  simp

/-- A run that only changes the word. -/
theorem word {f' : Word} (hs : s.pend = none) : (WRun.st (s.setWord f')).Is s True 1 f' 0 := by
  refine ⟨fun h ↦ absurd trivial h, fun _ ↦ ?_⟩
  obtain ⟨c, f, p, n⟩ := s
  cases hs
  simp [WState.setWord]

/-- A run that only multiplies the coefficient. -/
theorem scale {c' : ℂ} (hs : s.pend = none) : (WRun.st (s.scale c')).Is s True c' s.word 0 := by
  refine ⟨fun h ↦ absurd trivial h, fun _ ↦ ?_⟩
  obtain ⟨c, f, p, n⟩ := s
  cases hs
  simp [WState.scale]

end WRun.Is

/-! ## One step of the interpreter -/

section Step

variable (gs : GadgetEnv) (ae : ArrEnv) (dim : Nat) (pl : Bool) (tape : Nat → Bool)
variable (d : Nat) (env : VarEnv) (W : Nat → Nat) (s : WState)

theorem exec_skip : exec gs ae dim pl tape (d + 1) .skip env W s = .st s := rfl

theorem exec_seq (a b : Circ) :
    exec gs ae dim pl tape (d + 1) (.seq a b) env W s =
      (exec gs ae dim pl tape (d + 1) a env W s).bind (exec gs ae dim pl tape (d + 1) b env W) :=
  rfl

/-- A sequence whose first part ends in a state. -/
theorem exec_seq_st (a b : Circ) {s₁ : WState}
    (h : exec gs ae dim pl tape (d + 1) a env W s = .st s₁) :
    exec gs ae dim pl tape (d + 1) (.seq a b) env W s =
      exec gs ae dim pl tape (d + 1) b env W s₁ := by
  rw [exec_seq, h]
  rfl

theorem exec_seq_fun (a b : Circ) :
    exec gs ae dim pl tape (d + 1) (.seq a b) env W =
      fun s ↦ (exec gs ae dim pl tape (d + 1) a env W s).bind
        (exec gs ae dim pl tape (d + 1) b env W) := rfl

/-- Three statements at the head of a sequence, taken together. -/
theorem exec_seq2 (a b r : Circ) :
    exec gs ae dim pl tape (d + 1) (.seq a (.seq b r)) env W s =
      (exec gs ae dim pl tape (d + 1) (.seq a b) env W s).bind
        (exec gs ae dim pl tape (d + 1) r env W) := by
  simp only [exec_seq_fun, WRun.bind_assoc]

theorem exec_seq3 (a b c r : Circ) :
    exec gs ae dim pl tape (d + 1) (.seq a (.seq b (.seq c r))) env W s =
      (exec gs ae dim pl tape (d + 1) (.seq a (.seq b c)) env W s).bind
        (exec gs ae dim pl tape (d + 1) r env W) := by
  simp only [exec_seq_fun, WRun.bind_assoc]

/-- Five statements at the head of a sequence, taken together. -/
theorem exec_seq5 (a b c e f r : Circ) :
    exec gs ae dim pl tape (d + 1) (.seq a (.seq b (.seq c (.seq e (.seq f r))))) env W s =
      (exec gs ae dim pl tape (d + 1) (.seq a (.seq b (.seq c (.seq e f)))) env W s).bind
        (exec gs ae dim pl tape (d + 1) r env W) := by
  simp only [exec_seq_fun, WRun.bind_assoc]

theorem exec_cif (k : GExpr) (b : Circ) :
    exec gs ae dim pl tape (d + 1) (.cif k b) env W s =
      guardStep dim tape (k.eval env ae) (exec gs ae dim pl tape (d + 1) b env W) s := rfl

theorem exec_ite (p : GPred) (a b : Circ) :
    exec gs ae dim pl tape (d + 1) (.ite p a b) env W s =
      if p.eval env ae = true then exec gs ae dim pl tape (d + 1) a env W s
      else exec gs ae dim pl tape (d + 1) b env W s := rfl

theorem exec_embed (o : GExpr) (b : Circ) :
    exec gs ae dim pl tape (d + 1) (.embed o b) env W s =
      exec gs ae dim pl tape (d + 1) b env (fun w ↦ W (o.eval env ae + w)) s := rfl

theorem exec_forRange (v : String) (lo hi : GExpr) (b : Circ) :
    exec gs ae dim pl tape (d + 1) (.forRange v lo hi b) env W s =
      runList (List.range (hi.eval env ae - lo.eval env ae))
        (fun k ↦ exec gs ae dim pl tape (d + 1) b ((v, lo.eval env ae + k) :: env) W) s := rfl

theorem exec_forRangeH (v : String) (lo hi : GExpr) (b : Circ) :
    exec gs ae dim pl tape (d + 1) (.forRangeH v lo hi b) env W s =
      runList (List.range (hi.eval env ae - lo.eval env ae))
        (fun k ↦ exec gs ae dim pl tape (d + 1) b ((v, lo.eval env ae + k) :: env) W) s := rfl

theorem exec_forRangeDown (v : String) (hi : GExpr) (b : Circ) :
    exec gs ae dim pl tape (d + 1) (.forRangeDown v hi b) env W s =
      runList (List.range (hi.eval env ae)).reverse
        (fun k ↦ exec gs ae dim pl tape (d + 1) b ((v, k) :: env) W) s := rfl

theorem exec_cifPar (v : String) (n k : GExpr) (q : GPred) (b : Circ) :
    exec gs ae dim pl tape (d + 1) (.cifPar v n k q b) env W s =
      runList (List.range (n.eval env ae))
        (fun j s ↦ if q.eval ((v, j) :: env) ae = true then
            guardStep dim tape (k.eval ((v, j) :: env) ae)
              (exec gs ae dim pl tape (d + 1) b ((v, j) :: env) W) s
          else .st s) s := rfl

/-- **A call runs its callee's body**, the formals bound to the arguments' values, the wires
sent through the call's map. -/
theorem exec_call {g : String} {dfn : GadgetDef} (hf : gs.find g = some dfn)
    (hr : isRev g = false) (args : List GExpr) (x : GExpr)
    (hp : pl = true ∨ (MapExpr.gen x).isId = true) :
    exec gs ae dim pl tape (d + 1) (.call g args (.gen x)) env W s =
      exec gs ae dim pl tape d dfn.body
        (dfn.params.zip (args.map (fun e ↦ e.eval env ae)) ++ env)
        (fun w ↦ W (x.eval ((idxVar, w) :: env) ae)) s := by
  show execC gs ae dim pl tape (exec gs ae dim pl tape d) (.call g args (.gen x)) env W s = _
  simp only [execC, hr, hp, hf, and_self, ite_true]

/-- **A call placed by `#i` runs its callee's body on the caller's wires.** -/
theorem exec_call_id {g : String} {dfn : GadgetDef} (hf : gs.find g = some dfn)
    (hr : isRev g = false) (args : List GExpr) :
    exec gs ae dim pl tape (d + 1) (.call g args MapExpr.idM) env W s =
      exec gs ae dim pl tape d dfn.body
        (dfn.params.zip (args.map (fun e ↦ e.eval env ae)) ++ env) W s := by
  have h := exec_call gs ae dim pl tape d env W s hf hr args (.var idxVar) (Or.inr rfl)
  have hW : (fun w ↦ W ((GExpr.var idxVar).eval ((idxVar, w) :: env) ae)) = W :=
    funext fun w ↦ by rw [idxVar_eval]
  rw [hW] at h
  exact h

/-! ## Loops -/

theorem runList_singleton (k : Nat) (e : Nat → WState → WRun) :
    runList [k] e s = e k s := by
  rw [runList_cons]
  exact WRun.bind_pure _

/-- **A loop of steps that only change the word**: the word goes through the stages `g`. -/
theorem runList_word {e : Nat → WState → WRun} {g : Nat → Word} :
    ∀ (m : Nat), (∀ k < m, ∀ s' : WState, s'.pend = none → s'.word = g k →
        e k s' = .st (s'.setWord (g (k + 1)))) →
      s.pend = none → s.word = g 0 → runList (List.range m) e s = .st (s.setWord (g m))
  | 0, _, _, h0 => by
      obtain ⟨c, f, p, n⟩ := s
      simp only at h0
      subst h0
      rfl
  | m + 1, h, hs, h0 => by
      rw [List.range_succ, runList_append,
        runList_word m (fun k hk ↦ h k (by omega)) hs h0, WRun.bind_st, runList_singleton,
        h m (Nat.lt_succ_self m) (s.setWord (g m)) hs rfl]
      rfl

/-- **A descending loop of steps that only change the word**: step `j` runs the index
`m − 1 − j`. -/
theorem runList_word_rev {e : Nat → WState → WRun} :
    ∀ (m : Nat) (t : WState) (g : Nat → Word),
      (∀ j < m, ∀ s' : WState, s'.pend = none → s'.word = g j →
        e (m - 1 - j) s' = .st (s'.setWord (g (j + 1)))) →
      t.pend = none → t.word = g 0 →
      runList (List.range m).reverse e t = .st (t.setWord (g m))
  | 0, t, g, _, _, h0 => by
      obtain ⟨c, f, p, n⟩ := t
      simp only at h0
      subst h0
      rfl
  | m + 1, t, g, h, hs, h0 => by
      have h1 : e m t = .st (t.setWord (g 1)) := by
        have h2 := h 0 (Nat.succ_pos m) t hs h0
        rwa [show m + 1 - 1 - 0 = m by omega] at h2
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        runList_cons, h1, WRun.bind_st,
        runList_word_rev m (t.setWord (g 1)) (fun j ↦ g (j + 1)) (fun j hj s' hs' hw' ↦ by
          have h2 := h (j + 1) (by omega) s' hs' hw'
          rwa [show m + 1 - 1 - (j + 1) = m - 1 - j by omega] at h2) hs rfl]
      rfl

/-- **A `for` loop of steps that only change the word**, the loop variable from `l0`. -/
theorem forRange_word (v : String) (lo top : GExpr) (b : Circ) (m l0 : Nat)
    (hlo : lo.eval env ae = l0) (htop : top.eval env ae = l0 + m) (g : Nat → Word)
    (h : ∀ k < m, ∀ s' : WState, s'.pend = none → s'.word = g k →
      exec gs ae dim pl tape (d + 1) b ((v, l0 + k) :: env) W s' = .st (s'.setWord (g (k + 1))))
    (hs : s.pend = none) (hw : s.word = g 0) :
    exec gs ae dim pl tape (d + 1) (.forRange v lo top b) env W s = .st (s.setWord (g m)) := by
  rw [exec_forRange, hlo, htop, Nat.add_sub_cancel_left]
  exact runList_word (s := s) m h hs hw

/-- **A descending `for` loop of steps that only change the word**: step `j` runs the loop
variable `m − 1 − j`. -/
theorem forRangeDown_word (v : String) (top : GExpr) (b : Circ) (m : Nat)
    (htop : top.eval env ae = m) (g : Nat → Word)
    (h : ∀ j < m, ∀ s' : WState, s'.pend = none → s'.word = g j →
      exec gs ae dim pl tape (d + 1) b ((v, m - 1 - j) :: env) W s' =
        .st (s'.setWord (g (j + 1))))
    (hs : s.pend = none) (hw : s.word = g 0) :
    exec gs ae dim pl tape (d + 1) (.forRangeDown v top b) env W s = .st (s.setWord (g m)) := by
  rw [exec_forRangeDown, htop]
  exact runList_word_rev m s g h hs hw

/-- **A loop of releases**: step `k` reads two positions of the tape, is live when its tag is
its outcome, multiplies the coefficient by `γ k` and leaves the word `g (k + 1)`. -/
theorem runList_releases {e : Nat → WState → WRun} (hs : s.pend = none) (γ : Nat → ℂ)
    (c : Nat → ℂ) (g : Nat → Word) (hc0 : c 0 = 1) (hg0 : g 0 = s.word) :
    ∀ (m : Nat), (∀ k < m, c (k + 1) = c k * γ k) →
      (∀ k < m, (e k ⟨s.coef * c k, g k, none, s.pos + 2 * k⟩).Is
        ⟨s.coef * c k, g k, none, s.pos + 2 * k⟩
        (tape (s.pos + 2 * k + 1) = tape (s.pos + 2 * k)) (γ k) (g (k + 1)) 2) →
      (runList (List.range m) e s).Is s
        (∀ k < m, tape (s.pos + 2 * k + 1) = tape (s.pos + 2 * k)) (c m) (g m) (2 * m)
  | 0, _, _ =>
      (WRun.Is.st hs).congr (by simp) (fun _ ↦ hc0.symm) (fun _ ↦ hg0.symm) rfl
  | m + 1, hc, step => by
      rw [List.range_succ, runList_append]
      have ih := runList_releases hs γ c g hc0 hg0 m (fun k hk ↦ hc k (by omega))
        (fun k hk ↦ step k (by omega))
      refine (ih.bind fun _ ↦ (by rw [runList_singleton]; exact step m (Nat.lt_succ_self m))).congr
        ?_ (fun _ ↦ (hc m (Nat.lt_succ_self m)).symm) (fun _ ↦ rfl) (by omega)
      constructor
      · rintro ⟨h1, h2⟩ k hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
        · exact h1 k hk
        · exact h2
      · intro h
        exact ⟨fun k hk ↦ h k (by omega), h m (Nat.lt_succ_self m)⟩

/-! ## The gates, on a state with no Hadamard waiting -/

variable {s}

theorem exec_X (hs : s.pend = none) (q : GExpr) (hq : W (q.eval env ae) < dim) :
    exec gs ae dim pl tape (d + 1) (.X q) env W s =
      .st (s.setWord (update s.word (W (q.eval env ae)) (!s.word (W (q.eval env ae))))) := by
  show execC gs ae dim pl tape _ (.X q) env W s = _
  simp only [execC, hs, hq, and_self, ite_true]

theorem exec_CX (hs : s.pend = none) (a t : GExpr) (ha : W (a.eval env ae) < dim)
    (ht : W (t.eval env ae) < dim) (hat : W (a.eval env ae) ≠ W (t.eval env ae)) :
    exec gs ae dim pl tape (d + 1) (.CX a t) env W s =
      .st (s.setWord (update s.word (W (t.eval env ae))
        (xor (s.word (W (t.eval env ae))) (s.word (W (a.eval env ae)))))) := by
  show execC gs ae dim pl tape _ (.CX a t) env W s = _
  simp only [execC, hs, ha, ht, hat, ne_eq, not_false_eq_true, and_self, ite_true]

theorem exec_CCX (hs : s.pend = none) (a b t : GExpr) (ha : W (a.eval env ae) < dim)
    (hb : W (b.eval env ae) < dim) (ht : W (t.eval env ae) < dim)
    (hab : W (a.eval env ae) ≠ W (b.eval env ae)) (hat : W (a.eval env ae) ≠ W (t.eval env ae))
    (hbt : W (b.eval env ae) ≠ W (t.eval env ae)) :
    exec gs ae dim pl tape (d + 1) (.CCX a b t) env W s =
      .st (s.setWord (update s.word (W (t.eval env ae))
        (xor (s.word (W (t.eval env ae)))
          (s.word (W (a.eval env ae)) && s.word (W (b.eval env ae)))))) := by
  show execC gs ae dim pl tape _ (.CCX a b t) env W s = _
  simp only [execC, hs, ha, hb, ht, hab, hat, hbt, ne_eq, not_false_eq_true, and_self, ite_true]

/-- A `Z`: the sign of the wire. -/
theorem exec_Z (hs : s.pend = none) (q k : GExpr) (hk : k.eval env ae = 0)
    (hq : W (q.eval env ae) < dim) :
    exec gs ae dim pl tape (d + 1) (.Rz q k) env W s =
      .st (s.scale (sgn (s.word (W (q.eval env ae))))) := by
  show execC gs ae dim pl tape _ (.Rz q k) env W s = _
  simp only [execC, hs, hq, and_self, ite_true, hk, rzPhase_zero]
  rfl

/-- A controlled `Z`: the sign of the two wires' and. -/
theorem exec_CZ (hs : s.pend = none) (a t k : GExpr) (hk : k.eval env ae = 0)
    (ha : W (a.eval env ae) < dim) (ht : W (t.eval env ae) < dim)
    (hat : W (a.eval env ae) ≠ W (t.eval env ae)) :
    exec gs ae dim pl tape (d + 1) (.ctrl a (.Rz t k)) env W s =
      .st (s.scale (sgn (s.word (W (a.eval env ae)) && s.word (W (t.eval env ae))))) := by
  show execC gs ae dim pl tape _ (.ctrl a (.Rz t k)) env W s = _
  simp only [execC, hs, ha, ht, hat, ne_eq, not_false_eq_true, and_self, ite_true, hk,
    rzPhase_zero]
  congr 2
  cases s.word (W (a.eval env ae)) <;> cases s.word (W (t.eval env ae)) <;> simp [sgn]

/-! ## A phase under a record -/

/-- **A correction under a record.**  When the body only multiplies the coefficient, by `φ` of
the word, the control is live when its tag is the record's value, and the coefficient is `φ`
when the record is set. -/
theorem exec_guardPhase (hs : s.pend = none) (k : GExpr) (fix : Circ)
    (hk : k.eval env ae < dim) (φ : Word → ℂ)
    (hfix : ∀ s' : WState, s'.pend = none →
      exec gs ae dim pl tape (d + 1) fix env W s' = .st (s'.scale (φ s'.word))) :
    (exec gs ae dim pl tape (d + 1) (.cif k fix) env W s).Is s
      (tape s.pos = s.word (k.eval env ae))
      (if s.word (k.eval env ae) = true then φ s.word else 1) s.word 1 := by
  obtain ⟨c, f, p, n⟩ := s
  cases hs
  rw [exec_cif]
  unfold guardStep
  simp only [and_self, hk, ite_true, WState.step]
  constructor
  · intro hL
    rw [ite_eq_right (fun e ↦ hL e.symm)]
  · intro hL
    have hL' : f (k.eval env ae) = tape n := hL.symm
    rw [ite_eq_left hL']
    by_cases ht : tape n = true
    · rw [ite_eq_left ht, hfix _ rfl, hL', ite_eq_left ht]
      rfl
    · rw [ite_eq_right ht, hL', ite_eq_right ht, mul_one]

/-! ## A wire released by measurement -/

/-- **A wire released by measurement.**  A Hadamard on the wire `q`, its measurement into the
clear record `k`, and under the record a body that multiplies the coefficient by `φ` of the word
and flips `q`.  The run is live when the tag read by the control is the outcome `o`; the wire is
left clear, the record holds `o`, and the coefficient is `(√2/2)·(−1)^(o ∧ wire)`, times `φ` of
the word after the measurement when `o` is set. -/
theorem exec_releaseBy (hs : s.pend = none) (q k : GExpr) (body : Circ)
    (hq : W (q.eval env ae) < dim) (hk : k.eval env ae < dim)
    (hqk : W (q.eval env ae) ≠ k.eval env ae) (hrec : s.word (k.eval env ae) = false)
    (φ : Word → ℂ)
    (hbody : ∀ s' : WState, s'.pend = none →
      exec gs ae dim pl tape (d + 1) body env W s' =
        .st ⟨s'.coef * φ s'.word,
          update s'.word (W (q.eval env ae)) (!s'.word (W (q.eval env ae))), none, s'.pos⟩) :
    (exec gs ae dim pl tape (d + 1)
        (.seq (.H q) (.seq (.measure q k) (.cif k body))) env W s).Is s
      (tape (s.pos + 1) = tape s.pos)
      ((Real.sqrt 2 / 2 : ℂ) * sgn (tape s.pos && s.word (W (q.eval env ae))) *
        (if tape s.pos = true then
          φ (update (update s.word (W (q.eval env ae)) true) (k.eval env ae) true) else 1))
      (update (update s.word (W (q.eval env ae)) false) (k.eval env ae) (tape s.pos)) 2 := by
  obtain ⟨c, f, p, n⟩ := s
  cases hs
  simp only at hrec
  have hkq : k.eval env ae ≠ W (q.eval env ae) := fun e ↦ hqk e.symm
  -- the Hadamard and the measurement
  have hH : exec gs ae dim pl tape (d + 1) (.H q) env W ⟨c, f, none, n⟩ =
      .st ⟨c, f, some (W (q.eval env ae)), n⟩ := by
    show execC gs ae dim pl tape _ (.H q) env W _ = _
    simp only [execC, hq, and_self, ite_true]
  have hM : exec gs ae dim pl tape (d + 1) (.measure q k) env W
      ⟨c, f, some (W (q.eval env ae)), n⟩ =
      .st ⟨c * ((Real.sqrt 2 / 2 : ℂ) * sgn (tape n && f (W (q.eval env ae)))),
        update (update f (W (q.eval env ae)) (tape n)) (k.eval env ae) (tape n), none,
        n + 1⟩ := by
    show execC gs ae dim pl tape _ (.measure q k) env W _ = _
    simp only [execC, measStep, hq, hk, hqk, ne_eq, not_false_eq_true, and_self, ite_true, hrec,
      Bool.false_xor]
    congr 3
    by_cases ht : tape n = true <;> by_cases hfq : f (W (q.eval env ae)) = true <;>
      simp [sgn, ht, hfq]
  rw [exec_seq, hH, WRun.bind_st, exec_seq, hM, WRun.bind_st, exec_cif]
  unfold guardStep
  simp only [and_self, hk, ite_true, update_eq, WState.step]
  constructor
  · intro hL
    have hL' : ¬ tape n = tape (n + 1) := fun e ↦ hL e.symm
    rw [ite_eq_right hL']
  · intro hL
    have hL' : tape n = tape (n + 1) := hL.symm
    rw [ite_eq_left hL']
    by_cases ht : tape n = true
    · have ht1 : tape (n + 1) = true := by rw [← hL']; exact ht
      rw [ite_eq_left ht1, hbody _ rfl]
      simp only [WRun.st.injEq, WState.mk.injEq, ht, ite_true, and_true]
      refine ⟨by ring, ?_⟩
      funext w
      by_cases hw : w = W (q.eval env ae)
      · subst hw
        simp [update_neq _ _ _ _ hqk]
      · by_cases hw2 : w = k.eval env ae
        · subst hw2
          simp [update_neq _ _ _ _ hkq]
        · simp [update_neq _ _ _ _ hw, update_neq _ _ _ _ hw2]
    · have ht0 : tape n = false := by simpa using! ht
      have ht1 : ¬ tape (n + 1) = true := by rw [← hL']; exact ht
      rw [ite_eq_right ht1]
      simp only [ht0, Bool.false_eq_true, ite_false, mul_one]

/-- **A wire released by measurement, with a correction.**  The body under the record is a
correction `fix` that only multiplies the coefficient, by `φ` of the word, then the flip of the
wire.  With a correction whose phase is the sign of the wire's value the two signs cancel. -/
theorem exec_release (hs : s.pend = none) (q k : GExpr) (fix : Circ)
    (hq : W (q.eval env ae) < dim) (hk : k.eval env ae < dim)
    (hqk : W (q.eval env ae) ≠ k.eval env ae) (hrec : s.word (k.eval env ae) = false)
    (φ : Word → ℂ)
    (hfix : ∀ s' : WState, s'.pend = none →
      exec gs ae dim pl tape (d + 1) fix env W s' = .st (s'.scale (φ s'.word))) :
    (exec gs ae dim pl tape (d + 1)
        (.seq (.H q) (.seq (.measure q k) (.cif k (.seq fix (.X q))))) env W s).Is s
      (tape (s.pos + 1) = tape s.pos)
      ((Real.sqrt 2 / 2 : ℂ) * sgn (tape s.pos && s.word (W (q.eval env ae))) *
        (if tape s.pos = true then
          φ (update (update s.word (W (q.eval env ae)) true) (k.eval env ae) true) else 1))
      (update (update s.word (W (q.eval env ae)) false) (k.eval env ae) (tape s.pos)) 2 :=
  exec_releaseBy gs ae dim pl tape d env W hs q k _ hq hk hqk hrec φ fun s' hs' ↦ by
    obtain ⟨c', f', p', n'⟩ := s'
    cases hs'
    rw [exec_seq, hfix _ rfl, WRun.bind_st,
      exec_X gs ae dim pl tape d env W (s := WState.scale ⟨c', f', none, n'⟩ (φ f')) rfl q hq]
    rfl

/-- **A wire cleared by measurement**: no correction, the wire's flip alone under the record.
The sign `(−1)^(o ∧ wire)` is left in the coefficient. -/
theorem exec_clear (hs : s.pend = none) (q k : GExpr) (hq : W (q.eval env ae) < dim)
    (hk : k.eval env ae < dim) (hqk : W (q.eval env ae) ≠ k.eval env ae)
    (hrec : s.word (k.eval env ae) = false) :
    (exec gs ae dim pl tape (d + 1)
        (.seq (.H q) (.seq (.measure q k) (.cif k (.X q)))) env W s).Is s
      (tape (s.pos + 1) = tape s.pos)
      ((Real.sqrt 2 / 2 : ℂ) * sgn (tape s.pos && s.word (W (q.eval env ae))))
      (update (update s.word (W (q.eval env ae)) false) (k.eval env ae) (tape s.pos)) 2 :=
  (exec_releaseBy gs ae dim pl tape d env W hs q k _ hq hk hqk hrec (fun _ ↦ 1) fun s' hs' ↦ by
    rw [exec_X gs ae dim pl tape d env W hs' q hq, mul_one]
    obtain ⟨c, f, p, n⟩ := s'
    cases hs'
    rfl).congr Iff.rfl (fun _ ↦ by split_ifs <;> ring) (fun _ ↦ rfl) rfl

end Step

#verify_clean rzPhase_zero
#verify_clean WRun.Is.bind
#verify_clean exec_call
#verify_clean exec_call_id
#verify_clean runList_word
#verify_clean runList_releases
#verify_clean exec_CZ
#verify_clean exec_guardPhase
#verify_clean exec_releaseBy
#verify_clean exec_release
#verify_clean exec_clear

end FormalRV.Descent.Passes.GroundExec
