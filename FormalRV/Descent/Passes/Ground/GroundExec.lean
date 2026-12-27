import FormalRV.Descent.Passes.Ground.GroundKraus
import FormalRV.QParamSpec.Hoare.KrausWords

/-!
# A reference interpreter of the source on basis words

A measuring program computes on basis words: each Kraus operator of the command it lowers to
sends a word to a multiple of a word.  `exec` is the program's run on a word, given a tape of
bits: the outcomes of its measurements and the values its classical controls read, in order.

* The state (`WState`): a coefficient, a word, a Hadamard waiting for the measurement of its wire
  (`pend`), and the position on the tape.  Its vector is `WState.vec`.
* A run (`WRun`) ends in a state, is zero (`zero`: the tape names a branch this word does not
  take), or is refused (`err`: a wire out of range, two wires of a gate equal, a Hadamard not
  followed by the measurement of its wire, a call that is reversed, placed by a map or of an
  unknown gadget, a `prim`, a control of anything but a phase, the call depth exhausted).
* A flip, a `CNOT`, a Toffoli change the word; a phase and a controlled phase multiply the
  coefficient; a Hadamard waits; the measurement of its wire reads the outcome `o` from the tape,
  leaves the wire in `o`, flips the record by `o`, and multiplies the coefficient by
  `(√2/2)·(−1)^(o ∧ wire)`.  A measurement with no Hadamard waiting reads the outcome from the
  tape and is zero unless the wire holds it.  A classical control reads its tag from the tape, is
  zero unless the record holds it, and runs its body when the tag is set (`guardStep`).  A record
  parity is the loop over its records.  A call runs the callee's body one depth down.
* The wires of the source go through a wire function `W`: an `embed` composes a shift into it,
  and a call placed by a map `i ↦ e` composes the map.  The flag `pl` says whether placed calls
  are run (`true`: the authored source is run as written) or refused (`false`: only calls placed
  by `#i` run, which is the fragment the lowering's rules invert).
* `Sound C e`: for every Kraus operator `K` of `C` there is a list of bits such that, on every
  tape that continues it from the state's position and on every state, the run `e` is refused,
  or is zero and `K` sends the state's vector to zero, or ends in a state whose vector is `K`
  applied to the first, the position advanced by the list's length.
* `exec_sound`: a source that eventually lowers to `C` (`GAt`) runs soundly for `C`, at every
  depth, in a `GadgetsOK` library, placed calls refused and `W` the `embed` shift.  `exec_kraus`
  is the form used on a word from position `0`: for every Kraus operator there is a tape whose
  run gives the operator's action on every word.
* `WRun.Ext r' r`: `r'` is `r` unless `r` is refused; it passes through sequences, loops and
  classical controls.  `MapInline/MapInlineExec` proves with it that the run of an authored
  source with its placed calls is the run of its map-inlined form.

So a statement about the Kraus operators of a lowered program on words is a statement about
`exec` on the source: no matrix is left in it.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.QParamSpec.Hoare (krausList Word mem_krausList_skip mem_krausList_embedU
  mem_krausList_useq mem_krausList_meas hmeas_true hmeas_false)

/-! ## The leaves a source lowers to -/

section Leaves

variable {gs : GadgetEnv} {ae : ArrEnv} {dim : Nat} {env : VarEnv} {off : Nat}

theorem GAt.X_inv {q : GExpr} {C : BaseCom dim} (h : GAt gs ae dim env off (.X q) C) :
    C = Com.embedU (BaseUCom.X (off + q.eval env ae)) :=
  GAt.unique h ⟨1, fun g hg r ↦ by
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    rw [FormalRV.QParam.elab_X]; simp [Circ.toBaseCom, nexpr_eval]⟩

theorem GAt.CX_inv {a t : GExpr} {C : BaseCom dim} (h : GAt gs ae dim env off (.CX a t) C) :
    C = Com.embedU (BaseUCom.CNOT (off + a.eval env ae) (off + t.eval env ae)) :=
  GAt.unique h ⟨1, fun g hg r ↦ by
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    rw [FormalRV.QParam.elab_CX]; simp [Circ.toBaseCom, nexpr_eval]⟩

theorem GAt.CCX_inv {a b t : GExpr} {C : BaseCom dim}
    (h : GAt gs ae dim env off (.CCX a b t) C) :
    C = Com.embedU
      (BaseUCom.CCX (off + a.eval env ae) (off + b.eval env ae) (off + t.eval env ae)) :=
  GAt.unique h ⟨1, fun g hg r ↦ by
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    rw [FormalRV.QParam.elab_CCX]; simp [Circ.toBaseCom, nexpr_eval]⟩

theorem GAt.H_inv {q : GExpr} {C : BaseCom dim} (h : GAt gs ae dim env off (.H q) C) :
    C = Com.embedU (BaseUCom.H (off + q.eval env ae)) :=
  GAt.unique h ⟨1, fun g hg r ↦ by
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    rw [FormalRV.QParam.elab_H]; simp [Circ.toBaseCom, nexpr_eval]⟩

theorem GAt.Rz_inv {q k : GExpr} {C : BaseCom dim} (h : GAt gs ae dim env off (.Rz q k) C) :
    C = Com.embedU
      (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (k.eval env ae))) (off + q.eval env ae)) :=
  GAt.unique h ⟨1, fun g hg r ↦ by
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    rw [FormalRV.QParam.elab_Rz]; simp [Circ.toBaseCom, nexpr_eval]⟩

theorem GAt.cRz_inv {a t k : GExpr} {C : BaseCom dim}
    (h : GAt gs ae dim env off (.ctrl a (.Rz t k)) C) :
    C = Com.embedU (BaseUCom.controlled_Rz (off + a.eval env ae) (off + t.eval env ae)
      (-(Real.pi / (2 : ℝ) ^ (k.eval env ae)))) :=
  GAt.unique h ⟨2, fun g hg r ↦ by
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 + 1 := ⟨g - 2, by omega⟩
    rw [FormalRV.QParam.elab_ctrl, FormalRV.QParam.elab_Rz]
    simp [Circ.toBaseCom, nexpr_eval, BaseUCom.controlled_Rz]⟩

end Leaves

namespace GroundExec

/-! ## States and runs -/

/-- **The state of a run on words**: a coefficient, a word, the wire of a Hadamard waiting for
its measurement, the position on the tape. -/
structure WState where
  coef : ℂ
  word : Word
  pend : Option Nat
  pos : Nat

/-- The vector of a state. -/
noncomputable def WState.vec (dim : Nat) (s : WState) : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ :=
  s.coef • (match s.pend with
    | none => f_to_vec dim s.word
    | some q => uc_eval (BaseUCom.H q : BaseUCom dim) * f_to_vec dim s.word)

theorem WState.vec_none {dim : Nat} {s : WState} (h : s.pend = none) :
    s.vec dim = s.coef • f_to_vec dim s.word := by
  simp only [WState.vec, h]

theorem WState.vec_some {dim : Nat} {s : WState} {q : Nat} (h : s.pend = some q) :
    s.vec dim = s.coef • (uc_eval (BaseUCom.H q : BaseUCom dim) * f_to_vec dim s.word) := by
  simp only [WState.vec, h]

/-- The state with another word. -/
def WState.setWord (s : WState) (f : Word) : WState := { s with word := f }

/-- The state with its coefficient multiplied. -/
def WState.scale (s : WState) (c : ℂ) : WState := { s with coef := s.coef * c }

/-- The state one position further on the tape. -/
def WState.step (s : WState) : WState := { s with pos := s.pos + 1 }

/-- **The end of a run**: refused, zero, or a state. -/
inductive WRun where
  | err
  | zero
  | st (s : WState)

/-- A run continued. -/
def WRun.bind : WRun → (WState → WRun) → WRun
  | .err, _ => .err
  | .zero, _ => .zero
  | .st s, k => k s

@[simp] theorem WRun.bind_err (k : WState → WRun) : WRun.err.bind k = .err := rfl

@[simp] theorem WRun.bind_zero (k : WState → WRun) : WRun.zero.bind k = .zero := rfl

@[simp] theorem WRun.bind_st (s : WState) (k : WState → WRun) : (WRun.st s).bind k = k s := rfl

theorem WRun.bind_pure (r : WRun) : r.bind .st = r := by cases r <;> rfl

theorem WRun.bind_assoc (r : WRun) (f g : WState → WRun) :
    (r.bind f).bind g = r.bind (fun s ↦ (f s).bind g) := by cases r <;> rfl

/-- Cells run in order. -/
def runList (ks : List Nat) (e : Nat → WState → WRun) (s : WState) : WRun :=
  ks.foldl (fun acc k ↦ acc.bind (e k)) (.st s)

theorem foldl_bind (e : Nat → WState → WRun) : ∀ (ks : List Nat) (r : WRun),
    ks.foldl (fun acc k ↦ acc.bind (e k)) r = r.bind (runList ks e)
  | [], r => (WRun.bind_pure r).symm
  | k :: ks, r => by
      rw [List.foldl_cons, foldl_bind e ks, WRun.bind_assoc]
      congr 1
      funext s
      exact (foldl_bind e ks (e k s)).symm

@[simp] theorem runList_nil (e : Nat → WState → WRun) (s : WState) : runList [] e s = .st s := rfl

theorem runList_cons (k : Nat) (ks : List Nat) (e : Nat → WState → WRun) (s : WState) :
    runList (k :: ks) e s = (e k s).bind (runList ks e) :=
  foldl_bind e ks (e k s)

theorem runList_append (ks ks' : List Nat) (e : Nat → WState → WRun) (s : WState) :
    runList (ks ++ ks') e s = (runList ks e s).bind (runList ks' e) := by
  unfold runList
  rw [List.foldl_append, foldl_bind]
  rfl

/-! ## The interpreter -/

/-- The phase of `Rz(q, k)` on a set wire. -/
noncomputable def rzPhase (k : Nat) : ℂ :=
  Complex.exp (((-(Real.pi / (2 : ℝ) ^ k) : ℝ) : ℂ) * Complex.I)

section Exec

variable (gs : GadgetEnv) (ae : ArrEnv) (dim : Nat) (pl : Bool) (tape : Nat → Bool)

/-- **A classical control on the record wire `wk`**: the tag read from the tape is the record's
value, or the run is zero; the body runs when the tag is set. -/
def guardStep (wk : Nat) (body : WState → WRun) (s : WState) : WRun :=
  if s.pend = none ∧ wk < dim then
    if s.word wk = tape s.pos then
      if tape s.pos = true then body s.step else .st s.step
    else .zero
  else .err

/-- **The measurement of the wire `w` into the record wire `wk`**, the outcome read from the
tape.  After a Hadamard on `w` the wire is left in the outcome and the record flipped by it, with
the coefficient `(√2/2)·(−1)^(outcome ∧ wire)`; with no Hadamard waiting the run is zero unless
the wire holds the outcome. -/
noncomputable def measStep (w wk : Nat) (s : WState) : WRun :=
  match s.pend with
  | some p =>
      if p = w ∧ w < dim ∧ wk < dim ∧ w ≠ wk then
        .st ⟨s.coef * ((Real.sqrt 2 / 2 : ℂ) *
            (if tape s.pos = true ∧ s.word w = true then -1 else 1)),
          update (update s.word w (tape s.pos)) wk (xor (s.word wk) (tape s.pos)), none,
          s.pos + 1⟩
      else .err
  | none =>
      if w < dim ∧ wk < dim then
        if s.word w = tape s.pos then
          .st (s.setWord (update s.word wk (xor (s.word wk) (tape s.pos)))).step
        else .zero
      else .err

/-- One level of the interpreter: calls run by `rec`.  `W` sends a wire of the source to its
wire on the device: an `embed` and a placed call compose it. -/
noncomputable def execC (rec : Circ → VarEnv → (Nat → Nat) → WState → WRun) :
    Circ → VarEnv → (Nat → Nat) → WState → WRun
  | .skip, _, _, s => .st s
  | .X q, env, W, s =>
      if s.pend = none ∧ W (q.eval env ae) < dim then
        .st (s.setWord (update s.word (W (q.eval env ae)) (!s.word (W (q.eval env ae)))))
      else .err
  | .CX a t, env, W, s =>
      if s.pend = none ∧ W (a.eval env ae) < dim ∧ W (t.eval env ae) < dim ∧
          W (a.eval env ae) ≠ W (t.eval env ae) then
        .st (s.setWord (update s.word (W (t.eval env ae))
          (xor (s.word (W (t.eval env ae))) (s.word (W (a.eval env ae))))))
      else .err
  | .CCX a b t, env, W, s =>
      if s.pend = none ∧ W (a.eval env ae) < dim ∧ W (b.eval env ae) < dim ∧
          W (t.eval env ae) < dim ∧ W (a.eval env ae) ≠ W (b.eval env ae) ∧
          W (a.eval env ae) ≠ W (t.eval env ae) ∧ W (b.eval env ae) ≠ W (t.eval env ae) then
        .st (s.setWord (update s.word (W (t.eval env ae))
          (xor (s.word (W (t.eval env ae)))
            (s.word (W (a.eval env ae)) && s.word (W (b.eval env ae))))))
      else .err
  | .H q, env, W, s =>
      if s.pend = none ∧ W (q.eval env ae) < dim then
        .st { s with pend := some (W (q.eval env ae)) }
      else .err
  | .Rz q k, env, W, s =>
      if s.pend = none ∧ W (q.eval env ae) < dim then
        .st (s.scale (if s.word (W (q.eval env ae)) = true then rzPhase (k.eval env ae) else 1))
      else .err
  | .measure q k, env, W, s => measStep dim tape (W (q.eval env ae)) (k.eval env ae) s
  | .cif k b, env, W, s => guardStep dim tape (k.eval env ae) (execC rec b env W) s
  | .prim _ _, _, _, _ => .err
  | .call g args (.gen x), env, W, s =>
      if isRev g = false ∧ (pl = true ∨ (MapExpr.gen x).isId = true) then
        match gs.find g with
        | some d => rec d.body (d.params.zip (args.map (fun e ↦ e.eval env ae)) ++ env)
            (fun w ↦ W (x.eval ((idxVar, w) :: env) ae)) s
        | none => .err
      else .err
  | .call _ _ (.table _), _, _, _ => .err
  | .ctrl a (.Rz t k), env, W, s =>
      if s.pend = none ∧ W (a.eval env ae) < dim ∧ W (t.eval env ae) < dim ∧
          W (a.eval env ae) ≠ W (t.eval env ae) then
        .st (s.scale
          (if s.word (W (a.eval env ae)) = true ∧ s.word (W (t.eval env ae)) = true then
            rzPhase (k.eval env ae) else 1))
      else .err
  | .ctrl _ _, _, _, _ => .err
  | .embed o b, env, W, s => execC rec b env (fun w ↦ W (o.eval env ae + w)) s
  | .ite p a b, env, W, s =>
      if p.eval env ae = true then execC rec a env W s else execC rec b env W s
  | .seq a b, env, W, s => (execC rec a env W s).bind (execC rec b env W)
  | .forRange v lo hi b, env, W, s =>
      runList (List.range (hi.eval env ae - lo.eval env ae))
        (fun k ↦ execC rec b ((v, lo.eval env ae + k) :: env) W) s
  | .forRangeH v lo hi b, env, W, s =>
      runList (List.range (hi.eval env ae - lo.eval env ae))
        (fun k ↦ execC rec b ((v, lo.eval env ae + k) :: env) W) s
  | .forRangeDown v hi b, env, W, s =>
      runList (List.range (hi.eval env ae)).reverse
        (fun k ↦ execC rec b ((v, k) :: env) W) s
  | .cifPar v n k q b, env, W, s =>
      runList (List.range (n.eval env ae))
        (fun j s ↦ if q.eval ((v, j) :: env) ae = true then
            guardStep dim tape (k.eval ((v, j) :: env) ae) (execC rec b ((v, j) :: env) W) s
          else .st s) s

/-- **The run of a source on a word**, to call depth `d`, its wires sent through `W`. -/
noncomputable def exec : Nat → Circ → VarEnv → (Nat → Nat) → WState → WRun
  | 0 => fun _ _ _ _ ↦ .err
  | d + 1 => execC gs ae dim pl tape (exec d)

end Exec

/-- The local index of a call's map reads itself: a call placed by `#i` keeps the wires. -/
theorem idxVar_eval (ae : ArrEnv) (w : Nat) (E : VarEnv) :
    (GExpr.var idxVar).eval ((idxVar, w) :: E) ae = w := by
  show FormalRV.Symbolic.ScalarEnv.get ((idxVar, w) :: E) idxVar = w
  rw [FormalRV.Symbolic.ScalarEnv.get_cons, ite_eq_left rfl]

/-! ## One run in place of another -/

/-- `r'` is `r`, unless `r` is refused. -/
def WRun.Ext (r' r : WRun) : Prop := r ≠ .err → r' = r

theorem WRun.Ext.refl (r : WRun) : r.Ext r := fun _ ↦ rfl

theorem WRun.Ext.bind {r' r : WRun} {f' f : WState → WRun} (h : r'.Ext r)
    (hf : ∀ s, (f' s).Ext (f s)) : (r'.bind f').Ext (r.bind f) := by
  intro hne
  cases r with
  | err => exact absurd rfl hne
  | zero => rw [h (by simp)]; rfl
  | st s => rw [h (by simp)]; exact hf s hne

theorem runList_ext {e' e : Nat → WState → WRun} :
    ∀ (ks : List Nat), (∀ k ∈ ks, ∀ s, (e' k s).Ext (e k s)) →
      ∀ s, (runList ks e' s).Ext (runList ks e s)
  | [], _, s => WRun.Ext.refl _
  | k :: ks, h, s => by
      rw [runList_cons, runList_cons]
      exact (h k (by simp) s).bind (runList_ext ks fun j hj ↦ h j (by simp [hj]))

theorem guardStep_ext (dim : Nat) (tape : Nat → Bool) (wk : Nat) {b' b : WState → WRun}
    (h : ∀ s, (b' s).Ext (b s)) (s : WState) :
    (guardStep dim tape wk b' s).Ext (guardStep dim tape wk b s) := by
  intro hne
  unfold guardStep at hne ⊢
  split_ifs at hne ⊢ with h1 h2 h3
  · exact h _ hne
  · rfl
  · rfl
  · rfl

/-! ## Soundness for the Kraus operators -/

section Sound

variable {dim : Nat}

/-- The tape continues the list `τ` from position `p`. -/
def TapeAt (tape : Nat → Bool) : Nat → List Bool → Prop
  | _, [] => True
  | p, b :: τ => tape p = b ∧ TapeAt tape (p + 1) τ

theorem tapeAt_append {tape : Nat → Bool} : ∀ {τ₁ τ₂ : List Bool} {p : Nat},
    TapeAt tape p (τ₁ ++ τ₂) ↔ TapeAt tape p τ₁ ∧ TapeAt tape (p + τ₁.length) τ₂
  | [], τ₂, p => by simp [TapeAt]
  | b :: τ₁, τ₂, p => by
      simp only [List.cons_append, TapeAt, List.length_cons, tapeAt_append (τ₁ := τ₁), and_assoc]
      rw [show p + 1 + τ₁.length = p + (τ₁.length + 1) by omega]

/-- The tape that holds a list of bits, then zeros. -/
def tapeOf (τ : List Bool) : Nat → Bool := fun i ↦ τ.getD i false

theorem tapeAt_tapeOf_aux : ∀ (τ pre : List Bool), TapeAt (tapeOf (pre ++ τ)) pre.length τ
  | [], _ => trivial
  | b :: τ, pre => by
      refine ⟨by simp [tapeOf], ?_⟩
      have h := tapeAt_tapeOf_aux τ (pre ++ [b])
      rwa [List.append_assoc, List.singleton_append, List.length_append, List.length_singleton]
        at h

theorem tapeAt_tapeOf (τ : List Bool) : TapeAt (tapeOf τ) 0 τ := tapeAt_tapeOf_aux τ []

/-- What a run from the state `s` says of the operator `K`, the tape read over `n` positions. -/
def WRun.Holds (dim : Nat) (K : Square dim) (s : WState) (n : Nat) : WRun → Prop
  | .err => True
  | .zero => K * s.vec dim = 0
  | .st r => r.pos = s.pos + n ∧ K * s.vec dim = r.vec dim

/-- **A run sound for a command**: every Kraus operator has a list of bits on whose tapes the
run, when not refused, is the operator's action on the state's vector. -/
def Sound (C : BaseCom dim) (e : (Nat → Bool) → WState → WRun) : Prop :=
  ∀ K ∈ krausList C, ∃ τ : List Bool, ∀ (tape : Nat → Bool) (s : WState),
    TapeAt tape s.pos τ → (e tape s).Holds dim K s τ.length

theorem WRun.Holds.of_eq {K K' : Square dim} {s s' : WState} {n n' : Nat} {r : WRun}
    (hv : K * s.vec dim = K' * s'.vec dim) (hp : s'.pos + n' = s.pos + n)
    (h : r.Holds dim K' s' n') : r.Holds dim K s n := by
  cases r with
  | err => trivial
  | zero => exact hv.trans h
  | st r => exact ⟨h.1.trans hp, hv.trans h.2⟩

namespace Sound

theorem congr {C : BaseCom dim} {e e' : (Nat → Bool) → WState → WRun}
    (h : ∀ tape s, e tape s = e' tape s) (hs : Sound C e') : Sound C e := by
  intro K hK
  obtain ⟨τ, hτ⟩ := hs K hK
  exact ⟨τ, fun tape s hag ↦ by rw [h]; exact hτ tape s hag⟩

/-- A refused run is sound for every command. -/
theorem err {C : BaseCom dim} : Sound C (fun _ _ ↦ .err) :=
  fun _ _ ↦ ⟨[], fun _ _ _ ↦ trivial⟩

theorem skip : Sound (Com.cskip : BaseCom dim) (fun _ s ↦ .st s) := by
  intro K hK
  refine ⟨[], fun tape s _ ↦ ⟨rfl, ?_⟩⟩
  rw [mem_krausList_skip.mp hK, Matrix.one_mul]

/-- A gate layer: no bit read. -/
theorem embedU {u : BaseUCom dim} {e : (Nat → Bool) → WState → WRun}
    (h : ∀ tape s, (e tape s).Holds dim (uc_eval u) s 0) : Sound (Com.embedU u) e := by
  intro K hK
  rw [mem_krausList_embedU.mp hK]
  exact ⟨[], fun tape s _ ↦ h tape s⟩

/-- **A sequence**: the lists append, the runs compose. -/
theorem useq {A B : BaseCom dim} {eA eB : (Nat → Bool) → WState → WRun} (hA : Sound A eA)
    (hB : Sound B eB) : Sound (Com.useq A B) (fun tape s ↦ (eA tape s).bind (eB tape)) := by
  intro K hK
  obtain ⟨K₂, h₂, K₁, h₁, rfl⟩ := mem_krausList_useq.mp hK
  obtain ⟨τ₁, hτ₁⟩ := hA K₁ h₁
  obtain ⟨τ₂, hτ₂⟩ := hB K₂ h₂
  refine ⟨τ₁ ++ τ₂, fun tape s hag ↦ ?_⟩
  obtain ⟨ha1, ha2⟩ := tapeAt_append.mp hag
  have h1 := hτ₁ tape s ha1
  show ((eA tape s).bind (eB tape)).Holds dim (K₂ * K₁) s (τ₁ ++ τ₂).length
  cases hr : eA tape s with
  | err => trivial
  | zero =>
      rw [hr] at h1
      show K₂ * K₁ * s.vec dim = 0
      rw [Matrix.mul_assoc, h1, Matrix.mul_zero]
  | st r =>
      rw [hr] at h1
      obtain ⟨hp, hv⟩ := h1
      have h2 := hτ₂ tape r (by rw [hp]; exact ha2)
      show (eB tape r).Holds dim (K₂ * K₁) s (τ₁ ++ τ₂).length
      refine h2.of_eq ?_ ?_
      · rw [Matrix.mul_assoc, hv]
      · rw [hp, List.length_append, Nat.add_assoc]

/-- An ascending fold of cells after a seed. -/
theorem foldl {X : Nat → BaseCom dim} {e : (Nat → Bool) → Nat → WState → WRun} :
    ∀ (ks : List Nat) (S : BaseCom dim) (eS : (Nat → Bool) → WState → WRun), Sound S eS →
      (∀ k ∈ ks, Sound (X k) (fun tape ↦ e tape k)) →
      Sound (ks.foldl (fun acc k ↦ Com.useq acc (X k)) S)
        (fun tape s ↦ (eS tape s).bind (runList ks (e tape)))
  | [], S, eS, hS, _ => hS.congr fun tape s ↦ WRun.bind_pure _
  | k :: ks, S, eS, hS, h => by
      have h' := foldl ks (Com.useq S (X k)) _ (hS.useq (h k (by simp)))
        (fun j hj ↦ h j (by simp [hj]))
      refine h'.congr fun tape s ↦ ?_
      rw [WRun.bind_assoc]
      congr 1
      funext s'
      exact runList_cons k ks (e tape) s'

/-- A loop whose cells are folded from `skip`. -/
theorem loop {X : Nat → BaseCom dim} {e : (Nat → Bool) → Nat → WState → WRun} (ks : List Nat)
    (h : ∀ k ∈ ks, Sound (X k) (fun tape ↦ e tape k)) :
    Sound (ks.foldl (fun acc k ↦ Com.useq acc (X k)) Com.cskip)
      (fun tape ↦ runList ks (e tape)) :=
  foldl ks Com.cskip _ skip h

/-- A head-first fold of cells. -/
theorem foldr {X : Nat → BaseCom dim} {e : (Nat → Bool) → Nat → WState → WRun} :
    ∀ (ks : List Nat), (∀ k ∈ ks, Sound (X k) (fun tape ↦ e tape k)) →
      Sound (ks.foldr (fun k acc ↦ Com.useq (X k) acc) Com.cskip)
        (fun tape ↦ runList ks (e tape))
  | [], _ => skip
  | k :: ks, h =>
      ((h k (by simp)).useq (foldr ks fun j hj ↦ h j (by simp [hj]))).congr
        fun tape s ↦ runList_cons k ks (e tape) s

/-- **A classical control**: the branch of the set record reads the tag `true` and runs the
body; the branch of the clear record reads the tag `false`. -/
theorem guard {wk : Nat} {B : BaseCom dim} {eB : (Nat → Bool) → WState → WRun}
    (hB : Sound B eB) :
    Sound (Com.meas wk B Com.cskip) (fun tape ↦ guardStep dim tape wk (eB tape)) := by
  intro K hK
  rcases mem_krausList_meas.mp hK with ⟨K', hK', rfl⟩ | ⟨K', hK', rfl⟩
  · obtain ⟨τ, hτ⟩ := hB K' hK'
    refine ⟨true :: τ, fun tape s hag ↦ ?_⟩
    obtain ⟨h0, hag'⟩ := hag
    show (guardStep dim tape wk (eB tape) s).Holds dim _ s _
    unfold guardStep
    by_cases hc : s.pend = none ∧ wk < dim
    · rw [ite_eq_left hc, h0]
      by_cases hw : s.word wk = true
      · rw [ite_eq_left hw, ite_eq_left rfl]
        refine (hτ tape s.step hag').of_eq ?_
          (by simp [WState.step, Nat.add_assoc, Nat.add_comm 1])
        rw [Matrix.mul_assoc, WState.vec_none hc.1, Matrix.mul_smul,
          f_to_vec_proj dim wk hc.2 true, ite_eq_left hw, one_smul,
          WState.vec_none (s := s.step) hc.1]
        rfl
      · rw [ite_eq_right hw]
        show K' * BaseUCom.proj wk dim true * s.vec dim = 0
        rw [Matrix.mul_assoc, WState.vec_none hc.1, Matrix.mul_smul,
          f_to_vec_proj dim wk hc.2 true, ite_eq_right hw, zero_smul, smul_zero, Matrix.mul_zero]
    · rw [ite_eq_right hc]
      trivial
  · rw [mem_krausList_skip.mp hK', Matrix.one_mul]
    refine ⟨[false], fun tape s hag ↦ ?_⟩
    have h0 : tape s.pos = false := hag.1
    show (guardStep dim tape wk (eB tape) s).Holds dim _ s _
    unfold guardStep
    by_cases hc : s.pend = none ∧ wk < dim
    · rw [ite_eq_left hc, h0]
      by_cases hw : s.word wk = false
      · rw [ite_eq_left hw, ite_eq_right (by simp)]
        refine ⟨rfl, ?_⟩
        rw [WState.vec_none hc.1, Matrix.mul_smul, f_to_vec_proj dim wk hc.2 false, ite_eq_left hw,
          one_smul]
        exact (WState.vec_none (s := s.step) hc.1).symm
      · rw [ite_eq_right hw]
        show BaseUCom.proj wk dim false * s.vec dim = 0
        rw [WState.vec_none hc.1, Matrix.mul_smul, f_to_vec_proj dim wk hc.2 false, ite_eq_right hw,
          zero_smul, smul_zero]
    · rw [ite_eq_right hc]
      trivial

/-- **A measurement into a record.** -/
theorem measure (w wk : Nat) :
    Sound (Com.meas w (Com.embedU (BaseUCom.X wk)) Com.cskip : BaseCom dim)
      (fun tape ↦ measStep dim tape w wk) := by
  intro K hK
  rcases mem_krausList_meas.mp hK with ⟨K', hK', rfl⟩ | ⟨K', hK', rfl⟩
  · rw [mem_krausList_embedU.mp hK']
    refine ⟨[true], fun tape s hag ↦ ?_⟩
    have h0 : tape s.pos = true := hag.1
    obtain ⟨c, f, p, n⟩ := s
    cases p with
    | none =>
        simp only [measStep]
        by_cases hc : w < dim ∧ wk < dim
        · rw [ite_eq_left hc]
          by_cases hw : f w = tape n
          · rw [ite_eq_left hw]
            refine ⟨rfl, ?_⟩
            rw [h0] at hw
            rw [Matrix.mul_assoc, WState.vec_none rfl, WState.vec_none rfl, Matrix.mul_smul,
              f_to_vec_proj dim w hc.1 true, ite_eq_left hw, one_smul, Matrix.mul_smul,
              f_to_vec_X_uc_eval dim wk hc.2]
            show c • f_to_vec dim (update f wk (!f wk)) =
              c • f_to_vec dim (update f wk (xor (f wk) (tape n)))
            rw [show tape n = true from h0, Bool.xor_true]
          · rw [ite_eq_right hw]
            rw [h0] at hw
            show uc_eval (BaseUCom.X wk) * BaseUCom.proj w dim true *
              WState.vec dim ⟨c, f, none, n⟩ = 0
            rw [Matrix.mul_assoc, WState.vec_none rfl, Matrix.mul_smul,
              f_to_vec_proj dim w hc.1 true, ite_eq_right hw, zero_smul, smul_zero, Matrix.mul_zero]
        · rw [ite_eq_right hc]
          trivial
    | some p =>
        simp only [measStep]
        by_cases hc : p = w ∧ w < dim ∧ wk < dim ∧ w ≠ wk
        · rw [ite_eq_left hc]
          obtain ⟨rfl, hw, hk, hne⟩ := hc
          refine ⟨rfl, ?_⟩
          rw [Matrix.mul_assoc, WState.vec_some rfl, WState.vec_none rfl, Matrix.mul_smul,
            Matrix.mul_smul, hmeas_true hw hk hne f, smul_smul]
          show (c * ((Real.sqrt 2 / 2 : ℂ) * (if f p = true then -1 else 1))) •
              f_to_vec dim (update (update f p true) wk (!f wk)) =
            (c * ((Real.sqrt 2 / 2 : ℂ) * (if tape n = true ∧ f p = true then -1 else 1))) •
              f_to_vec dim (update (update f p (tape n)) wk (xor (f wk) (tape n)))
          rw [show tape n = true from h0, Bool.xor_true]
          simp
        · rw [ite_eq_right hc]
          trivial
  · rw [mem_krausList_skip.mp hK', Matrix.one_mul]
    refine ⟨[false], fun tape s hag ↦ ?_⟩
    have h0 : tape s.pos = false := hag.1
    obtain ⟨c, f, p, n⟩ := s
    cases p with
    | none =>
        simp only [measStep]
        by_cases hc : w < dim ∧ wk < dim
        · rw [ite_eq_left hc]
          by_cases hw : f w = tape n
          · rw [ite_eq_left hw]
            refine ⟨rfl, ?_⟩
            rw [h0] at hw
            rw [WState.vec_none rfl, WState.vec_none rfl, Matrix.mul_smul,
              f_to_vec_proj dim w hc.1 false, ite_eq_left hw, one_smul]
            show c • f_to_vec dim f = c • f_to_vec dim (update f wk (xor (f wk) (tape n)))
            rw [show tape n = false from h0, Bool.xor_false]
            congr 1
            refine f_to_vec_congr dim _ _ fun i _ ↦ ?_
            by_cases hi : i = wk
            · subst hi
              rw [update_eq]
            · rw [update_neq _ _ _ _ hi]
          · rw [ite_eq_right hw]
            rw [h0] at hw
            show BaseUCom.proj w dim false * WState.vec dim ⟨c, f, none, n⟩ = 0
            rw [WState.vec_none rfl, Matrix.mul_smul, f_to_vec_proj dim w hc.1 false, ite_eq_right hw,
              zero_smul, smul_zero]
        · rw [ite_eq_right hc]
          trivial
    | some p =>
        simp only [measStep]
        by_cases hc : p = w ∧ w < dim ∧ wk < dim ∧ w ≠ wk
        · rw [ite_eq_left hc]
          obtain ⟨rfl, hw, hk, hne⟩ := hc
          refine ⟨rfl, ?_⟩
          rw [WState.vec_some rfl, WState.vec_none rfl, Matrix.mul_smul, hmeas_false hw f,
            smul_smul]
          show (c * (Real.sqrt 2 / 2 : ℂ)) • f_to_vec dim (update f p false) =
            (c * ((Real.sqrt 2 / 2 : ℂ) * (if tape n = true ∧ f p = true then -1 else 1))) •
              f_to_vec dim (update (update f p (tape n)) wk (xor (f wk) (tape n)))
          rw [show tape n = false from h0, Bool.xor_false]
          congr 1
          · simp
          · refine f_to_vec_congr dim _ _ fun i _ ↦ ?_
            by_cases hi : i = wk
            · subst hi
              rw [update_eq, update_neq _ _ _ _ (fun e ↦ hne e.symm)]
            · rw [update_neq _ _ _ _ hi]
        · rw [ite_eq_right hc]
          trivial

end Sound

/-- A run that changes the word and the coefficient of a state with no Hadamard waiting. -/
theorem holds_word {K : Square dim} {s r : WState} {c : ℂ} (hs : s.pend = none)
    (hr : r.pend = none) (hp : r.pos = s.pos) (hc : r.coef = s.coef * c)
    (h : K * f_to_vec dim s.word = c • f_to_vec dim r.word) : (WRun.st r).Holds dim K s 0 := by
  refine ⟨hp, ?_⟩
  rw [WState.vec_none hs, WState.vec_none hr, Matrix.mul_smul, h, smul_smul, hc]

end Sound

/-! ## The interpreter is sound -/

section Main

variable {gs : GadgetEnv} {ae : ArrEnv} {dim : Nat}

/-- **One level of the interpreter is sound**, when the runs of its calls are: with placed
calls refused and the wires shifted by the `embed` offset. -/
theorem execC_sound (hgs : GadgetsOK gs)
    (rec : (Nat → Bool) → Circ → VarEnv → (Nat → Nat) → WState → WRun)
    (hrec : ∀ (c : Circ) (env : VarEnv) (off : Nat) (C : BaseCom dim),
      GAt gs ae dim env off c C → Sound C (fun tape ↦ rec tape c env (fun w ↦ off + w))) :
    ∀ (c : Circ) (env : VarEnv) (off : Nat) (C : BaseCom dim), GAt gs ae dim env off c C →
      Sound C (fun tape ↦ execC gs ae dim false tape (rec tape) c env (fun w ↦ off + w)) := by
  intro c
  induction c with
  | skip =>
      intro env off C h
      rw [GAt.skip_inv h]
      exact Sound.skip
  | X q =>
      intro env off C h
      rw [GAt.X_inv h]
      refine Sound.embedU fun tape s ↦ ?_
      simp only [execC]
      split_ifs with hc
      · exact holds_word (c := 1) hc.1 hc.1 rfl (mul_one _).symm
          (by rw [one_smul]; exact f_to_vec_X_uc_eval dim _ hc.2 _)
      · trivial
  | CX a t =>
      intro env off C h
      rw [GAt.CX_inv h]
      refine Sound.embedU fun tape s ↦ ?_
      simp only [execC]
      split_ifs with hc
      · exact holds_word (c := 1) hc.1 hc.1 rfl (mul_one _).symm
          (by rw [one_smul]; exact f_to_vec_CNOT_proved dim _ _ _ hc.2.1 hc.2.2.1 hc.2.2.2)
      · trivial
  | CCX a b t =>
      intro env off C h
      rw [GAt.CCX_inv h]
      refine Sound.embedU fun tape s ↦ ?_
      simp only [execC]
      split_ifs with hc
      · obtain ⟨hp, ha, hb, ht, hab, hat, hbt⟩ := hc
        refine holds_word (c := 1) hp hp rfl (mul_one _).symm ?_
        rw [one_smul]
        exact f_to_vec_CCX dim _ _ _ _ ha hb ht hab hat hbt
      · trivial
  | H q =>
      intro env off C h
      rw [GAt.H_inv h]
      refine Sound.embedU fun tape s ↦ ?_
      simp only [execC]
      split_ifs with hc
      · refine ⟨rfl, ?_⟩
        rw [WState.vec_none hc.1, Matrix.mul_smul]
        exact (WState.vec_some (s := { s with pend := some (off + q.eval env ae) }) rfl).symm
      · trivial
  | Rz q k =>
      intro env off C h
      rw [GAt.Rz_inv h]
      refine Sound.embedU fun tape s ↦ ?_
      simp only [execC]
      by_cases hc : s.pend = none ∧ off + q.eval env ae < dim
      · rw [ite_eq_left hc]
        exact holds_word hc.1 hc.1 rfl rfl (f_to_vec_Rz_uc_eval dim _ hc.2 _ _)
      · rw [ite_eq_right hc]
        trivial
  | measure q k =>
      intro env off C h
      rw [GAt.measure_inv h]
      exact Sound.measure _ _
  | cif k b ih =>
      intro env off C h
      obtain ⟨B, hB, rfl⟩ := GAt.cif_iff.mp h
      exact Sound.guard (ih env off B hB)
  | prim n args =>
      intro env off C h
      exact Sound.err
  | call g args m =>
      intro env off C h
      cases m with
      | table es => exact Sound.err
      | gen x =>
          by_cases hc : isRev g = false ∧ (false = true ∨ (MapExpr.gen x).isId = true)
          · have hid : (MapExpr.gen x).isId = true := by simpa using! hc.2
            have hm := isId_eq hid
            rw [hm] at h
            have hx : x = GExpr.var idxVar := by
              have h' : MapExpr.gen x = MapExpr.gen (GExpr.var idxVar) := hm
              injection h'
            subst hx
            cases hfind : gs.find g with
            | none =>
                refine Sound.err.congr fun tape s ↦ ?_
                simp only [execC, hc, hfind, and_self, ite_true]
            | some d =>
                refine (hrec _ _ _ _ ((GAt.call_iff gs ae dim hgs hfind hc.1 env off C).mp h)).congr
                  fun tape s ↦ ?_
                simp only [execC, hc, hfind, and_self, ite_true]
                rfl
          · refine Sound.err.congr fun tape s ↦ ?_
            simp only [execC, hc, ite_false]
  | ctrl a b _ =>
      intro env off C h
      cases b with
      | Rz t k =>
          rw [GAt.cRz_inv h]
          refine Sound.embedU fun tape s ↦ ?_
          simp only [execC]
          by_cases hc : s.pend = none ∧ off + a.eval env ae < dim ∧ off + t.eval env ae < dim ∧
              off + a.eval env ae ≠ off + t.eval env ae
          · rw [ite_eq_left hc]
            exact holds_word hc.1 hc.1 rfl rfl
              (FormalRV.SQIRPort.controlled_Rz_acts_on_basis_correct dim _ _ hc.2.1 hc.2.2.1
                hc.2.2.2 _ _)
          · rw [ite_eq_right hc]
            trivial
      | _ => exact Sound.err
  | embed o b ih =>
      intro env off C h
      exact (ih env _ C (GAt.embed_iff.mp h)).congr fun tape s ↦ by
        simp only [execC, Nat.add_assoc]
  | ite p a b iha ihb =>
      intro env off C h
      have h' := GAt.ite_iff.mp h
      by_cases hp : p.eval env ae = true
      · rw [ite_eq_left hp] at h'
        exact (iha env off C h').congr fun tape s ↦ by simp only [execC]; rw [ite_eq_left hp]
      · rw [ite_eq_right hp] at h'
        exact (ihb env off C h').congr fun tape s ↦ by simp only [execC]; rw [ite_eq_right hp]
  | seq a b iha ihb =>
      intro env off C h
      obtain ⟨A, B, hA, hB, rfl⟩ := GAt.seq_inv h
      exact (iha env off A hA).useq (ihb env off B hB)
  | forRange v lo hi b ih =>
      intro env off C h
      obtain ⟨X, hX, rfl⟩ := GAt.forRange_iff.mp h
      exact Sound.loop (e := fun tape k ↦ execC gs ae dim false tape (rec tape) b
          ((v, lo.eval env ae + k) :: env) (fun w ↦ off + w)) _
        fun k hk ↦ ih _ off (X k) (hX k (List.mem_range.mp hk))
  | forRangeH v lo hi b ih =>
      intro env off C h
      obtain ⟨X, hX, rfl⟩ := GAt.forRangeH_iff.mp h
      exact Sound.foldr (e := fun tape k ↦ execC gs ae dim false tape (rec tape) b
          ((v, lo.eval env ae + k) :: env) (fun w ↦ off + w)) _
        fun k hk ↦ ih _ off (X k) (hX k (List.mem_range.mp hk))
  | forRangeDown v hi b ih =>
      intro env off C h
      obtain ⟨X, hX, rfl⟩ := GAt.forRangeDown_iff.mp h
      exact Sound.loop (e := fun tape k ↦ execC gs ae dim false tape (rec tape) b
          ((v, k) :: env) (fun w ↦ off + w)) _
        fun k hk ↦ ih _ off (X k) (hX k (by simpa using! hk))
  | cifPar v n k q b ih =>
      intro env off C h
      obtain ⟨X, hX, rfl⟩ := GAt.forRange_iff.mp (GAt.cifPar_unfold.mp h)
      have h0 : (GExpr.lit 0).eval env ae = 0 := rfl
      rw [h0, Nat.sub_zero] at hX ⊢
      refine Sound.loop (e := fun tape j s ↦ if q.eval ((v, j) :: env) ae = true then
          guardStep dim tape (k.eval ((v, j) :: env) ae)
            (execC gs ae dim false tape (rec tape) b ((v, j) :: env) (fun w ↦ off + w)) s
        else .st s) _ fun j hj ↦ ?_
      have hj' := hX j (List.mem_range.mp hj)
      rw [Nat.zero_add] at hj'
      have h2 := GAt.ite_iff.mp hj'
      by_cases hq : q.eval ((v, j) :: env) ae = true
      · rw [ite_eq_left hq] at h2
        obtain ⟨B, hB, hXj⟩ := GAt.cif_iff.mp h2
        rw [hXj]
        exact (Sound.guard (ih _ off B hB)).congr fun tape s ↦ by beta_reduce; rw [ite_eq_left hq]
      · rw [ite_eq_right hq] at h2
        rw [GAt.skip_inv h2]
        exact Sound.skip.congr fun tape s ↦ by beta_reduce; rw [ite_eq_right hq]

/-- **The interpreter is sound.**  A source that eventually lowers to `C` runs soundly for `C`,
its placed calls refused: for every Kraus operator of `C` there is a list of bits on whose tapes
the run, when not refused, is the operator's action. -/
theorem exec_sound (hgs : GadgetsOK gs) :
    ∀ (d : Nat) (c : Circ) (env : VarEnv) (off : Nat) (C : BaseCom dim),
      GAt gs ae dim env off c C →
        Sound C (fun tape ↦ exec gs ae dim false tape d c env (fun w ↦ off + w))
  | 0, _, _, _, _, _ => Sound.err
  | d + 1, c, env, off, C, h =>
      execC_sound hgs (fun tape ↦ exec gs ae dim false tape d) (exec_sound hgs d) c env off C h

/-- **Every Kraus operator of a lowered source is a run on words.**  For each operator there is a
tape such that on every word the run from position `0`, when not refused, is zero and the
operator sends the word to zero, or ends in a state whose vector is the operator's on the
word. -/
theorem exec_kraus (hgs : GadgetsOK gs) (d : Nat) {c : Circ} {env : VarEnv} {off : Nat}
    {C : BaseCom dim} (h : GAt gs ae dim env off c C) :
    ∀ K ∈ krausList C, ∃ tape : Nat → Bool, ∀ f : Word,
      match exec gs ae dim false tape d c env (fun w ↦ off + w) ⟨1, f, none, 0⟩ with
      | .err => True
      | .zero => K * f_to_vec dim f = 0
      | .st r => K * f_to_vec dim f = r.vec dim := by
  intro K hK
  obtain ⟨τ, hτ⟩ := exec_sound hgs d c env off C h K hK
  refine ⟨tapeOf τ, fun f ↦ ?_⟩
  have h1 : (exec gs ae dim false (tapeOf τ) d c env (fun w ↦ off + w) ⟨1, f, none, 0⟩).Holds
      dim K ⟨1, f, none, 0⟩ τ.length := hτ (tapeOf τ) ⟨1, f, none, 0⟩ (tapeAt_tapeOf τ)
  have hv : WState.vec dim ⟨1, f, none, 0⟩ = f_to_vec dim f := by
    rw [WState.vec_none rfl, one_smul]
  cases hr : exec gs ae dim false (tapeOf τ) d c env (fun w ↦ off + w) ⟨1, f, none, 0⟩ with
  | err => trivial
  | zero =>
      rw [hr] at h1
      exact hv ▸ h1
  | st r =>
      rw [hr] at h1
      exact hv ▸ h1.2

end Main

#verify_clean WRun.Ext.bind
#verify_clean runList_ext
#verify_clean guardStep_ext
#verify_clean foldl_bind
#verify_clean tapeAt_append
#verify_clean tapeAt_tapeOf
#verify_clean Sound.useq
#verify_clean Sound.foldl
#verify_clean Sound.foldr
#verify_clean Sound.guard
#verify_clean Sound.measure
#verify_clean execC_sound
#verify_clean exec_sound
#verify_clean exec_kraus

end GroundExec

end FormalRV.Descent.Passes
