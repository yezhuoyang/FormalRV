import FormalRV.Descent.Passes.Noise.LocatedNoise

/-!
# The located noise model is satisfiable

`LocatedNoise.locatedRow_of` takes a located realisation (`LocatedGround`) and the trace
preservation of the machine's run (`hT`).  This module shows both are available for a program that
`groundDenote` gives a meaning, under a checkable condition.

* `circOKB`: every gate of an allocated circuit acts on wires of the device, a two-qubit gate on
  two different wires, every measured wire and record wire on the device.  It is a Boolean
  computation on the circuit the allocator emits (`allocCircAt`), at a parameter point.
  `comOK_of_circOKB`: such a circuit lowers to a well-formed command (`ComOK`), so its channel is a
  `Chan` and preserves trace.
* `progOKB`: the program is built of leaves, `nop`, sequence, `when` and placement only, and its
  allocated circuit passes `circOKB`.  `leafOKB` is the same for one leaf.
* `idealAs_of_allocated`: an allocated program that passes is an `IdealAs`.
* `LocatedAs.trace_eq`: every located realisation of a program that passes preserves trace — so
  `hT` follows from the model.  `locatedRow_of_checked` is `locatedRow_of` without `hT`.
* `locatedGround_ideal`: the ideal run is a located realisation with no idle location, and
  preserves trace.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ScopedCalls FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.ContextualAllocation (Placement AllocatedAs)
open FormalRV.QParamSpecPPM.AllocatedNormalization (controlWire alloc_condNot_eq)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (ComOK c_eval_trace_preserving)
open FormalRV.Framework.BaseUCom (WellTyped_seq_iff WellTyped_app1_iff WellTyped_app2_iff)
open scoped Matrix ComplexOrder

local notation "ACursor" => FormalRV.QParamSpecPPM.ContextualAllocation.Cursor

variable {dim : Nat}

/-! ## The circuit checker -/

/-- **Every gate, measurement and record of the circuit is on the device**, at the environment
`env` and offset `off`: one-qubit gates on a wire below `dim`, `CX` and `CCX` on distinct wires
below `dim`, a measurement's qubit and record below `dim`, a `cif`'s record below `dim`.  Loops,
calls, quantum controls and record parities over a body are refused (no leaf emits them). -/
def circOKB (ae : ArrEnv) (dim : Nat) : VarEnv → Nat → Circ → Bool
  | _, _, .skip => true
  | env, off, .X q => decide (off + q.eval env ae < dim)
  | env, off, .H q => decide (off + q.eval env ae < dim)
  | env, off, .Rz q _ => decide (off + q.eval env ae < dim)
  | env, off, .CX a b =>
      decide (off + a.eval env ae < dim ∧ off + b.eval env ae < dim ∧
        off + a.eval env ae ≠ off + b.eval env ae)
  | env, off, .CCX a b c =>
      decide (off + a.eval env ae < dim ∧ off + b.eval env ae < dim ∧ off + c.eval env ae < dim ∧
        off + a.eval env ae ≠ off + b.eval env ae ∧ off + a.eval env ae ≠ off + c.eval env ae ∧
        off + b.eval env ae ≠ off + c.eval env ae)
  | env, off, .measure q c => decide (off + q.eval env ae < dim ∧ c.eval env ae < dim)
  | env, off, .cif c b => decide (c.eval env ae < dim) && circOKB ae dim env off b
  | env, off, .seq a b => circOKB ae dim env off a && circOKB ae dim env off b
  | env, off, .ite p a b =>
      if p.eval env ae then circOKB ae dim env off a else circOKB ae dim env off b
  | _, _, _ => false

/-- **A checked circuit lowers to a well-formed command.** -/
theorem comOK_of_circOKB (ae : ArrEnv) : ∀ (c : Circ) (env : VarEnv) (off : Nat) (C : BaseCom dim),
    circOKB ae dim env off c = true → c.toBaseCom ae dim env off = some C → ComOK C
  | .skip, env, off, C, _, h => by
      simp only [Circ.toBaseCom, Option.some.injEq] at h; subst h; exact .cskip
  | .X q, env, off, C, hok, h => by
      simp only [circOKB, decide_eq_true_eq] at hok
      simp only [Circ.toBaseCom, Option.some.injEq] at h; subst h
      exact .embedU (UCom.WellTyped.app1 hok)
  | .H q, env, off, C, hok, h => by
      simp only [circOKB, decide_eq_true_eq] at hok
      simp only [Circ.toBaseCom, Option.some.injEq] at h; subst h
      exact .embedU (UCom.WellTyped.app1 hok)
  | .Rz q k, env, off, C, hok, h => by
      simp only [circOKB, decide_eq_true_eq] at hok
      simp only [Circ.toBaseCom, Option.some.injEq] at h; subst h
      exact .embedU (UCom.WellTyped.app1 hok)
  | .CX a b, env, off, C, hok, h => by
      simp only [circOKB, decide_eq_true_eq] at hok
      simp only [Circ.toBaseCom, Option.some.injEq] at h; subst h
      exact .embedU (UCom.WellTyped.app2 hok.1 hok.2.1 hok.2.2)
  | .CCX a b c, env, off, C, hok, h => by
      simp only [circOKB, decide_eq_true_eq] at hok
      simp only [Circ.toBaseCom, Option.some.injEq] at h; subst h
      refine .embedU ?_
      simp only [FormalRV.Arithmetic.Gate.toUCom, BaseUCom.CCX, BaseUCom.H, BaseUCom.T,
        BaseUCom.TDAG, BaseUCom.CNOT, WellTyped_seq_iff, WellTyped_app1_iff, WellTyped_app2_iff]
      omega
  | .measure q c, env, off, C, hok, h => by
      simp only [circOKB, decide_eq_true_eq] at hok
      simp only [Circ.toBaseCom, Option.some.injEq] at h; subst h
      exact .meas hok.1 (.embedU (UCom.WellTyped.app1 hok.2)) .cskip
  | .cif c b, env, off, C, hok, h => by
      simp only [circOKB, Bool.and_eq_true, decide_eq_true_eq] at hok
      cases hb : b.toBaseCom ae dim env off with
      | none => simp [Circ.toBaseCom, hb] at h
      | some B =>
        simp only [Circ.toBaseCom, hb, Option.some.injEq] at h; subst h
        exact .meas hok.1 (comOK_of_circOKB ae b env off B hok.2 hb) .cskip
  | .seq a b, env, off, C, hok, h => by
      simp only [circOKB, Bool.and_eq_true] at hok
      cases ha : a.toBaseCom ae dim env off with
      | none => simp [Circ.toBaseCom, ha] at h
      | some A =>
        cases hb : b.toBaseCom ae dim env off with
        | none => simp [Circ.toBaseCom, ha, hb] at h
        | some B =>
          simp only [Circ.toBaseCom, ha, hb, Option.some.injEq] at h; subst h
          exact .useq (comOK_of_circOKB ae a env off A hok.1 ha)
            (comOK_of_circOKB ae b env off B hok.2 hb)
  | .ite p a b, env, off, C, hok, h => by
      cases hp : p.eval env ae with
      | true =>
        simp only [circOKB, hp, ite_true] at hok
        simp only [Circ.toBaseCom, hp, ite_true] at h
        exact comOK_of_circOKB ae a env off C hok h
      | false =>
        simp only [circOKB, hp, Bool.false_eq_true, ite_false] at hok
        simp only [Circ.toBaseCom, hp, Bool.false_eq_true, ite_false] at h
        exact comOK_of_circOKB ae b env off C hok h
  | .cifPar _ _ _ _ _, _, _, _, hok, _ => by simp [circOKB] at hok
  | .ctrl _ _, _, _, _, hok, _ => by simp [circOKB] at hok
  | .embed _ _, _, _, _, hok, _ => by simp [circOKB] at hok
  | .forRange _ _ _ _, _, _, _, hok, _ => by simp [circOKB] at hok
  | .forRangeH _ _ _ _, _, _, _, hok, _ => by simp [circOKB] at hok
  | .forRangeDown _ _ _, _, _, _, hok, _ => by simp [circOKB] at hok
  | .call _ _ _, _, _, _, hok, _ => by simp [circOKB] at hok
  | .prim _ _, _, _, _, hok, _ => by simp [circOKB] at hok

/-- **A checked circuit lowers**: `circOKB` refuses every constructor `toBaseCom` refuses. -/
theorem toBaseCom_some_of_circOKB (ae : ArrEnv) : ∀ (c : Circ) (env : VarEnv) (off : Nat),
    circOKB ae dim env off c = true → ∃ C : BaseCom dim, c.toBaseCom ae dim env off = some C
  | .skip, _, _, _ => ⟨_, rfl⟩
  | .X _, _, _, _ => ⟨_, rfl⟩
  | .H _, _, _, _ => ⟨_, rfl⟩
  | .Rz _ _, _, _, _ => ⟨_, rfl⟩
  | .CX _ _, _, _, _ => ⟨_, rfl⟩
  | .CCX _ _ _, _, _, _ => ⟨_, rfl⟩
  | .measure _ _, _, _, _ => ⟨_, rfl⟩
  | .cif c b, env, off, hok => by
      simp only [circOKB, Bool.and_eq_true] at hok
      obtain ⟨B, hB⟩ := toBaseCom_some_of_circOKB ae b env off hok.2
      exact ⟨Com.meas (c.eval env ae) B Com.cskip, by simp only [Circ.toBaseCom, hB]⟩
  | .seq a b, env, off, hok => by
      simp only [circOKB, Bool.and_eq_true] at hok
      obtain ⟨A, hA⟩ := toBaseCom_some_of_circOKB ae a env off hok.1
      obtain ⟨B, hB⟩ := toBaseCom_some_of_circOKB ae b env off hok.2
      exact ⟨Com.useq A B, by simp only [Circ.toBaseCom, hA, hB]⟩
  | .ite p a b, env, off, hok => by
      cases hp : p.eval env ae with
      | true =>
        simp only [circOKB, hp, ite_true] at hok
        obtain ⟨A, hA⟩ := toBaseCom_some_of_circOKB ae a env off hok
        exact ⟨A, by simp only [Circ.toBaseCom, hp, ite_true, hA]⟩
      | false =>
        simp only [circOKB, hp, Bool.false_eq_true, ite_false] at hok
        obtain ⟨B, hB⟩ := toBaseCom_some_of_circOKB ae b env off hok
        exact ⟨B, by simp only [Circ.toBaseCom, hp, Bool.false_eq_true, ite_false, hB]⟩
  | .cifPar _ _ _ _ _, _, _, hok => by simp [circOKB] at hok
  | .ctrl _ _, _, _, hok => by simp [circOKB] at hok
  | .embed _ _, _, _, hok => by simp [circOKB] at hok
  | .forRange _ _ _ _, _, _, hok => by simp [circOKB] at hok
  | .forRangeH _ _ _ _, _, _, hok => by simp [circOKB] at hok
  | .forRangeDown _ _ _, _, _, hok => by simp [circOKB] at hok
  | .call _ _ _, _, _, hok => by simp [circOKB] at hok
  | .prim _ _, _, _, hok => by simp [circOKB] at hok

/-! ## The program checker -/

/-- The programs a located realisation exists for: leaves, `nop`, sequence, `when`, placement. -/
def locShape : QParamPPMAST → Bool
  | .nop => true
  | .app a b => locShape a && locShape b
  | .cond _ b => locShape b
  | .condNot _ b => locShape b
  | .embed _ b => locShape b
  | x => isLeaf x

/-- **The checker of a ground program at a placement and cursor**: it has the located shape, the
allocator accepts it, and the circuit the allocator emits passes `circOKB`. -/
def progOKB (cfg : Placement) (s : ACursor) (ae : ArrEnv) (dim : Nat) (env : VarEnv)
    (x : QParamPPMAST) : Bool :=
  locShape x &&
    match allocCircAt cfg.ancBase cfg.mBase cfg.measAnc cfg.dataOff s.base s.cmap x with
    | some r => circOKB ae dim env 0 r.1
    | none => false

/-- **The checker of one leaf**: `progOKB` on a leaf. -/
def leafOKB (cfg : Placement) (s : ACursor) (ae : ArrEnv) (dim : Nat) (env : VarEnv)
    (x : QParamPPMAST) : Bool :=
  isLeaf x && progOKB cfg s ae dim env x

/-- The checker, as a proposition on the allocated circuit. -/
def ProgOK (cfg : Placement) (s : ACursor) (ae : ArrEnv) (dim : Nat) (env : VarEnv)
    (x : QParamPPMAST) : Prop :=
  locShape x = true ∧ ∃ (c : Circ) (b : GExpr) (cm : CMap),
    allocCircAt cfg.ancBase cfg.mBase cfg.measAnc cfg.dataOff s.base s.cmap x = some (c, b, cm) ∧
    circOKB ae dim env 0 c = true

theorem progOKB_iff (cfg : Placement) (s : ACursor) (ae : ArrEnv) (dim : Nat) (env : VarEnv)
    (x : QParamPPMAST) : progOKB cfg s ae dim env x = true ↔ ProgOK cfg s ae dim env x := by
  unfold progOKB ProgOK
  rw [Bool.and_eq_true]
  refine and_congr Iff.rfl ?_
  cases h : allocCircAt cfg.ancBase cfg.mBase cfg.measAnc cfg.dataOff s.base s.cmap x with
  | none => simp
  | some r =>
    obtain ⟨c, b, cm⟩ := r
    simp

theorem progOKB_circ {cfg : Placement} {s : ACursor} {ae : ArrEnv} {env : VarEnv}
    {x : QParamPPMAST} (hok : progOKB cfg s ae dim env x = true) {c : Circ} {b : GExpr} {cm : CMap}
    (h : allocCircAt cfg.ancBase cfg.mBase cfg.measAnc cfg.dataOff s.base s.cmap x =
      some (c, b, cm)) : circOKB ae dim env 0 c = true := by
  simp only [progOKB, h, Bool.and_eq_true] at hok
  exact hok.2

/-- **A checked allocated program is a channel and preserves trace.** -/
theorem allocated_chan {cfg : Placement} {s s' : ACursor} {ae : ArrEnv} {env : VarEnv}
    {x : QParamPPMAST} {C : BaseCom dim} (hok : progOKB cfg s ae dim env x = true)
    (hA : AllocatedAs cfg s s' ae dim env x C) :
    Chan (c_eval C) ∧ ∀ ρ : Square dim, (c_eval C ρ).trace = ρ.trace := by
  obtain ⟨c, actual, ha, hd, he⟩ := hA
  have hC : ComOK actual := comOK_of_circOKB ae c env 0 actual (progOKB_circ hok ha) hd
  exact ⟨(chan_c_eval hC).congr (fun ρ ↦ (he ρ).symm),
    fun ρ ↦ by rw [← he ρ]; exact c_eval_trace_preserving hC ρ⟩

theorem progOKB_app {cfg : Placement} {s s1 : ACursor} {ae : ArrEnv} {env : VarEnv}
    {a b : QParamPPMAST} (hok : progOKB cfg s ae dim env (.app a b) = true) {ca : Circ}
    (ha : allocCircAt cfg.ancBase cfg.mBase cfg.measAnc cfg.dataOff s.base s.cmap a =
      some (ca, s1.base, s1.cmap)) :
    progOKB cfg s ae dim env a = true ∧ progOKB cfg s1 ae dim env b = true := by
  simp only [progOKB, locShape, Bool.and_eq_true] at hok ⊢
  obtain ⟨⟨la, lb⟩, hc⟩ := hok
  simp only [allocCircAt, ha] at hc
  cases hb : allocCircAt cfg.ancBase cfg.mBase cfg.measAnc cfg.dataOff s1.base s1.cmap b with
  | none => simp [hb] at hc
  | some r =>
    simp only [hb, Option.map_some, circOKB, Bool.and_eq_true] at hc
    exact ⟨⟨la, by simp only [ha]; exact hc.1⟩, ⟨lb, hc.2⟩⟩

theorem alloc_cond_eq' (cfg : Placement) (before : ACursor) (c : CSite) (p : QParamPPMAST) :
    allocCircAt cfg.ancBase cfg.mBase cfg.measAnc cfg.dataOff before.base before.cmap
        (.cond c p) =
      (controlWire before c).bind (fun w ↦
        (allocCircAt cfg.ancBase cfg.mBase cfg.measAnc cfg.dataOff before.base before.cmap p).map
          (fun r ↦ (Circ.cif w r.1, r.2.1, r.2.2))) := by
  cases c with
  | mk idx reg =>
    cases reg with
    | c => rfl
    | m =>
      simp only [allocCircAt, controlWire]
      cases (before.cmap.find? (fun e ↦ e.1 == idx)).map Prod.snd <;> rfl

theorem progOKB_cond {cfg : Placement} {s : ACursor} {ae : ArrEnv} {env : VarEnv}
    {c : CSite} {w : GExpr} {b : QParamPPMAST}
    (hok : progOKB cfg s ae dim env (.cond c b) = true) (hw : controlWire s c = some w) :
    w.eval env ae < dim ∧ progOKB cfg s ae dim env b = true := by
  simp only [progOKB, locShape, Bool.and_eq_true] at hok ⊢
  obtain ⟨lb, hc⟩ := hok
  rw [alloc_cond_eq', hw] at hc
  simp only [Option.bind_some] at hc
  cases hb : allocCircAt cfg.ancBase cfg.mBase cfg.measAnc cfg.dataOff s.base s.cmap b with
  | none => simp [hb] at hc
  | some r =>
    simp only [hb, Option.map_some, circOKB, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.1, lb, hc.2⟩

theorem progOKB_condNot {cfg : Placement} {s : ACursor} {ae : ArrEnv} {env : VarEnv}
    {c : CSite} {w : GExpr} {b : QParamPPMAST}
    (hok : progOKB cfg s ae dim env (.condNot c b) = true) (hw : controlWire s c = some w) :
    w.eval env ae < dim ∧ progOKB cfg s ae dim env b = true := by
  simp only [progOKB, locShape, Bool.and_eq_true] at hok ⊢
  obtain ⟨lb, hc⟩ := hok
  rw [alloc_condNot_eq, hw] at hc
  simp only [Option.bind_some] at hc
  cases hb : allocCircAt cfg.ancBase cfg.mBase cfg.measAnc cfg.dataOff s.base s.cmap b with
  | none => simp [hb] at hc
  | some r =>
    simp only [hb, Option.map_some, circOKB, Bool.and_eq_true, decide_eq_true_eq,
      Nat.zero_add] at hc
    exact ⟨hc.1, lb, hc.2.1.2⟩

theorem progOKB_embed (cfg : Placement) (s : ACursor) (ae : ArrEnv) (env : VarEnv) (o : GExpr)
    (b : QParamPPMAST) :
    progOKB cfg s ae dim env (.embed o b) =
      progOKB { cfg with dataOff := .add cfg.dataOff o } s ae dim env b := by
  simp only [progOKB, locShape, allocCircAt]

/-! ## The checker, leaf by leaf

What `progOKB` asks of each leaf, as explicit conditions on wires.  Each is sufficient; the wires
are the ones the allocator's circuit names. -/

theorem circOKB_foldl_seq (ae : ArrEnv) (env : VarEnv) (off : Nat) {α : Type} (g : α → Circ) :
    ∀ (L : List α) (init : Circ),
      circOKB ae dim env off (L.foldl (fun acc x ↦ .seq acc (g x)) init) =
        (circOKB ae dim env off init && L.all (fun x ↦ circOKB ae dim env off (g x)))
  | [], init => by simp
  | x :: L, init => by
      simp only [List.foldl_cons, List.all_cons]
      rw [circOKB_foldl_seq ae env off g L]
      simp only [circOKB, Bool.and_assoc]

/-- `measure q -> c` at placement `off`: the qubit `off + q` and the record `c` on the device. -/
theorem progOKB_meas (cfg : Placement) (s : ACursor) (ae : ArrEnv) (env : VarEnv) (q c : GExpr)
    (hq : (GExpr.add cfg.dataOff q).eval env ae < dim) (hc : c.eval env ae < dim) :
    progOKB cfg s ae dim env (.meas q c) = true := by
  simp [progOKB, locShape, isLeaf, allocCircAt, circOKB, hq, hc]

/-- A Pauli-frame update: every factor's wire on the device. -/
theorem progOKB_frameP (cfg : Placement) (s : ACursor) (ae : ArrEnv) (env : VarEnv)
    (P : List PFactorS)
    (hP : ∀ f ∈ P, (wireOf cfg.ancBase cfg.dataOff f).eval env ae < dim) :
    progOKB cfg s ae dim env (.frameP P) = true := by
  have hg : ∀ f ∈ P,
      circOKB ae dim env 0 (pauliGate (wireOf cfg.ancBase cfg.dataOff f) f.kind) = true := by
    intro f hf
    have := hP f hf
    cases hk : f.kind <;> simp [pauliGate, zGate, circOKB, this]
  simp only [progOKB, locShape, isLeaf, allocCircAt, frameCirc, circOKB_foldl_seq, circOKB,
    Bool.true_and, List.all_eq_true]
  exact hg

/-- The circuit of a joint Pauli measurement: every factor's wire on the device and different
from the parity ancilla; the parity ancilla and the record on the device.  The factors' wires need
not be pairwise distinct for the command to be well formed. -/
theorem circOKB_measP (ae : ArrEnv) (env : VarEnv) (ab off ma : GExpr) (P : List PFactorS)
    (rec : GExpr)
    (hP : ∀ f ∈ P, (wireOf ab off f).eval env ae < dim ∧
      (wireOf ab off f).eval env ae ≠ ma.eval env ae)
    (hm : ma.eval env ae < dim) (hr : rec.eval env ae < dim) :
    circOKB ae dim env 0 (measPCircAtWire ab off ma P rec) = true := by
  have hpre : ∀ f ∈ P, circOKB ae dim env 0 (toZBasis (wireOf ab off f) f.kind) = true := by
    intro f hf
    have := (hP f hf).1
    cases hk : f.kind <;> simp [toZBasis, sdgGate, circOKB, this]
  have hpost : ∀ f ∈ P, circOKB ae dim env 0 (fromZBasis (wireOf ab off f) f.kind) = true := by
    intro f hf
    have := (hP f hf).1
    cases hk : f.kind <;> simp [fromZBasis, sGate, zGate, sdgGate, circOKB, this]
  have hcx : ∀ f ∈ P, (wireOf ab off f).eval env ae < dim ∧ ma.eval env ae < dim ∧
      (wireOf ab off f).eval env ae ≠ ma.eval env ae :=
    fun f hf ↦ ⟨(hP f hf).1, hm, (hP f hf).2⟩
  simp only [measPCircAtWire, circOKB, circOKB_foldl_seq, List.all_map, List.all_reverse,
    Bool.true_and, Bool.and_eq_true, List.all_eq_true, Function.comp, decide_eq_true_eq,
    Nat.zero_add]
  exact ⟨hpre, hcx, ⟨hm, hr⟩, hcx, hpost⟩

/-- A joint Pauli measurement: the conditions of `circOKB_measP`, the record being the site's own
wire in `c` and the fresh wire `mBase + base` in `m`. -/
theorem progOKB_measP (cfg : Placement) (s : ACursor) (ae : ArrEnv) (env : VarEnv)
    (P : List PFactorS) (dst : CSite)
    (hP : ∀ f ∈ P, (wireOf cfg.ancBase cfg.dataOff f).eval env ae < dim ∧
      (wireOf cfg.ancBase cfg.dataOff f).eval env ae ≠ cfg.measAnc.eval env ae)
    (hm : cfg.measAnc.eval env ae < dim)
    (hr : (match dst.reg with
      | .c => dst.idx
      | .m => GExpr.add cfg.mBase s.base).eval env ae < dim) :
    progOKB cfg s ae dim env (.measP P dst) = true := by
  obtain ⟨idx, reg⟩ := dst
  cases reg with
  | c =>
    simp only [progOKB, locShape, isLeaf, allocCircAt, measPCirc, recOf, Bool.true_and]
    exact circOKB_measP ae env _ _ _ P _ hP hm hr
  | m =>
    simp only [progOKB, locShape, isLeaf, allocCircAt, Bool.true_and]
    exact circOKB_measP ae env _ _ _ P _ hP hm hr

/-- A `|T>` or `|Y+>` preparation: the ancilla `ancBase + a` and its reset record `mBase + base`
on the device.  (A `|CCZ>` preparation occupies three sites and three reset records; its rule
is separate.) -/
theorem progOKB_prepMagic (cfg : Placement) (s : ACursor) (ae : ArrEnv) (env : VarEnv)
    (sp : MagicSpecies) (a : GExpr) (hsp : sp ≠ .cczState)
    (ha : (GExpr.add cfg.ancBase a).eval env ae < dim)
    (hr : (GExpr.add cfg.mBase s.base).eval env ae < dim) :
    progOKB cfg s ae dim env (.prepMagic sp a) = true := by
  cases sp with
  | cczState => exact absurd rfl hsp
  | tState =>
    simp [progOKB, locShape, isLeaf, allocCircAt, prepCirc, Circ.mzInto, tGate, sGate, zGate,
      sdgGate, tdgGate, circOKB, ha, hr]
  | yState =>
    simp [progOKB, locShape, isLeaf, allocCircAt, prepCirc, Circ.mzInto, sGate, zGate,
      sdgGate, circOKB, ha, hr]

/-- A `|CCZ>` preparation: the three ancillas `ancBase + a + i` and the three reset records
`mBase + base + i` on the device. -/
theorem progOKB_prepCcz (cfg : Placement) (s : ACursor) (ae : ArrEnv) (env : VarEnv) (a : GExpr)
    (ha : (GExpr.add cfg.ancBase a).eval env ae + 2 < dim)
    (hr : (GExpr.add cfg.mBase s.base).eval env ae + 2 < dim) :
    progOKB cfg s ae dim env (.prepMagic .cczState a) = true := by
  simp only [FormalRV.Symbolic.NExpr.eval] at ha hr
  simp [progOKB, locShape, isLeaf, allocCircAt, prepCirc, Circ.mzInto, circOKB]
  simp only [FormalRV.Symbolic.NExpr.eval]
  omega

/-- A `|AutoCCZ>` preparation: the nine ancillas `ancBase + a + i` and the nine reset records
`mBase + base + i` on the device. -/
theorem progOKB_prepAutoCcz (cfg : Placement) (s : ACursor) (ae : ArrEnv) (env : VarEnv)
    (a : GExpr) (ha : (GExpr.add cfg.ancBase a).eval env ae + 8 < dim)
    (hr : (GExpr.add cfg.mBase s.base).eval env ae + 8 < dim) :
    progOKB cfg s ae dim env (.prepAutoCcz a) = true := by
  simp only [FormalRV.Symbolic.NExpr.eval] at ha hr
  simp [progOKB, locShape, isLeaf, allocCircAt, prepAutoCirc, autoPairCirc, Circ.mzInto, circOKB]
  simp only [FormalRV.Symbolic.NExpr.eval]
  omega

/-- A record parity: the fresh destination wire `mBase + base` and every source record on the
device. -/
theorem progOKB_parityC (cfg : Placement) (s : ACursor) (ae : ArrEnv) (env : VarEnv)
    (v : String) (len : Nat) (src : GExpr) (q : GPred) (dst : GExpr)
    (hw : (GExpr.add cfg.mBase s.base).eval env ae < dim)
    (hs : ∀ k < len, (src.subst [(v, .lit k)]).eval env ae < dim) :
    progOKB cfg s ae dim env (.parityC v (.lit len) ⟨src, .c⟩ q ⟨dst, .m⟩) = true := by
  simp only [progOKB, locShape, isLeaf, allocCircAt, circOKB_foldl_seq, circOKB, Bool.true_and,
    List.all_eq_true, List.mem_range]
  intro k hk
  split <;> simp [hw, hs k hk]

/-! ## A checked allocated program is an ideal located realisation -/

theorem idealAs_leaf {ae : ArrEnv} {env : VarEnv} {x : QParamPPMAST} (hx : isLeaf x = true)
    {cfg : Placement} {s s' : ACursor} {C : BaseCom dim}
    (h : AllocatedAs cfg s s' ae dim env x C) (hok : progOKB cfg s ae dim env x = true) :
    ∃ C' : BaseCom dim, IdealAs ae dim env cfg s s' x C' ∧ ∀ ρ, c_eval C' ρ = c_eval C ρ :=
  ⟨C, .leaf hx h (allocated_chan hok h).1, fun _ ↦ rfl⟩

/-- **A checked allocated program is an `IdealAs`**, for a command with the same channel. -/
theorem idealAs_of_allocated {ae : ArrEnv} {env : VarEnv} :
    ∀ (x : QParamPPMAST) (cfg : Placement) (s s' : ACursor) (C : BaseCom dim),
      AllocatedAs cfg s s' ae dim env x C → progOKB cfg s ae dim env x = true →
      ∃ C' : BaseCom dim, IdealAs ae dim env cfg s s' x C' ∧ ∀ ρ, c_eval C' ρ = c_eval C ρ
  | .nop, cfg, s, s', C, h, _ => by
      obtain ⟨rfl, e⟩ := h.nop_inv
      exact ⟨Com.cskip, .nop, fun ρ ↦ by rw [e ρ]; rfl⟩
  | .app a b, cfg, s, s', C, h, hok => by
      obtain ⟨s1, A, B, hA, hB, e⟩ := h.app_inv
      obtain ⟨ca, act, hca, -, -⟩ := id hA
      obtain ⟨oa, ob⟩ := progOKB_app hok hca
      obtain ⟨A', iA, eA⟩ := idealAs_of_allocated a cfg s s1 A hA oa
      obtain ⟨B', iB, eB⟩ := idealAs_of_allocated b cfg s1 s' B hB ob
      exact ⟨Com.useq A' B', .app iA iB, fun ρ ↦ by rw [e ρ]; simp only [c_eval_useq, eA, eB]⟩
  | .cond c b, cfg, s, s', C, h, hok => by
      obtain ⟨w, A, hw, hA, e⟩ := FormalRV.QParamSpecPPM.AllocatedNormalization.cond_inv h
      obtain ⟨-, ob⟩ := progOKB_cond hok hw
      obtain ⟨A', iA, eA⟩ := idealAs_of_allocated b cfg s s' A hA ob
      exact ⟨Com.meas (w.eval env ae) A' Com.cskip, .cond hw iA,
        fun ρ ↦ by rw [e ρ]; simp only [c_eval_meas, eA]⟩
  | .condNot c b, cfg, s, s', C, h, hok => by
      obtain ⟨w, A, hw, hA, e⟩ := FormalRV.QParamSpecPPM.AllocatedNormalization.condNot_inv h
      obtain ⟨hk, ob⟩ := progOKB_condNot hok hw
      obtain ⟨A', iA, eA⟩ := idealAs_of_allocated b cfg s s' A hA ob
      exact ⟨FormalRV.QParamPPM.CczTeleport.condNotCom (w.eval env ae) A', .condNot hw hk iA,
        fun ρ ↦ by rw [e ρ]; simp only [c_eval_condNotCom, c_eval_meas, eA]⟩
  | .embed o b, cfg, s, s', C, h, hok => by
      rw [progOKB_embed] at hok
      obtain ⟨C', iC, eC⟩ := idealAs_of_allocated b { cfg with dataOff := .add cfg.dataOff o }
        s s' C h hok
      exact ⟨C', .embed iC, eC⟩
  | .gate _, _, _, _, _, h, hok => idealAs_leaf rfl h hok
  | .meas _ _, _, _, _, _, h, hok => idealAs_leaf rfl h hok
  | .measP _ _, _, _, _, _, h, hok => idealAs_leaf rfl h hok
  | .frameP _, _, _, _, _, h, hok => idealAs_leaf rfl h hok
  | .prepMagic _ _, _, _, _, _, h, hok => idealAs_leaf rfl h hok
  | .parityC _ _ _ _ _, _, _, _, _, h, hok => idealAs_leaf rfl h hok
  | .prepAutoCcz _, _, _, _, _, h, hok => idealAs_leaf rfl h hok
  | .rot _, _, _, _, _, _, hok => by simp [progOKB, locShape, isLeaf] at hok
  | .ite _ _ _, _, _, _, _, _, hok => by simp [progOKB, locShape, isLeaf] at hok
  | .forRange _ _ _ _, _, _, _, _, _, hok => by simp [progOKB, locShape, isLeaf] at hok
  | .forRangeH _ _ _ _, _, _, _, _, _, hok => by simp [progOKB, locShape, isLeaf] at hok
  | .forRangeDown _ _ _, _, _, _, _, _, hok => by simp [progOKB, locShape, isLeaf] at hok
  | .call _ _ _, _, _, _, _, _, hok => by simp [progOKB, locShape, isLeaf] at hok
  | .ppmRot _ _ _ _ _ _ _ _, _, _, _, _, _, hok => by simp [progOKB, locShape, isLeaf] at hok
  | .frameC _, _, _, _, _, _, hok => by simp [progOKB, locShape, isLeaf] at hok

/-! ## Every located realisation of a checked program preserves trace -/

/-- **The located model implies trace preservation.**  Every located realisation of a checked
program preserves trace, on every input: the noise at a location preserves trace by the model, an
ideal step because its command is well formed, a `when` because its record is on the device. -/
theorem LocatedAs.trace_eq {rs : LocRates} (hrs : rs.Nonneg) {ae : ArrEnv} {env : VarEnv}
    {cfg : Placement} {s s' : ACursor} {x : QParamPPMAST} {N : Square dim → Square dim} {v : Nat}
    (h : LocatedAs rs ae dim env cfg s s' x N v) (hok : progOKB cfg s ae dim env x = true) :
    ∀ ρ : Square dim, (N ρ).trace = ρ.trace := by
  induction h with
  | @leaf cfg s s' x C Nl hx hA hl hc =>
    intro ρ
    show (Nl (c_eval C ρ)).trace = ρ.trace
    rw [hl.trace_eq, (allocated_chan hok hA).2]
  | @idleAfter cfg s s' x N Nl v h hl ih =>
    intro ρ
    show (Nl (N ρ)).trace = ρ.trace
    rw [hl.trace_eq, ih hok]
  | @idleBefore cfg s s' x N Nl v h hl ih =>
    intro ρ
    show (N (Nl ρ)).trace = ρ.trace
    rw [ih hok, hl.trace_eq]
  | nop => exact fun ρ ↦ rfl
  | @app cfg s0 s1 s2 a b Na Nb va vb ha hb iha ihb =>
    obtain ⟨Ca, hCa, -⟩ := ha.close hrs
    obtain ⟨ca, act, hca, -, -⟩ := hCa
    obtain ⟨oa, ob⟩ := progOKB_app hok hca
    intro ρ
    show (Nb (Na ρ)).trace = ρ.trace
    rw [ihb ob, iha oa]
  | @cond cfg s s' c w b Nb v hw hb ihb =>
    obtain ⟨hk, ob⟩ := progOKB_cond hok hw
    intro ρ
    have t := c_eval_trace_preserving (ComOK.meas hk .cskip .cskip) ρ
    simp only [c_eval_meas, c_eval_skip, Matrix.trace_add] at t
    simp only [condMap, Matrix.trace_add]
    rw [ihb ob]
    exact t
  | @condNot cfg s s' c w b Nb v hw hk hb ihb =>
    obtain ⟨-, ob⟩ := progOKB_condNot hok hw
    intro ρ
    have t := c_eval_trace_preserving (ComOK.meas hk .cskip .cskip)
      (recFlip (dim := dim) (w.eval env ae) ρ)
    simp only [c_eval_meas, c_eval_skip, Matrix.trace_add] at t
    show (recFlip (w.eval env ae) (condMap (w.eval env ae) Nb
      (recFlip (w.eval env ae) ρ))).trace = ρ.trace
    rw [recFlip_trace hk]
    simp only [condMap, Matrix.trace_add]
    rw [ihb ob, t, recFlip_trace hk]
  | @embed cfg s s' o b N v hb ihb =>
    rw [progOKB_embed] at hok
    exact ihb hok

/-- **A noisy leaf**: a checked leaf followed by a location that fails with probability
`p = locRate rs x ≤ 1`, applying a trace-preserving channel `Ψ`, is a located realisation. -/
theorem LocatedAs.stochastic_leaf {rs : LocRates} (hrs : rs.Nonneg) {ae : ArrEnv} {env : VarEnv}
    {cfg : Placement} {s s' : ACursor} {x : QParamPPMAST} {C : BaseCom dim}
    {Ψ Nl : Square dim → Square dim}
    (hx : isLeaf x = true) (hA : AllocatedAs cfg s s' ae dim env x C)
    (hok : progOKB cfg s ae dim env x = true) (h1 : locRate rs x ≤ 1)
    (hΨ : Chan Ψ) (hΨt : ∀ σ : Square dim, (Ψ σ).trace = σ.trace)
    (hN : ∀ σ, Nl σ = ((1 - locRate rs x : ℝ) : ℂ) • σ + (locRate rs x : ℂ) • Ψ σ) :
    LocatedAs rs ae dim env cfg s s' x (Nl ∘ c_eval C) 0 := by
  have hl := locNoise_stochastic (locRate_nonneg hrs x) h1 hΨ hΨt hN
  exact LocatedAs.leaf hx hA hl (hl.chan.comp (allocated_chan hok hA).1)

/-! ## The ground program -/

/-- **The checker of a `.qppm` program at a parameter point**: instantiate, resolve, scope — as
`groundDenote` does — and check the scoped program at the root placement. -/
def groundOKB (policy : Synthesis.Policy) (genv : PPMGadgetEnv) (f F : Nat) (ae : ArrEnv)
    (dim ab mb ma : Nat) (env : VarEnv) (p : QParamPPMAST) : Bool :=
  match inst genv ae f env p with
  | none => false
  | some G =>
    match rsv policy G with
    | none => false
    | some G' =>
      match scopeL genv F (.lit 0) [] G' with
      | none => false
      | some r => progOKB (rootCfg ab mb ma) rootCursor ae dim [] (QParamPPMAST.seqAll r.1)

/-- **A checked program has a meaning**: `groundOKB` gives `groundDenote`'s command. -/
theorem groundDenote_of_groundOKB {policy : Synthesis.Policy} {genv : PPMGadgetEnv} {f F : Nat}
    {ae : ArrEnv} {ab mb ma : Nat} {env : VarEnv} {p : QParamPPMAST}
    (hok : groundOKB policy genv f F ae dim ab mb ma env p = true) :
    ∃ actual : BaseCom dim, groundDenote policy genv f F ae dim ab mb ma env p = some actual := by
  cases hi : inst genv ae f env p with
  | none => simp [groundOKB, hi] at hok
  | some G =>
    cases hv : rsv policy G with
    | none => simp [groundOKB, hi, hv] at hok
    | some G' =>
      cases hs : scopeL genv F (.lit 0) [] G' with
      | none => simp [groundOKB, hi, hv, hs] at hok
      | some r =>
        obtain ⟨outs, bx, am⟩ := r
        simp only [groundOKB, hi, hv, hs] at hok
        cases ha : allocCircAt (.lit ab) (.lit mb) (.lit ma) (.lit 0) (.lit 0) []
            (QParamPPMAST.seqAll outs) with
        | none => simp [progOKB, rootCfg, rootCursor, ha] at hok
        | some r =>
          obtain ⟨c, next, cm⟩ := r
          have hc : circOKB ae dim [] 0 c = true :=
            progOKB_circ (cfg := rootCfg ab mb ma) (s := rootCursor) hok ha
          obtain ⟨C, hC⟩ := toBaseCom_some_of_circOKB ae c [] 0 hc
          have ht : toCircFresh (.lit ab) (.lit mb) (.lit ma) (QParamPPMAST.seqAll outs) =
              some c := by
            simp only [toCircFresh, ha, Option.map_some]
          refine ⟨C, ?_⟩
          simp only [groundDenote, hi, hv, hs, Option.bind_eq_bind, Option.bind_some, ht, hC]

/-- **The ideal run is a located realisation and preserves trace.**  For a program that
`groundDenote` gives a meaning and that passes the checker, the ideal channel is a located
realisation with no idle location, on a machine of any non-negative rates. -/
theorem locatedGround_ideal {rs : LocRates} (hrs : rs.Nonneg) {policy : Synthesis.Policy}
    {genv : PPMGadgetEnv} {f F : Nat} {ae : ArrEnv} {ab mb ma : Nat} {env : VarEnv}
    {p : QParamPPMAST} {actual : BaseCom dim}
    (hden : groundDenote policy genv f F ae dim ab mb ma env p = some actual)
    (hok : groundOKB policy genv f F ae dim ab mb ma env p = true) :
    LocatedGround rs policy genv f F ae dim ab mb ma env p (c_eval actual) 0 ∧
      ∀ ρ : Square dim, (c_eval actual ρ).trace = ρ.trace := by
  cases hi : inst genv ae f env p with
  | none => simp [groundOKB, hi] at hok
  | some G =>
    cases hv : rsv policy G with
    | none => simp [groundOKB, hi, hv] at hok
    | some G' =>
      cases hs : scopeL genv F (.lit 0) [] G' with
      | none => simp [groundOKB, hi, hv, hs] at hok
      | some r =>
        obtain ⟨outs, bx, am⟩ := r
        simp only [groundOKB, hi, hv, hs] at hok
        simp only [groundDenote, hi, hv, hs, Option.bind_eq_bind, Option.bind_some] at hden
        cases hc : toCircFresh (.lit ab) (.lit mb) (.lit ma) (QParamPPMAST.seqAll outs) with
        | none => simp [hc] at hden
        | some c =>
          simp only [hc, Option.bind_some] at hden
          unfold toCircFresh at hc
          cases ha : allocCircAt (.lit ab) (.lit mb) (.lit ma) (.lit 0) (.lit 0) []
              (QParamPPMAST.seqAll outs) with
          | none => simp [ha] at hc
          | some r =>
            obtain ⟨c', next, cm⟩ := r
            simp only [ha, Option.map_some, Option.some.injEq] at hc
            subst hc
            have hA : AllocatedAs (rootCfg ab mb ma) rootCursor ⟨next, cm⟩ ae dim []
                (QParamPPMAST.seqAll outs) actual := ⟨c', actual, ha, hden, fun _ ↦ rfl⟩
            obtain ⟨C', iC, e⟩ := idealAs_of_allocated _ _ _ _ _ hA hok
            have hL := LocatedAs.ideal hrs iC
            have e' : c_eval C' = c_eval actual := funext e
            rw [e'] at hL
            exact ⟨⟨G, G', outs, bx, am, ⟨next, cm⟩, 0, hi, hv, hs, hL, le_rfl⟩,
              (allocated_chan hok hA).2⟩

/-- **Every located realisation of a checked program preserves trace.** -/
theorem locatedGround_trace_eq {rs : LocRates} (hrs : rs.Nonneg) {policy : Synthesis.Policy}
    {genv : PPMGadgetEnv} {f F : Nat} {ae : ArrEnv} {ab mb ma : Nat} {env : VarEnv}
    {p : QParamPPMAST} {N : Square dim → Square dim} {V : Nat}
    (hN : LocatedGround rs policy genv f F ae dim ab mb ma env p N V)
    (hok : groundOKB policy genv f F ae dim ab mb ma env p = true) :
    ∀ ρ : Square dim, (N ρ).trace = ρ.trace := by
  obtain ⟨G, G', outs, bx, am, s', v, hi, hv, hs, hn, -⟩ := hN
  simp only [groundOKB, hi, hv, hs] at hok
  exact hn.trace_eq hrs hok

/-- **The located row for a checked program**: `locatedRow_of` with the trace preservation of
the machine's run derived from the model. -/
theorem locatedRow_of_checked {rs : LocRates} (hrs : rs.Nonneg) {policy : Synthesis.Policy}
    {genv : PPMGadgetEnv} {f F : Nat} {ae : ArrEnv} {ab mb ma : Nat} {env : VarEnv}
    {p : QParamPPMAST} {V : Nat}
    {src row : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx} {D : Nat}
    {pool : List Nat} {ε lam : ℝ} {C : BaseCom dim} {N : Square dim → Square dim}
    {Et : Option SExpr} {E L : SExpr}
    (hLG : LocatedGround rs policy genv f F ae dim ab mb ma env p N V)
    (hok : groundOKB policy genv f F ae dim ab mb ma env p = true)
    (h : ApproxSemanticAt src de fuel c dim D pool ε C) (cN : Chan N)
    (hN : ∀ ρ : Square dim, ρ.PosSemidef → ∀ O : Square dim, Obs O →
      ‖(O * (N ρ - c_eval C ρ)).trace‖ ≤ 2 * lam * ρ.trace.re)
    (hdim : D ≤ dim)
    (ha : row.assumes = src.assumes) (he : row.ensures = src.ensures)
    (ho : row.outcomes = widen L (widen E src.outcomes)) (hne : NoNe src.outcomes)
    (hd : OutcomesOnData de fuel c D src.outcomes)
    (hEt : ε + 2 * lam ≤ boundValue de fuel c Et) (hE : ε ≤ (SExpr.evalF de fuel c E).re)
    (hL : lam ≤ (SExpr.evalF de fuel c L).re) :
    NoisyRow row de fuel c dim D pool Et N :=
  locatedRow_of h cN hN (fun ρ _ _ _ ↦ locatedGround_trace_eq hrs hLG hok ρ) hdim ha he ho hne hd
    hEt hE hL

#verify_clean comOK_of_circOKB
#verify_clean allocated_chan
#verify_clean progOKB_meas
#verify_clean progOKB_frameP
#verify_clean progOKB_measP
#verify_clean progOKB_prepMagic
#verify_clean progOKB_parityC
#verify_clean progOKB_condNot
#verify_clean progOKB_prepAutoCcz
#verify_clean idealAs_of_allocated
#verify_clean LocatedAs.trace_eq
#verify_clean LocatedAs.stochastic_leaf
#verify_clean toBaseCom_some_of_circOKB
#verify_clean groundDenote_of_groundOKB
#verify_clean locatedGround_ideal
#verify_clean locatedGround_trace_eq
#verify_clean locatedRow_of_checked

end FormalRV.Descent.Passes
