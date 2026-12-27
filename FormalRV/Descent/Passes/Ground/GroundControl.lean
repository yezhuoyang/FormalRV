import FormalRV.Descent.Passes.Ground.GroundChannel
import FormalRV.QParamSpecPPM.PrimitiveRuns.CheckedRunFreshness
import FormalRV.QParamSpec.Hoare.Frame.ProjectorParity

/-!
# An admitted source that reads a wire as a control

`GroundChannel` and `GroundFresh` derive, from the admission, that the source executes to a
trace-preserving command that acts below the data width.  This module derives how the command
uses one wire `q`: its channel moves the basis projectors of `q` through, with the parity of the
source's flips of `q` (`Hoare.ChanPar`).  At parity even the command reads `q` as a control.

The admission does not say which wires a gate targets, so the source is asked for it, by a
judgment over the same IR:

* `runCtl q`: in a run, no Hadamard is on `q` and no `CNOT` or Toffoli targets it.  Flips of `q`,
  rotations about `Z`, controlled phases and controls on `q` are free; `runPar q` counts the
  flips of `q`, mod 2.
* `CtlI`, `CtlL`: a measurement's record is not `q`; a branch body, a loop trip and a record
  parity's body are even; a placed body, a conditional's branches and a sequence keep the
  judgment; a call is left to the call rule.  `parI`, `parL`: the parity of an item, of a list.
* `FrzI`, `FrzL`: the simpler judgment of a source that never targets `q`, flips included; it
  gives `CtlL` at parity even (`FrzL.ctl`).
* `level_chanPar`: an admitted IR list that meets `CtlL q` executes to a command with
  `ChanPar q (parL q …)`.  `callChanPar`: the call rule, by induction on the call depth, for the
  judgment's own call rule `CtlCall`; the callee's body is related to the regrouped IR
  (`dict_regroup`), and `ChanPar` is a property of the channel.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.QParamSpecPPM.SourceSequenceAssociation (Related)
open FormalRV.QParamSpec.Hoare (ChanPar chanPar_X chanPar_Rz chanPar_CNOT chanPar_CCX
  chanPar_ctrlRz ComAvoids)
open FormalRV.QParamSpecPPM.RunCertificateProducer (check checked Admitted)

/-! ## The judgment -/

/-- **A run reads the wire `q` as a control, but for its flips**: no Hadamard is on `q`, no
`CNOT` or Toffoli targets it. -/
def runCtl (q : Nat) (ae : ArrEnv) (env : VarEnv) (off : Nat) : Circ → Prop
  | .H a => off + a.eval env ae ≠ q
  | .CX _ t => off + t.eval env ae ≠ q
  | .CCX _ _ t => off + t.eval env ae ≠ q
  | .seq a b => runCtl q ae env off a ∧ runCtl q ae env off b
  | _ => True

/-- The parity of a run on `q`: the number of its flips of `q`, mod 2. -/
def runPar (q : Nat) (ae : ArrEnv) (env : VarEnv) (off : Nat) : Circ → Bool
  | .X a => decide (off + a.eval env ae = q)
  | .seq a b => xor (runPar q ae env off a) (runPar q ae env off b)
  | _ => false

/-- A record parity's body does not target `q`. -/
def leafCtl (q : Nat) (ae : ArrEnv) (env : VarEnv) (off : Nat) : Circ → Prop
  | .X a => off + a.eval env ae ≠ q
  | .CX _ t => off + t.eval env ae ≠ q
  | _ => True

mutual
/-- The parity of an item on `q`: a run's, a placed body's, the taken branch's of a conditional;
every other item is even when it meets `CtlI`. -/
def parI (q : Nat) (ae : ArrEnv) : VarEnv → Nat → Item Run → Bool
  | env, off, .leaf r => runPar q ae env off r.src
  | env, off, .embed o b => parL q ae env (off + o.eval env ae) b
  | env, off, .ite p x y => if p.eval env ae then parL q ae env off x else parL q ae env off y
  | _, _, .meas _ _ => false
  | _, _, .loop _ _ _ _ _ => false
  | _, _, .cond _ _ => false
  | _, _, .call _ _ _ => false
  | _, _, .condPar _ _ _ _ _ => false

/-- The parity of an item list on `q`. -/
def parL (q : Nat) (ae : ArrEnv) : VarEnv → Nat → List (Item Run) → Bool
  | _, _, [] => false
  | env, off, i :: is => xor (parI q ae env off i) (parL q ae env off is)
end

mutual
/-- **What the source must satisfy for the wire `q`**: no gate of a run targets it but a flip, no
measurement records into it, and every body that runs conditionally or repeatedly is even on
it; a call is left to `ctlC`. -/
def CtlI (ctlC : String → List GExpr → MapExpr → VarEnv → Nat → Prop) (q : Nat) (ae : ArrEnv) :
    VarEnv → Nat → Item Run → Prop
  | env, off, .leaf r => runCtl q ae env off r.src
  | env, _, .meas _ k => k.eval env ae ≠ q
  | env, off, .embed o b => CtlL ctlC q ae env (off + o.eval env ae) b
  | env, off, .loop .asc v lo hi b =>
      ∀ k < hi.eval env ae - lo.eval env ae,
        CtlL ctlC q ae ((v, lo.eval env ae + k) :: env) off b ∧
          parL q ae ((v, lo.eval env ae + k) :: env) off b = false
  | env, off, .loop .head v lo hi b =>
      ∀ k < hi.eval env ae - lo.eval env ae,
        CtlL ctlC q ae ((v, lo.eval env ae + k) :: env) off b ∧
          parL q ae ((v, lo.eval env ae + k) :: env) off b = false
  | env, off, .loop .desc v _ hi b =>
      ∀ k < hi.eval env ae,
        CtlL ctlC q ae ((v, k) :: env) off b ∧ parL q ae ((v, k) :: env) off b = false
  | env, off, .ite p x y =>
      (p.eval env ae = true → CtlL ctlC q ae env off x) ∧
        (p.eval env ae = false → CtlL ctlC q ae env off y)
  | env, off, .cond _ b => CtlL ctlC q ae env off b ∧ parL q ae env off b = false
  | env, off, .call g as m => ctlC g as m env off
  | env, off, .condPar _ _ _ _ b => leafCtl q ae env off (srcL b)

/-- The judgment of an item list. -/
def CtlL (ctlC : String → List GExpr → MapExpr → VarEnv → Nat → Prop) (q : Nat) (ae : ArrEnv) :
    VarEnv → Nat → List (Item Run) → Prop
  | _, _, [] => True
  | env, off, i :: is => CtlI ctlC q ae env off i ∧ CtlL ctlC q ae env off is
end

mutual
/-- The judgment of an item is monotone in the call rule. -/
theorem CtlI.mono {ctlC ctlC' : String → List GExpr → MapExpr → VarEnv → Nat → Prop} {q : Nat}
    {ae : ArrEnv} (h : ∀ g as m env off, ctlC g as m env off → ctlC' g as m env off) :
    ∀ (env : VarEnv) (off : Nat) (i : Item Run), CtlI ctlC q ae env off i →
      CtlI ctlC' q ae env off i
  | _, _, .leaf _, hi => hi
  | _, _, .meas _ _, hi => hi
  | env, _, .embed _ b, hi => CtlL.mono h env _ b hi
  | _, off, .loop .asc _ _ _ b, hi => fun k hk ↦ ⟨CtlL.mono h _ off b (hi k hk).1, (hi k hk).2⟩
  | _, off, .loop .head _ _ _ b, hi =>
      fun k hk ↦ ⟨CtlL.mono h _ off b (hi k hk).1, (hi k hk).2⟩
  | _, off, .loop .desc _ _ _ b, hi =>
      fun k hk ↦ ⟨CtlL.mono h _ off b (hi k hk).1, (hi k hk).2⟩
  | env, off, .ite _ x y, hi =>
      ⟨fun hp ↦ CtlL.mono h env off x (hi.1 hp), fun hp ↦ CtlL.mono h env off y (hi.2 hp)⟩
  | env, off, .cond _ b, hi => ⟨CtlL.mono h env off b hi.1, hi.2⟩
  | env, off, .call g as m, hi => h g as m env off hi
  | _, _, .condPar _ _ _ _ _, hi => hi

/-- The judgment of a list is monotone in the call rule. -/
theorem CtlL.mono {ctlC ctlC' : String → List GExpr → MapExpr → VarEnv → Nat → Prop} {q : Nat}
    {ae : ArrEnv} (h : ∀ g as m env off, ctlC g as m env off → ctlC' g as m env off) :
    ∀ (env : VarEnv) (off : Nat) (is : List (Item Run)), CtlL ctlC q ae env off is →
      CtlL ctlC' q ae env off is
  | _, _, [], _ => trivial
  | env, off, i :: is, hi => ⟨CtlI.mono h env off i hi.1, CtlL.mono h env off is hi.2⟩
end

/-! ## A source that never targets the wire -/

/-- **A run never targets the wire `q`**: no flip, no Hadamard is on `q`, no `CNOT` or Toffoli
targets it. -/
def runFrz (q : Nat) (ae : ArrEnv) (env : VarEnv) (off : Nat) : Circ → Prop
  | .X a => off + a.eval env ae ≠ q
  | .H a => off + a.eval env ae ≠ q
  | .CX _ t => off + t.eval env ae ≠ q
  | .CCX _ _ t => off + t.eval env ae ≠ q
  | .seq a b => runFrz q ae env off a ∧ runFrz q ae env off b
  | _ => True

/-- A run that never targets `q` meets the run's judgment and is even. -/
theorem runFrz_ctl {q : Nat} {ae : ArrEnv} {env : VarEnv} {off : Nat} :
    ∀ (c : Circ), runFrz q ae env off c →
      runCtl q ae env off c ∧ runPar q ae env off c = false
  | .seq a b, h => by
      obtain ⟨ha, ha'⟩ := runFrz_ctl a h.1
      obtain ⟨hb, hb'⟩ := runFrz_ctl b h.2
      exact ⟨⟨ha, hb⟩, by simp only [runPar, ha', hb', Bool.xor_false]⟩
  | .X a, h => ⟨trivial, decide_eq_false h⟩
  | .H _, h => ⟨h, rfl⟩
  | .CX _ _, h => ⟨h, rfl⟩
  | .CCX _ _ _, h => ⟨h, rfl⟩
  | .skip, _ => ⟨trivial, rfl⟩
  | .Rz _ _, _ => ⟨trivial, rfl⟩
  | .measure _ _, _ => ⟨trivial, rfl⟩
  | .cif _ _, _ => ⟨trivial, rfl⟩
  | .prim _ _, _ => ⟨trivial, rfl⟩
  | .call _ _ _, _ => ⟨trivial, rfl⟩
  | .ctrl _ _, _ => ⟨trivial, rfl⟩
  | .embed _ _, _ => ⟨trivial, rfl⟩
  | .ite _ _ _, _ => ⟨trivial, rfl⟩
  | .forRange _ _ _ _, _ => ⟨trivial, rfl⟩
  | .forRangeH _ _ _ _, _ => ⟨trivial, rfl⟩
  | .forRangeDown _ _ _, _ => ⟨trivial, rfl⟩
  | .cifPar _ _ _ _ _, _ => ⟨trivial, rfl⟩

mutual
/-- **The source never targets the wire `q`**: no gate of a run targets it, flips included, no
measurement records into it, no record parity's body targets it; a call is left to `ctlC`. -/
def FrzI (ctlC : String → List GExpr → MapExpr → VarEnv → Nat → Prop) (q : Nat) (ae : ArrEnv) :
    VarEnv → Nat → Item Run → Prop
  | env, off, .leaf r => runFrz q ae env off r.src
  | env, _, .meas _ k => k.eval env ae ≠ q
  | env, off, .embed o b => FrzL ctlC q ae env (off + o.eval env ae) b
  | env, off, .loop .asc v lo hi b =>
      ∀ k < hi.eval env ae - lo.eval env ae, FrzL ctlC q ae ((v, lo.eval env ae + k) :: env) off b
  | env, off, .loop .head v lo hi b =>
      ∀ k < hi.eval env ae - lo.eval env ae, FrzL ctlC q ae ((v, lo.eval env ae + k) :: env) off b
  | env, off, .loop .desc v _ hi b => ∀ k < hi.eval env ae, FrzL ctlC q ae ((v, k) :: env) off b
  | env, off, .ite p x y =>
      (p.eval env ae = true → FrzL ctlC q ae env off x) ∧
        (p.eval env ae = false → FrzL ctlC q ae env off y)
  | env, off, .cond _ b => FrzL ctlC q ae env off b
  | env, off, .call g as m => ctlC g as m env off
  | env, off, .condPar _ _ _ _ b => leafCtl q ae env off (srcL b)

/-- The same of an item list. -/
def FrzL (ctlC : String → List GExpr → MapExpr → VarEnv → Nat → Prop) (q : Nat) (ae : ArrEnv) :
    VarEnv → Nat → List (Item Run) → Prop
  | _, _, [] => True
  | env, off, i :: is => FrzI ctlC q ae env off i ∧ FrzL ctlC q ae env off is
end

mutual
/-- An item that never targets `q` meets the judgment and is even. -/
theorem FrzI.ctl {ctlC : String → List GExpr → MapExpr → VarEnv → Nat → Prop} {q : Nat}
    {ae : ArrEnv} :
    ∀ (env : VarEnv) (off : Nat) (i : Item Run), FrzI ctlC q ae env off i →
      CtlI ctlC q ae env off i ∧ parI q ae env off i = false
  | _, _, .leaf r, h => runFrz_ctl r.src h
  | _, _, .meas _ _, h => ⟨h, rfl⟩
  | env, _, .embed _ b, h => FrzL.ctl env _ b h
  | _, off, .loop .asc _ _ _ b, h => ⟨fun k hk ↦ FrzL.ctl _ off b (h k hk), rfl⟩
  | _, off, .loop .head _ _ _ b, h => ⟨fun k hk ↦ FrzL.ctl _ off b (h k hk), rfl⟩
  | _, off, .loop .desc _ _ _ b, h => ⟨fun k hk ↦ FrzL.ctl _ off b (h k hk), rfl⟩
  | env, off, .ite p x y, h => by
      refine ⟨⟨fun hp ↦ (FrzL.ctl env off x (h.1 hp)).1, fun hp ↦ (FrzL.ctl env off y (h.2 hp)).1⟩,
        ?_⟩
      cases hp : p.eval env ae
      · simp only [parI, hp]
        exact (FrzL.ctl env off y (h.2 hp)).2
      · simp only [parI, hp]
        exact (FrzL.ctl env off x (h.1 hp)).2
  | env, off, .cond _ b, h => ⟨FrzL.ctl env off b h, rfl⟩
  | _, _, .call _ _ _, h => ⟨h, rfl⟩
  | _, _, .condPar _ _ _ _ _, h => ⟨h, rfl⟩

/-- **A list that never targets `q` meets the judgment and is even.** -/
theorem FrzL.ctl {ctlC : String → List GExpr → MapExpr → VarEnv → Nat → Prop} {q : Nat}
    {ae : ArrEnv} :
    ∀ (env : VarEnv) (off : Nat) (is : List (Item Run)), FrzL ctlC q ae env off is →
      CtlL ctlC q ae env off is ∧ parL q ae env off is = false
  | _, _, [], _ => ⟨trivial, rfl⟩
  | env, off, i :: is, h => by
      obtain ⟨hi, hi'⟩ := FrzI.ctl env off i h.1
      obtain ⟨hl, hl'⟩ := FrzL.ctl env off is h.2
      exact ⟨⟨hi, hl⟩, by simp only [parL, hi', hl', Bool.xor_false]⟩
end

/-- **The judgment's call rule, to call depth `n`**: the callee's IR meets the judgment at the
bound parameter point, one call level down, and is even; identity-placed or shifted. -/
def CtlCall (gs : GadgetEnv) (q : Nat) (ae : ArrEnv) :
    Nat → String → List GExpr → MapExpr → VarEnv → Nat → Prop
  | 0, _, _, _, _, _ => False
  | n + 1, g, as, m, env, off =>
      ∀ d, gs.find g = some d → ∀ R, dict d.body = some R →
        (m = MapExpr.idM →
          CtlL (CtlCall gs q ae n) q ae (d.params.zip (as.map (fun e ↦ e.eval env ae)) ++ env)
              off R ∧
            parL q ae (d.params.zip (as.map (fun e ↦ e.eval env ae)) ++ env) off R = false) ∧
        (∀ o, shiftOf m = some o →
          CtlL (CtlCall gs q ae n) q ae (d.params.zip (as.map (fun e ↦ e.eval env ae)) ++ env)
              (off + o.eval env ae) R ∧
            parL q ae (d.params.zip (as.map (fun e ↦ e.eval env ae)) ++ env)
              (off + o.eval env ae) R = false)

/-! ## Runs, measurements and record parities -/

variable {gs : GadgetEnv} {ae : ArrEnv} {dim : Nat}

/-- An admitted run that meets `runCtl q` lowers to a command with the run's parity on `q`. -/
theorem chanPar_admitted {q : Nat} (hq : q < dim) {env : VarEnv} {off : Nat} {c : Circ}
    (h : Admitted dim env ae off c) :
    ∀ (Cs : BaseCom dim), c.toBaseCom ae dim env off = some Cs → runCtl q ae env off c →
      ChanPar q (runPar q ae env off c) Cs := by
  induction h with
  | leaf h =>
    intro Cs hs hc
    cases h with
    | skip =>
        simp only [Circ.toBaseCom, Option.some.injEq] at hs
        subst hs
        exact ChanPar.skip
    | x a ha =>
        simp only [Circ.toBaseCom, Option.some.injEq] at hs
        subst hs
        exact chanPar_X hq _ ha
    | h a ha =>
        simp only [Circ.toBaseCom, Option.some.injEq] at hs
        subst hs
        refine ChanPar.of_avoids (ComAvoids.embedU _ ?_)
        simp only [runCtl] at hc
        simp only [BaseUCom.H, BaseUCom.is_fresh]
        exact fun e ↦ hc e.symm
    | rz a k ha =>
        simp only [Circ.toBaseCom, Option.some.injEq] at hs
        subst hs
        exact chanPar_Rz hq _ _ ha
    | cx a b ha hb hab =>
        simp only [Circ.toBaseCom, Option.some.injEq] at hs
        subst hs
        simp only [runCtl] at hc
        exact chanPar_CNOT hq _ _ ha hb (by omega) hc
    | ccx a b t ha hb ht hab hat hbt =>
        simp only [Circ.toBaseCom, Option.some.injEq] at hs
        subst hs
        simp only [runCtl] at hc
        exact chanPar_CCX hq _ _ _ ha hb ht (by omega) (by omega) (by omega) hc
    | ctrlRz a b k ha hb hab =>
        simp only [Circ.toBaseCom, Option.some.injEq] at hs
        subst hs
        exact chanPar_ctrlRz hq _ _ ha hb (by omega) _
  | @seq a b _ _ iha ihb =>
    intro Cs hs hc
    cases hA : a.toBaseCom ae dim env off with
    | none => simp only [Circ.toBaseCom, hA] at hs; contradiction
    | some A =>
      cases hB : b.toBaseCom ae dim env off with
      | none => simp only [Circ.toBaseCom, hA, hB] at hs; contradiction
      | some B =>
        have he : Com.useq A B = Cs := by
          simpa only [Circ.toBaseCom, hA, hB, Option.some.injEq] using! hs
        subst he
        exact (iha A hA hc.1).useq (ihb B hB hc.2)

/-- A checked run that meets `runCtl q` executes to a command with the run's parity on `q`. -/
theorem chanPar_run {q D : Nat} (hq : q < dim) (hD : D ≤ dim) {env : VarEnv} {off : Nat}
    {c : Circ} (hc : check D env ae off c = true) (hctl : runCtl q ae env off c)
    {C : BaseCom dim} (h : GAt gs ae dim env off c C) : ChanPar q (runPar q ae env off c) C := by
  have hdim := FormalRV.QParamSpecPPM.CheckedRunFreshness.check_mono hD hc
  have hadmit := checked dim env ae off c hdim
  obtain ⟨f, hf⟩ := h
  have hsrc : c.toBaseCom ae dim env off = some C :=
    (hadmit.source_uniform gs (max f (FormalRV.QParam.depth c)) (le_max_right _ _) env).symm.trans
      (hf _ (le_max_left _ _) env)
  exact chanPar_admitted hq hadmit C hsrc hctl

/-- A measurement into a record other than `q` is even on `q`. -/
theorem chanPar_measure {q : Nat} (hq : q < dim) {env : VarEnv} {off : Nat} {w k : GExpr}
    {C : BaseCom dim} (hk : k.eval env ae < dim) (hkq : k.eval env ae ≠ q)
    (h : GAt gs ae dim env off (.measure w k) C) : ChanPar q false C := by
  obtain ⟨f, hf⟩ := h
  have e := (hf (f + 1) (by omega) env).symm.trans
    (FormalRV.QParamSpecPPM.MeasurementCapsule.source_pin gs (f + 1) ae dim env off w k)
  cases Option.some.inj e
  have hX := chanPar_X hq (k.eval env ae) hk
  rw [decide_eq_false hkq] at hX
  exact ChanPar.meas _ hX ChanPar.skip

/-- A record parity's body that does not target `q` is even on `q`. -/
theorem chanPar_leaf {q : Nat} (hq : q < dim) {env : VarEnv} {off : Nat} :
    ∀ (b : Circ), parLeaf b = true → (∀ x ∈ leafWires ae env off b, x < dim) →
      (leafWires ae env off b).Nodup → leafCtl q ae env off b →
      ChanPar q false (leafCom ae env off b : BaseCom dim)
  | .X a, _, hin, _, hc => by
      have hX := chanPar_X hq (off + a.eval env ae) (hin _ (by simp [leafWires]))
      rw [decide_eq_false hc] at hX
      exact hX
  | .CX a t, _, hin, hnd, hc => by
      simp only [leafWires, List.nodup_cons, List.mem_singleton, List.not_mem_nil,
        not_false_eq_true, List.nodup_nil, and_true] at hnd
      exact chanPar_CNOT hq _ _ (hin _ (by simp [leafWires])) (hin _ (by simp [leafWires])) hnd hc
  | .ctrl a (.Rz t (.lit 0)), _, hin, hnd, _ => by
      simp only [leafWires, List.nodup_cons, List.mem_singleton, List.not_mem_nil,
        not_false_eq_true, List.nodup_nil, and_true] at hnd
      exact chanPar_ctrlRz hq _ _ (hin _ (by simp [leafWires])) (hin _ (by simp [leafWires])) hnd _

/-- The judgment does not read a binder the leaf does not. -/
theorem leafCtl_binder {q : Nat} {env : VarEnv} {off : Nat} (v : String) (j : Nat) :
    ∀ (b : Circ), v ∉ leafFree b → (leafCtl q ae ((v, j) :: env) off b ↔ leafCtl q ae env off b) := by
  intro b hv
  cases b with
  | X a =>
      simp only [leafFree] at hv
      simp only [leafCtl, FormalRV.QParam.EmbedMap.eval_cons_notFree a v j env ae hv]
  | CX a t =>
      simp only [leafFree, List.mem_append, not_or] at hv
      simp only [leafCtl, FormalRV.QParam.EmbedMap.eval_cons_notFree t v j env ae hv.2]
  | _ => exact Iff.rfl

/-! ## The IR -/

/-- The call rule, as a hypothesis: every admitted call site that meets the judgment's call rule
executes to a command that is even on `q`.  Discharged by induction on the call depth
(`callChanPar`). -/
def CallChanPar (q : Nat) (admC ctlC : String → List GExpr → MapExpr → VarEnv → Nat → Prop) :
    Prop :=
  ∀ (g : String) (as : List GExpr) (m : MapExpr) (env : VarEnv) (off : Nat) (C : BaseCom dim),
    admC g as m env off → ctlC g as m env off → GAt gs ae dim env off (callSrc g as m) C →
      ChanPar q false C

variable (q D : Nat) (hq : q < dim) (hD : D ≤ dim)

set_option linter.unusedSectionVars false in
include hq hD in
mutual
/-- **An admitted IR list that meets the judgment executes to a command with the list's parity
on `q`.** -/
theorem level_chanPar (admC ctlC : String → List GExpr → MapExpr → VarEnv → Nat → Prop)
    (hcall : CallChanPar (gs := gs) (ae := ae) (dim := dim) q admC ctlC) :
    ∀ (is : List (Item Run)) (env : VarEnv) (off : Nat) (C : BaseCom dim),
      AdmitL admC (SynthOK D ae) D ae env off is → CtlL ctlC q ae env off is →
      GAt gs ae dim env off (srcL is) C → ChanPar q (parL q ae env off is) C
  | [], env, off, C, _, _, h => by
      simp only [srcL] at h
      rw [GAt.skip_inv h]
      exact ChanPar.skip
  | [i], env, off, C, hadm, hctl, h => by
      simp only [srcL] at h
      have hi := item_chanPar admC ctlC hcall i env off C hadm.1 hctl.1 h
      simp only [parL, Bool.xor_false]
      exact hi
  | i :: j :: is, env, off, C, hadm, hctl, h => by
      simp only [srcL] at h
      obtain ⟨A, B, ha, hb, rfl⟩ := GAt.seq_inv h
      exact (item_chanPar admC ctlC hcall i env off A hadm.1 hctl.1 ha).useq
        (level_chanPar admC ctlC hcall (j :: is) env off B hadm.2 hctl.2 hb)

/-- **An admitted IR item that meets the judgment executes to a command with the item's parity
on `q`.** -/
theorem item_chanPar (admC ctlC : String → List GExpr → MapExpr → VarEnv → Nat → Prop)
    (hcall : CallChanPar (gs := gs) (ae := ae) (dim := dim) q admC ctlC) :
    ∀ (it : Item Run) (env : VarEnv) (off : Nat) (C : BaseCom dim),
      AdmitI admC (SynthOK D ae) D ae env off it → CtlI ctlC q ae env off it →
      GAt gs ae dim env off (srcI it) C → ChanPar q (parI q ae env off it) C
  | .leaf r, env, off, C, hadm, hctl, h => by
      simp only [srcI] at h
      rcases hadm with hr | hr
      · exact chanPar_run hq hD hr.1 hctl h
      · exact chanPar_run hq hD hr.1 hctl h
  | .meas w k, env, off, C, hadm, hctl, h => by
      simp only [srcI] at h
      exact chanPar_measure hq (lt_of_lt_of_le hadm.2.1 hD) hctl h
  | .cond s b, env, off, C, hadm, hctl, h => by
      simp only [srcI] at h
      obtain ⟨B, hB, rfl⟩ := GAt.cif_iff.mp h
      have hb := level_chanPar admC ctlC hcall b env off B hadm.2.2 hctl.1 hB
      rw [hctl.2] at hb
      exact ChanPar.meas _ hb ChanPar.skip
  | .embed o b, env, off, C, hadm, hctl, h => by
      simp only [srcI] at h
      exact level_chanPar admC ctlC hcall b env (off + o.eval env ae) C hadm hctl
        (GAt.embed_iff.mp h)
  | .loop .asc v lo hi b, env, off, C, hadm, hctl, h => by
      simp only [srcI] at h
      obtain ⟨X, hX, rfl⟩ := GAt.forRange_iff.mp h
      exact ChanPar.foldl X _ _ ChanPar.skip (fun k hk ↦ by
        have hb := level_chanPar admC ctlC hcall b _ off (X k) (hadm k (List.mem_range.mp hk))
          (hctl k (List.mem_range.mp hk)).1 (hX k (List.mem_range.mp hk))
        rw [(hctl k (List.mem_range.mp hk)).2] at hb
        exact hb)
  | .loop .head v lo hi b, env, off, C, hadm, hctl, h => by
      simp only [srcI] at h
      obtain ⟨X, hX, rfl⟩ := GAt.forRangeH_iff.mp h
      exact ChanPar.foldr X _ (fun k hk ↦ by
        have hb := level_chanPar admC ctlC hcall b _ off (X k) (hadm k (List.mem_range.mp hk))
          (hctl k (List.mem_range.mp hk)).1 (hX k (List.mem_range.mp hk))
        rw [(hctl k (List.mem_range.mp hk)).2] at hb
        exact hb)
  | .loop .desc v lo hi b, env, off, C, hadm, hctl, h => by
      simp only [srcI] at h
      obtain ⟨X, hX, rfl⟩ := GAt.forRangeDown_iff.mp h
      exact ChanPar.foldl X _ _ ChanPar.skip (fun k hk ↦ by
        have hk' := List.mem_range.mp (List.mem_reverse.mp hk)
        have hb := level_chanPar admC ctlC hcall b _ off (X k) (hadm k hk') (hctl k hk').1
          (hX k hk')
        rw [(hctl k hk').2] at hb
        exact hb)
  | .ite p x y, env, off, C, hadm, hctl, h => by
      simp only [srcI] at h
      have h' := GAt.ite_iff.mp h
      cases hp : p.eval env ae
      · rw [hp] at h'
        have hb := level_chanPar admC ctlC hcall y env off C (hadm.2 hp) (hctl.2 hp) h'
        simp only [parI, hp]
        exact hb
      · rw [hp] at h'
        have hb := level_chanPar admC ctlC hcall x env off C (hadm.1 hp) (hctl.1 hp) h'
        simp only [parI, hp]
        exact hb
  | .call g as m, env, off, C, hadm, hctl, h => by
      simp only [srcI] at h
      exact hcall g as m env off C hadm hctl h
  | .condPar v n s c b, env, off, C, hadm, hctl, h => by
      simp only [srcI] at h
      obtain ⟨-, -, hpb, -⟩ := hadm
      obtain ⟨hleaf, hfree, hwires, hnd, -⟩ := parBodyOK_spec hpb
      obtain ⟨X, hX, rfl⟩ := GAt.forRange_iff.mp (GAt.cifPar_unfold.mp h)
      refine ChanPar.foldl X _ _ ChanPar.skip (fun j hj ↦ ?_)
      have hj' := List.mem_range.mp hj
      have e0 : (GExpr.lit 0).eval env ae + j = j := by simp [nexpr_eval]
      have hXj := hX j hj'
      rw [e0] at hXj
      have hite := GAt.ite_iff.mp hXj
      cases hc : c.eval ((v, j) :: env) ae
      · rw [hc] at hite
        rw [GAt.skip_inv hite]
        exact ChanPar.skip
      · rw [hc] at hite
        obtain ⟨B, hB, hXe⟩ := GAt.cif_iff.mp hite
        rw [hXe]
        obtain ⟨hcom, hw⟩ := leaf_binder (dim := dim) (ae := ae) (env := env) (off := off) v j
          (srcL b) hfree
        rw [GAt.unique hB (GAt_leaf (srcL b) hleaf)]
        refine ChanPar.meas _ ?_ ChanPar.skip
        rw [hcom]
        exact chanPar_leaf hq (srcL b) hleaf (fun x hx ↦ lt_of_lt_of_le (hwires x hx) hD) hnd hctl
end

include hq hD in
/-- **The call rule, discharged**: to every call depth, an admitted call site that meets the
judgment's call rule executes to a command that is even on `q`. -/
theorem callChanPar (hgs : GadgetsOK gs)
    (hlib : ∀ g d, gs.find g = some d → (∃ R, dict d.body = some R) ∧ rawShiftFree d.body = true) :
    ∀ n, CallChanPar (gs := gs) (ae := ae) (dim := dim) q
      (AdmitCall gs (SynthOK D ae) D ae n) (CtlCall gs q ae n)
  | 0 => fun _ _ _ _ _ _ h _ ↦ h.elim
  | n + 1 => by
      intro g as m env off C hadm hctl h
      obtain ⟨d, hd, hr, har, hcase⟩ := hadm
      obtain ⟨⟨R, hR⟩, hshift⟩ := hlib g d hd
      obtain ⟨hcid, hcsh⟩ := hctl d hd R hR
      have ih := callChanPar hgs hlib n
      have body : ∀ off', AdmitL (AdmitCall gs (SynthOK D ae) D ae n) (SynthOK D ae) D ae
          (d.params.zip (as.map (fun e ↦ e.eval env ae)) ++ env) off' R →
          CtlL (CtlCall gs q ae n) q ae (d.params.zip (as.map (fun e ↦ e.eval env ae)) ++ env)
              off' R ∧
            parL q ae (d.params.zip (as.map (fun e ↦ e.eval env ae)) ++ env) off' R = false →
          ∀ C', GAt gs ae dim env off' (.call g as .idM) C' → ChanPar q false C' := by
        intro off' hadmR hctlR C' hC'
        have hb := (GAt.call_iff gs ae dim hgs hd hr env off' C').mp hC'
        obtain ⟨C'', hC'', hrel⟩ :=
          (SrcEquiv.sound (dict_regroup (Dict_of_dict hR) hshift)).2 _ off' C' hb
        have hp := level_chanPar q D hq hD _ _ ih R _ off' C'' hadmR hctlR.1 hC''
        rw [hctlR.2] at hp
        exact ChanPar.congr hrel.1 hp
      rcases hcase with ⟨rfl, hRa⟩ | ⟨o, ho, hRa⟩
      · have hsrc : callSrc g as MapExpr.idM = .call g as .idM := by
          simp [callSrc, shiftOf, MapExpr.idM]
        rw [hsrc] at h
        exact body off (hRa R hR) (hcid rfl) C h
      · have hsrc : callSrc g as m = .embed o (.call g as .idM) := by simp [callSrc, ho]
        rw [hsrc] at h
        exact body _ (hRa R hR) (hcsh o ho) C (GAt.embed_iff.mp h)

#verify_clean FrzL.ctl
#verify_clean chanPar_admitted
#verify_clean chanPar_run
#verify_clean chanPar_measure
#verify_clean chanPar_leaf
#verify_clean level_chanPar
#verify_clean callChanPar

end FormalRV.Descent.Passes
