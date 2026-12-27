import FormalRV.Descent.CtrlGadget
import FormalRV.Descent.Passes.Ground.GroundProgram

/-!
# P2b — control elimination, as a pass in front of the chain

`docs/design/PROG_TO_QPPM_PASSES.md` §3.2, §7 item 6.  OCaml twin: `compiler/lib/prog_to_qppm/ctrl_elim.ml`
(`descend`), run by `Progc.elaborate` after the record-base passes and before reversal.

The body rule (`ctrlOneG`), the twin (`twin`), the twin closure (`ctlClose`) and the program rule
(`elimCtrlG`) are the existing ones of `FormalRV/Descent/CtrlGadget.lean`; nothing is duplicated.
This module adds what was missing to make them a pass over a compilation unit:

* `ctrlCallees` — the seeds of the twin closure (`Ctrl_elim.ctrl_callees`);
* `ctrlElim` — the unit-level pass (`Ctrl_elim.descend`): originals first, then the twins in the
  closure's own order;
* the rules, as judgements `CtrlOne` and `ElimCtrl`, with `ctrlOneG_iff` / `elimCtrlG_iff`;
* `compileWithCtrl = (P6 ∘ P5 ∘ P4 ∘ P3) ∘ P2b` over a gadget library and a program body, and the
  transfer of the allocation theorem through it.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes.P2b

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.Descent.CtrlGadget
open FormalRV.Descent.Passes

/-! ## §1. The rules of the body rewrite  `slots; anc; cw ⊢ c ⇒C p` -/

/-- **The rules of one control layer.**  Nine arms are `Circ.ctrlOne`'s; `callId` cites the twin,
`callShift` and `window` copy the control across a window, `rz` keeps a controlled phase, `h` turns
a controlled Hadamard into one.  `measure`, `cif`, `cifPar`, `prim`, `ctrl` and a window over
anything but an identity-placed call have no rule. -/
inductive CtrlOne (slots : SlotTable) (anc cw : GExpr) : Circ → Circ → Prop where
  | skip : CtrlOne slots anc cw .skip .skip
  | x (q : GExpr) : CtrlOne slots anc cw (.X q) (.CX cw q)
  | cx (a b : GExpr) : CtrlOne slots anc cw (.CX a b) (.CCX cw a b)
  | ccx (a b t : GExpr) :
      CtrlOne slots anc cw (.CCX a b t)
        (.seq (.seq (.CCX cw a anc) (.CCX anc b t)) (.CCX cw a anc))
  | seq {p q p' q' : Circ} : CtrlOne slots anc cw p p' → CtrlOne slots anc cw q q' →
      CtrlOne slots anc cw (.seq p q) (.seq p' q')
  | ite (pr : GPred) {x y x' y' : Circ} : CtrlOne slots anc cw x x' → CtrlOne slots anc cw y y' →
      CtrlOne slots anc cw (.ite pr x y) (.ite pr x' y')
  | forRange (v : String) (lo hi : GExpr) {b b' : Circ} : CtrlOne slots anc cw b b' →
      CtrlOne slots anc cw (.forRange v lo hi b) (.forRange v lo hi b')
  | forRangeH (v : String) (lo hi : GExpr) {b b' : Circ} : CtrlOne slots anc cw b b' →
      CtrlOne slots anc cw (.forRangeH v lo hi b) (.forRangeH v lo hi b')
  | forRangeDown (v : String) (hi : GExpr) {b b' : Circ} : CtrlOne slots anc cw b b' →
      CtrlOne slots anc cw (.forRangeDown v hi b) (.forRangeDown v hi b')
  /-- [C-Call]: an identity-placed call cites the callee's twin; the control and the scratch ride
  in as two more wire arguments. -/
  | callId (n : String) (args : List GExpr) (m : MapExpr) : m.isId = true →
      CtrlOne slots anc cw (.call n args m) (.call (ctlName n) (args ++ [cw, anc]) m)
  /-- [C-CallShift]: a call placed by `@ shift(o)`: the control is copied to the callee's slot. -/
  | callShift (n : String) (args : List GExpr) (m : MapExpr) (o : GExpr) : m.isId = false →
      shiftOffsetOf m = some o →
      CtrlOne slots anc cw (.call n args m)
        (.seq (.seq (.CX cw (.add o (slots n).cw))
                    (.call (ctlName n) (args ++ [(slots n).cw, (slots n).anc]) m))
              (.CX cw (.add o (slots n).cw)))
  /-- [C-Window]: the reader's spelling of the same placement, `embed o (call … @id)`. -/
  | window (o : GExpr) (n : String) (args : List GExpr) (m : MapExpr) : m.isId = true →
      CtrlOne slots anc cw (.embed o (.call n args m))
        (.seq (.seq (.CX cw (.add o (slots n).cw))
                    (.embed o (.call (ctlName n) (args ++ [(slots n).cw, (slots n).anc]) m)))
              (.CX cw (.add o (slots n).cw)))
  | rz (q k : GExpr) : CtrlOne slots anc cw (.Rz q k) (.ctrl cw (.Rz q k))
  | h (q : GExpr) : CtrlOne slots anc cw (.H q) (ctrlH cw q)

theorem ctrlOne_of_fn (slots : SlotTable) (anc cw : GExpr) :
    ∀ (c p : Circ), ctrlOneG slots anc cw c = some p → CtrlOne slots anc cw c p := by
  intro c
  induction c with
  | skip => intro p h; cases Option.some.inj h; exact .skip
  | X q => intro p h; cases Option.some.inj h; exact .x q
  | CX a b => intro p h; cases Option.some.inj h; exact .cx a b
  | CCX a b t => intro p h; cases Option.some.inj h; exact .ccx a b t
  | H q => intro p h; cases Option.some.inj h; exact .h q
  | Rz q k => intro p h; cases Option.some.inj h; exact .rz q k
  | measure q c => intro p h; simp [ctrlOneG] at h
  | prim n a => intro p h; simp [ctrlOneG] at h
  | cif c b _ => intro p h; simp [ctrlOneG] at h
  | cifPar v n c q b _ => intro p h; simp [ctrlOneG] at h
  | ctrl q b _ => intro p h; simp [ctrlOneG] at h
  | call n args m =>
      intro p h
      simp only [ctrlOneG] at h
      by_cases hm : m.isId = true
      · simp only [hm, ite_true] at h
        cases Option.some.inj h
        exact .callId n args m hm
      · simp only [hm] at h
        cases ho : shiftOffsetOf m with
        | none => simp [ho] at h
        | some o =>
          simp only [ho] at h
          cases Option.some.inj h
          exact .callShift n args m o (by simpa using! hm) ho
  | embed o b _ =>
      intro p h
      cases b with
      | call n args m =>
          simp only [ctrlOneG] at h
          by_cases hm : m.isId = true
          · simp only [hm, ite_true] at h
            cases Option.some.inj h
            exact .window o n args m hm
          · simp [hm] at h
      | _ => simp [ctrlOneG] at h
  | seq x y ihx ihy =>
      intro p h
      simp only [ctrlOneG] at h
      cases hx : ctrlOneG slots anc cw x with
      | none => simp [hx] at h
      | some x' =>
        cases hy : ctrlOneG slots anc cw y with
        | none => simp [hx, hy] at h
        | some y' =>
          simp only [hx, hy] at h
          cases Option.some.inj h
          exact .seq (ihx _ hx) (ihy _ hy)
  | ite pr x y ihx ihy =>
      intro p h
      simp only [ctrlOneG] at h
      cases hx : ctrlOneG slots anc cw x with
      | none => simp [hx] at h
      | some x' =>
        cases hy : ctrlOneG slots anc cw y with
        | none => simp [hx, hy] at h
        | some y' =>
          simp only [hx, hy] at h
          cases Option.some.inj h
          exact .ite pr (ihx _ hx) (ihy _ hy)
  | forRange v lo hi b ih =>
      intro p h
      simp only [ctrlOneG, Option.map_eq_some_iff] at h
      obtain ⟨b', hb, rfl⟩ := h
      exact .forRange v lo hi (ih _ hb)
  | forRangeH v lo hi b ih =>
      intro p h
      simp only [ctrlOneG, Option.map_eq_some_iff] at h
      obtain ⟨b', hb, rfl⟩ := h
      exact .forRangeH v lo hi (ih _ hb)
  | forRangeDown v hi b ih =>
      intro p h
      simp only [ctrlOneG, Option.map_eq_some_iff] at h
      obtain ⟨b', hb, rfl⟩ := h
      exact .forRangeDown v hi (ih _ hb)

theorem fn_of_ctrlOne (slots : SlotTable) (anc cw : GExpr) {c p : Circ}
    (h : CtrlOne slots anc cw c p) : ctrlOneG slots anc cw c = some p := by
  induction h with
  | skip => rfl
  | x q => rfl
  | cx a b => rfl
  | ccx a b t => rfl
  | seq _ _ ihp ihq => simp [ctrlOneG, ihp, ihq]
  | ite pr _ _ ihx ihy => simp [ctrlOneG, ihx, ihy]
  | forRange v lo hi _ ih => simp [ctrlOneG, ih]
  | forRangeH v lo hi _ ih => simp [ctrlOneG, ih]
  | forRangeDown v hi _ ih => simp [ctrlOneG, ih]
  | callId n args m hm => simp [ctrlOneG, hm]
  | callShift n args m o hm ho => simp [ctrlOneG, hm, ho]
  | window o n args m hm => simp [ctrlOneG, hm]
  | rz q k => rfl
  | h q => rfl

/-- **The body rules are the body function**: neither weaker nor stronger. -/
theorem ctrlOneG_iff (slots : SlotTable) (anc cw : GExpr) (c p : Circ) :
    ctrlOneG slots anc cw c = some p ↔ CtrlOne slots anc cw c p :=
  ⟨ctrlOne_of_fn slots anc cw c p, fn_of_ctrlOne slots anc cw⟩

/-! ## §1b. The rules of the program rewrite  `slots; anc ⊢ c ⇒E p` -/

/-- **The rules of the program-level pass.**  A controlled phase is kept ([E-CtrlRz]); any other
control must be over a control-free body, which is rewritten by the body rules ([E-Ctrl]); a
window or a classical branch is passed through only when its body is already `ctrlPPMReady`; the
rest are congruences and identities. -/
inductive ElimCtrl (slots : SlotTable) (anc : GExpr) : Circ → Circ → Prop where
  | ctrlRz (c q k : GExpr) : ElimCtrl slots anc (.ctrl c (.Rz q k)) (.ctrl c (.Rz q k))
  | ctrl (cw : GExpr) {b b' p : Circ} : (∀ q k, b ≠ .Rz q k) → hasCtrl b = false →
      ElimCtrl slots anc b b' → CtrlOne slots anc cw b' p → ElimCtrl slots anc (.ctrl cw b) p
  | seq {x y x' y' : Circ} : ElimCtrl slots anc x x' → ElimCtrl slots anc y y' →
      ElimCtrl slots anc (.seq x y) (.seq x' y')
  | ite (pr : GPred) {x y x' y' : Circ} : ElimCtrl slots anc x x' → ElimCtrl slots anc y y' →
      ElimCtrl slots anc (.ite pr x y) (.ite pr x' y')
  | forRange (v : String) (lo hi : GExpr) {b b' : Circ} : ElimCtrl slots anc b b' →
      ElimCtrl slots anc (.forRange v lo hi b) (.forRange v lo hi b')
  | forRangeH (v : String) (lo hi : GExpr) {b b' : Circ} : ElimCtrl slots anc b b' →
      ElimCtrl slots anc (.forRangeH v lo hi b) (.forRangeH v lo hi b')
  | forRangeDown (v : String) (hi : GExpr) {b b' : Circ} : ElimCtrl slots anc b b' →
      ElimCtrl slots anc (.forRangeDown v hi b) (.forRangeDown v hi b')
  | embed (o : GExpr) (b : Circ) : ctrlPPMReady b = true →
      ElimCtrl slots anc (.embed o b) (.embed o b)
  | cif (c : GExpr) (b : Circ) : ctrlPPMReady b = true →
      ElimCtrl slots anc (.cif c b) (.cif c b)
  | cifPar (v : String) (n c : GExpr) (q : GPred) (b : Circ) : ctrlPPMReady b = true →
      ElimCtrl slots anc (.cifPar v n c q b) (.cifPar v n c q b)
  | skip : ElimCtrl slots anc .skip .skip
  | x (q : GExpr) : ElimCtrl slots anc (.X q) (.X q)
  | cx (a b : GExpr) : ElimCtrl slots anc (.CX a b) (.CX a b)
  | ccx (a b t : GExpr) : ElimCtrl slots anc (.CCX a b t) (.CCX a b t)
  | h (q : GExpr) : ElimCtrl slots anc (.H q) (.H q)
  | rz (q k : GExpr) : ElimCtrl slots anc (.Rz q k) (.Rz q k)
  | measure (q c : GExpr) : ElimCtrl slots anc (.measure q c) (.measure q c)
  | prim (n : String) (a : List GExpr) : ElimCtrl slots anc (.prim n a) (.prim n a)
  | call (n : String) (a : List GExpr) (m : MapExpr) :
      ElimCtrl slots anc (.call n a m) (.call n a m)

theorem elimCtrlG_ctrl_eq (slots : SlotTable) (anc cw : GExpr) (b : Circ)
    (hb : ∀ q k, b ≠ .Rz q k) :
    elimCtrlG slots anc (.ctrl cw b) =
      if hasCtrl b then none
      else match elimCtrlG slots anc b with
        | some b' => ctrlOneG slots anc cw b'
        | none => none := by
  cases b <;> first | exact absurd rfl (hb _ _) | rfl

theorem elimCtrl_of_fn (slots : SlotTable) (anc : GExpr) :
    ∀ (c p : Circ), elimCtrlG slots anc c = some p → ElimCtrl slots anc c p := by
  intro c
  induction c with
  | skip => intro p h; cases Option.some.inj h; exact .skip
  | X q => intro p h; cases Option.some.inj h; exact .x q
  | CX a b => intro p h; cases Option.some.inj h; exact .cx a b
  | CCX a b t => intro p h; cases Option.some.inj h; exact .ccx a b t
  | H q => intro p h; cases Option.some.inj h; exact .h q
  | Rz q k => intro p h; cases Option.some.inj h; exact .rz q k
  | measure q c => intro p h; cases Option.some.inj h; exact .measure q c
  | prim n a => intro p h; cases Option.some.inj h; exact .prim n a
  | call n a m => intro p h; cases Option.some.inj h; exact .call n a m
  | cif c b _ =>
      intro p h
      simp only [elimCtrlG] at h
      by_cases hr : ctrlPPMReady b = true
      · simp only [hr, ite_true] at h; cases Option.some.inj h; exact .cif c b hr
      · simp [hr] at h
  | cifPar v n c q b _ =>
      intro p h
      simp only [elimCtrlG] at h
      by_cases hr : ctrlPPMReady b = true
      · simp only [hr, ite_true] at h; cases Option.some.inj h; exact .cifPar v n c q b hr
      · simp [hr] at h
  | embed o b _ =>
      intro p h
      simp only [elimCtrlG] at h
      by_cases hr : ctrlPPMReady b = true
      · simp only [hr, ite_true] at h; cases Option.some.inj h; exact .embed o b hr
      · simp [hr] at h
  | ctrl cw b ih =>
      intro p h
      by_cases hb : ∃ q k, b = .Rz q k
      · obtain ⟨q, k, rfl⟩ := hb
        simp only [elimCtrlG] at h
        cases Option.some.inj h
        exact .ctrlRz cw q k
      · have hb' : ∀ q k, b ≠ .Rz q k := fun q k e ↦ hb ⟨q, k, e⟩
        rw [elimCtrlG_ctrl_eq slots anc cw b hb'] at h
        by_cases hc : hasCtrl b = true
        · simp [hc] at h
        · simp only [hc] at h
          cases hx : elimCtrlG slots anc b with
          | none => simp [hx] at h
          | some b' =>
            simp only [hx] at h
            exact .ctrl cw hb' (by simpa using! hc) (ih _ hx) (ctrlOne_of_fn slots anc cw _ _ h)
  | seq x y ihx ihy =>
      intro p h
      simp only [elimCtrlG] at h
      cases hx : elimCtrlG slots anc x with
      | none => simp [hx] at h
      | some x' =>
        cases hy : elimCtrlG slots anc y with
        | none => simp [hx, hy] at h
        | some y' =>
          simp only [hx, hy] at h
          cases Option.some.inj h
          exact .seq (ihx _ hx) (ihy _ hy)
  | ite pr x y ihx ihy =>
      intro p h
      simp only [elimCtrlG] at h
      cases hx : elimCtrlG slots anc x with
      | none => simp [hx] at h
      | some x' =>
        cases hy : elimCtrlG slots anc y with
        | none => simp [hx, hy] at h
        | some y' =>
          simp only [hx, hy] at h
          cases Option.some.inj h
          exact .ite pr (ihx _ hx) (ihy _ hy)
  | forRange v lo hi b ih =>
      intro p h
      simp only [elimCtrlG, Option.map_eq_some_iff] at h
      obtain ⟨b', hb, rfl⟩ := h
      exact .forRange v lo hi (ih _ hb)
  | forRangeH v lo hi b ih =>
      intro p h
      simp only [elimCtrlG, Option.map_eq_some_iff] at h
      obtain ⟨b', hb, rfl⟩ := h
      exact .forRangeH v lo hi (ih _ hb)
  | forRangeDown v hi b ih =>
      intro p h
      simp only [elimCtrlG, Option.map_eq_some_iff] at h
      obtain ⟨b', hb, rfl⟩ := h
      exact .forRangeDown v hi (ih _ hb)

theorem fn_of_elimCtrl (slots : SlotTable) (anc : GExpr) {c p : Circ}
    (h : ElimCtrl slots anc c p) : elimCtrlG slots anc c = some p := by
  induction h with
  | ctrlRz c q k => rfl
  | ctrl cw hb hc _ hone ih =>
      rw [elimCtrlG_ctrl_eq slots anc cw _ hb]
      simp [hc, ih, fn_of_ctrlOne slots anc cw hone]
  | seq _ _ ihx ihy => simp [elimCtrlG, ihx, ihy]
  | ite pr _ _ ihx ihy => simp [elimCtrlG, ihx, ihy]
  | forRange v lo hi _ ih => simp [elimCtrlG, ih]
  | forRangeH v lo hi _ ih => simp [elimCtrlG, ih]
  | forRangeDown v hi _ ih => simp [elimCtrlG, ih]
  | embed o b hr => simp [elimCtrlG, hr]
  | cif c b hr => simp [elimCtrlG, hr]
  | cifPar v n c q b hr => simp [elimCtrlG, hr]
  | _ => rfl

/-- **The program rules are the program function.** -/
theorem elimCtrlG_iff (slots : SlotTable) (anc : GExpr) (c p : Circ) :
    elimCtrlG slots anc c = some p ↔ ElimCtrl slots anc c p :=
  ⟨elimCtrl_of_fn slots anc c p, fn_of_elimCtrl slots anc⟩

/-! ## §2. The unit-level pass -/

/-- The gadgets a body calls from under a control: the seeds of the twin closure
(`Ctrl_elim.ctrl_callees`). -/
def ctrlCallees : Circ → List String
  | .ctrl _ b => calledNames b
  | .seq a b | .ite _ a b => ctrlCallees a ++ ctrlCallees b
  | .cif _ b | .cifPar _ _ _ _ b | .embed _ b => ctrlCallees b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => ctrlCallees b
  | _ => []

/-- The fuel of the twin closure; exhaustion is a refusal (`Ctrl_elim.descend` uses the same). -/
def closeFuel : Nat := 64

/-- A compilation unit below P2a: the gadget library and the program body. -/
abbrev SrcUnit := GadgetEnv × Circ

/-- **P2b.**  A unit whose program has no control is returned unchanged.  Otherwise the library
is closed under twinning from the gadgets called under a control, the program's controls are
rewritten, and the twins are appended after the originals in the closure's order. -/
def ctrlElim (slots : SlotTable) (anc : GExpr) : SrcUnit → Option SrcUnit
  | (gs, c) =>
      if hasCtrl c then
        match ctlClose slots gs closeFuel (ctrlCallees c), elimCtrlG slots anc c with
        | some genv, some c' => some (gs ++ genv.filter (fun g => isCtl g.name), c')
        | _, _ => none
      else some (gs, c)

/-- **[P2b-Unit]**, the judgement `ctrlElim` computes. -/
inductive CtrlElimUnit (slots : SlotTable) (anc : GExpr) : SrcUnit → SrcUnit → Prop where
  | noCtrl (gs : GadgetEnv) (c : Circ) : hasCtrl c = false →
      CtrlElimUnit slots anc (gs, c) (gs, c)
  | twins (gs genv : GadgetEnv) (c c' : Circ) : hasCtrl c = true →
      ctlClose slots gs closeFuel (ctrlCallees c) = some genv →
      elimCtrlG slots anc c = some c' →
      CtrlElimUnit slots anc (gs, c) (gs ++ genv.filter (fun g => isCtl g.name), c')

theorem ctrlElim_iff (slots : SlotTable) (anc : GExpr) (u u' : SrcUnit) :
    ctrlElim slots anc u = some u' ↔ CtrlElimUnit slots anc u u' := by
  obtain ⟨gs, c⟩ := u
  constructor
  · intro h
    simp only [ctrlElim] at h
    by_cases hc : hasCtrl c = true
    · simp only [hc, ite_true] at h
      cases h1 : ctlClose slots gs closeFuel (ctrlCallees c) with
      | none => simp [h1] at h
      | some genv =>
        cases h2 : elimCtrlG slots anc c with
        | none => simp [h1, h2] at h
        | some c' =>
          simp only [h1, h2] at h
          cases Option.some.inj h
          exact .twins gs genv c c' hc h1 h2
    · simp only [hc] at h
      cases Option.some.inj h
      exact .noCtrl gs c (by simpa using! hc)
  · intro h
    cases h with
    | noCtrl _ _ hc => simp [ctrlElim, hc]
    | twins _ genv _ c' hc h1 h2 => simp [ctrlElim, hc, h1, h2]

/-- A unit with no control in its program is a fixed point (the other corpus units). -/
theorem ctrlElim_id (slots : SlotTable) (anc : GExpr) (gs : GadgetEnv) (c : Circ)
    (h : hasCtrl c = false) : ctrlElim slots anc (gs, c) = some (gs, c) := by
  simp [ctrlElim, h]

/-! ## §3. The chain behind it -/

/-- `P6 ∘ P5 ∘ P4 ∘ P3` over a unit, as the artifact prints it. -/
def compileUnit : SrcUnit → Option (List PPMGadget × QParamPPMAST)
  | (gs, c) =>
      match compileGadgets gs, (compileK c).map printed with
      | some G, some T => some (G, T)
      | _, _ => none

/-- **`(P6 ∘ P5 ∘ P4 ∘ P3) ∘ P2b`.** -/
def compileWithCtrl (slots : SlotTable) (anc : GExpr) (u : SrcUnit) :
    Option (List PPMGadget × QParamPPMAST) :=
  (ctrlElim slots anc u).bind compileUnit

/-- What a successful composition is: a P2b output whose library and body the chain compiles. -/
theorem compileWithCtrl_spec {slots : SlotTable} {anc : GExpr} {u : SrcUnit}
    {G : List PPMGadget} {T : QParamPPMAST} (h : compileWithCtrl slots anc u = some (G, T)) :
    ∃ u' : SrcUnit, CtrlElimUnit slots anc u u' ∧ compileGadgets u'.1 = some G ∧
      (compileK u'.2).map printed = some T := by
  simp only [compileWithCtrl, Option.bind_eq_some_iff] at h
  obtain ⟨⟨gs', c'⟩, hu, hc⟩ := h
  refine ⟨(gs', c'), (ctrlElim_iff slots anc u _).1 hu, ?_⟩
  simp only [compileUnit] at hc
  cases hG : compileGadgets gs' with
  | none => simp [hG] at hc
  | some G' =>
    cases hT : (compileK c').map printed with
    | none => simp [hG, hT] at hc
    | some T' =>
      simp only [hG, hT, Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact ⟨rfl, rfl⟩

/-- **No gadget of an artifact that is `compileWithCtrl` of its source reuses a resource** —
the twins included. -/
theorem compileWithCtrl_gadgets_no_reuse {slots : SlotTable} {anc : GExpr} {u : SrcUnit}
    {G : List PPMGadget} {T : QParamPPMAST} (h : compileWithCtrl slots anc u = some (G, T))
    (t : PPMGadget) (ht : t ∈ G) (ρ : Res) (aenv : ArrEnv) (env : VarEnv) :
    (claims ρ aenv t.body env).Nodup := by
  obtain ⟨u', -, hG, -⟩ := compileWithCtrl_spec h
  exact compileGadgets_no_reuse hG t ht ρ aenv env

/-- **Nor does its program body.** -/
theorem compileWithCtrl_program_no_reuse {slots : SlotTable} {anc : GExpr} {u : SrcUnit}
    {G : List PPMGadget} {T : QParamPPMAST} (h : compileWithCtrl slots anc u = some (G, T))
    (ρ : Res) (aenv : ArrEnv) (env : VarEnv) : (claims ρ aenv T env).Nodup := by
  obtain ⟨u', -, -, hT⟩ := compileWithCtrl_spec h
  exact printed_no_reuse hT ρ aenv env

#verify_clean ctrlOne_of_fn
#verify_clean fn_of_ctrlOne
#verify_clean ctrlOneG_iff
#verify_clean elimCtrl_of_fn
#verify_clean fn_of_elimCtrl
#verify_clean elimCtrlG_iff
#verify_clean ctrlElim_iff
#verify_clean ctrlElim_id
#verify_clean compileWithCtrl_spec
#verify_clean compileWithCtrl_gadgets_no_reuse
#verify_clean compileWithCtrl_program_no_reuse

end FormalRV.Descent.Passes.P2b
