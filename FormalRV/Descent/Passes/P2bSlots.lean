import FormalRV.Descent.CtrlGadget

/-!
# What P2b needs of its slot table, as a checker at a parameter point

`ctrlOneG` uses two kinds of wire that the source program never names:

* the scratch wire of a frame (`anc`), the middle wire of the three Toffolis that replace a
  controlled `CCX`;
* at a window (`g(…) @ shift(o)` under a control), the callee's slot pair `slots g = ⟨cw, anc⟩`,
  local to the window: the control is CNOT-copied to `o + cw`, the twin runs with control `o + cw`
  and scratch `o + anc`, and the copy is undone.

A **control site** is one frame in one execution: its control wire, its scratch wire, the wires its
controlled body touches (calls inlined), and, at a window, the outer control the copy came from.
`sitesTop` enumerates them at a parameter point by walking the SOURCE program along the same arms as
`elimCtrlG`/`ctrlOneG`.  The rewrite is the controlled body on every site only if (`Site.ok`):

1. control ≠ scratch;
2. the body touches neither the control nor the scratch;
3. at a window, the copy wire is not the outer control (else the copy is `CX q q`).

Two further facts are about the state, not the table, and are checked separately because the table
decides whether they can hold: every copy wire and every scratch wire starts `|0⟩`.  A sufficient
static condition is that the source program touches none of them (`slotsFreshAt`) and that they lie
inside the declared width (`slotsWithinAt`).

Everything here evaluates in the kernel: the recursion is structural on a fuel that bounds the
syntax depth along call chains; running out, an unknown gadget, an unsupported placement or a
shape `ctrlOneG` refuses gives `none`, and `none` is a failed check.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes.P2b

open FormalRV.Shor.Program.GateLang
open FormalRV.Descent.CtrlGadget

/-- Concatenate the results of `f` over a list; `none` if any is. -/
def collect {α β : Type} (f : α → Option (List β)) : List α → Option (List β)
  | [] => some []
  | a :: as =>
      match f a, collect f as with
      | some x, some xs => some (x ++ xs)
      | _, _ => none

/-- The absolute qubit wires a body touches at a parameter point, calls inlined, at offset `off`. -/
def wiresAt (gs : GadgetEnv) (ae : ArrEnv) : Nat → VarEnv → Nat → Circ → Option (List Nat)
  | 0, _, _, _ => none
  | f + 1, env, off, c =>
      match c with
      | .skip => some []
      | .X q => some [off + q.eval env ae]
      | .H q => some [off + q.eval env ae]
      | .Rz q _ => some [off + q.eval env ae]
      | .CX a b => some [off + a.eval env ae, off + b.eval env ae]
      | .CCX a b t => some [off + a.eval env ae, off + b.eval env ae, off + t.eval env ae]
      | .measure q _ => some [off + q.eval env ae]
      | .prim _ _ => none
      | .cif _ b => wiresAt gs ae f env off b
      | .cifPar v n _ _ b =>
          collect (fun k => wiresAt gs ae f ((v, k) :: env) off b) (List.range (n.eval env ae))
      | .ctrl q b => (wiresAt gs ae f env off b).map (fun ws => (off + q.eval env ae) :: ws)
      | .embed o b => wiresAt gs ae f env (off + o.eval env ae) b
      | .seq a b =>
          match wiresAt gs ae f env off a, wiresAt gs ae f env off b with
          | some x, some y => some (x ++ y)
          | _, _ => none
      | .ite p a b => if p.eval env ae then wiresAt gs ae f env off a else wiresAt gs ae f env off b
      | .forRange v lo hi b =>
          collect (fun k => wiresAt gs ae f ((v, lo.eval env ae + k) :: env) off b)
            (List.range (hi.eval env ae - lo.eval env ae))
      | .forRangeH v lo hi b =>
          collect (fun k => wiresAt gs ae f ((v, lo.eval env ae + k) :: env) off b)
            (List.range (hi.eval env ae - lo.eval env ae))
      | .forRangeDown v hi b =>
          collect (fun k => wiresAt gs ae f ((v, k) :: env) off b) (List.range (hi.eval env ae))
      | .call n args m =>
          match gs.find n with
          | none => none
          | some d =>
              let env' := d.params.zip (args.map (fun e => e.eval env ae)) ++ env
              if m.isId then wiresAt gs ae f env' off d.body
              else match shiftOffsetOf m with
                | some o => wiresAt gs ae f env' (off + o.eval env ae) d.body
                | none => none

/-- One frame of one execution of a controlled body. -/
structure Site where
  /-- the frame's control wire -/
  cw : Nat
  /-- the frame's scratch wire -/
  anc : Nat
  /-- the wires the controlled body touches -/
  body : List Nat
  /-- at a window: the outer control this frame's control is copied from -/
  outer : Option Nat
  deriving Repr, DecidableEq

/-- The three conditions on a site. -/
def Site.ok (s : Site) : Bool :=
  (s.cw != s.anc) && !s.body.contains s.cw && !s.body.contains s.anc && (s.outer != some s.cw)

/-- The window sites below a controlled body, along `ctrlOneG`'s arms.  `cw` is the control of the
enclosing frame, an absolute wire. -/
def sitesUnder (slots : SlotTable) (gs : GadgetEnv) (ae : ArrEnv) :
    Nat → VarEnv → Nat → Nat → Circ → Option (List Site)
  | 0, _, _, _, _ => none
  | f + 1, env, off, cw, c =>
      match c with
      | .skip => some []
      | .X _ => some []
      | .CX _ _ => some []
      | .CCX _ _ _ => some []
      | .H _ => some []
      | .Rz _ _ => some []
      | .seq a b =>
          match sitesUnder slots gs ae f env off cw a, sitesUnder slots gs ae f env off cw b with
          | some x, some y => some (x ++ y)
          | _, _ => none
      | .ite p a b =>
          if p.eval env ae then sitesUnder slots gs ae f env off cw a
          else sitesUnder slots gs ae f env off cw b
      | .forRange v lo hi b =>
          collect (fun k => sitesUnder slots gs ae f ((v, lo.eval env ae + k) :: env) off cw b)
            (List.range (hi.eval env ae - lo.eval env ae))
      | .forRangeH v lo hi b =>
          collect (fun k => sitesUnder slots gs ae f ((v, lo.eval env ae + k) :: env) off cw b)
            (List.range (hi.eval env ae - lo.eval env ae))
      | .forRangeDown v hi b =>
          collect (fun k => sitesUnder slots gs ae f ((v, k) :: env) off cw b)
            (List.range (hi.eval env ae))
      | .call n args m =>
          match gs.find n with
          | none => none
          | some d =>
              let env' := d.params.zip (args.map (fun e => e.eval env ae)) ++ env
              if m.isId then sitesUnder slots gs ae f env' off cw d.body
              else match shiftOffsetOf m with
                | none => none
                | some o =>
                    let off' := off + o.eval env ae
                    let c' := off' + (slots n).cw.eval env ae
                    let a' := off' + (slots n).anc.eval env ae
                    match wiresAt gs ae f env' off' d.body,
                          sitesUnder slots gs ae f env' off' c' d.body with
                    | some ws, some inner => some (⟨c', a', ws, some cw⟩ :: inner)
                    | _, _ => none
      | .embed o (.call n args m) =>
          match gs.find n with
          | none => none
          | some d =>
              if m.isId then
                let env' := d.params.zip (args.map (fun e => e.eval env ae)) ++ env
                let off' := off + o.eval env ae
                let c' := off' + (slots n).cw.eval env ae
                let a' := off' + (slots n).anc.eval env ae
                match wiresAt gs ae f env' off' d.body,
                      sitesUnder slots gs ae f env' off' c' d.body with
                | some ws, some inner => some (⟨c', a', ws, some cw⟩ :: inner)
                | _, _ => none
              else none
      | _ => none

/-- Every control site of a program at a parameter point, along `elimCtrlG`'s arms. -/
def sitesTop (slots : SlotTable) (anc : GExpr) (gs : GadgetEnv) (ae : ArrEnv) :
    Nat → VarEnv → Circ → Option (List Site)
  | 0, _, _ => none
  | f + 1, env, c =>
      match c with
      | .ctrl _ (.Rz _ _) => some []
      | .ctrl cw b =>
          if hasCtrl b then none
          else
            match wiresAt gs ae f env 0 b, sitesUnder slots gs ae f env 0 (cw.eval env ae) b with
            | some ws, some inner => some (⟨cw.eval env ae, anc.eval env ae, ws, none⟩ :: inner)
            | _, _ => none
      | .seq a b =>
          match sitesTop slots anc gs ae f env a, sitesTop slots anc gs ae f env b with
          | some x, some y => some (x ++ y)
          | _, _ => none
      | .ite p a b =>
          if p.eval env ae then sitesTop slots anc gs ae f env a
          else sitesTop slots anc gs ae f env b
      | .forRange v lo hi b =>
          collect (fun k => sitesTop slots anc gs ae f ((v, lo.eval env ae + k) :: env) b)
            (List.range (hi.eval env ae - lo.eval env ae))
      | .forRangeH v lo hi b =>
          collect (fun k => sitesTop slots anc gs ae f ((v, lo.eval env ae + k) :: env) b)
            (List.range (hi.eval env ae - lo.eval env ae))
      | .forRangeDown v hi b =>
          collect (fun k => sitesTop slots anc gs ae f ((v, k) :: env) b)
            (List.range (hi.eval env ae))
      | .embed _ b => if ctrlPPMReady b then some [] else none
      | .cif _ b => if ctrlPPMReady b then some [] else none
      | .cifPar _ _ _ _ b => if ctrlPPMReady b then some [] else none
      | _ => some []

/-- ★ **The slot table is sound for this program at this point**: every control site meets the
three conditions. -/
def slotsOKAt (slots : SlotTable) (anc : GExpr) (gs : GadgetEnv) (ae : ArrEnv) (fuel : Nat)
    (env : VarEnv) (c : Circ) : Bool :=
  match sitesTop slots anc gs ae fuel env c with
  | some ss => ss.all Site.ok
  | none => false

/-- The wires P2b adds: every scratch wire, and every window's copy wire. -/
def Site.added (s : Site) : List Nat := if s.outer.isSome then [s.cw, s.anc] else [s.anc]

/-- The source program touches no added wire (so an added wire that starts `|0⟩` is `|0⟩` when its
site is entered, the sites restoring them). -/
def slotsFreshAt (slots : SlotTable) (anc : GExpr) (gs : GadgetEnv) (ae : ArrEnv) (fuel : Nat)
    (env : VarEnv) (c : Circ) : Bool :=
  match sitesTop slots anc gs ae fuel env c, wiresAt gs ae fuel env 0 c with
  | some ss, some ws => ss.all (fun s => s.added.all (fun w => !ws.contains w))
  | _, _ => false

/-- Every added wire lies below `W`.  With `windowsOnly`, only the window sites are asked: the
program-level scratch `anc` is named by every program-level site, whether or not its body ever
reaches a `CCX` in that frame. -/
def slotsWithinAt (slots : SlotTable) (anc : GExpr) (gs : GadgetEnv) (ae : ArrEnv) (fuel : Nat)
    (env : VarEnv) (c : Circ) (W : Nat) (windowsOnly : Bool) : Bool :=
  match sitesTop slots anc gs ae fuel env c with
  | some ss => ss.all (fun s => (windowsOnly && s.outer.isNone) || s.added.all (fun w => w < W))
  | none => false

end FormalRV.Descent.Passes.P2b
