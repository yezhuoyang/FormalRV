import FormalRV.Descent.CoherentPPM.Compiler

/-!
# The coherent `Circ → PPM` compiler: events, allocation and the census

The intermediate form, a flat list of PPM events produced by stage one of elaboration (`Event`,
`QParamPPMAST.events`); stage two, the allocator of ancilla wires and classical slots in program
order (`Alloc`, `condStmt`, `alloc`), and the pooled allocator that reuses wires (`allocPool`); the
entry point (`lower`, `lowerPooled`, `eventsOf`); and the resource census read off the events
rather than off the lowering (`Census`, `rotCensus`, `circCensus`).
-/

namespace FormalRV.QParamPPM

open FormalRV.PauliRotation
open FormalRV.PPM.Prog
open FormalRV.Resource
open FormalRV.Shor.Program.GateLang
open FormalRV.Descent.AngleDepth
open FormalRV.Descent.LowerRotN
open FormalRV.Descent.ExactQFTInPPM
open FormalRV.Descent
open FormalRV.Framework (Gate)

set_option autoImplicit false

/-! ## §3. THE INTERMEDIATE FORM — a flat list of PPM *events*.

Elaboration is two-stage, and the split is what keeps the parametric layer symbolic: stage one
instantiates the parameters into a flat `List Event` (rotations, measurements, conditional blocks);
stage two allocates ancillas and classical slots, which requires `Nat` indices and therefore cannot
happen before instantiation (`METHOD.md` §1.2).

`Event.cond` carries its body as a NESTED list, not a marker pair.  A `begin`/`end` marker pair
would let a malformed program open a block it never closes, and the allocator would then condition
the rest of the program — a silent, unbounded error.  The nesting makes it unrepresentable. -/

inductive Event where
  /-- One depth-parametric rotation. -/
  | rot  (r : RotN)
  /-- Measure `Z[q]`, binding the outcome to the SOURCE program's classical bit `c`. -/
  | meas (q c : Nat)
  /-- Run the block, gated on the source program's classical bit `c`. -/
  | cond (c : Nat) (body : List Event)
  /-- Measure a Pauli PRODUCT into the source program's classical bit `c`.  ADDED 2026-08-22:
  `meas` above is single-wire Z, so a product had no elaborated form. -/
  | measP (P : PauliProduct) (c : Nat)
  /-- A Pauli-frame update.  ADDED 2026-08-22. -/
  | frameP (P : PauliProduct)
  deriving Repr

/-- **STAGE ONE, ONE LEVEL OF CALL.**  Instantiate parameters; keep the block structure.  Mirrors
`PPMSym.rots` (`Parametric.lean:69`) arm for arm, with the three new leaves.

`recCall` IS HOW THE CALLEE IS REACHED, and it is a PARAMETER rather than a self-reference.  That
is what makes this definition STRUCTURAL on the term: every arm but `.call` recurses into a genuine
subterm, and `.call` hands the callee's body to `recCall` instead.  `eventsInAt` below closes the
loop by supplying `recCall` at one less unit of call fuel.

IT WAS `partial` UNTIL 2026-08-30, AND A `partial def` HAS NO EQUATIONS.  Nothing about the
gadget-call route could be stated, let alone proved — the call rule in
`Descent/PPMLoopCallRules.lean` is exactly what that blocked.  Splitting the recursion into
"one level" (here) and "how many levels" (`eventsInAt`) makes both halves structural, so the kernel
still reduces them and the `#guard`s that ride on this route still evaluate. -/
def QParamPPMAST.eventsStep (genv : PPMGadgetEnv)
    (recCall : VarEnv → ArrEnv → Nat → QParamPPMAST → List Event)
    (env : VarEnv) (aenv : ArrEnv) (off : Nat) (ancBase : Nat) :
    QParamPPMAST → List Event
  | .call nm as m =>
      -- PHASE L0's ELABORATION.  A call is INLINED here, not earlier: the AST keeps the call so
      -- the printed program stays parametric, and only elaboration to ground events expands it.
      match genv.find? (fun g => g.name == nm) with
      | none   => []          -- counted by `refusals`; never silently dropped
      | some g =>
          let body := QParamPPMAST.substE (g.params.zip as) g.body
          -- PLACEMENT.  `shift b` composes with the offset, which is what `embed` already means.
          -- Any other map is REFUSED rather than applied wrongly -- `Circ.place`'s general case
          -- needs a `QParamPPMAST.place`, which does not exist yet.
          match m with
          | .gen (.var v) => if v == idxVar then recCall env aenv off body else []
          | .gen (.add (.var v) e) =>
              if v == idxVar then recCall env aenv (off + e.eval env aenv) body else []
          | .gen (.add e (.var v)) =>
              if v == idxVar then recCall env aenv (off + e.eval env aenv) body else []
          | _ => []
  | .nop         => []
  | .gate g      => (gateRots (g.eval env aenv off)).map (fun r => .rot (ofRot r))
  | .rot r       => [.rot (r.eval env aenv off)]
  | .meas q c    => [.meas (off + q.eval env aenv) (c.eval env aenv)]
  | .measP P dst => [.measP ((P.map (fun f => (⟨f.reg.offset off ancBase + f.qubit.eval env aenv, f.kind⟩ : PFactor))).mergeSort
                              (fun a b => a.qubit ≤ b.qubit)) (dst.eval env aenv)]
  | .frameP P    => [.frameP ((P.map (fun f => (⟨f.reg.offset off ancBase + f.qubit.eval env aenv, f.kind⟩ : PFactor))).mergeSort
                              (fun a b => a.qubit ≤ b.qubit))]
  -- A CLIFFORD FRAME UPDATE HAS NO GROUND `PPMStmt`.  `PPMStmt.frame` carries a PAULI, and
  --   emitting one here would write `Z` where the program said `S` -- a WRONG instruction, not a
  --   lossy one.  So it produces nothing, and the loss is reported by `needsCliffordFrame` rather
  --   than defended by a default; a consumer that grounds a program must check it first.
  | .frameC _    => []
  -- A RECORD PARITY HAS NO GROUND `Event` either.  Nothing is emitted and `callRefusals`
  --   counts it, so a consumer requiring zero refusals refuses the program.
  | .parityC _ _ _ _ _ => []
  -- A NEGATED GUARD HAS NO GROUND `Event` (`Event.cond` is positive only).  Nothing is emitted
  --   and `callRefusals` counts it, exactly as for a record parity.
  | .condNot _ _ => []
  -- invisible on the ground rail, exactly as `prepMagic` (no `Event` draws a resource)
  | .prepAutoCcz _ => []
  | .cond c b    => [.cond (c.eval env aenv) (QParamPPMAST.eventsStep genv recCall env aenv off ancBase b)]
  | .app p q     => QParamPPMAST.eventsStep genv recCall env aenv off ancBase p ++ QParamPPMAST.eventsStep genv recCall env aenv off ancBase q
  | .embed o b   => QParamPPMAST.eventsStep genv recCall env aenv (off + o.eval env aenv) ancBase b
  | .ite p x y   => if p.eval env aenv then QParamPPMAST.eventsStep genv recCall env aenv off ancBase x
                                        else QParamPPMAST.eventsStep genv recCall env aenv off ancBase y
  | .forRange v lo hi b =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun acc k => acc ++ QParamPPMAST.eventsStep genv recCall ((v, lo.eval env aenv + k) :: env) aenv off ancBase b) []
  | .forRangeH v lo hi b =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldr
        (fun k acc => QParamPPMAST.eventsStep genv recCall ((v, lo.eval env aenv + k) :: env) aenv off ancBase b ++ acc) []
  | .forRangeDown v hi b =>
      -- **`.reverse` IS LOAD-BEARING, AND IT WAS MISSING.**  `forRangeDown` IS the descending
      -- loop (`for n > k >= 0:`), so trip `k = hi-1` runs FIRST.  Written without the reverse,
      -- this arm ran a DESCENDING loop in ASCENDING order — measured on a call-free three-trip
      -- loop, `events` gave wires [2,1,0] and `eventsIn` gave [0,1,2].  No `.call` is needed to
      -- trigger it, so it is not a gadget-path bug: any program using `forRangeDown` elaborated
      -- time-reversed through the Phase L0 route, and `ShorLegacy.prog` is the file that uses it.
      -- The four `paramPPM = groundPPM` `#guard`s ride on `events` below and could not see this.
      ((List.range (hi.eval env aenv)).reverse).foldl
        (fun acc k => acc ++ QParamPPMAST.eventsStep genv recCall ((v, k) :: env) aenv off ancBase b) []
  -- A PREPARED MAGIC STATE IS INVISIBLE ON THE GROUND RAIL, and that is a REAL GAP, not a
  --   convention.  `Event` has no magic constructor, so there is nothing here to emit; the
  --   ground `PPMStmt` records only the CONSUMPTION (`useT`/`useCCZ`) and never the draw.
  --   Anything pricing distillation off `events`/`eventsIn` is therefore counting consumers,
  --   not supply -- pair it with a `prepMagic` count taken from the PARAMETRIC program.
  | .prepMagic _ _ => []
  -- A PARAMETRIC ROTATION HAS NO GROUND EXPANSION, and that is the point of the node: its
  --   Clifford+T sequence depends on the SYMBOLIC exponent, so there is no fixed list of
  --   events to emit.  Its cost travels with the instruction instead (`tCount` and friends),
  --   and the spec layer reads it there.  Emitting an approximation here would put a
  --   fabricated circuit on the ground rail.
  | .ppmRot _ _ _ _ _ _ _ _ => []


/-- **HOW MANY LEVELS OF GADGET CALL TO ELABORATE.**  Structural on the fuel; `eventsStep` is
structural on the term.  Fuel `0` elaborates nothing, which is the honest reading: a program whose
call nesting outruns the budget yields no events rather than a partial expansion.

A SELF-RECURSIVE GADGET IS WHY THIS IS BOUNDED AT ALL.  `Lookup.prog`'s `unaryQROMSegCoh`
calls itself under `if d != 0`; nothing in the AST says the recursion terminates, so an unbounded
elaboration is not merely hard to justify to Lean — it can genuinely diverge. -/
def QParamPPMAST.eventsInAt (genv : PPMGadgetEnv) (ancBase : Nat) :
    Nat → VarEnv → ArrEnv → Nat → QParamPPMAST → List Event
  | 0,        _,   _,    _,   _ => []
  | fuel + 1, env, aenv, off, t =>
      QParamPPMAST.eventsStep genv (QParamPPMAST.eventsInAt genv ancBase fuel) env aenv off ancBase t

/-- THE ANCILLA BASE FOR CALLERS THAT DO NOT KNOW THE PROGRAM'S WIRE BOUND.  Deliberately LARGE:
overlapping the data region is a wrong program, whereas a gap in the wire numbering is only waste. -/
def ancBaseDefault : Nat := 64

/-- The call-nesting budget `eventsIn` elaborates with.  IT IS A CEILING, NOT A COUNT: a corpus
program nests gadget calls a handful deep, and the margin exists so that raising the depth of a
`.qppm` never silently truncates its elaboration.  `eventsInAt` is exposed so a caller that needs a
different budget states it rather than editing this. -/
def callFuelDefault : Nat := 256

/-- **STAGE ONE.**  SIGNATURE AND BEHAVIOUR UNCHANGED — this is `eventsInAt` at the default call
budget, and every existing consumer (`QParamSpecPPM/Spec.lean`, the `Pins.lean` `#guard`s) reads it
exactly as before. -/
def QParamPPMAST.eventsIn (genv : PPMGadgetEnv) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (t : QParamPPMAST) : List Event :=
  QParamPPMAST.eventsInAt genv ancBaseDefault callFuelDefault env aenv off t

/-- **CALLS THIS ELABORATION DROPPED.**  THE COMPANION `eventsIn` HAD NO COUNTERPART.

`eventsIn` returns `[]` for a call it cannot resolve — an unknown gadget name, or a placement `m`
outside the `id()`/`shift(e)` fragment.  `refusals` below takes a `List Event`, so it cannot see
such a call AT ALL: the events simply never exist.  Measured: an unresolved call yields
`events = 0, refusals = 0` — a dropped gadget is INVISIBLE, and `GadgetLoop.qppm` lowered to
the EMPTY program while `refusalsAt` reported zero refusals.

This mirrors `eventsIn` arm for arm, including loop unrolling and the `ite` branch, so it counts
the calls that THIS elaboration actually dropped — a call inside a zero-trip loop is not dropped
and is not counted.  Pair it with `refusals` at every count; neither alone is sound. -/
partial def QParamPPMAST.callRefusals (genv : PPMGadgetEnv) (env : VarEnv) (aenv : ArrEnv) :
    QParamPPMAST → Nat
  | .frameC _ => 0
  | .call nm as m =>
      match genv.find? (fun g => g.name == nm) with
      | none   => 1
      | some g =>
          let body := QParamPPMAST.substE (g.params.zip as) g.body
          match m with
          | .gen (.var v) =>
              if v == idxVar then QParamPPMAST.callRefusals genv env aenv body else 1
          | .gen (.add (.var v) _) =>
              if v == idxVar then QParamPPMAST.callRefusals genv env aenv body else 1
          | .gen (.add _ (.var v)) =>
              if v == idxVar then QParamPPMAST.callRefusals genv env aenv body else 1
          | _ => 1
  | .nop | .gate _ | .rot _ | .meas _ _ | .measP _ _ | .frameP _ => 0
  -- the ground elaboration drops a record parity (no `Event` carries one): a refusal
  | .parityC _ _ _ _ _ => 1
  -- the ground elaboration drops a negated guard (no `Event` carries one): a refusal
  | .condNot _ _ => 1
  -- an `|AutoCCZ⟩` preparation contains no call
  | .prepAutoCcz _ => 0
  | .cond _ b    => QParamPPMAST.callRefusals genv env aenv b
  | .app p q     => QParamPPMAST.callRefusals genv env aenv p + QParamPPMAST.callRefusals genv env aenv q
  | .embed _ b   => QParamPPMAST.callRefusals genv env aenv b
  | .ite p x y   => if p.eval env aenv then QParamPPMAST.callRefusals genv env aenv x
                                        else QParamPPMAST.callRefusals genv env aenv y
  | .forRange v lo hi b =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun acc k => acc + QParamPPMAST.callRefusals genv ((v, lo.eval env aenv + k) :: env) aenv b) 0
  | .forRangeH v lo hi b =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun acc k => acc + QParamPPMAST.callRefusals genv ((v, lo.eval env aenv + k) :: env) aenv b) 0
  | .forRangeDown v hi b =>
      (List.range (hi.eval env aenv)).foldl
        (fun acc k => acc + QParamPPMAST.callRefusals genv ((v, k) :: env) aenv b) 0
  -- A magic preparation contains no call, so it refuses nothing.
  | .prepMagic _ _ => 0
  -- A parametric rotation contains no call.
  | .ppmRot _ _ _ _ _ _ _ _ => 0

/-- **STAGE ONE, GADGET-FREE.**  UNCHANGED behaviour: the `oldRoute = newRoute` `#guard`s ride
on this function, so Phase L0 added `eventsIn` BESIDE it rather than rewriting it.  A `.call` here
yields no events and is counted by `refusals` — use `eventsIn` with a gadget environment to expand
one. -/
def QParamPPMAST.events (env : VarEnv) (aenv : ArrEnv) (off : Nat) (ancBase : Nat) : QParamPPMAST → List Event
  | .call _ _ _  => []
  | .nop         => []
  | .gate g      => (gateRots (g.eval env aenv off)).map (fun r => .rot (ofRot r))
  | .rot r       => [.rot (r.eval env aenv off)]
  | .meas q c    => [.meas (off + q.eval env aenv) (c.eval env aenv)]
  -- Every factor's wire is offset by `off`, exactly as the single-wire arm does — the placement
  -- discipline must not differ between the one-factor and many-factor forms.
  | .measP P dst => [.measP ((P.map (fun f => (⟨f.reg.offset off ancBase + f.qubit.eval env aenv, f.kind⟩ : PFactor))).mergeSort
                              (fun a b => a.qubit ≤ b.qubit)) (dst.eval env aenv)]
  | .frameP P    => [.frameP ((P.map (fun f => (⟨f.reg.offset off ancBase + f.qubit.eval env aenv, f.kind⟩ : PFactor))).mergeSort
                              (fun a b => a.qubit ≤ b.qubit))]
  -- A CLIFFORD FRAME UPDATE HAS NO GROUND `PPMStmt`.  `PPMStmt.frame` carries a PAULI, and
  --   emitting one here would write `Z` where the program said `S` -- a WRONG instruction, not a
  --   lossy one.  So it produces nothing, and the loss is reported by `needsCliffordFrame` rather
  --   than defended by a default; a consumer that grounds a program must check it first.
  | .frameC _    => []
  | .parityC _ _ _ _ _ => []
  | .condNot _ _ => []
  | .prepAutoCcz _ => []
  | .cond c b    => [.cond (c.eval env aenv) (QParamPPMAST.events env aenv off ancBase b)]
  | .app p q     => QParamPPMAST.events env aenv off ancBase p ++ QParamPPMAST.events env aenv off ancBase q
  | .embed o b   => QParamPPMAST.events env aenv (off + o.eval env aenv) ancBase b
  | .ite p x y   => if p.eval env aenv then QParamPPMAST.events env aenv off ancBase x
                                        else QParamPPMAST.events env aenv off ancBase y
  | .forRange v lo hi b =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun acc k => acc ++ QParamPPMAST.events ((v, lo.eval env aenv + k) :: env) aenv off ancBase b) []
  | .forRangeH v lo hi b =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldr
        (fun k acc => QParamPPMAST.events ((v, lo.eval env aenv + k) :: env) aenv off ancBase b ++ acc) []
  | .forRangeDown v hi b =>
      ((List.range (hi.eval env aenv)).reverse).foldl
        (fun acc k => acc ++ QParamPPMAST.events ((v, k) :: env) aenv off ancBase b) []
  -- A PREPARED MAGIC STATE IS INVISIBLE ON THE GROUND RAIL, and that is a REAL GAP, not a
  --   convention.  `Event` has no magic constructor, so there is nothing here to emit; the
  --   ground `PPMStmt` records only the CONSUMPTION (`useT`/`useCCZ`) and never the draw.
  --   Anything pricing distillation off `events`/`eventsIn` is therefore counting consumers,
  --   not supply -- pair it with a `prepMagic` count taken from the PARAMETRIC program.
  | .prepMagic _ _ => []
  -- A PARAMETRIC ROTATION HAS NO GROUND EXPANSION, and that is the point of the node: its
  --   Clifford+T sequence depends on the SYMBOLIC exponent, so there is no fixed list of
  --   events to emit.  Its cost travels with the instruction instead (`tCount` and friends),
  --   and the spec layer reads it there.  Emitting an approximation here would put a
  --   fabricated circuit on the ground rail.
  | .ppmRot _ _ _ _ _ _ _ _ => []

/-! ## §4. STAGE TWO — THE ALLOCATOR.

Ancilla wires and classical slots are allocated in program order, exactly as `lowerFlat` /
`lowerFlatN` already thread them.  The one addition is `cmap`: the SOURCE program names its classical
bits (`recBase + g`, `q` itself for `mz`), while `PPMStmt.wfAt` forces a measurement's `dst` to be
the NEXT UNBOUND slot.  So the two numbering schemes must be related by a map, and `cmap` is it.

A source bit may be measured MORE THAN ONCE (`mz` reuses `q` as its own record slot, and the
program measures-and-resets the same wire in successive rounds).  `cmap` therefore holds the MOST
RECENT binding — `insert` at the front, `find?` first-match — which is the read-your-last-write
semantics `cif` needs.  A map keyed once would silently point every later `cif` at round 0's
outcome. -/

/-! `lowerFlatN` WAS DEFINED HERE, AND ITS DOCSTRING RECORDED WHY:

      "Flat `List RotN` lowering, threading ancillas and slots.  Same recipe as
       `ExactShorPPM.lowerFlatN`; restated here so this module does not import that
       1300-line file."

That trade looked like an import-hygiene choice and was a correctness one.  `ExactShorPPM` also
proves `lowerFlatN_denote` — that the lowering of an arbitrary `List RotN` denotes that sequence's
own unitary, on EVERY measurement branch, at EVERY depth.  Naming a SECOND constant with the same
body meant that theorem said nothing about the program THIS module emits.  Two definitionally-equal
constants are still two constants, and no `rfl` bridges them for free.

THE ONE COPY IS NOW `FormalRV.Descent.LowerRotN.lowerFlatN`, beside `lowerRotN`, `rotAncN` and
`rotSlotsN` — a module this file already imported.  The 1300-line file was never the dependency;
`LowerRotN` was. -/

/-- Allocator state. -/
structure Alloc where
  /-- next free ancilla wire -/
  anc  : Nat
  /-- next unbound PPM outcome slot (the `p` register) -/
  slot : Nat
  /-- source classical bit ↦ PPM slot, most recent first -/
  cmap : List (Nat × Nat)
  /-- next unbound HIGHER-PROGRAM record (the `c` register), 0-based in measurement order.
      A SECOND COUNTER, not a slice of `slot`: the two registers are independent and both start
      at 0.  `GRAMMAR.md` §9.6 hands surface slots out in TIME order, and `Err.slotOutOfOrder`
      enforces it, so counting source measurements in program order reproduces exactly the `c[j]`
      the author wrote. -/
  recIdx : Nat := 0
  deriving Repr

/-- Gate one already-lowered statement on selector slot `s`, with `flag` a `|0⟩` wire.
`none` = outside the fragment (a four-way selective destruction cannot take a third selector). -/
def condStmt (s flag : Nat) : PPMStmt → Option PPMStmt
  | .frame P             => some (.correct [s] P [])
  | .correct par thn els => some (.correctQ (par.map (fun i => [s, i])) thn els)
  | .correctQ mons thn els => some (.correctQ (mons.map (fun m => s :: m)) thn els)
  | .measure dst P       => some (.measureSel [s] dst P [⟨flag, PKind.z⟩])
  -- A RECORD SURVIVES GATING UNCHANGED.  The inner `measure` became a `measureSel`, which binds
  --   its slot on BOTH branches, so `src` is bound either way and the naming stays true.  Gating
  --   the export would be wrong in the other direction: it would leave the record unwritten while
  --   the slot it names exists.
  | .record dst src      => some (.record dst src)
  | .measureSel sel dst Pt Pe =>
      some (.measureSel2 [s] sel dst [⟨flag, PKind.z⟩] [⟨flag, PKind.z⟩] Pe Pt)
  | .measureSel2 .. => none
  | .useT q              => some (.useT q)
  | .useCCZ a b c        => some (.useCCZ a b c)

/-- **THE ALLOCATOR.**  Returns the lowered program and the final state.  `flag` is a dedicated
`|0⟩` wire, allocated once by `lower` below and never written, so `condStmt`'s skip branch is
deterministic.

**IT WAS `partial` UNTIL 2026-08-31, AND IT NEVER NEEDED TO BE.**  A `partial def` has no
equations, so NOTHING could be proved about the ground path: `lower` routes through here, which is
why every matrix-level theorem in the tree is about `lowerFlat` rather than about the program the
compiler actually emits — and why `Descent/NumericPPMCheck.lean` had to check the emitter by
EXECUTION instead.

THE SUPPOSED OBSTACLE WAS `Event.cond`, which carries a `List Event`, so the recursion goes
through a NESTED inductive.  Lean accepts that: it is still structural, and it still REDUCES in the
kernel (a `termination_by` definition would type-check and then fail every `#guard`).  Measured
before committing to it — the two `#guard`s that stood beside the probe evaluated. -/
def alloc (flag : Nat) (st : Alloc) : List Event → PPMProg × Alloc
  | [] => ([], st)
  | .rot r :: es =>
      let blk := lowerRotN st.anc st.slot r
      let st' := { st with anc := st.anc + rotAncN r, slot := st.slot + rotSlotsN r }
      let (rest, st'') := alloc flag st' es
      (blk ++ rest, st'')
  -- A SOURCE MEASUREMENT WRITES BOTH REGISTERS: the PPM outcome slot that physically holds the
  -- ±1 result, and the higher program's record that NAMES it.  The `record` export is what makes
  -- an algorithm's answer findable — before it, `cmap` held the correspondence and `lower` threw
  -- it away, so `DJ.ppm`'s three answer bits were indistinguishable from 54 teleportation
  -- outcomes sharing one flat register.
  | .meas q c :: es =>
      let blk := [PPMStmt.measure st.slot [⟨q, PKind.z⟩], PPMStmt.record st.recIdx st.slot]
      let st' := { st with slot := st.slot + 1, recIdx := st.recIdx + 1
                         , cmap := (c, st.slot) :: st.cmap }
      let (rest, st'') := alloc flag st' es
      (blk ++ rest, st'')
  | .measP P c :: es =>
      let blk := [PPMStmt.measure st.slot P, PPMStmt.record st.recIdx st.slot]
      let st' := { st with slot := st.slot + 1, recIdx := st.recIdx + 1
                         , cmap := (c, st.slot) :: st.cmap }
      let (rest, st'') := alloc flag st' es
      (blk ++ rest, st'')
  | .frameP P :: es =>
      -- a frame update binds NO slot: it is classical bookkeeping with zero physical operations.
      let (rest, st') := alloc flag st es
      (PPMStmt.frame P :: rest, st')
  | .cond c body :: es =>
      -- the selector: the PPM slot the source bit `c` was most recently bound to.  An UNBOUND
      -- source bit means the program conditions on something it never measured; the block is
      -- dropped and `Alloc.cmap` still records nothing, so `lowerReport` can see it.
      match st.cmap.find? (fun p => p.1 == c) with
      | none => alloc flag st es
      | some (_, s) =>
          let (inner, st') := alloc flag st body
          let gated := inner.filterMap (condStmt s flag)
          -- `filterMap` DROPS a refused statement.  `condStmt` refuses only `measureSel2`, and
          -- `lowerRefusals` below counts them so a drop can never be silent.
          let (rest, st'') := alloc flag st' es
          (gated ++ rest, st'')

/-- Statements `alloc` would DROP: the refused arm, counted so the compilation cannot lie by
omission.  Pair every use of `lower` with `#guard lowerRefusals … = 0`.  `partial` until
2026-08-31 for the same non-reason as `alloc`. -/
def refusals : List Event → Nat
  | [] => 0
  | .rot _ :: es | .meas _ _ :: es | .measP _ _ :: es | .frameP _ :: es => refusals es
  | .cond _ body :: es =>
      -- inside a `cond`, a nested `cond`'s own body is gated twice; `condStmt` handles the outer
      -- gate only, so a nested block whose statements are already `measureSel2` is the refused case.
      (body.countP (fun e => match e with | .rot r => decide (4 ≤ r.angle.exp) | _ => false))
        + refusals body + refusals es

/-! ## §4b. THE POOLED ALLOCATOR — AND THE MEASUREMENT THAT FORCED IT.

`alloc` above is MONOTONE: every rotation gets a fresh ancilla wire and no wire is ever reused.  That
is what `lowerFlat` / `lowerFlatN` have always done, and for a rotation-list semantics it is the right
choice — the denotation theorems (`lowerGate_denote`, `lowerRotN`'s cascade) are stated over an
ancilla region that is written once.

**It is not a machine.**  Measured on the GE2021 coherent program at the toy environment: 13 344
rotations ⇒ **14 557 ancilla wires**, against 901 data wires.  Fed to the FTQ VM's `ge2021-d27`
device that is 14 643 logical patches = **31 963 680 physical qubits**, and the machine GE2021
reports has 19 248 768 — so the schedule is refused with `BoardOverflow`, at `N = 15`.  The paper's
own architecture recycles: a magic patch is consumed by one injection and re-requested for the next.

`allocPool` is that machine.  Ancillas are drawn round-robin from a fixed window
`[poolBase, poolBase + poolSize)`, so the ancilla footprint is a DECLARED CONSTANT rather than a
function of the program length.

## WHY REUSE IS SCHEDULE-SOUND HERE, AND WHERE THE OBLIGATION MOVES TO

Reuse is sound exactly when two blocks sharing a wire never overlap in time.  Two things make that
hold, and neither is an assumption:

1. `PPMListing.emit` gives layer `i` the window `[i·2τ, (i+1)·2τ)` — merge then decode — so distinct
   layers are disjoint in time by construction.
2. Within ONE layer, the greedy scheduler pairs only `sitesDisjoint` statements
   (`PPMListing` §7), and two blocks drawn from the same pool slot SHARE that site.  So the scheduler
   refuses to pair them — automatically, with no extra check.

**WHAT DOES NOT TRANSFER, STATED PLAINLY.**  A reused patch is not a fresh `|0⟩`: the previous
block left it in an `X` or `Y` eigenstate.  The physical machine re-prepares it (`request_ancilla`),
and the emitted listing does NOT currently carry that syscall — `PPMListing.mergeOp` emits `measure`
and `decodeSyndrome` only.  So the pooled listing prices the SPACE honestly and omits the
re-preparation TIME, which is the one-directional error to be aware of.  The monotone lowering is
kept, unchanged, for every semantic theorem; the pool is for the schedule. -/

/-- Round-robin ancilla base for a block needing `k` wires, from the window
`[poolBase, poolBase + poolSize)`.  A block that would run past the end restarts at the base, so the
window is never exceeded — which is what makes the footprint a declared constant. -/
def poolTake (poolBase poolSize cur k : Nat) : Nat × Nat :=
  if cur + k ≤ poolSize then (poolBase + cur, cur + k) else (poolBase, min k poolSize)

/-- **THE POOLED ALLOCATOR.**  Identical to `alloc` except that ancilla wires are drawn from the
window rather than from an ever-rising counter.  Classical slots are still monotone — an outcome slot
is classical memory, it is not a patch, and `PPMStmt.wfAt` forces `dst` to be the next unbound one.

`partial` UNTIL 2026-08-31, FOR THE SAME NON-REASON AS `alloc`: the recursion into a `cond`'s
body goes through `Event`'s nested `List Event`, which Lean's structural recursion accepts and which
still reduces in the kernel. -/
def allocPool (flag poolBase poolSize : Nat) (cur : Nat) (st : Alloc) :
    List Event → PPMProg × Alloc × Nat
  | [] => ([], st, cur)
  -- **THE `record` EXPORT WAS MISSING HERE, AND ONLY HERE.**  `alloc` emits `measure` AND
  --   `record` on both measurement arms; this allocator emitted only the `measure`, so every
  --   answer bit a pooled program produced was anonymous — the exact defect `alloc`'s `.meas`
  --   docstring describes, fixed there and never here.  It stayed invisible because the two
  --   allocators only ever agreed on ROTATION events, which neither of them records; the
  --   `lower`/`lowerPooled` length pin below compared two programs that had no measurement in
  --   them.  Consolidating the rotation rule put real `.measP` events on both rails and the
  --   pin failed at 148 vs 98 — exactly the 50 dropped records.
  | .measP P c :: es =>
      let blk := [PPMStmt.measure st.slot P, PPMStmt.record st.recIdx st.slot]
      let st' := { st with slot := st.slot + 1, recIdx := st.recIdx + 1
                         , cmap := (c, st.slot) :: st.cmap }
      let (rest, st'', cur') := allocPool flag poolBase poolSize cur st' es
      (blk ++ rest, st'', cur')
  | .frameP P :: es =>
      let (rest, st', cur') := allocPool flag poolBase poolSize cur st es
      (PPMStmt.frame P :: rest, st', cur')
  | .rot r :: es =>
      let (a, cur') := poolTake poolBase poolSize cur (rotAncN r)
      let blk := lowerRotN a st.slot r
      let st' := { st with slot := st.slot + rotSlotsN r }
      let (rest, st'', cur'') := allocPool flag poolBase poolSize cur' st' es
      (blk ++ rest, st'', cur'')
  | .meas q c :: es =>
      let blk := [PPMStmt.measure st.slot [⟨q, PKind.z⟩], PPMStmt.record st.recIdx st.slot]
      let st' := { st with slot := st.slot + 1, recIdx := st.recIdx + 1
                         , cmap := (c, st.slot) :: st.cmap }
      let (rest, st'', cur'') := allocPool flag poolBase poolSize cur st' es
      (blk ++ rest, st'', cur'')
  | .cond c body :: es =>
      match st.cmap.find? (fun p => p.1 == c) with
      | none => allocPool flag poolBase poolSize cur st es
      | some (_, s) =>
          let (inner, st', cur') := allocPool flag poolBase poolSize cur st body
          let gated := inner.filterMap (condStmt s flag)
          let (rest, st'', cur'') := allocPool flag poolBase poolSize cur' st' es
          (gated ++ rest, st'', cur'')

/-! ## §5. THE ENTRY POINT. -/

/-- **COMPILE AND ELABORATE.**  `dataW` is the source program's wire bound: the flag sits at
`dataW`, ancillas start at `dataW + 1`, so nothing collides with the program's own wires. -/
def lower (env : VarEnv) (aenv : ArrEnv) (dataW : Nat) (c : Circ) : Option PPMProg :=
  (Circ.toQParamPPMAST c).map (fun p =>
    (alloc dataW ⟨dataW + 1, 0, [], 0⟩ (QParamPPMAST.events env aenv 0 (dataW + 1) p)).1)

/-- **COMPILE AND ELABORATE *WITH A GADGET ENVIRONMENT*.**

**`lower` DROPS EVERY GADGET CALL, SILENTLY.**  It elaborates through `events`, whose `.call` arm
is `[]` — so a program that calls a gadget compiles to a program with the gadget's work MISSING, and
nothing reports it (`refusals` takes a `List Event`, so it cannot see events that were never made).
That is fine for `lower`'s own callers, which pass circuits whose calls `QParam.elabAt` already
resolved — but it means `lower` is not the entry point for a program that still HAS calls.

This is: same allocator, same ancilla base, but elaborated through `eventsInAt`, which resolves a
call against `genv` at the placed offset. -/
def lowerIn (genv : PPMGadgetEnv) (env : VarEnv) (aenv : ArrEnv) (dataW : Nat)
    (c : Circ) : Option PPMProg :=
  (Circ.toQParamPPMAST c).map (fun p =>
    (alloc dataW ⟨dataW + 1, 0, [], 0⟩
      (QParamPPMAST.eventsInAt genv (dataW + 1) callFuelDefault env aenv 0 p)).1)

/-- **COMPILE AND ELABORATE WITH A BOUNDED ANCILLA FOOTPRINT.**  Same program, ancillas drawn
from `[dataW+1, dataW+1+poolSize)`.  The total wire footprint is then `dataW + 1 + poolSize`,
independent of the program's length — which is what a device has. -/
def lowerPooled (env : VarEnv) (aenv : ArrEnv) (dataW poolSize : Nat) (c : Circ) : Option PPMProg :=
  (Circ.toQParamPPMAST c).map (fun p =>
    (allocPool dataW (dataW + 1) poolSize 0 ⟨dataW + 1, 0, [], 0⟩ (QParamPPMAST.events env aenv 0 (dataW + 1) p)).1)

/-- The events a program elaborates to — exposed so the resource census and the refusal count read
the SAME object the lowering does. -/
def eventsOf (env : VarEnv) (aenv : ArrEnv) (c : Circ) : Option (List Event) :=
  (Circ.toQParamPPMAST c).map (QParamPPMAST.events env aenv 0 ancBaseDefault)

/-! ## §6. THE RESOURCE CENSUS — read off the EVENTS, not off the lowering.

Counting the lowered `PPMProg` would count `useT` statements, which is only the depth-3 magic.
A depth-`e ≥ 4` rotation emits ONE `useT` and `e − 3` deeper states that `lowerRotN`'s cascade
consumes WITHOUT a `useT` statement (`LowerRotN.lean:154` — "No `useT`: at depth ≥ 4 the consumed
state is not a T state").  So the T-count of the lowered program UNDER-COUNTS the magic, exactly as
`ExactShorPPM.lean:1232` proves.  This census reports both columns. -/

structure Census where
  /-- rotations by depth: `0` (identity), `1` (Pauli frame), `2` (π/4, Clifford), `3` (π/8 = T) -/
  clifford  : Nat
  /-- depth-3 rotations — one `|T⟩` each -/
  tCount    : Nat
  /-- depth-≥4 rotations — each needs a `|T⟩` AND `exp − 3` deeper, unpriced states -/
  deepRots  : Nat
  /-- total non-`|T⟩` magic states the deep cascades consume -/
  deepMagic : Nat
  /-- the largest depth any rotation reaches -/
  maxDepth  : Nat
  /-- measurements -/
  meas      : Nat
  /-- conditional blocks -/
  conds     : Nat
  deriving Repr, BEq, DecidableEq

instance : Inhabited Census := ⟨⟨0,0,0,0,0,0,0⟩⟩

def Census.add (a b : Census) : Census :=
  ⟨a.clifford + b.clifford, a.tCount + b.tCount, a.deepRots + b.deepRots,
   a.deepMagic + b.deepMagic, max a.maxDepth b.maxDepth, a.meas + b.meas, a.conds + b.conds⟩

def rotCensus (r : RotN) : Census :=
  match r.angle.exp with
  | 0 => ⟨1,0,0,0,0,0,0⟩
  | 1 => ⟨1,0,0,0,1,0,0⟩
  | 2 => ⟨1,0,0,0,2,0,0⟩
  | 3 => ⟨0,1,0,0,3,0,0⟩
  | (k+4) => ⟨0,1,1,k+1,k+4,0,0⟩

/-- One symbolic rotation's census, through the SAME numeric bridge §7b validates. -/
def rotCensusS (r : RotSym) : Census := rotCensus (RotSym.eval [] [] 0 r)

/-- A list of rotations, summed. -/
def rotsCensus (rs : List RotSym) : Census :=
  rs.foldr (fun r acc => (rotCensusS r).add acc) default

/-- **THE ROTATION CENSUS OF A SOURCE PROGRAM.**

IT USED TO READ THE COMPILER'S OWN SCRATCH PAPER.  `census` ran over the `.rot` leaves that
`toQParamPPMAST` emitted *before* `injectT` redeemed them — so it could only ever agree with the
compiler, and the moment that intermediate stopped existing it measured nothing at all.  Reading
the SOURCE `Circ` through the leaf rules makes §7d independent evidence instead of a tautology.

It refuses exactly where the compiler refuses (`prim`, and a quantum control over a non-`Rz`
body), so "the refused arms refuse" is still pinned by the same figures.

**IT IS A STRAIGHT-LINE CENSUS AND MUST NOT BE COMPARED WITH `magicCount`.**  It has no
environment, so `.ite` ADDS both arms where the compiler takes the one that runs, and a loop body
is counted ONCE where `magicCount` multiplies by the trip count.  §7d's figures are exact because
those programs have neither; `scripts/lean_checks/CompileAllProgs.lean` records what happens to anyone who
forgets — six programs reported as losing magic, `Grover` at exactly 2×.

`.call` SCORES ZERO — the same known under-count `magicCount`'s call arm carries, and for the
same reason: resolving a callee needs the gadget environment and, for a recursive gadget, a fuel
bound rather than a lookup.

**AND SINCE §2f″ IT IS AN UPPER BOUND ON THE COMPILED PROGRAM, NOT A MODEL OF IT.**  This walks
the source circuit LEAF BY LEAF; the emitter gathers straight-line RUNS and merges Cliffords across
them, so a program whose run contains a cancelling pair emits strictly fewer `clifford` and `meas`
than this counts.  THAT INDEPENDENCE IS THE POINT and it is why §7d's figures are still evidence —
but do not read the two as agreeing, and do not "fix" one against the other.  `#guard`s that watch
the MERGED output live in §7d″ and use `ppmTally`, which reads the emitter. -/
def circCensus : Circ → Option Census
  | .skip             => some default
  | .X q              => some (rotsCensus (gateRotsSym (.X q)))
  | .CX a b           => some (rotsCensus (gateRotsSym (.CX a b)))
  | .CCX a b c        => some (rotsCensus (gateRotsSym (.CCX a b c)))
  | .H q              => some (rotsCensus (hRotsSym q))
  | .Rz q k           => some (rotsCensus [rzRotSym q k])
  | .ctrl a (.Rz b k) => some (rotsCensus (cpRungSym k a b))
  | .ctrl _ _         => none
  | .prim _ _         => none
  | .measure _ _      => some ⟨0,0,0,0,0,1,0⟩
  | .call _ _ _       => some default
  | .cif _ b          => (circCensus b).map (Census.add ⟨0,0,0,0,0,0,1⟩)
  -- refused, as `toPPMPending` refuses it
  | .cifPar _ _ _ _ _ => none
  | .embed _ b        => circCensus b
  | .ite _ x y        => match circCensus x, circCensus y with
                         | some x', some y' => some (x'.add y')
                         | _, _ => none
  | .seq a b          => match circCensus a, circCensus b with
                         | some a', some b' => some (a'.add b')
                         | _, _ => none
  | .forRange _ _ _ b  => circCensus b
  | .forRangeH _ _ _ b => circCensus b
  | .forRangeDown _ _ b => circCensus b

end FormalRV.QParamPPM
