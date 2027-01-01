import FormalRV.Compile.Passes.Select.SelectSound
import FormalRV.Compile.Passes.Readout.ReadoutPass
import FormalRV.Compile.Passes.SurgeryTemplate
import FormalRV.QParamQEC.OfGExpr
import FormalRV.Core.Symbolic.Canon
import FormalRV.Compile.Admission.RecursiveResourceEnvelope

/-!
# L5 — layout, VQEC → QEC, as inference rules

Design: `docs/design/QPPM_TO_QEC_PASSES.md` §3.3.  OCaml twin:
`compiler/lib/qppm_to_qec/lowering/lower_resolve.ml` and
`compiler/lib/qppm_to_qec/lowering/lower_alloc.ml`.

The judgement `Lays Γ v q Γ'` has three components in `Γ`:

* the symbolic cursors of the syndrome, physical-ancilla and record namespaces;
* the record map, newest first — a source slot bound to the `c` band holding its value, or a
  barrier;
* the merged-block counter.

The rules cover sequence, surgery measurement, frame, conditional frame, Pauli rotation,
runtime guard, parameter branch, ascending and descending loops, calls, and preparations of
source ancilla ports.

**Ports.**  A preparation takes fresh logical-ancilla blocks at the cursor and binds its source
slots to them; a port operand resolves by `plookup`, the same last-writer discipline as records.
After a guard, a parameter branch or a loop, every slot the body may prepare becomes a barrier;
after a call, every slot does, below the callee's own bindings (`anc_env` in the compiler).

**Data flow.**  A read resolves by `lookup`: scan from the newest entry; an entry for the same
slot answers (a barrier refuses); an entry that is not provably a different slot also refuses.
After a guard, a parameter branch or a loop, every slot the body may write becomes a barrier:
reading it later would need a value selected by the run (R1's `maybe_written` and its loop and
branch export escapes).  A loop trip starts from those barriers too: an earlier trip may have
overwritten the slot (R1's `loop_entry`).

**Allocation.**  A measurement takes its bands at the cursors and advances them, so every band
it writes is fresh (`LayoutSoundM.lean` proves it).  The syndrome width is the protocol's
`rounds × parents × checks`, a side condition at every parameter point; the reservation may
exceed it, which is how R1 sizes a symbolically aliased target.  A loop body is laid out once,
at cursors `trip × W` past the loop's, where the pitch `W` bounds one trip at every in-range
parameter point.

**Names.**  Emitted code binds names the source does not have: the one-trip loops of a
parameter branch and the counter of a descending loop.  They are `reserved` (`rv_` names other
than the data base).  Every expression a rule copies from VQEC must be free of them (`srcFree`),
and each binder must not occur in the state the body is laid out from.

**Brackets.**  The parameter-branch rule takes any expression denoting the bracket `[p]`.  The
translation R1 and `QParamQEC.ofGPred` use qualifies (`ofGPred_bracket`, §5).
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Layout

open FormalRV.QParamPPM (CSite CReg)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Compile.RecursiveResourceEnvelope (levels)
open FormalRV.QParam.GateLang (GPred VarEnv ArrEnv)
open FormalRV.Compile.Passes.Select
  (TUnit Quart cczPorts cczRecords VProg VLeaf Operand rvDatabase FusedGate FuseKind Trio
  toffPorts toffRecords toffV)
open FormalRV.Compile.Passes.QecSemantics (surgeryBlock parentBlocks Env)
open FormalRV.Compile.PreparationExecution (arity)

/-! ## §1. Record bindings -/

inductive Entry where
  | bound (s : CSite) (band : Band)
  | barrier (s : CSite)
  /-- A loop's records (R1's `lift_exports`): for every `x` in `[lo, hi)`, slot `s` holds band
  `band`, both expressions in `x`, the trip that wrote them. -/
  | family (s : CSite) (x : String) (lo hi : IdxExpr) (band : Band)
  /-- Bindings of an enclosing frame, evaluated there: in register `r`, each cell
  `(slot, lo, hi)` holds the parity of the absolute records `[lo, hi)`.  No rule makes one; the
  call rule's proof carries the caller's bindings through the callee's layout this way. -/
  | frozen (r : FormalRV.QParamPPM.CReg) (cells : List (Nat × Nat × Nat))
  deriving DecidableEq

def Entry.slot : Entry → CSite
  | .bound s _ => s
  | .barrier s => s
  | .family s _ _ _ _ => s
  | .frozen r _ => ⟨.var "*", r⟩

/-- The read `b` is a constant slot that every value of `a`'s index lies above or below. -/
def sepConst (a b : CSite) : Bool :=
  match FormalRV.Core.Symbolic.Poly.isConst? (FormalRV.Core.Symbolic.norm b.idx) with
  | some k => FormalRV.Core.Symbolic.Poly.le? (FormalRV.Core.Symbolic.norm (.lit (k + 1)))
        (FormalRV.Core.Symbolic.norm a.idx) ||
      FormalRV.Core.Symbolic.Poly.le? (FormalRV.Core.Symbolic.norm (.add a.idx (.lit 1)))
        (FormalRV.Core.Symbolic.norm (.lit k))
  | none => false

/-- A barrier on `a` does not hide the read `b`: different registers, different literal
indices, or a constant read that no value of `a`'s index reaches (`sepConst`).  A barrier
hides every slot its index can denote, at any point. -/
def distinct (a b : CSite) : Bool :=
  (a.reg != b.reg) || (match a.idx, b.idx with
    | .lit x, .lit y => x != y
    | _, _ => false) || sepConst a b

/-- Every register, as barrier slots: a callee may write any record. -/
def callWrites : List CSite := [⟨.var "*", .c⟩, ⟨.var "*", .m⟩]

/-- The source slots a VQEC body may write, given the slots each call may write. -/
def writtenBy (cs : String → List IdxExpr → IdxExpr → List CSite) : VProg → List CSite
  | .leaf (.measure _ d) => [d]
  | .leaf (.readout _ _ d) => [d]
  | .leaf (.fused _ _ _ _ _ _ r₀ r₁ r₂ r₃ r₄ r₅) => [r₀, r₁, r₂, r₃, r₄, r₅]
  | .leaf (.fusedH _ _ h₁ p h₂) => h₁.records ++ p.records ++ h₂.records
  | .leaf (.hadamard _ _ h) => h.records
  | .leaf (.fusedPair _ _ _ p _ r₆ r₇) => p.records ++ [r₆, r₇]
  | .leaf (.ccz _ _ _ us ns) => cczRecords us ns
  | .leaf (.toffoli _ _ _ pre x₁ us ns x₂ post) => toffRecords pre x₁ us ns x₂ post
  | .seq a b => writtenBy cs a ++ writtenBy cs b
  | .guard _ b => writtenBy cs b
  | .ite _ a b => writtenBy cs a ++ writtenBy cs b
  | .forRange _ _ _ b | .forDown _ _ b => writtenBy cs b
  | .call g args δ => cs g args δ
  | _ => []

/-! ## §1b. Port bindings -/

/-- A source ancilla slot bound to the logical-ancilla block its preparation took, or a barrier:
a literal slot hides that slot, any other expression every slot. -/
inductive PEntry where
  | bound (slot : IdxExpr) (patch : IdxExpr)
  | barrier (slot : IdxExpr)
  /-- A port binding of an enclosing frame, evaluated there: source slot `slot` on the
  absolute logical-ancilla block `block`.  Only proofs make one. -/
  | frozen (slot block : Nat)
  /-- A slot a guard or branch body may prepare, in the environment of the guard: it hides
  exactly that slot. -/
  | mask (slot : IdxExpr)
  deriving DecidableEq

def PEntry.slot : PEntry → IdxExpr
  | .bound s _ => s
  | .barrier s => s
  | .frozen s _ => .lit s
  | .mask s => s

/-- Two literal slots that differ. -/
def litDistinct (a b : IdxExpr) : Bool :=
  match a, b with
  | .lit x, .lit y => x != y
  | _, _ => false

/-- The expression normalises to a positive constant. -/
def posConst (e : IdxExpr) : Bool :=
  match FormalRV.Core.Symbolic.Poly.isConst? (FormalRV.Core.Symbolic.norm e) with
  | some k => decide (0 < k)
  | none => false

/-- Two slots that denote one slot at every parameter point: equal normal forms (R1 keys a
port by its folded normal form). -/
def slotEq (a b : IdxExpr) : Bool :=
  a == b || decide (FormalRV.Core.Symbolic.norm a = FormalRV.Core.Symbolic.norm b)

/-- One slot lies above the other as polynomials, at every point. -/
def sepPoly (a b : IdxExpr) : Bool :=
  FormalRV.Core.Symbolic.Poly.le? (FormalRV.Core.Symbolic.norm (.add a (.lit 1)))
    (FormalRV.Core.Symbolic.norm b) ||
    Core.Symbolic.Poly.le? (Core.Symbolic.norm (.add b (.lit 1))) (FormalRV.Core.Symbolic.norm a)

/-- Two slots that differ at every parameter point: different literals, a difference that
normalises to a positive constant (`anc_lookup`'s `disjoint`: `i + 1` against `i`), or one above
the other (`sepPoly`). -/
def pdistinct (a b : IdxExpr) : Bool :=
  litDistinct a b || posConst (.sub a b) || posConst (.sub b a) || sepPoly a b

/-- One slot at every parameter point: the same register and equal normal forms (R1 keys a
record by its folded printed slot, `slot_key`). -/
def siteEq (a b : CSite) : Bool := decide (a.reg = b.reg) && slotEq a.idx b.idx

/-- Two slots that differ at every parameter point: different registers, or indices that
`pdistinct` separates (`6·i` against `6·i + 1`). -/
def sdistinct (a b : CSite) : Bool := (a.reg != b.reg) || pdistinct a.idx b.idx

/-- What holds wherever a sub-program runs: an expression is nonzero (a branch arm's bracket),
or a loop binder lies in its range. -/
inductive Fact where
  | nz (e : IdxExpr)
  | range (v : String) (lo hi : IdxExpr)
  deriving DecidableEq

def Fact.Holds (env : Env) : Fact → Prop
  | .nz e => env.eval e ≠ 0
  | .range v lo hi => env.eval lo ≤ env.eval (.var v) ∧ env.eval (.var v) < env.eval hi

def Fact.freeVars : Fact → List String
  | .nz e => e.freeVars []
  | .range v lo hi => v :: (lo.freeVars [] ++ hi.freeVars [])

/-- The names the facts mention. -/
def factsFV (F : List Fact) : List String := F.flatMap Fact.freeVars

def FactsHold (env : Env) (F : List Fact) : Prop := ∀ f ∈ F, f.Holds env

/-- The instances of a family's index `f` (in `x`) worth trying for a read at `g`: the read's
variables, and the solution of an affine `f` at a constant read.  Any candidate is checked. -/
def famCandidates (x : String) (f g : IdxExpr) : List IdxExpr :=
  (g.freeVars []).map .var ++
    (match FormalRV.Core.Symbolic.Poly.isConst? (FormalRV.Core.Symbolic.norm g),
        FormalRV.Core.Symbolic.Poly.isConst? (FormalRV.Core.Symbolic.norm (f.subst [(x, .lit 0)])),
        Core.Symbolic.Poly.isConst? (FormalRV.Core.Symbolic.norm (f.subst [(x, .lit 1)])) with
     | some c, some b, some b1 =>
         if b ≤ c ∧ b < b1 ∧ (c - b) % (b1 - b) = 0 then [.lit ((c - b) / (b1 - b))] else []
     | _, _, _ => [])

/-- The facts place `e` in `[lo, hi)`: the three are constants in order, `lo ≤ e < hi` holds
as polynomial inequalities at every point, or `e` is a loop binder whose range lies inside. -/
def inRange (F : List Fact) (e lo hi : IdxExpr) : Bool :=
  (match FormalRV.Core.Symbolic.Poly.isConst? (FormalRV.Core.Symbolic.norm e),
      FormalRV.Core.Symbolic.Poly.isConst? (FormalRV.Core.Symbolic.norm lo),
      FormalRV.Core.Symbolic.Poly.isConst? (FormalRV.Core.Symbolic.norm hi) with
   | some c, some l, some h => decide (l ≤ c ∧ c < h)
   | _, _, _ => false) ||
  (Core.Symbolic.Poly.le? (FormalRV.Core.Symbolic.norm lo) (FormalRV.Core.Symbolic.norm e) &&
    FormalRV.Core.Symbolic.Poly.le? (FormalRV.Core.Symbolic.norm (.add e (.lit 1)))
      (FormalRV.Core.Symbolic.norm hi)) ||
  F.any fun f ↦ match f with
    | .range y lo' hi' =>
        decide (FormalRV.Core.Symbolic.norm e = FormalRV.Core.Symbolic.norm (.var y)) &&
          Core.Symbolic.Poly.le? (Core.Symbolic.norm lo) (FormalRV.Core.Symbolic.norm lo') &&
          Core.Symbolic.Poly.le? (FormalRV.Core.Symbolic.norm hi') (FormalRV.Core.Symbolic.norm hi)
    | .nz _ => false

/-- A read at `g` is none of the slots `f` of a family over `x`: `g` does not mention `x`, and
every slot lies above or below it at every point. -/
def famApart (x : String) (f g : IdxExpr) : Bool :=
  !(g.freeVars []).contains x &&
    (FormalRV.Core.Symbolic.Poly.le? (FormalRV.Core.Symbolic.norm (.add g (.lit 1)))
        (FormalRV.Core.Symbolic.norm f) ||
      FormalRV.Core.Symbolic.Poly.le? (FormalRV.Core.Symbolic.norm (.add f (.lit 1)))
        (FormalRV.Core.Symbolic.norm g))

/-- Last-writer resolution of a record, under the facts `F`.  A binding is passed when its slot
differs from the read's; a barrier only when `distinct` separates them; a family of another
register always, and of the read's register by answering, when the read is one of its slots
`f(e)` for an `e` the facts place in its range, or when `famApart` shows it is none of them. -/
def lookup (F : List Fact) (s : CSite) : List Entry → Option Band
  | [] => none
  | .bound s' band :: rest =>
      if siteEq s' s then some band else if sdistinct s' s then lookup F s rest else none
  | .barrier s' :: rest => if distinct s' s then lookup F s rest else none
  | .family s' x lo hi band :: rest =>
      if s'.reg != s.reg then lookup F s rest else
      match (famCandidates x s'.idx s.idx).find? (fun e ↦
          decide (Core.Symbolic.norm (s'.idx.subst [(x, e)]) = FormalRV.Core.Symbolic.norm s.idx) &&
            inRange F e lo hi) with
      | some e => some ⟨band.lo.subst [(x, e)], band.hi.subst [(x, e)]⟩
      | none => if famApart x s'.idx s.idx then lookup F s rest else none
  | .frozen _ _ :: _ => none

/-- Last-writer resolution of a port.  A binding is passed when its slot differs from the
operand's; a barrier only when both are different literals, since a symbolic barrier hides
every slot. -/
def plookup (e : IdxExpr) : List PEntry → Option IdxExpr
  | [] => none
  | .bound s patch :: rest =>
      if slotEq s e then some patch else if pdistinct s e then plookup e rest else none
  | .barrier s :: rest => if litDistinct s e then plookup e rest else none
  | .frozen _ _ :: _ => none
  | .mask s :: rest => if pdistinct s e then plookup e rest else none

/-- The `i`-th slot of a port at `slot`, as R1 folds it. -/
def portSlot (slot : IdxExpr) (i : Nat) : IdxExpr :=
  match slot with
  | .lit n => .lit (n + i)
  | s => if i = 0 then s else .add s (.lit i)

/-- The ancilla slots a VQEC body may prepare, a call's from `pcs`; a non-literal slot
stands for every slot. -/
def pwrittenBy (pcs : String → List IdxExpr → IdxExpr → List IdxExpr) : VProg → List IdxExpr
  | .leaf (.prepare sp slot) => (List.range (arity sp)).map (portSlot slot)
  | .leaf (.readout slot _ _) => [slot]
  | .leaf (.fused _ _ _ a₀ a₁ a₂ _ _ _ _ _ _) => [a₀, a₁, a₂]
  | .leaf (.fusedH _ _ h₁ p h₂) => h₁.ports ++ p.ports ++ h₂.ports
  | .leaf (.hadamard _ _ h) => h.ports
  | .leaf (.fusedPair _ _ _ p a₃ _ _) => p.ports ++ [a₃]
  | .leaf (.ccz _ _ _ us ns) => cczPorts us ns
  | .leaf (.toffoli _ _ _ pre x₁ us ns x₂ post) => toffPorts pre x₁ us ns x₂ post
  | .seq a b | .ite _ a b => pwrittenBy pcs a ++ pwrittenBy pcs b
  | .guard _ b | .forRange _ _ _ b | .forDown _ _ b => pwrittenBy pcs b
  | .call g args δ => pcs g args δ
  | _ => []

/-! ## §2. Names -/

/-- Names emitted code binds and the source does not: branch trips, descending counters,
hidden call bases.  The data base `rv_database` is not one: both sides bind it. -/
def reserved (x : String) : Bool := x.startsWith "rv_" && x != rvDatabase

/-- A source expression: it mentions no reserved name. -/
def srcFree (e : IdxExpr) : Bool := (e.freeVars []).all fun x ↦ !reserved x

/-- What a guard or branch body may prepare, as port entries in the guard's environment: a mask
over each slot a preparation takes at a source slot; a barrier over each slot a loop or call
may prepare, since a loop's slots name its binder and a call's its callee. -/
def pmasksBy (pcs : String → List IdxExpr → IdxExpr → List IdxExpr) : VProg → List PEntry
  | .leaf (.prepare sp slot) => (List.range (arity sp)).map fun i ↦
      if srcFree slot then .mask (portSlot slot i) else .barrier (portSlot slot i)
  | .leaf (.readout slot _ _) => [if srcFree slot then .mask slot else .barrier slot]
  | .leaf (.fused _ _ _ a₀ a₁ a₂ _ _ _ _ _ _) =>
      [a₀, a₁, a₂].map fun a ↦ if srcFree a then .mask a else .barrier a
  | .leaf (.fusedH _ _ h₁ p h₂) =>
      (h₁.ports ++ p.ports ++ h₂.ports).map fun a ↦ if srcFree a then .mask a else .barrier a
  | .leaf (.hadamard _ _ h) =>
      h.ports.map fun a ↦ if srcFree a then .mask a else .barrier a
  | .leaf (.fusedPair _ _ _ p a₃ _ _) =>
      (p.ports ++ [a₃]).map fun a ↦ if srcFree a then .mask a else .barrier a
  | .leaf (.ccz _ _ _ us ns) =>
      (cczPorts us ns).map fun a ↦ if srcFree a then .mask a else .barrier a
  | .leaf (.toffoli _ _ _ pre x₁ us ns x₂ post) =>
      (toffPorts pre x₁ us ns x₂ post).map fun a ↦ if srcFree a then .mask a else .barrier a
  | .seq a b | .ite _ a b => pmasksBy pcs a ++ pmasksBy pcs b
  | .guard _ b => pmasksBy pcs b
  | .forRange _ _ _ b | .forDown _ _ b => (pwrittenBy pcs b).map .barrier
  | .call g args δ => (pcs g args δ).map .barrier
  | _ => []

def targetFree (t : LTarget) : Bool := t.all fun f ↦ srcFree f.patch && srcFree f.logical

/-! ## §3. The layout state -/

structure Cursors where
  syn : IdxExpr
  phys : IdxExpr
  /-- The next logical-ancilla block. -/
  logical : IdxExpr
  records : IdxExpr
  deriving DecidableEq

structure LState where
  cur : Cursors
  recs : List Entry
  ports : List PEntry
  blk : Nat
  /-- The source registers the program keeps in the source record register: every write of one
  is followed by a store, and a read may name its cell.  No rule changes it. -/
  mirror : List FormalRV.QParamPPM.CReg
  deriving DecidableEq

/-- The cursors a program body, or a gadget body in its own frame, starts from. -/
def zeroCursors : Cursors := ⟨.lit 0, .lit 0, .lit 0, .lit 0⟩

def Cursors.freeVars (c : Cursors) : List String :=
  c.syn.freeVars [] ++ c.phys.freeVars [] ++ c.logical.freeVars [] ++ c.records.freeVars []

/-- The names a binding's meaning depends on; a barrier's meaning depends on none. -/
def Entry.freeVars : Entry → List String
  | .bound s band => s.idx.freeVars [] ++ band.lo.freeVars [] ++ band.hi.freeVars []
  | .barrier _ => []
  | .family s x lo hi band => lo.freeVars [] ++ hi.freeVars [] ++
      (s.idx.freeVars [] ++ band.lo.freeVars [] ++ band.hi.freeVars []).filter (· != x)
  | .frozen _ _ => []

def PEntry.freeVars : PEntry → List String
  | .bound s patch => s.freeVars [] ++ patch.freeVars []
  | .barrier _ => []
  | .frozen _ _ => []
  | .mask s => s.freeVars []

def LState.freeVars (Γ : LState) : List String :=
  Γ.cur.freeVars ++ Γ.recs.flatMap Entry.freeVars ++ Γ.ports.flatMap PEntry.freeVars

/-- The data operands of a request, all in family `fam`; `none` if one names a port. -/
def dataTarget (fam : String) : List Operand → Option LTarget
  | [] => some []
  | .data f :: ops => if f.lfam = fam then (dataTarget fam ops).map (f :: ·) else none
  | .port _ _ :: _ => none

/-- The operands of a request as a target: a data operand must be in family `fam`; a port
operand resolves to the logical-ancilla block its slot's latest preparation took. -/
def portTarget (fam : String) (ports : List PEntry) : List Operand → Option LTarget
  | [] => some []
  | .data f :: ops => if f.lfam = fam then (portTarget fam ports ops).map (f :: ·) else none
  | .port e kind :: ops =>
      match plookup e ports with
      | some patch => (portTarget fam ports ops).map
        (⟨"LogicalAncilla", patch, .lit 0, kind, 0⟩ :: ·)
      | none => none

/-- The source expressions of a request: data factors and port slots. -/
def opsFree : List Operand → Bool
  | [] => true
  | .data f :: ops => srcFree f.patch && srcFree f.logical && opsFree ops
  | .port e _ :: ops => srcFree e && opsFree ops

/-- A code's protocol parameters: rounds per surgery (`d`), and the merged-type name by arity. -/
structure Protocol where
  rounds : Nat
  mergedType : Nat → String
  /-- The source registers the printed program keeps in the source record register (R1's
  `store_regs`).  A validation parameter: the target register starts as the source's records,
  so every choice is sound, and only the right one converts to the printed program. -/
  mirror : List FormalRV.QParamPPM.CReg := []
  /-- The width of the destructive readout of a port of each kind: the support of the code's
  logical-0 representative when it is uniform and positive, `none` otherwise. -/
  readout : FormalRV.PPM.Prog.PKind → Option Nat := fun _ ↦ none
  /-- The fusions the validated program applies (`fuse-cx`, `fuse-cz`, `fuse-hcxh`, docs §8.11);
  none by default.  A validation parameter, like `mirror`: every choice is sound. -/
  fuse : FuseKind → Bool := fun _ ↦ false
  /-- Whether the readout pass runs over the kinds `readout` reads out (`dead-port-read`, docs
  §8.10); the fused gates read their ancilla out with `readout`'s width either way. -/
  deadRead : Bool := true

/-- The optional front passes of a validation: the readout pass over the kinds `readout` reads
out (docs §8.10), and the fusions `fuse` selects (docs §8.11). -/
structure FrontOpts where
  readout : FormalRV.PPM.Prog.PKind → Bool
  fuse : FuseKind → Bool

/-- The front passes of a protocol: the kinds the code reads out destructively, and its
fusions. -/
def Protocol.eligible (π : Protocol) : FrontOpts :=
  ⟨fun kind ↦ π.deadRead && (π.readout kind).isSome, π.fuse⟩

/-- The bands of one surgery template at the cursors: helper, checks, outcomes, syndrome and
parent-extraction ancillas.  `width` is the parent syndrome width. -/
def Cursors.helper (c : Cursors) : Band := ⟨c.phys, .add c.phys (.lit 1)⟩
def Cursors.checks (c : Cursors) (π : Protocol) : Band :=
  ⟨.add c.phys (.lit 1), .add (.add c.phys (.lit 1)) (.lit (2 * π.rounds))⟩
def Cursors.outcome (c : Cursors) (π : Protocol) : Band :=
  ⟨c.records, .add c.records (.lit (2 * π.rounds))⟩
def Cursors.syndrome (c : Cursors) (width : IdxExpr) : Band := ⟨c.syn, .add c.syn width⟩
def Cursors.parent (c : Cursors) (π : Protocol) (width : IdxExpr) : Band :=
  ⟨(c.checks π).hi, .add (c.checks π).hi width⟩

/-- The merged block of one template instance. -/
def Cursors.merged (c : Cursors) (π : Protocol) (target : LTarget) (blk : Nat) : MergedBlock :=
  { mty := π.mergedType target.length, mname := "LogicDataMerged" ++ toString blk
    manc := c.helper, mcheckAnc := c.checks π, mout := c.outcome π, mcommuting := true }

/-- The cursors after a template reserving `reserve` syndrome bits and parent ancillas. -/
def Cursors.advance (c : Cursors) (π : Protocol) (reserve : IdxExpr) : Cursors :=
  { syn := .add c.syn reserve
    phys := .add (.add (.add c.phys (.lit 1)) (.lit (2 * π.rounds))) reserve
    logical := c.logical
    records := .add c.records (.lit (2 * π.rounds)) }

/-- The band whose parity is the measurement's source outcome: the final check pair. -/
def Cursors.selector (c : Cursors) (π : Protocol) : Band :=
  ⟨.sub (c.outcome π).hi (.lit 2), (c.outcome π).hi⟩

/-- The cursors `n` pitches past `c`. -/
def Cursors.shift (c : Cursors) (n : IdxExpr) (W : Cursors) : Cursors :=
  { syn := .add c.syn (.mul n W.syn), phys := .add c.phys (.mul n W.phys)
    logical := .add c.logical (.mul n W.logical), records := .add c.records (.mul n W.records) }

/-- At a parameter point, the cursors `stop` lie within one pitch `W` of `start`. -/
def Cursors.Within (env : Env) (start stop W : Cursors) : Prop :=
  env.eval stop.syn ≤ env.eval start.syn + env.eval W.syn ∧
    env.eval stop.phys ≤ env.eval start.phys + env.eval W.phys ∧
    env.eval stop.logical ≤ env.eval start.logical + env.eval W.logical ∧
    env.eval stop.records ≤ env.eval start.records + env.eval W.records

/-! ## §4. Calls -/

/-- A self-recursive gadget's resource recurrence (`Recursive_contract`): the formal the
recursion descends on, the number of self-calls a level makes, and the cursors one level
advances with its self-calls reserving nothing; and the ancilla slots a self-call bars
(`pbar`), a literal barring that slot and any other expression every slot. -/
structure RecInfo where
  rank : String
  children : Nat
  perLevel : Cursors
  pbar : List IdxExpr
  deriving DecidableEq

/-- The solved recurrence: every level's cursors, times the levels (`solve_report`). -/
def RecInfo.solved (ri : RecInfo) : Cursors :=
  ⟨.mul (levels ri.children ri.rank) ri.perLevel.syn,
    .mul (levels ri.children ri.rank) ri.perLevel.phys,
    .mul (levels ri.children ri.rank) ri.perLevel.logical,
    .mul (levels ri.children ri.rank) ri.perLevel.records⟩

/-- A self-call's reservation: `[r ≠ 0] · w` (`Resource_frame.call` with a self rank).  At rank
zero the call cannot run. -/
def selfReserve (r : String) (w : IdxExpr) : IdxExpr :=
  .mul (.sub (.lit 1) (.sub (.lit 1) (.sub (.var r) (.lit 0)))) w

/-- What a caller knows of a laid-out gadget: its source formals, the state its body ends in
(laid out from zero cursors with no bindings), and its rank: `rank + depth`, with `depth` an
expression in the formals, bounds the calls a run of the gadget nests.  A self-recursive
gadget also records its recurrence. -/
structure GSum where
  params : List String
  finish : LState
  rank : Nat
  depth : IdxExpr
  recur : Option RecInfo
  deriving DecidableEq

/-- The hidden formals every gadget takes after its source formals. -/
def baseNames : List String :=
  [rvDatabase, "rv_ancillabase", "rv_logicalancillabase", "rv_synbase", "rv_recbase"]

/-- A call's actual arguments: the source arguments, the data base, the four resource cursors,
the data and logical-ancilla families (`Call_summary.instantiate`). -/
def callActuals (fam : String) (args : List IdxExpr) (δ : IdxExpr) (c : Cursors) : List IdxExpr :=
  args ++ [δ, c.phys, c.logical, c.syn, c.records, .var fam, .var "LogicalAncilla"]

/-- The substitution a call site applies to the callee's summary. -/
def callSubst (params : List String) (args : List IdxExpr) (δ : IdxExpr) :
    List (String × IdxExpr) :=
  params.zip args ++ [(rvDatabase, δ)]

/-- A gadget's rank ceiling in its own frame. -/
def GSum.ceiling (sg : GSum) : IdxExpr := .add (.lit sg.rank) sg.depth

/-- A call's rank, in the caller's terms. -/
def GSum.callRank (sg : GSum) (args : List IdxExpr) (δ : IdxExpr) : IdxExpr :=
  sg.ceiling.subst (callSubst sg.params args δ)

def Cursors.inst (σ : List (String × IdxExpr)) (c : Cursors) : Cursors :=
  ⟨c.syn.subst σ, c.phys.subst σ, c.logical.subst σ, c.records.subst σ⟩

def Cursors.plus (c d : Cursors) : Cursors :=
  ⟨.add c.syn d.syn, .add c.phys d.phys, .add c.logical d.logical, .add c.records d.records⟩

/-- A callee binding in the caller's terms: its slot and band instantiated, the band shifted by
the caller's record cursor.  A barrier's meaning names no variable, so it is kept. -/
def Entry.inst (σ : List (String × IdxExpr)) (cr : IdxExpr) : Entry → Entry
  | .bound s b => .bound ⟨s.idx.subst σ, s.reg⟩ ⟨.add cr (b.lo.subst σ), .add cr (b.hi.subst σ)⟩
  | .barrier s => .barrier s
  | .family s x lo hi b =>
      if σ.any (fun p ↦ p.1 == x || (p.2.freeVars []).contains x) || (cr.freeVars []).contains x
      then .barrier s
      else .family ⟨s.idx.subst σ, s.reg⟩ x (lo.subst σ) (hi.subst σ)
        ⟨.add cr (b.lo.subst σ), .add cr (b.hi.subst σ)⟩
  | .frozen r cells => .frozen r cells

/-- A callee port binding in the caller's terms: its slot instantiated, its block shifted by
the caller's logical-ancilla cursor.  A barrier is kept, so it hides what it hid. -/
def PEntry.inst (σ : List (String × IdxExpr)) (lab : IdxExpr) : PEntry → PEntry
  | .bound s p => .bound (s.subst σ) (.add lab (p.subst σ))
  | .barrier s => .barrier s
  | .frozen s b => .frozen s b
  | .mask s => .mask (s.subst σ)

/-- The state after a call of a gadget summarised by `sg`. -/
def LState.afterCall (Γ : LState) (sg : GSum) (args : List IdxExpr) (δ : IdxExpr) : LState :=
  { cur := Γ.cur.plus (sg.finish.cur.inst (callSubst sg.params args δ))
    recs := sg.finish.recs.map (Entry.inst (callSubst sg.params args δ) Γ.cur.records) ++ Γ.recs
    ports := sg.finish.ports.map (PEntry.inst (callSubst sg.params args δ) Γ.cur.logical) ++
      Γ.ports
    blk := Γ.blk
    mirror := Γ.mirror }

/-- Two cursor tuples that evaluate alike. -/
def Cursors.EvalEq (env : Env) (c d : Cursors) : Prop :=
  env.eval c.syn = env.eval d.syn ∧ env.eval c.phys = env.eval d.phys ∧
    env.eval c.logical = env.eval d.logical ∧ env.eval c.records = env.eval d.records

/-- A self-call's reservations at the actuals: the solved recurrence, guarded by the rank. -/
def RecInfo.reservation (ri : RecInfo) (σ : List (String × IdxExpr)) : Cursors :=
  ⟨selfReserve ri.rank (ri.solved.syn.subst σ), selfReserve ri.rank (ri.solved.phys.subst σ),
    selfReserve ri.rank (ri.solved.logical.subst σ),
    selfReserve ri.rank (ri.solved.records.subst σ)⟩

/-- The state after a self-call inside the recursive gadget's own body: the cursors past the
solved recurrence at the actuals, reserved only at nonzero rank; every record slot a barrier
(`recursive_stub`), and the recurrence's port barriers. -/
def LState.afterSelfCall (Γ : LState) (sg : GSum) (ri : RecInfo) (args : List IdxExpr)
    (δ : IdxExpr) : LState :=
  { cur := Γ.cur.plus (ri.reservation (callSubst sg.params args δ))
    recs := callWrites.map .barrier ++ Γ.recs
    ports := ri.pbar.map .barrier ++ Γ.ports
    blk := Γ.blk
    mirror := Γ.mirror }

/-- The port barriers `pbar` cover every slot the port entries `ports` may hide, at any actuals:
some barrier is symbolic, or the entry's slot is a literal barred there. -/
def pbarOK (pbar : List IdxExpr) (ports : List PEntry) : Bool :=
  ports.all fun e ↦ pbar.any (fun w ↦ !(w matches .lit _)) ||
    match e.slot with
    | .lit n => pbar.contains (.lit n)
    | _ => false

/-- A site covering every slot a callee entry, instantiated at a call, may hide: a binding's
slot, a barrier's site, and a family's whole register. -/
def Entry.coverSite (σ : List (String × IdxExpr)) : Entry → CSite
  | .bound s _ => ⟨s.idx.subst σ, s.reg⟩
  | .barrier s => s
  | .family s _ _ _ _ => ⟨.var "*", s.reg⟩
  | .frozen r _ => ⟨.var "*", r⟩

/-- The source slots a call of `g` may write, in the caller's terms: sites covering the callee's
final bindings; every slot for a recursive or unsummarised callee. -/
def callSlots (sums : String → Option GSum) (g : String) (args : List IdxExpr) (δ : IdxExpr) :
    List CSite :=
  match sums g with
  | some sg =>
      if sg.recur.isSome then callWrites
      else sg.finish.recs.map (Entry.coverSite (callSubst sg.params args δ))
  | none => callWrites

/-- The source slots a VQEC body may write. -/
abbrev written (sums : String → Option GSum) (b : VProg) : List CSite :=
  writtenBy (callSlots sums) b

/-- The source ancilla slot a callee's port entry may hide, in the caller's terms. -/
def PEntry.pcover (σ : List (String × IdxExpr)) : PEntry → IdxExpr
  | .bound s _ => s.subst σ
  | .barrier s => s
  | .frozen s _ => .lit s
  | .mask s => s.subst σ

/-- The source ancilla slots a call of `g` may prepare, in the caller's terms: slots covering
the callee's final port bindings; a recursive callee's self-call barriers where they cover its
final bindings; every slot otherwise. -/
def pcallSlots (sums : String → Option GSum) (g : String) (args : List IdxExpr) (δ : IdxExpr) :
    List IdxExpr :=
  match sums g with
  | some sg =>
      match sg.recur with
      | some ri => if pbarOK ri.pbar sg.finish.ports then ri.pbar else [.var "*"]
      | none => sg.finish.ports.map (PEntry.pcover (callSubst sg.params args δ))
  | none => [.var "*"]

/-- The source ancilla slots a VQEC body may prepare. -/
abbrev pwritten (sums : String → Option GSum) (b : VProg) : List IdxExpr :=
  pwrittenBy (pcallSlots sums) b

/-- What a guard or branch body may prepare, as port entries. -/
abbrev pmasks (sums : String → Option GSum) (b : VProg) : List PEntry :=
  pmasksBy (pcallSlots sums) b

/-- Where a loop trip over body `b` starts: `off` pitches past the loop's cursors, with every
slot the body may write a barrier. -/
def LState.trip (sums : String → Option GSum) (Γ : LState) (b : VProg) (off : IdxExpr)
    (W : Cursors) : LState :=
  { cur := Γ.cur.shift off W, recs := (written sums b).map .barrier ++ Γ.recs
    ports := (pwritten sums b).map .barrier ++ Γ.ports, blk := Γ.blk, mirror := Γ.mirror }

/-- After a loop of `n` trips at pitch `W`. -/
def LState.afterLoop (sums : String → Option GSum) (Γ : LState) (b : VProg) (n : IdxExpr)
    (W : Cursors) (blk : Nat) : LState :=
  { cur := Γ.cur.shift n W, recs := (written sums b).map .barrier ++ Γ.recs
    ports := (pwritten sums b).map .barrier ++ Γ.ports, blk := blk, mirror := Γ.mirror }

/-- A record a loop exports: the slot trip `x` wrote and that trip's band, in `x`. -/
structure Export where
  site : CSite
  x : String
  band : Band
  deriving DecidableEq

def Export.entry (e : Export) (lo hi : IdxExpr) : Entry := .family e.site e.x lo hi e.band

/-- The exports of a loop over `v`, during its trips: the trips before the current one. -/
abbrev famTrip (ex : List Export) (lo : IdxExpr) (v : String) : List Entry :=
  ex.map (·.entry lo (.var v))

/-- A trip's entry state with the records of the trips before it: `X`, newest. -/
def LState.tripX (sums : String → Option GSum) (Γ : LState) (b : VProg) (off : IdxExpr)
    (W : Cursors) (X : List Entry) : LState :=
  { Γ.trip sums b off W with recs := X ++ (Γ.trip sums b off W).recs }

/-- After a loop, with the families `X` it exports. -/
def LState.afterLoopX (sums : String → Option GSum) (Γ : LState) (b : VProg) (n : IdxExpr)
    (W : Cursors) (blk : Nat) (X : List Entry) : LState :=
  { Γ.afterLoop sums b n W blk with recs := X ++ (Γ.afterLoop sums b n W blk).recs }

/-- A binding a loop's last trip made, read after the loop: the trip's name `x` at its value
`a` there (R1's `lift_exports` final iteration).  A family whose binder is `x` or occurs in `a`
becomes a barrier over its slot. -/
def Entry.last (x : String) (a : IdxExpr) : Entry → Entry
  | .bound s b => .bound ⟨s.idx.subst [(x, a)], s.reg⟩ ⟨b.lo.subst [(x, a)], b.hi.subst [(x, a)]⟩
  | .barrier s => .barrier s
  | .family s y lo hi b =>
      if y == x || (a.freeVars []).contains y then .barrier s
      else .family ⟨s.idx.subst [(x, a)], s.reg⟩ y (lo.subst [(x, a)]) (hi.subst [(x, a)])
        ⟨b.lo.subst [(x, a)], b.hi.subst [(x, a)]⟩
  | .frozen r cells => .frozen r cells

/-- The bindings a trip laid out from `start` to `stop` added. -/
def tripAdds (start stop : LState) : List Entry :=
  stop.recs.take (stop.recs.length - start.recs.length)

/-- The last trip's bindings, read after the loop with `x` at `a`. -/
def lastOf (x : String) (a : IdxExpr) (start stop : LState) : List Entry :=
  (tripAdds start stop).map (Entry.last x a)

/-- The last trip's bindings when `last` claims one. -/
def lastIf (last : Bool) (x : String) (a : IdxExpr) (start stop : LState) : List Entry :=
  if last then lastOf x a start stop else []

/-- A loop over `[lo, hi)` runs at least once at every point: `lo + 1 ≤ hi` as polynomials. -/
def atLeastOnce (lo hi : IdxExpr) : Bool :=
  Core.Symbolic.Poly.le? (Core.Symbolic.norm (.add lo (.lit 1))) (FormalRV.Core.Symbolic.norm hi)

/-- A loop over `v` may export `e`, laid out from `start` to `stop`: its binder is a fresh
reserved name; its slot increases strictly with the trip, so trips write different slots; the
trip ends with `e`'s slot at `v` bound to `e`'s band at `v`; every entry the trip added in that
register binds that same slot; and the family's slot at `v` is, up to normal form, a slot the
body writes, whose barrier covers the family. -/
def exportOK (sums : String → Option GSum) (b : VProg) (v : String) (start stop : LState)
    (e : Export) : Bool :=
  let atv (i : IdxExpr) : IdxExpr := i.subst [(e.x, .var v)]
  reserved e.x && e.x != v &&
    !(e.site.idx.freeVars []).contains v && !(e.band.lo.freeVars []).contains v &&
    !(e.band.hi.freeVars []).contains v &&
    posConst (.sub (e.site.idx.subst [(e.x, .add (.var e.x) (.lit 1))]) e.site.idx) &&
    (match lookup [] ⟨atv e.site.idx, e.site.reg⟩ stop.recs with
     | some band => decide (FormalRV.Core.Symbolic.norm (atv e.band.lo) =
       FormalRV.Core.Symbolic.norm band.lo) &&
         decide (FormalRV.Core.Symbolic.norm (atv e.band.hi) = FormalRV.Core.Symbolic.norm band.hi)
     | none => false) &&
    (stop.recs.take (stop.recs.length - start.recs.length)).all (fun en ↦
      en.slot.reg != e.site.reg || match en with
        | .bound s _ => decide (FormalRV.Core.Symbolic.norm s.idx =
          FormalRV.Core.Symbolic.norm (atv e.site.idx))
        | _ => false) &&
    (written sums b).any (fun w ↦ w.reg == e.site.reg &&
      decide (FormalRV.Core.Symbolic.norm w.idx = FormalRV.Core.Symbolic.norm (atv e.site.idx)))

/-! ## §4a. Rotations -/

/-- A rotation's statement at the cursors: its ancilla and record reservations are offset by
the physical-ancilla and record cursors.  The commuting flag is
R1's certificate annotation for pairwise-commuting factors; the ideal semantics does not read
it. -/
def Cursors.rotSpec (c : Cursors) (π : Protocol) (ng : Bool) (target : LTarget)
    (exp magic al ah cl ch : IdxExpr) : PpmRotSpec :=
  { rneg := ng, rcommuting := true, raxis := target, rexp := exp, rmagic := magic
    ranc := ⟨.add c.phys al, .add c.phys ah⟩, rbits := ⟨.add c.records cl, .add c.records ch⟩
    rrounds := .lit π.rounds }

/-- After a rotation: the physical-ancilla and record cursors past its reservations. -/
def LState.afterRot (Γ : LState) (ah ch : IdxExpr) : LState :=
  { Γ with cur := { Γ.cur with phys := .add Γ.cur.phys ah, records := .add Γ.cur.records ch } }

/-! ## §4b. Preparations -/

/-- The blocks a preparation of species `sp` takes at the cursors. -/
def Cursors.prepBand (c : Cursors) (sp : FormalRV.QParamPPM.MagicSpecies) : Band :=
  ⟨c.logical, .add c.logical (.lit (arity sp))⟩

/-- The delivery statement of a species. -/
def prepStmt (sp : FormalRV.QParamPPM.MagicSpecies) (band : Band) : Stmt :=
  match sp with
  | .tState => .magic .tState (.lit 1) (some band)
  | .cczState => .magic .cczState (.lit 1) (some band)
  | .yState => .prepState .yPlus band

/-- After a preparation: the cursor past its blocks, and its slots bound to them. -/
def LState.afterPrep (Γ : LState) (sp : FormalRV.QParamPPM.MagicSpecies) (slot : IdxExpr) :
    LState :=
  { Γ with cur := { Γ.cur with logical := .add Γ.cur.logical (.lit (arity sp)) }
           ports := (List.range (arity sp)).map (fun i ↦
             .bound (portSlot slot i) (.add Γ.cur.logical (.lit i))) ++ Γ.ports }

/-! ## §4b'. The destructive readout (docs §8.10) -/

/-- The readout template: the transversal readout of one port factor into `band`, then its
decode. -/
def readoutBlock (f : LFactor) (band : Band) : Prog :=
  .seq (.stmt (.measLogical f band)) (.stmt (.decode (.lit 1) (some (.cRec, band))))

/-- The record band of a readout of width `w` at the cursors. -/
def Cursors.readoutBand (c : Cursors) (w : Nat) : Band := ⟨c.records, .add c.records (.lit w)⟩

/-- After a readout: the record cursor past its band, the slot bound to the band, and the port
hidden (its block is destroyed). -/
def LState.afterReadout (Γ : LState) (dst : CSite) (slot : IdxExpr) (w : Nat) : LState :=
  { cur := { Γ.cur with records := .add Γ.cur.records (.lit w) }
    recs := .bound dst (Γ.cur.readoutBand w) :: Γ.recs
    ports := .mask slot :: Γ.ports, blk := Γ.blk, mirror := Γ.mirror }

/-! ## §4b''. The fused gates (docs §8.11) -/

/-- The factor `kind` of the fused gate's ancilla, the logical-ancilla block at `blk`. -/
def ancillaFactor (blk : IdxExpr) (kind : FormalRV.PPM.Prog.PKind) : LFactor :=
  ⟨"LogicalAncilla", blk, .lit 0, kind, 0⟩

/-- The cursors inside a fused block: after its ancilla block, after the first surgery, after
the second, after the readout. -/
def Cursors.fused₁ (c : Cursors) : Cursors := { c with logical := .add c.logical (.lit 1) }
def Cursors.fused₂ (c : Cursors) (π : Protocol) (reserve₁ : IdxExpr) : Cursors :=
  c.fused₁.advance π reserve₁
def Cursors.fused₃ (c : Cursors) (π : Protocol) (reserve₁ reserve₂ : IdxExpr) : Cursors :=
  (c.fused₂ π reserve₁).advance π reserve₂
def Cursors.fused₄ (c : Cursors) (π : Protocol) (reserve₁ reserve₂ : IdxExpr) (w : Nat) :
    Cursors :=
  { c.fused₃ π reserve₁ reserve₂ with
    records := .add (c.fused₃ π reserve₁ reserve₂).records (.lit w) }

/-- **The lattice-surgery gate** of a fused pattern at the cursors (R1's `lower_fused`): `|+⟩`
on a fresh logical-ancilla block `x`; the surgery of `Z_c Z_x`; the surgery of `X_x` and the
targets `ts` (one, or two for `fuse-cx-pair`); the readout of `Z_x`; the frames `Z_c` on the
second surgery's outcome, `ts` on the first's and on the readout's.  `width₁ width₂` are the parent
syndrome widths, `reserve₁ reserve₂` their reserves, `w` the readout width. -/
def fusedBlock (π : Protocol) (c : LFactor) (ts : LTarget) (cur : Cursors) (blk : Nat)
    (width₁ reserve₁ width₂ reserve₂ : IdxExpr) (w : Nat) : Prog :=
  let x : Band := ⟨cur.logical, .add cur.logical (.lit 1)⟩
  let c₁ := cur.fused₁
  let c₂ := cur.fused₂ π reserve₁
  let c₃ := cur.fused₃ π reserve₁ reserve₂
  let t₁ : LTarget := [c, ancillaFactor cur.logical .z]
  let t₂ : LTarget := ancillaFactor cur.logical .x :: ts
  .seq (.seq (.seq (.seq (.stmt (.alloc .logical x)) (.stmt (.prepState .plus x)))
    (.seq (surgeryBlock t₁ (c₁.merged π t₁ blk) (.lit π.rounds) (c₁.syndrome width₁)
        (c₁.parent π width₁))
      (surgeryBlock t₂ (c₂.merged π t₂ (blk + 1)) (.lit π.rounds) (c₂.syndrome width₂)
        (c₂.parent π width₂))))
    (readoutBlock (ancillaFactor cur.logical .z) (c₃.readoutBand w)))
    (.seq (.seq (.stmt (.condFrame [.bits .cRec (c₂.selector π) 0] [c]))
      (.stmt (.condFrame [.bits .cRec (c₁.selector π) 0] ts)))
      (.stmt (.condFrame [.bits .cRec (c₃.readoutBand w) 0] ts)))

/-- After a fused gate: the cursors past its block, barriers over the pattern's six record slots
and masks over its three ports, which the gate does not produce. -/
def LState.afterFused (Γ : LState) (π : Protocol) (reserve₁ reserve₂ : IdxExpr) (w : Nat)
    (ports : List IdxExpr) (records : List CSite) : LState :=
  { cur := Γ.cur.fused₄ π reserve₁ reserve₂ w
    recs := records.map .barrier ++ Γ.recs
    ports := ports.map .mask ++ Γ.ports
    blk := Γ.blk + 2
    mirror := Γ.mirror }

/-- The cursors inside the `H` gadget: after the second surgery, after the third, and after the
readout (the first surgery starts at `fused₁`, past the ancilla block). -/
def Cursors.had₂ (c : Cursors) (π : Protocol) (reserve₁ : IdxExpr) : Cursors :=
  c.fused₁.advance π reserve₁
def Cursors.had₃ (c : Cursors) (π : Protocol) (reserve₁ reserve₂ : IdxExpr) : Cursors :=
  (c.had₂ π reserve₁).advance π reserve₂
def Cursors.had₄ (c : Cursors) (π : Protocol) (reserve₁ reserve₂ reserve₃ : IdxExpr) : Cursors :=
  (c.had₃ π reserve₁ reserve₂).advance π reserve₃
def Cursors.had₅ (c : Cursors) (π : Protocol) (reserve₁ reserve₂ reserve₃ : IdxExpr) (w : Nat) :
    Cursors :=
  { c.had₄ π reserve₁ reserve₂ reserve₃ with
    records := .add (c.had₄ π reserve₁ reserve₂ reserve₃).records (.lit w) }

/-- **The `H` gadget** on the qubit of the `Z` factor `q` at the cursors (R1's `lower_h`, its
parity corrections written as two frames each): `|+⟩` on a fresh logical-ancilla block `x`; the
surgeries of `X_q Z_x` (outcome `m₁`) and `Z_q` (`m₂`); the frame `X_q^m₂`; the surgery of
`X_x X_q` (`m₃`); the readout of `Z_x` (`m₄`); the frames `X_q^m₁`, `X_q^m₄`, `Z_q^m₂`, `Z_q^m₃`. -/
def hadBlock (π : Protocol) (q : LFactor) (cur : Cursors) (blk : Nat)
    (width₁ reserve₁ width₂ reserve₂ width₃ reserve₃ : IdxExpr) (w : Nat) : Prog :=
  let x : Band := ⟨cur.logical, .add cur.logical (.lit 1)⟩
  let c₁ := cur.fused₁
  let c₂ := cur.had₂ π reserve₁
  let c₃ := cur.had₃ π reserve₁ reserve₂
  let c₄ := cur.had₄ π reserve₁ reserve₂ reserve₃
  let t₁ : LTarget := [q.asX, ancillaFactor cur.logical .z]
  let t₂ : LTarget := [q]
  let t₃ : LTarget := [ancillaFactor cur.logical .x, q.asX]
  .seq (.seq (.seq (.seq (.stmt (.alloc .logical x)) (.stmt (.prepState .plus x)))
    (.seq (surgeryBlock t₁ (c₁.merged π t₁ blk) (.lit π.rounds) (c₁.syndrome width₁)
        (c₁.parent π width₁))
      (.seq (surgeryBlock t₂ (c₂.merged π t₂ (blk + 1)) (.lit π.rounds) (c₂.syndrome width₂)
          (c₂.parent π width₂))
        (.stmt (.condFrame [.bits .cRec (c₂.selector π) 0] [q.asX])))))
    (.seq (surgeryBlock t₃ (c₃.merged π t₃ (blk + 2)) (.lit π.rounds) (c₃.syndrome width₃)
        (c₃.parent π width₃))
      (readoutBlock (ancillaFactor cur.logical .z) (c₄.readoutBand w))))
    (.seq (.seq (.stmt (.condFrame [.bits .cRec (c₁.selector π) 0] [q.asX]))
        (.stmt (.condFrame [.bits .cRec (c₄.readoutBand w) 0] [q.asX])))
      (.seq (.stmt (.condFrame [.bits .cRec (c₂.selector π) 0] [q]))
        (.stmt (.condFrame [.bits .cRec (c₃.selector π) 0] [q]))))

/-- After the `H` gadget: the cursors past its block, barriers over the quarters' six record
slots and masks over their three ports. -/
def LState.afterHad (Γ : LState) (π : Protocol) (reserve₁ reserve₂ reserve₃ : IdxExpr) (w : Nat)
    (ports : List IdxExpr) (records : List CSite) : LState :=
  { cur := Γ.cur.had₅ π reserve₁ reserve₂ reserve₃ w
    recs := records.map .barrier ++ Γ.recs
    ports := ports.map .mask ++ Γ.ports
    blk := Γ.blk + 3
    mirror := Γ.mirror }

/-- Record sites pairwise apart at every parameter point. -/
def sdistinctAll : List CSite → Bool
  | [] => true
  | r :: rest => rest.all (sdistinct r) && sdistinctAll rest

/-- A program's statements in sequence. -/
def seqList : List Prog → Prog
  | [] => .skip
  | [p] => p
  | p :: ps => .seq p (seqList ps)

/-- **The teleported `CCZ`** at the cursors (R1's `lower_ccz`): `|CCZ⟩` on three fresh
logical-ancilla blocks `x y z`; the surgeries of `Z_a Z_x`, `Z_b Z_y`, `Z_c Z_z`; the readouts of
`X_x X_y X_z`; the frames `Z_a Z_b Z_c` on the readouts; the fix-ups `CZ_bc`, `CZ_ac`, `CZ_ab`
(fused blocks) under the surgeries' outcomes; the frames `Z_c`, `Z_b`, `Z_a` under two outcomes
each.  The fix-ups are laid out in the order R1 allocates them (`ab`, `ac`, `bc`) and printed in
the order R1 prints them.  `wd` gives each surgery's syndrome width and reserve; `wx`, `wz` are
the readout widths of the two kinds.  The second component is the cursors after the block. -/
def cczPlan (π : Protocol) (wd : LTarget → IdxExpr × IdxExpr) (a b c : LFactor) (cur : Cursors)
    (blk wx wz : Nat) : Prog × Cursors :=
  let band : Band := ⟨cur.logical, .add cur.logical (.lit 3)⟩
  let anc := fun (j : Nat) (kind : FormalRV.PPM.Prog.PKind) ↦
    ancillaFactor (.add cur.logical (.lit j)) kind
  let ta : LTarget := [a, anc 0 .z]
  let tb : LTarget := [b, anc 1 .z]
  let tc : LTarget := [c, anc 2 .z]
  let c₁ : Cursors := { cur with logical := .add cur.logical (.lit 3) }
  let c₂ := c₁.advance π (wd ta).2
  let c₃ := c₂.advance π (wd tb).2
  let c₄ := c₃.advance π (wd tc).2
  let c₅ : Cursors := { c₄ with records := .add c₄.records (.lit wx) }
  let c₆ : Cursors := { c₅ with records := .add c₅.records (.lit wx) }
  let c₇ : Cursors := { c₆ with records := .add c₆.records (.lit wx) }
  let f₁ := fun (cc : Cursors) (p : LFactor) ↦ ([p, ancillaFactor cc.logical .z] : LTarget)
  let f₂ := fun (cc : Cursors) (q : LFactor) ↦ ([ancillaFactor cc.logical .x, q] : LTarget)
  let fb := fun (cc : Cursors) (bk : Nat) (p q : LFactor) ↦
    fusedBlock π p [q] cc bk (wd (f₁ cc p)).1 (wd (f₁ cc p)).2 (wd (f₂ cc q)).1 (wd (f₂ cc q)).2 wz
  let fe := fun (cc : Cursors) (p q : LFactor) ↦ cc.fused₄ π (wd (f₁ cc p)).2 (wd (f₂ cc q)).2 wz
  let c₈ := fe c₇ a b
  let c₉ := fe c₈ a c
  let sel := fun (bd : Band) ↦ CSel.bits .cRec bd 0
  (seqList [.stmt (.alloc .logical band), .stmt (.magic .cczState (.lit 1) (some band)),
    surgeryBlock ta (c₁.merged π ta blk) (.lit π.rounds) (c₁.syndrome (wd ta).1)
      (c₁.parent π (wd ta).1),
    surgeryBlock tb (c₂.merged π tb (blk + 1)) (.lit π.rounds) (c₂.syndrome (wd tb).1)
      (c₂.parent π (wd tb).1),
    surgeryBlock tc (c₃.merged π tc (blk + 2)) (.lit π.rounds) (c₃.syndrome (wd tc).1)
      (c₃.parent π (wd tc).1),
    readoutBlock (anc 0 .x) (c₄.readoutBand wx), readoutBlock (anc 1 .x) (c₅.readoutBand wx),
    readoutBlock (anc 2 .x) (c₆.readoutBand wx),
    .stmt (.condFrame [sel (c₄.readoutBand wx)] [a]),
    .stmt (.condFrame [sel (c₅.readoutBand wx)] [b]),
    .stmt (.condFrame [sel (c₆.readoutBand wx)] [c]),
    .guard [sel (c₁.selector π)] (fb c₉ (blk + 7) b c),
    .guard [sel (c₂.selector π)] (fb c₈ (blk + 5) a c),
    .guard [sel (c₃.selector π)] (fb c₇ (blk + 3) a b),
    .guard [sel (c₁.selector π)] (.stmt (.condFrame [sel (c₂.selector π)] [c])),
    .guard [sel (c₁.selector π)] (.stmt (.condFrame [sel (c₃.selector π)] [b])),
    .guard [sel (c₂.selector π)] (.stmt (.condFrame [sel (c₃.selector π)] [a]))],
   fe c₉ b c)

/-- After a teleported `CCZ`: the cursors past its block, barriers over the pattern's record
slots and masks over its ports. -/
def LState.afterCcz (Γ : LState) (π : Protocol) (wd : LTarget → IdxExpr × IdxExpr)
    (a b c : LFactor) (wx wz : Nat) (ports : List IdxExpr) (records : List CSite) : LState :=
  { cur := (cczPlan π wd a b c Γ.cur Γ.blk wx wz).2
    recs := records.map .barrier ++ Γ.recs
    ports := ports.map .mask ++ Γ.ports
    blk := Γ.blk + 9
    mirror := Γ.mirror }

/-! ## §5. The rules -/

/-- **The rules of L5.**  `nchecks` is the number of stabilizers per block of the declared code.
`C` is the rank ceiling of the body being laid out: every call's rank lies below it.  The
index `F` lists the facts that hold wherever the judged program runs: the ranges of the
enclosing loop trips and the brackets of the enclosing branch arms. -/
inductive Lays (fam : String) (π : Protocol) (nchecks : Nat) (sums : String → Option GSum)
    (C : IdxExpr) : List Fact → LState → VProg → Prog → LState → Prop where
  | skip {F : List Fact} {Γ : LState} : Lays fam π nchecks sums C F Γ .skip .skip Γ
  | seq {F : List Fact} {Γ Γ₁ Γ₂ : LState} {a b : VProg} {qa qb : Prog} :
      Lays fam π nchecks sums C F Γ a qa Γ₁ → Lays fam π nchecks sums C F Γ₁ b qb Γ₂ →
      Lays fam π nchecks sums C F Γ (.seq a b) (.seq qa qb) Γ₂
  /-- A-Measure: the surgery template at the cursors; the source slot is bound to its final
  check pair. -/
  | measure {F : List Fact} {Γ : LState} {ops : List Operand} {dst : CSite} {target : LTarget}
      (width reserve : IdxExpr)
      (htarget : portTarget fam Γ.ports ops = some target) (hfree : opsFree ops = true)
      (hdst : srcFree dst.idx = true)
      (hwidth : ∀ env : Env, env.eval width =
        π.rounds * ((parentBlocks (env.target target)).length * nchecks))
      (hreserve : ∀ env : Env, env.eval width ≤ env.eval reserve)
      (hmir : dst.reg ∉ Γ.mirror) :
      Lays fam π nchecks sums C F Γ (.leaf (.measure ops dst))
        (surgeryBlock target (Γ.cur.merged π target Γ.blk) (.lit π.rounds)
          (Γ.cur.syndrome width) (Γ.cur.parent π width))
        { cur := Γ.cur.advance π reserve, recs := .bound dst (Γ.cur.selector π) :: Γ.recs
          ports := Γ.ports, blk := Γ.blk + 1, mirror := Γ.mirror }
  /-- A-MeasureStore: the surgery template, then the outcome stored into the slot's cell of the
  source record register, for a register the program keeps there. -/
  | measureStore {F : List Fact} {Γ : LState} {ops : List Operand} {dst : CSite}
      {target : LTarget} (width reserve : IdxExpr)
      (htarget : portTarget fam Γ.ports ops = some target) (hfree : opsFree ops = true)
      (hdst : srcFree dst.idx = true)
      (hwidth : ∀ env : Env, env.eval width =
        π.rounds * ((parentBlocks (env.target target)).length * nchecks))
      (hreserve : ∀ env : Env, env.eval width ≤ env.eval reserve)
      (hmir : dst.reg ∈ Γ.mirror) :
      Lays fam π nchecks sums C F Γ (.leaf (.measure ops dst))
        (.seq (surgeryBlock target (Γ.cur.merged π target Γ.blk) (.lit π.rounds)
            (Γ.cur.syndrome width) (Γ.cur.parent π width))
          (.stmt (.storeSrc dst.reg dst.idx (.bits .cRec (Γ.cur.selector π) 0))))
        { cur := Γ.cur.advance π reserve, recs := .bound dst (Γ.cur.selector π) :: Γ.recs
          ports := Γ.ports, blk := Γ.blk + 1, mirror := Γ.mirror }
  /-- A-Readout: the destructive readout of a port, for a register the program does not keep;
  the slot is bound to the whole band, and the port is hidden. -/
  | readout {F : List Fact} {Γ : LState} {e : IdxExpr} {kind : FormalRV.PPM.Prog.PKind}
      {dst : CSite} {f : LFactor} {w : Nat}
      (htarget : portTarget fam Γ.ports [.port e kind] = some [f]) (hfree : srcFree e = true)
      (hdst : srcFree dst.idx = true) (hw : π.readout kind = some w) (hw0 : 0 < w)
      (hmir : dst.reg ∉ Γ.mirror) :
      Lays fam π nchecks sums C F Γ (.leaf (.readout e kind dst))
        (readoutBlock f (Γ.cur.readoutBand w)) (Γ.afterReadout dst e w)
  /-- A-ReadoutStore: the same, then the outcome stored into the slot's cell of the source
  record register, for a register the program keeps there. -/
  | readoutStore {F : List Fact} {Γ : LState} {e : IdxExpr} {kind : FormalRV.PPM.Prog.PKind}
      {dst : CSite} {f : LFactor} {w : Nat}
      (htarget : portTarget fam Γ.ports [.port e kind] = some [f]) (hfree : srcFree e = true)
      (hdst : srcFree dst.idx = true) (hw : π.readout kind = some w) (hw0 : 0 < w)
      (hmir : dst.reg ∈ Γ.mirror) :
      Lays fam π nchecks sums C F Γ (.leaf (.readout e kind dst))
        (.seq (readoutBlock f (Γ.cur.readoutBand w))
          (.stmt (.storeSrc dst.reg dst.idx (.bits .cRec (Γ.cur.readoutBand w) 0))))
        (Γ.afterReadout dst e w)
  /-- A-Fused: the lattice-surgery gate for a fused pattern, for record registers the program
  does not keep; the pattern's records and ports are not produced (docs §8.11). -/
  | fused {F : List Fact} {Γ : LState} {g : FusedGate} {c t : LFactor}
      {a₀ a₁ a₂ : IdxExpr} {r₀ r₁ r₂ r₃ r₄ r₅ : CSite} {w : Nat}
      (width₁ reserve₁ width₂ reserve₂ : IdxExpr)
      (hc : c.lfam = fam) (ht : t.lfam = fam)
      (hfree : opsFree [.data c, .data t, .port a₀ .z, .port a₁ .z, .port a₂ .z] = true)
      (hrec : [r₀, r₁, r₂, r₃, r₄, r₅].all (fun r ↦ srcFree r.idx) = true)
      (hdist : (sdistinct r₀ r₁ && sdistinct r₂ r₃ && sdistinct r₄ r₅) = true)
      (hports : (pdistinct a₀ a₁ && pdistinct a₀ a₂ && pdistinct a₁ a₂) = true)
      (hkind : c.lkind = .z ∧ t.lkind = (match g with | .cx => .x | .cz => .z))
      (hwidth₁ : ∀ env : Env, env.eval width₁ = π.rounds *
        ((parentBlocks (env.target [c, ancillaFactor Γ.cur.logical .z])).length * nchecks))
      (hwidth₂ : ∀ env : Env, env.eval width₂ = π.rounds *
        ((parentBlocks (env.target [ancillaFactor Γ.cur.logical .x, t])).length * nchecks))
      (hreserve₁ : ∀ env : Env, env.eval width₁ ≤ env.eval reserve₁)
      (hreserve₂ : ∀ env : Env, env.eval width₂ ≤ env.eval reserve₂)
      (hw : π.readout .z = some w) (hw0 : 0 < w)
      (hmir : [r₀, r₁, r₂, r₃, r₄, r₅].all (fun r ↦ !Γ.mirror.contains r.reg) = true) :
      Lays fam π nchecks sums C F Γ (.leaf (.fused g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅))
        (fusedBlock π c [t] Γ.cur Γ.blk width₁ reserve₁ width₂ reserve₂ w)
        (Γ.afterFused π reserve₁ reserve₂ w [a₀, a₁, a₂] [r₀, r₁, r₂, r₃, r₄, r₅])
  /-- A-FusedH: the lattice-surgery `CZ` on `c t` for `H_t CX(c, t) H_t` fused, for record
  registers the program does not keep; the pattern's eighteen records and nine ports are not
  produced (docs §8.11). -/
  | fusedH {F : List Fact} {Γ : LState} {c t : LFactor} {h₁ p h₂ : Trio} {w : Nat}
      (width₁ reserve₁ width₂ reserve₂ : IdxExpr)
      (hc : c.lfam = fam) (ht : t.lfam = fam)
      (hfree : opsFree [.data c, .data t] = true)
      (hpfree : (h₁.ports ++ p.ports ++ h₂.ports).all srcFree = true)
      (hrec : (h₁.records ++ p.records ++ h₂.records).all (fun r ↦ srcFree r.idx) = true)
      (hdist : [h₁, p, h₂].all (fun h ↦
        sdistinct h.r₀ h.r₁ && sdistinct h.r₂ h.r₃ && sdistinct h.r₄ h.r₅) = true)
      (hports : [h₁, p, h₂].all (fun h ↦
        pdistinct h.a₀ h.a₁ && pdistinct h.a₀ h.a₂ && pdistinct h.a₁ h.a₂) = true)
      (hkind : c.lkind = .z ∧ t.lkind = .z)
      (hwidth₁ : ∀ env : Env, env.eval width₁ = π.rounds *
        ((parentBlocks (env.target [c, ancillaFactor Γ.cur.logical .z])).length * nchecks))
      (hwidth₂ : ∀ env : Env, env.eval width₂ = π.rounds *
        ((parentBlocks (env.target [ancillaFactor Γ.cur.logical .x, t])).length * nchecks))
      (hreserve₁ : ∀ env : Env, env.eval width₁ ≤ env.eval reserve₁)
      (hreserve₂ : ∀ env : Env, env.eval width₂ ≤ env.eval reserve₂)
      (hw : π.readout .z = some w) (hw0 : 0 < w)
      (hmir : (h₁.records ++ p.records ++ h₂.records).all (fun r ↦ !Γ.mirror.contains r.reg) =
        true) :
      Lays fam π nchecks sums C F Γ (.leaf (.fusedH c t h₁ p h₂))
        (fusedBlock π c [t] Γ.cur Γ.blk width₁ reserve₁ width₂ reserve₂ w)
        (Γ.afterFused π reserve₁ reserve₂ w (h₁.ports ++ p.ports ++ h₂.ports)
          (h₁.records ++ p.records ++ h₂.records))
  /-- A-FusedPair: the lattice-surgery CNOT from `c` onto `X_t X_u` for `CX(c,t) CX(c,u)` fused,
  for record registers the program does not keep; the four quarters' eight records and four
  ports are not produced (docs §8.11). -/
  | fusedPair {F : List Fact} {Γ : LState} {c t u : LFactor} {p : Trio} {a₃ : IdxExpr}
      {r₆ r₇ : CSite} {w : Nat} (width₁ reserve₁ width₂ reserve₂ : IdxExpr)
      (hc : c.lfam = fam) (ht : t.lfam = fam) (hu : u.lfam = fam)
      (hfree : opsFree [.data c, .data t, .data u] = true)
      (hpfree : (p.ports ++ [a₃]).all srcFree = true)
      (hrec : (p.records ++ [r₆, r₇]).all (fun r ↦ srcFree r.idx) = true)
      (hdist : (sdistinct p.r₀ p.r₁ && sdistinct p.r₂ p.r₃ && sdistinct p.r₄ p.r₅ &&
        sdistinct r₆ r₇) = true)
      (hkind : c.lkind = .z ∧ t.lkind = .x ∧ u.lkind = .x)
      (hwidth₁ : ∀ env : Env, env.eval width₁ = π.rounds *
        ((parentBlocks (env.target [c, ancillaFactor Γ.cur.logical .z])).length * nchecks))
      (hwidth₂ : ∀ env : Env, env.eval width₂ = π.rounds *
        ((parentBlocks (env.target [ancillaFactor Γ.cur.logical .x, t, u])).length * nchecks))
      (hreserve₁ : ∀ env : Env, env.eval width₁ ≤ env.eval reserve₁)
      (hreserve₂ : ∀ env : Env, env.eval width₂ ≤ env.eval reserve₂)
      (hw : π.readout .z = some w) (hw0 : 0 < w)
      (hmir : (p.records ++ [r₆, r₇]).all (fun r ↦ !Γ.mirror.contains r.reg) = true) :
      Lays fam π nchecks sums C F Γ (.leaf (.fusedPair c t u p a₃ r₆ r₇))
        (fusedBlock π c [t, u] Γ.cur Γ.blk width₁ reserve₁ width₂ reserve₂ w)
        (Γ.afterFused π reserve₁ reserve₂ w (p.ports ++ [a₃]) (p.records ++ [r₆, r₇]))
  /-- A-Had: the `H` gadget for ppmc's `H` fused, for record registers the program does not
  keep; the quarters' six records and three ports are not produced (docs §8.11). -/
  | hadamard {F : List Fact} {Γ : LState} {q : LFactor} {xFirst : Bool} {h : Trio} {w : Nat}
      (width₁ reserve₁ width₂ reserve₂ width₃ reserve₃ : IdxExpr)
      (hq : q.lfam = fam) (hfree : opsFree [.data q] = true)
      (hpfree : h.ports.all srcFree = true)
      (hrec : h.records.all (fun r ↦ srcFree r.idx) = true)
      (hdist : (sdistinct h.r₀ h.r₁ && sdistinct h.r₂ h.r₃ && sdistinct h.r₄ h.r₅) = true)
      (hports : (pdistinct h.a₀ h.a₁ && pdistinct h.a₀ h.a₂ && pdistinct h.a₁ h.a₂) = true)
      (hkind : q.lkind = .z)
      (hwidth₁ : ∀ env : Env, env.eval width₁ = π.rounds *
        ((parentBlocks (env.target [q.asX, ancillaFactor Γ.cur.logical .z])).length * nchecks))
      (hwidth₂ : ∀ env : Env, env.eval width₂ = π.rounds *
        ((parentBlocks (env.target [q])).length * nchecks))
      (hwidth₃ : ∀ env : Env, env.eval width₃ = π.rounds *
        ((parentBlocks (env.target [ancillaFactor Γ.cur.logical .x, q.asX])).length * nchecks))
      (hreserve₁ : ∀ env : Env, env.eval width₁ ≤ env.eval reserve₁)
      (hreserve₂ : ∀ env : Env, env.eval width₂ ≤ env.eval reserve₂)
      (hreserve₃ : ∀ env : Env, env.eval width₃ ≤ env.eval reserve₃)
      (hw : π.readout .z = some w) (hw0 : 0 < w)
      (hmir : h.records.all (fun r ↦ !Γ.mirror.contains r.reg) = true) :
      Lays fam π nchecks sums C F Γ (.leaf (.hadamard q xFirst h))
        (hadBlock π q Γ.cur Γ.blk width₁ reserve₁ width₂ reserve₂ width₃ reserve₃ w)
        (Γ.afterHad π reserve₁ reserve₂ reserve₃ w h.ports h.records)
  | frame {F : List Fact} {Γ : LState} {ops : List Operand} {target : LTarget}
      (htarget : portTarget fam Γ.ports ops = some target) (hfree : opsFree ops = true) :
      Lays fam π nchecks sums C F Γ (.leaf (.frame ops)) (.stmt (.frame target)) Γ
  /-- A-CondFrame: the frame reads the band of the slot's reaching definition. -/
  | condFrame {F : List Fact} {Γ : LState} {s : CSite} {ops : List Operand} {target : LTarget}
      {band : Band}
      (htarget : portTarget fam Γ.ports ops = some target) (hfree : opsFree ops = true)
      (hs : srcFree s.idx = true) (hread : lookup F s Γ.recs = some band) :
      Lays fam π nchecks sums C F Γ (.leaf (.condFrame s ops))
        (.stmt (.condFrame [.bits .cRec band 0] target)) Γ
  /-- A-CondFrameSrc: the frame reads the slot's cell of the source record register. -/
  | condFrameSrc {F : List Fact} {Γ : LState} {s : CSite} {ops : List Operand}
      {target : LTarget}
      (htarget : portTarget fam Γ.ports ops = some target) (hfree : opsFree ops = true)
      (hs : srcFree s.idx = true) (hmir : s.reg ∈ Γ.mirror) :
      Lays fam π nchecks sums C F Γ (.leaf (.condFrame s ops))
        (.stmt (.condFrame [.src s.reg s.idx] target)) Γ
  /-- A-Guard: the body is laid out once; afterwards its writes are barriers. -/
  | guard {F : List Fact} {Γ Γ₁ : LState} {s : CSite} {b : VProg} {q : Prog} {band : Band}
      (hs : srcFree s.idx = true) (hread : lookup F s Γ.recs = some band)
      (hbody : Lays fam π nchecks sums C F Γ b q Γ₁) :
      Lays fam π nchecks sums C F Γ (.guard s b) (.guard [.bits .cRec band 0] q)
        { Γ₁ with recs := (written sums b).map .barrier ++ Γ.recs
                  ports := pmasks sums b ++ Γ.ports }
  /-- A-GuardSrc: the guard reads the slot's cell of the source record register. -/
  | guardSrc {F : List Fact} {Γ Γ₁ : LState} {s : CSite} {b : VProg} {q : Prog}
      (hs : srcFree s.idx = true) (hmir : s.reg ∈ Γ.mirror)
      (hbody : Lays fam π nchecks sums C F Γ b q Γ₁) :
      Lays fam π nchecks sums C F Γ (.guard s b) (.guard [.src s.reg s.idx] q)
        { Γ₁ with recs := (written sums b).map .barrier ++ Γ.recs
                  ports := pmasks sums b ++ Γ.ports }
  /-- A-If: the arms are laid out one after the other, each inside a loop of `[p]` or
  `1 - [p]` trips over a reserved binder; afterwards the writes of both arms are barriers.
  `g` is any expression denoting the bracket `[p]`.  Each arm runs only where its bracket is
  nonzero, which is a fact inside it. -/
  | ite {F : List Fact} {Γ Γ₁ Γ₂ : LState} {p : GPred} {a b : VProg} {qa qb : Prog}
      (g : IdxExpr) (gv ev : String)
      (hg : ∀ (σ : VarEnv) (aenv : ArrEnv), g.eval σ aenv = if p.eval σ aenv then 1 else 0)
      (hgfree : srcFree g = true) (hgv : reserved gv = true) (hev : reserved ev = true)
      (hgvΓ : gv ∉ Γ.freeVars)
        (hevΓ : ev ∉ (⟨Γ₁.cur, Γ.recs, Γ.ports, Γ₁.blk, Γ.mirror⟩ : LState).freeVars)
      (hgvF : gv ∉ factsFV F) (hevF : ev ∉ factsFV F)
      (hgvC : gv ∉ C.freeVars []) (hevC : ev ∉ C.freeVars [])
      (ha : Lays fam π nchecks sums C (.nz g :: F) Γ a qa Γ₁)
      (hb : Lays fam π nchecks sums C (.nz (.sub (.lit 1) g) :: F)
        ⟨Γ₁.cur, Γ.recs, Γ.ports, Γ₁.blk, Γ.mirror⟩ b qb Γ₂)
      (hgv₁ : gv ∉ Γ₁.cur.freeVars) (hev₂ : ev ∉ Γ₂.cur.freeVars) :
      Lays fam π nchecks sums C F Γ (.ite p a b)
        (.seq (.forRange gv (.lit 0) g qa) (.forRange ev (.lit 0) (.sub (.lit 1) g) qb))
        { Γ₂ with recs := (written sums a ++ written sums b).map .barrier ++ Γ.recs
                  ports := (pmasks sums a ++ pmasks sums b) ++ Γ.ports }
  /-- A-If with a constant condition: only the live arm is laid out, and its bindings stay. -/
  | iteTrue {F : List Fact} {Γ Γ₁ : LState} {p : GPred} {a b : VProg} {qa : Prog}
      (hp : ∀ (σ : VarEnv) (aenv : ArrEnv), p.eval σ aenv = true)
      (ha : Lays fam π nchecks sums C F Γ a qa Γ₁) :
      Lays fam π nchecks sums C F Γ (.ite p a b) qa Γ₁
  | iteFalse {F : List Fact} {Γ Γ₁ : LState} {p : GPred} {a b : VProg} {qb : Prog}
      (hp : ∀ (σ : VarEnv) (aenv : ArrEnv), p.eval σ aenv = false)
      (hb : Lays fam π nchecks sums C F Γ b qb Γ₁) :
      Lays fam π nchecks sums C F Γ (.ite p a b) qb Γ₁
  /-- A-For: the body is laid out once, `v - lo` pitches past the loop's cursors; inside it,
  `lo ≤ v < hi`.  Afterwards the families of every trip and, when the loop runs at least once
  and `last` asks for them, the last trip's bindings at `v = hi - 1`, above the barriers. -/
  | forRange {F : List Fact} {Γ Γb : LState} {v : String} {lo hi : IdxExpr} {b : VProg}
      {qb : Prog}
      (W : Cursors) (ex : List Export) (hvd : v ≠ rvDatabase) (hlo : srcFree lo = true)
      (hhi : srcFree hi = true)
      (hvΓ : v ∉ Γ.freeVars) (hvlo : v ∉ lo.freeVars []) (hvhi : v ∉ hi.freeVars [])
      (hvW : v ∉ W.freeVars) (hvF : v ∉ factsFV F) (hvC : v ∉ C.freeVars [])
      (hbody : Lays fam π nchecks sums C (.range v lo hi :: F)
        (Γ.tripX sums b (.sub (.var v) lo) W (ex.map (·.entry lo (.var v)))) b qb Γb)
      (hex : ∀ e ∈ ex, exportOK sums b v
        (Γ.tripX sums b (.sub (.var v) lo) W (ex.map (·.entry lo (.var v))))
        Γb e = true) (hexn : (ex.map (·.site.reg)).Nodup)
      (hpitch : ∀ env : Env, env.eval lo ≤ env.eval (.var v) → env.eval (.var v) < env.eval hi →
        Cursors.Within env (Γ.trip sums b (.sub (.var v) lo) W).cur Γb.cur W)
      (last : Bool) (hlast : last = true → ∀ env : Env, env.eval lo < env.eval hi) :
      Lays fam π nchecks sums C F Γ (.forRange v lo hi b) (.forRange v lo hi qb)
        (Γ.afterLoopX sums b (.sub hi lo) W Γb.blk (ex.map (·.entry lo hi) ++
          lastIf last v (.sub hi (.lit 1))
            (Γ.tripX sums b (.sub (.var v) lo) W (ex.map (·.entry lo (.var v)))) Γb))
  /-- A-ForDown: a reserved counter `k` ascends over `[0, hi)`, and a one-trip loop binds
  `v = hi - 1 - k`; the body is laid out once, `k` pitches past the loop's cursors; inside it,
  both lie in `[0, hi)`.  Afterwards, when the loop runs at least once and `last` asks for them,
  the last trip's bindings at `v = 0`, `k = hi - 1`, above the barriers. -/
  | forDown {F : List Fact} {Γ Γb : LState} {v kv : String} {hi : IdxExpr} {b : VProg}
      {qb : Prog}
      (W : Cursors) (hvd : v ≠ rvDatabase) (hk : reserved kv = true)
      (hhi : srcFree hi = true) (hkhi : kv ∉ hi.freeVars []) (hvhi : v ∉ hi.freeVars [])
      (hvk : v ≠ kv) (hvΓ : v ∉ Γ.freeVars) (hkΓ : kv ∉ Γ.freeVars) (hvW : v ∉ W.freeVars)
      (hkW : kv ∉ W.freeVars) (hvF : v ∉ factsFV F) (hkF : kv ∉ factsFV F)
      (hvC : v ∉ C.freeVars []) (hkC : kv ∉ C.freeVars [])
      (hbody : Lays fam π nchecks sums C (.range kv (.lit 0) hi :: .range v (.lit 0) hi :: F)
        (Γ.trip sums b (.var kv) W) b qb Γb)
      (hpitch : ∀ env : Env, env.eval (.var kv) < env.eval hi →
        env.eval (.var v) + env.eval (.var kv) + 1 = env.eval hi →
        Cursors.Within env (Γ.trip sums b (.var kv) W).cur Γb.cur W)
      (last : Bool) (hlast : last = true → ∀ env : Env, 0 < env.eval hi) :
      Lays fam π nchecks sums C F Γ (.forDown v hi b)
        (.forRange kv (.lit 0) hi (.forRange v (.sub (.sub hi (.lit 1)) (.var kv))
          (.add (.sub (.sub hi (.lit 1)) (.var kv)) (.lit 1)) qb))
        (Γ.afterLoopX sums b hi W Γb.blk
          ((lastIf last v (.lit 0) (Γ.trip sums b (.var kv) W) Γb).map
            (Entry.last kv (.sub hi (.lit 1)))))
  /-- A-Rotate: one rotation statement at the cursors. -/
  | rotate {F : List Fact} {Γ : LState} {ng : Bool} {ops : List Operand}
      {exp magic al ah cl ch : IdxExpr} {target : LTarget}
      (htarget : portTarget fam Γ.ports ops = some target) (hfree : opsFree ops = true)
      (hexp : srcFree exp = true) :
      Lays fam π nchecks sums C F Γ (.leaf (.rotate ng ops exp magic al ah cl ch))
        (.stmt (.ppmRot (Γ.cur.rotSpec π ng target exp magic al ah cl ch))) (Γ.afterRot ah ch)
  /-- A-Prepare: fresh logical-ancilla blocks at the cursor, the delivery, and the port's
  slots bound to the blocks (`Local_plan.preparation`). -/
  | prepare {F : List Fact} {Γ : LState} {sp : FormalRV.QParamPPM.MagicSpecies} {slot : IdxExpr}
      (hslot : srcFree slot = true) :
      Lays fam π nchecks sums C F Γ (.leaf (.prepare sp slot))
        (.seq (.stmt (.alloc .logical (Γ.cur.prepBand sp)))
        (.stmt (prepStmt sp (Γ.cur.prepBand sp)))) (Γ.afterPrep sp slot)
  /-- A-Call: the callee's summary, instantiated at the actuals (`Call_summary.instantiate`);
  the call's rank lies below the ceiling wherever the call runs. -/
  | call {F : List Fact} {Γ : LState} {g : String} {args : List IdxExpr} {δ : IdxExpr}
      {sg : GSum}
      (hfind : sums g = some sg) (hlen : sg.params.length = args.length)
      (hargs : args.all srcFree = true) (hδ : srcFree δ = true)
      (hrank : ∀ env : Env, FactsHold env F → env.eval (sg.callRank args δ) < env.eval C)
      (hmir : sg.finish.mirror = Γ.mirror) :
      Lays fam π nchecks sums C F Γ (.call g args δ) (.call g (callActuals fam args δ Γ.cur))
        (Γ.afterCall sg args δ)
  /-- A-SelfCall: a recursive gadget calling itself reserves its solved recurrence at the
  actuals, guarded by its rank; the call runs only at nonzero rank. -/
  | selfCall {F : List Fact} {Γ : LState} {g : String} {args : List IdxExpr} {δ : IdxExpr}
      {sg : GSum} {ri : RecInfo}
      (hfind : sums g = some sg) (hrec : sg.recur = some ri)
      (hlen : sg.params.length = args.length)
      (hargs : args.all srcFree = true) (hδ : srcFree δ = true)
      (hrank : ∀ env : Env, FactsHold env F → env.eval (sg.callRank args δ) < env.eval C)
      (hpos : ∀ env : Env, FactsHold env F → env.eval (.var ri.rank) ≠ 0)
      (hmir : sg.finish.mirror = Γ.mirror) :
      Lays fam π nchecks sums C F Γ (.call g args δ) (.call g (callActuals fam args δ Γ.cur))
        (Γ.afterSelfCall sg ri args δ)
  /-- A-Ccz: the teleported `CCZ` for ppmc's `CCZ(a,b,c)` fused, for record registers the
  program does not keep; the pattern's records and ports are not produced (docs §8.12). -/
  | ccz {F : List Fact} {Γ : LState} {a b c : LFactor} {us : List TUnit} {ns : List Quart}
      {wx wz : Nat} (wd : LTarget → IdxExpr × IdxExpr)
      (ha : a.lfam = fam) (hb : b.lfam = fam) (hc : c.lfam = fam)
      (hfree : opsFree [.data a, .data b, .data c] = true)
      (hpfree : (cczPorts us ns).all srcFree = true)
      (hrec : (cczRecords us ns).all (fun r ↦ srcFree r.idx) = true)
      (hdist : sdistinctAll (cczRecords us ns) = true)
      (hkind : a.lkind = .z ∧ b.lkind = .z ∧ (c.lkind = .z ∨ c.lkind = .x))
      (hlen : us.length = 7 ∧ ns.length = 3)
      (hwidth : ∀ (t : LTarget) (env : Env),
        env.eval (wd t).1 = π.rounds * ((parentBlocks (env.target t)).length * nchecks))
      (hreserve : ∀ (t : LTarget) (env : Env), env.eval (wd t).1 ≤ env.eval (wd t).2)
      (hwx : π.readout .x = some wx) (hwz : π.readout .z = some wz) (hwx0 : 0 < wx)
      (hwz0 : 0 < wz)
      (hmir : (cczRecords us ns).all (fun r ↦ !Γ.mirror.contains r.reg) = true) :
      Lays fam π nchecks sums C F Γ (.leaf (.ccz a b c us ns))
        (cczPlan π wd a b c Γ.cur Γ.blk wx wz).1
        (Γ.afterCcz π wd a b c wx wz (cczPorts us ns) (cczRecords us ns))
  /-- A-Toffoli: ppmc’s `CCX(a, b, t)` fused (`fuse-toffoli`, docs §8.12) is laid out as its
  program `toffV`: a negative quarter on `Z_t` for each absent bracket and the teleported `CCZ`
  with the factor `X_t`, the quarters' ports read out where `rd` reads their kind out
  (`Readout.toffVR`); afterwards the pattern’s records are barriers and its ports masks. -/
  | toffoli {F : List Fact} {Γ Γ₁ : LState} {a b t : LFactor} {pre : Option Quart}
      {x₁ : Quart} {us : List TUnit} {ns : List Quart} {x₂ : Quart} {post : Option Quart}
      {q : Prog} {rd : FormalRV.PPM.Prog.PKind → Bool}
      (ha : a.lfam = fam) (hb : b.lfam = fam) (ht : t.lfam = fam)
      (hfree : opsFree [.data a, .data b, .data t] = true)
      (hpfree : (toffPorts pre x₁ us ns x₂ post).all srcFree = true)
      (hrec : (toffRecords pre x₁ us ns x₂ post).all (fun r ↦ srcFree r.idx) = true)
      (hdist : sdistinctAll (toffRecords pre x₁ us ns x₂ post) = true)
      (hkind : a.lkind = .z ∧ b.lkind = .z ∧ t.lkind = .z)
      (hlen : us.length = 7 ∧ ns.length = 3)
      (hmir : (toffRecords pre x₁ us ns x₂ post).all (fun r ↦ !Γ.mirror.contains r.reg) = true)
      (hbody : Lays fam π nchecks sums C F Γ (Readout.toffVR rd a b t pre x₁ us ns x₂ post) q Γ₁) :
      Lays fam π nchecks sums C F Γ (.leaf (.toffoli a b t pre x₁ us ns x₂ post)) q
        { Γ₁ with recs := (toffRecords pre x₁ us ns x₂ post).map .barrier ++ Γ.recs
                  ports := (toffPorts pre x₁ us ns x₂ post).map .mask ++ Γ.ports }
  /-- Cursors equal to the derived ones at every parameter point may replace them: `derive`
  keeps its cursors in canonical form (`cCursors`), so a long body's expressions stay small. -/
  | conv {F : List Fact} {Γ Γ₁ : LState} {v : VProg} {q : Prog} {c : Cursors}
      (h : Lays fam π nchecks sums C F Γ v q Γ₁) (hc : ∀ env : Env, Cursors.EvalEq env Γ₁.cur c) :
      Lays fam π nchecks sums C F Γ v q { Γ₁ with cur := c }

/-! ## §5. The bracket of a predicate -/

section bracket

open FormalRV.Core.Symbolic (NExpr)
open FormalRV.QParamQEC (ofGExpr ofGPred)
open FormalRV.QParamQEC.File (ltI eqI notI)

/-- The index translation preserves evaluation. -/
theorem ofGExpr_eval : ∀ (e : FormalRV.QParam.GateLang.GExpr) (e' : IdxExpr),
    ofGExpr e = .ok e' → ∀ (σ : VarEnv) (aenv : ArrEnv), e'.eval σ aenv = e.eval σ aenv := by
  intro e
  induction e with
  | var s => intro e' h σ aenv; simp only [ofGExpr, Except.ok.injEq] at h; subst h; rfl
  | lit n => intro e' h σ aenv; simp only [ofGExpr, Except.ok.injEq] at h; subst h; rfl
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb | pow a b iha ihb
  | mod a b iha ihb =>
      intro e' h σ aenv
      cases ha : ofGExpr a with
      | error m => simp [ofGExpr, ha, bind, Except.bind] at h
      | ok a' =>
        cases hb : ofGExpr b with
        | error m => simp [ofGExpr, ha, hb, bind, Except.bind] at h
        | ok b' =>
          simp only [ofGExpr, ha, hb, bind, Except.bind, pure, Except.pure,
            Except.ok.injEq] at h
          subst h
          simp only [NExpr.eval, iha a' ha σ aenv, ihb b' hb σ aenv]
  | idx n i ih =>
      intro e' h σ aenv
      cases hi : ofGExpr i with
      | error m => simp [ofGExpr, hi, bind, Except.bind] at h
      | ok i' =>
        simp only [ofGExpr, hi, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst h
        simp only [NExpr.eval, ih i' hi σ aenv]
  | tableMax n b ih =>
      intro e' h σ aenv
      cases hb : ofGExpr b with
      | error m => simp [ofGExpr, hb, bind, Except.bind] at h
      | ok b' =>
        simp only [ofGExpr, hb, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst h
        simp only [NExpr.eval, ih b' hb σ aenv]
  | ifLt x y a b ihx ihy iha ihb =>
      intro e' h σ aenv
      cases hx : ofGExpr x with
      | error m => simp [ofGExpr, hx, bind, Except.bind] at h
      | ok x' =>
      cases hy : ofGExpr y with
      | error m => simp [ofGExpr, hx, hy, bind, Except.bind] at h
      | ok y' =>
      cases ha : ofGExpr a with
      | error m => simp [ofGExpr, hx, hy, ha, bind, Except.bind] at h
      | ok a' =>
      cases hb : ofGExpr b with
      | error m => simp [ofGExpr, hx, hy, ha, hb, bind, Except.bind] at h
      | ok b' =>
        simp only [ofGExpr, hx, hy, ha, hb, bind, Except.bind, pure, Except.pure,
          Except.ok.injEq] at h
        subst h
        simp only [NExpr.eval, ltI, notI, ihx x' hx σ aenv, ihy y' hy σ aenv, iha a' ha σ aenv,
          ihb b' hb σ aenv]
        by_cases hlt : x.eval σ aenv < y.eval σ aenv
        · have h1 : 1 - (y.eval σ aenv - x.eval σ aenv) = 0 := by omega
          simp [hlt, h1]
        · have h1 : y.eval σ aenv - x.eval σ aenv = 0 := by omega
          simp [hlt, h1]
  | recBand lo hi st _ _ _ =>
      intro e' h σ aenv
      simp [ofGExpr, FormalRV.QParamQEC.refuse] at h

/-- **A translated predicate denotes its bracket**, so it meets the parameter-branch rule's
premise. -/
theorem ofGPred_bracket {p : GPred} {g : IdxExpr} (h : ofGPred p = .ok g) :
    ∀ (σ : VarEnv) (aenv : ArrEnv), g.eval σ aenv = if p.eval σ aenv then 1 else 0 := by
  intro σ aenv
  cases p with
  | testBit c n =>
      cases hc : ofGExpr c with
      | error _ => simp [ofGPred, hc, bind, Except.bind] at h
      | ok c' =>
        cases hn : ofGExpr n with
        | error _ => simp [ofGPred, hc, hn, bind, Except.bind] at h
        | ok n' =>
          simp only [ofGPred, hc, hn, bind, Except.bind, pure, Except.pure,
            Except.ok.injEq] at h
          subst h
          simp only [eqI, NExpr.eval, ofGExpr_eval c c' hc σ aenv, ofGExpr_eval n n' hn σ aenv,
            GPred.eval, Nat.testBit_eq_decide_div_mod_eq]
          have hlt := Nat.mod_lt (c.eval σ aenv / 2 ^ n.eval σ aenv) (by decide : 2 > 0)
          by_cases h1 : c.eval σ aenv / 2 ^ n.eval σ aenv % 2 = 1
          · simp [h1]
          · simp only [h1, decide_false, Bool.false_eq_true, ite_false]
            omega
  | isZero e =>
      cases he : ofGExpr e with
      | error _ => simp [ofGPred, he, bind, Except.bind] at h
      | ok e' =>
        simp only [ofGPred, he, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst h
        simp only [eqI, NExpr.eval, ofGExpr_eval e e' he σ aenv, GPred.eval]
        by_cases h0 : e.eval σ aenv = 0
        · simp [h0]
        · simp only [beq_iff_eq, h0, ite_false]
          omega
  | nonzero e =>
      cases he : ofGExpr e with
      | error _ => simp [ofGPred, he, bind, Except.bind] at h
      | ok e' =>
        simp only [ofGPred, he, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst h
        simp only [ltI, NExpr.eval, ofGExpr_eval e e' he σ aenv, GPred.eval]
        by_cases h0 : e.eval σ aenv = 0
        · simp [h0]
        · simp only [bne_iff_ne, ne_eq, h0, not_false_eq_true, ite_true]
          omega

end bracket

end FormalRV.Compile.Passes.Layout
