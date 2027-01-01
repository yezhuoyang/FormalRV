import FormalRV.Compile.Passes.Layout.LayoutRules

/-!
# S6 — resolution, VQEC → VQECᴿ: definitions, bindings and states

Design: `docs/design/QPPM_TO_QEC_PASSES.md` §8.3–§8.4.  OCaml twin:
`compiler/lib/qppm_to_qec/lowering/lower_ssa.ml` (VQECᴿ) and
`compiler/lib/qppm_to_qec/lowering/lower_resolve.ml`.

Resolution is L5's def-use half.  It decides which definition every record read and every port
operand names, and nothing else: no cursor, band or block exists here.  A definition (`Def`) is
the value a measurement leaf wrote, possibly read at a solved loop trip (`subst`) or through a
call (`call`); a port definition (`PDef`) is a block a preparation defined, possibly through a
call.

The bindings are `LayoutRules`' own, with a definition where `Lays` keeps a band: `DEntry` for
`Entry`, `DPEntry` for `PEntry`.  `dlookup` and `dplookup` are `lookup` and `plookup` case for
case, since a lookup reads slots and never the payload it carries.  The rules of S6 over a family
table are `ResolvedM.Resolves`.  Allocation (S7, `Allocated.lean`) interprets every definition as a
band, and `LayoutBridgeM.lays_of_resolves` proves that the two stages together make a `Lays`
derivation.

The `frozen` bindings of `Entry`/`PEntry` have no counterpart: only proofs make them.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Resolve

open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.QParam.GateLang (GPred VarEnv ArrEnv)
open FormalRV.Compile.Passes.Select (TUnit Quart cczPorts cczRecords VProg VLeaf Operand rvDatabase
  toffPorts toffRecords toffV)
open FormalRV.Compile.PreparationExecution (arity)
open FormalRV.Compile.Passes.Layout (Fact FactsHold factsFV distinct siteEq sdistinct slotEq
  pdistinct litDistinct posConst famCandidates inRange portSlot reserved srcFree callWrites
  writtenBy pwrittenBy callSubst famApart opsFree)

/-! ## §1. Definitions -/

/-- What a record read names: the value measurement leaf `l` of this unit wrote; a definition
read under a substitution of its binders (a loop export read at a solved trip, or a trip's
definition renamed to its export binder); a callee's definition through call site `k`, its
formals bound by `σ`. -/
inductive Def where
  | leaf (l : Nat)
  | subst (σ : List (String × IdxExpr)) (d : Def)
  | call (k : Nat) (σ : List (String × IdxExpr)) (d : Def)
  deriving DecidableEq

/-- What a port operand names: block `i` of preparation `l` of this unit, or a callee's block
through call site `k`. -/
inductive PDef where
  | prep (l i : Nat)
  | call (k : Nat) (σ : List (String × IdxExpr)) (p : PDef)
  deriving DecidableEq

/-! ## §2. Bindings -/

/-- `Layout.Entry` with a definition for its band. -/
inductive DEntry where
  | bound (s : CSite) (d : Def)
  | barrier (s : CSite)
  | family (s : CSite) (x : String) (lo hi : IdxExpr) (d : Def)
  deriving DecidableEq

def DEntry.slot : DEntry → CSite
  | .bound s _ => s
  | .barrier s => s
  | .family s _ _ _ _ => s

/-- `Layout.PEntry` with a port definition for its block. -/
inductive DPEntry where
  | bound (slot : IdxExpr) (p : PDef)
  | barrier (slot : IdxExpr)
  | mask (slot : IdxExpr)
  deriving DecidableEq

def DPEntry.slot : DPEntry → IdxExpr
  | .bound s _ => s
  | .barrier s => s
  | .mask s => s

/-- `Layout.lookup`, case for case: a family read at trip `e` names the family's definition
under `x ↦ e`. -/
def dlookup (F : List Fact) (s : CSite) : List DEntry → Option Def
  | [] => none
  | .bound s' d :: rest =>
      if siteEq s' s then some d else if sdistinct s' s then dlookup F s rest else none
  | .barrier s' :: rest => if distinct s' s then dlookup F s rest else none
  | .family s' x lo hi d :: rest =>
      if s'.reg != s.reg then dlookup F s rest else
      match (famCandidates x s'.idx s.idx).find? (fun e ↦
          decide (Core.Symbolic.norm (s'.idx.subst [(x, e)]) = FormalRV.Core.Symbolic.norm s.idx) &&
            inRange F e lo hi) with
      | some e => some (.subst [(x, e)] d)
      | none => if famApart x s'.idx s.idx then dlookup F s rest else none

/-- `Layout.plookup`, case for case. -/
def dplookup (e : IdxExpr) : List DPEntry → Option PDef
  | [] => none
  | .bound s p :: rest =>
      if slotEq s e then some p else if pdistinct s e then dplookup e rest else none
  | .barrier s :: rest => if litDistinct s e then dplookup e rest else none
  | .mask s :: rest => if pdistinct s e then dplookup e rest else none

/-- The names a binding's slot part mentions (`Entry.freeVars` without its band). -/
def DEntry.slotVars : DEntry → List String
  | .bound s _ => s.idx.freeVars []
  | .barrier _ => []
  | .family s x lo hi _ => lo.freeVars [] ++ hi.freeVars [] ++ (s.idx.freeVars []).filter (· != x)

def DPEntry.slotVars : DPEntry → List String
  | .bound s _ => s.freeVars []
  | .barrier _ => []
  | .mask s => s.freeVars []

/-! ## §3. Calls -/

/-- A self-recursive gadget's recurrence, as resolution sees it: its rank formal and the port
slots a self-call bars (`Layout.RecInfo` without its cursors). -/
structure RRec where
  rank : String
  children : Nat
  pbar : List IdxExpr
  deriving DecidableEq

/-- What a caller's resolution knows of a gadget: its source formals, the bindings its body ends
with (from no bindings), the kept registers, its rank ceiling, and a recursive gadget's
recurrence (`Layout.GSum` without its cursors). -/
structure RSum where
  params : List String
  recs : List DEntry
  ports : List DPEntry
  mirror : List FormalRV.QParamPPM.CReg
  rank : Nat
  depth : IdxExpr
  recur : Option RRec
  deriving DecidableEq

def RSum.ceiling (sg : RSum) : IdxExpr := .add (.lit sg.rank) sg.depth

def RSum.callRank (sg : RSum) (args : List IdxExpr) (δ : IdxExpr) : IdxExpr :=
  sg.ceiling.subst (callSubst sg.params args δ)

/-- A callee binding in the caller's terms, through call site `k` (`Layout.Entry.inst` without
the record base, which allocation adds). -/
def DEntry.inst (k : Nat) (σ : List (String × IdxExpr)) : DEntry → DEntry
  | .bound s d => .bound ⟨s.idx.subst σ, s.reg⟩ (.call k σ d)
  | .barrier s => .barrier s
  | .family s x lo hi d =>
      if σ.any (fun p ↦ p.1 == x || (p.2.freeVars []).contains x) then .barrier s
      else .family ⟨s.idx.subst σ, s.reg⟩ x (lo.subst σ) (hi.subst σ) (.call k σ d)

def DPEntry.inst (k : Nat) (σ : List (String × IdxExpr)) : DPEntry → DPEntry
  | .bound s p => .bound (s.subst σ) (.call k σ p)
  | .barrier s => .barrier s
  | .mask s => .mask (s.subst σ)

/-- `Layout.Entry.coverSite`: a site covering every slot the binding may hide. -/
def DEntry.coverSite (σ : List (String × IdxExpr)) : DEntry → CSite
  | .bound s _ => ⟨s.idx.subst σ, s.reg⟩
  | .barrier s => s
  | .family s _ _ _ _ => ⟨.var "*", s.reg⟩

def DPEntry.pcover (σ : List (String × IdxExpr)) : DPEntry → IdxExpr
  | .bound s _ => s.subst σ
  | .barrier s => s
  | .mask s => s.subst σ

/-- `Layout.pbarOK`. -/
def pbarOK (pbar : List IdxExpr) (ports : List DPEntry) : Bool :=
  ports.all fun e ↦ pbar.any (fun w ↦ !(w matches .lit _)) ||
    match e.slot with
    | .lit n => pbar.contains (.lit n)
    | _ => false

/-- `Layout.callSlots`. -/
def rcallSlots (rsums : String → Option RSum) (g : String) (args : List IdxExpr) (δ : IdxExpr) :
    List CSite :=
  match rsums g with
  | some sg =>
      if sg.recur.isSome then callWrites
      else sg.recs.map (DEntry.coverSite (callSubst sg.params args δ))
  | none => callWrites

abbrev rwritten (rsums : String → Option RSum) (b : VProg) : List CSite :=
  writtenBy (rcallSlots rsums) b

/-- `Layout.pcallSlots`. -/
def rpcallSlots (rsums : String → Option RSum) (g : String) (args : List IdxExpr) (δ : IdxExpr) :
    List IdxExpr :=
  match rsums g with
  | some sg =>
      match sg.recur with
      | some ri => if pbarOK ri.pbar sg.ports then ri.pbar else [.var "*"]
      | none => sg.ports.map (DPEntry.pcover (callSubst sg.params args δ))
  | none => [.var "*"]

abbrev rpwritten (rsums : String → Option RSum) (b : VProg) : List IdxExpr :=
  pwrittenBy (rpcallSlots rsums) b

/-- `Layout.pmasksBy`. -/
def rpmasksBy (pcs : String → List IdxExpr → IdxExpr → List IdxExpr) : VProg → List DPEntry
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
      (FormalRV.Compile.Passes.Select.toffPorts pre x₁ us ns x₂ post).map fun a ↦
        if srcFree a then .mask a else .barrier a
  | .seq a b | .ite _ a b => rpmasksBy pcs a ++ rpmasksBy pcs b
  | .guard _ b => rpmasksBy pcs b
  | .forRange _ _ _ b | .forDown _ _ b => (pwrittenBy pcs b).map .barrier
  | .call g args δ => (pcs g args δ).map .barrier
  | _ => []

abbrev rpmasks (rsums : String → Option RSum) (b : VProg) : List DPEntry :=
  rpmasksBy (rpcallSlots rsums) b

/-! ## §4. The resolution state -/

/-- `Layout.LState` without cursors and block counter: the bindings, the kept registers, and the
next label. -/
structure RState where
  recs : List DEntry
  ports : List DPEntry
  mirror : List FormalRV.QParamPPM.CReg
  next : Nat
  deriving DecidableEq

/-- The names the state's slot parts mention. -/
def RState.slotVars (Δ : RState) : List String :=
  Δ.recs.flatMap DEntry.slotVars ++ Δ.ports.flatMap DPEntry.slotVars

/-- Where a loop trip over `b` starts: every slot the body may write a barrier. -/
def RState.trip (rsums : String → Option RSum) (Δ : RState) (b : VProg) : RState :=
  { Δ with recs := (rwritten rsums b).map .barrier ++ Δ.recs
           ports := (rpwritten rsums b).map .barrier ++ Δ.ports }

/-- After a loop: the same barriers; the label counter where the trip left it. -/
def RState.afterLoop (rsums : String → Option RSum) (Δ : RState) (b : VProg) (next : Nat) :
    RState :=
  { Δ.trip rsums b with next := next }

/-- A record a loop exports: the slot trip `x` wrote, and that trip's definition renamed to `x`
(`Layout.Export` with a definition). -/
structure RExport where
  site : CSite
  x : String
  d : Def
  deriving DecidableEq

def RExport.entry (e : RExport) (lo hi : IdxExpr) : DEntry := .family e.site e.x lo hi e.d

abbrev rfamTrip (ex : List RExport) (lo : IdxExpr) (v : String) : List DEntry :=
  ex.map (·.entry lo (.var v))

def RState.tripX (rsums : String → Option RSum) (Δ : RState) (b : VProg) (X : List DEntry) :
    RState :=
  { Δ.trip rsums b with recs := X ++ (Δ.trip rsums b).recs }

def RState.afterLoopX (rsums : String → Option RSum) (Δ : RState) (b : VProg) (next : Nat)
    (X : List DEntry) : RState :=
  { Δ.afterLoop rsums b next with recs := X ++ (Δ.afterLoop rsums b next).recs }

/-- `Layout.Entry.last`: a trip's binding read after its loop with `x` at `a`. -/
def DEntry.last (x : String) (a : IdxExpr) : DEntry → DEntry
  | .bound s d => .bound ⟨s.idx.subst [(x, a)], s.reg⟩ (.subst [(x, a)] d)
  | .barrier s => .barrier s
  | .family s y lo hi d =>
      if y == x || (a.freeVars []).contains y then .barrier s
      else .family ⟨s.idx.subst [(x, a)], s.reg⟩ y (lo.subst [(x, a)]) (hi.subst [(x, a)])
        (.subst [(x, a)] d)

/-- `Layout.tripAdds`. -/
def rtripAdds (start stop : RState) : List DEntry :=
  stop.recs.take (stop.recs.length - start.recs.length)

/-- `Layout.lastIf`. -/
def rlastIf (last : Bool) (x : String) (a : IdxExpr) (start stop : RState) : List DEntry :=
  if last then (rtripAdds start stop).map (DEntry.last x a) else []

/-- `Layout.exportOK` with definitions: the trip ends binding the export's slot at `v` to a
definition `d`, and the export's definition is `d` renamed to the export binder.  The band
conditions of `exportOK` are allocation's (`Allocated.lean`). -/
def exportOK (rsums : String → Option RSum) (b : VProg) (v : String) (start stop : RState)
    (e : RExport) : Bool :=
  let atv (i : IdxExpr) : IdxExpr := i.subst [(e.x, .var v)]
  reserved e.x && e.x != v &&
    !(e.site.idx.freeVars []).contains v &&
    posConst (.sub (e.site.idx.subst [(e.x, .add (.var e.x) (.lit 1))]) e.site.idx) &&
    (match dlookup [] ⟨atv e.site.idx, e.site.reg⟩ stop.recs with
     | some d => decide (e.d = .subst [(v, .var e.x)] d)
     | none => false) &&
    (stop.recs.take (stop.recs.length - start.recs.length)).all (fun en ↦
      en.slot.reg != e.site.reg || match en with
        | .bound s _ => decide (FormalRV.Core.Symbolic.norm s.idx =
          FormalRV.Core.Symbolic.norm (atv e.site.idx))
        | _ => false) &&
    (rwritten rsums b).any (fun w ↦ w.reg == e.site.reg &&
      decide (FormalRV.Core.Symbolic.norm w.idx = FormalRV.Core.Symbolic.norm (atv e.site.idx)))

/-- After a call through site `k`: the callee's final bindings in the caller's terms, above the
caller's; one label consumed. -/
def RState.afterCall (Δ : RState) (sg : RSum) (args : List IdxExpr) (δ : IdxExpr) : RState :=
  { recs := sg.recs.map (DEntry.inst Δ.next (callSubst sg.params args δ)) ++ Δ.recs
    ports := sg.ports.map (DPEntry.inst Δ.next (callSubst sg.params args δ)) ++ Δ.ports
    mirror := Δ.mirror
    next := Δ.next + 1 }

/-- After a self-call: every record slot a barrier, the recurrence's port barriers. -/
def RState.afterSelfCall (Δ : RState) (ri : RRec) : RState :=
  { recs := callWrites.map .barrier ++ Δ.recs
    ports := ri.pbar.map .barrier ++ Δ.ports
    mirror := Δ.mirror
    next := Δ.next + 1 }

/-- After a preparation labelled `Δ.next`: its slots bound to its blocks. -/
def RState.afterPrep (Δ : RState) (sp : FormalRV.QParamPPM.MagicSpecies) (slot : IdxExpr) :
    RState :=
  { Δ with ports := (List.range (arity sp)).map (fun i ↦ .bound (portSlot slot i) (.prep Δ.next i))
                      ++ Δ.ports
           next := Δ.next + 1 }

/-! ## §5. VQECᴿ -/

/-- A resolved operand: a data factor as selection mapped it, or the block a port definition
names. -/
inductive ROperand where
  | data (f : LFactor)
  | port (p : PDef) (kind : FormalRV.PPM.Prog.PKind)
  deriving DecidableEq

/-- A resolved read: a definition's value, or the cell of a kept register. -/
inductive RRead where
  | bits (d : Def)
  | src (reg : FormalRV.QParamPPM.CReg) (idx : IdxExpr)
  deriving DecidableEq

/-- A resolved leaf.  A measurement and a preparation carry their labels; a measurement into a
kept register also stores its outcome. -/
inductive RLeaf where
  | measure (ops : List ROperand) (dst : CSite) (l : Nat) (store : Bool)
  | frame (ops : List ROperand)
  | condFrame (r : RRead) (ops : List ROperand)
  | prepare (sp : FormalRV.QParamPPM.MagicSpecies) (slot : IdxExpr) (l : Nat)
  | rotate (neg : Bool) (ops : List ROperand) (exp magic al ah cl ch : IdxExpr)
  /-- A destructive readout of the block port definition `p` names, labelled `l` (docs §8.10). -/
  | readout (p : PDef) (kind : FormalRV.PPM.Prog.PKind) (dst : CSite) (l : Nat) (store : Bool)
  /-- A fused gate on the data factors `c t` (docs §8.11): it binds nothing. -/
  | fused (g : FormalRV.Compile.Passes.Select.FusedGate) (c : LFactor) (ts : LTarget)
  /-- The `H` gadget on the qubit of the `Z` factor `q` (docs §8.11): it binds nothing. -/
  | had (q : LFactor)
  /-- The teleported `CCZ` on the data factors `a b c` (docs §8.12): it binds nothing. -/
  | ccz (a b c : LFactor)
  deriving DecidableEq

/-- The bindings live where a loop or branch starts (`Δ.recs`, `Δ.ports`): allocation checks
its fresh names against their bands and blocks. -/
abbrev Live := List DEntry × List DPEntry

/-- VQECᴿ programs.  A symbolic branch carries its bracket and the names of its two one-trip
loops; a literal one keeps its live arm; an ascending loop carries its exports; a descending
loop its counter; a call its site label and whether it is a self-call. -/
inductive RProg where
  | skip
  | leaf (l : RLeaf)
  | seq (a b : RProg)
  | guard (r : RRead) (body : RProg)
  | ite (g : IdxExpr) (gv ev : String) (live : Live) (a b : RProg)
  | iteLit (a : RProg)
  | forRange (v : String) (lo hi : IdxExpr) (ex : List RExport) (live : Live) (body : RProg)
  | forDown (v kv : String) (hi : IdxExpr) (live : Live) (body : RProg)
  | call (g : String) (args : List IdxExpr) (δ : IdxExpr) (k : Nat) (self : Bool)
  deriving DecidableEq

/-- The operands of a request, resolved (`Layout.portTarget` without blocks): a data operand
must be in family `fam`; a port operand names its slot's latest preparation. -/
def rtarget (fam : String) (ports : List DPEntry) : List Operand → Option (List ROperand)
  | [] => some []
  | .data f :: ops => if f.lfam = fam then (rtarget fam ports ops).map (.data f :: ·) else none
  | .port e kind :: ops =>
      match dplookup e ports with
      | some p => (rtarget fam ports ops).map (.port p kind :: ·)
      | none => none

end FormalRV.Compile.Passes.Resolve
