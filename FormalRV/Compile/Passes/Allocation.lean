import FormalRV.Compile.Passes.QecSemantics

/-!
# The allocation ledger of a `.qec` program

The quantum semantics (`QecSemantics`) is ideal: `alloc` does nothing there, and every check
measurement uses an ancilla of its own that the semantics creates and releases.  This module
states what the physical and logical-ancilla allocations of a printed program must satisfy, as
an executable check over the same programs, independent of the quantum state.

**Qubits are virtual.**  An index names one qubit, allocated once (SSA); the machine layer
reuses physical qubits and routes them.  So the ledger asks:

* **Fresh.**  Every allocation site takes a band disjoint from every band allocated before it,
  in absolute indices (the frame's base plus the band): an `alloc`, the workspace an `extract`
  declares with `using ancilla[…]`, and the workspace of a `ppmrot`.  Logical-ancilla blocks
  (`alloc LogicalAncilla[…]`) likewise.
* **Allocated before use.**  The surgery helper a `prepare |+>` and a `merge` name, and the
  check ancillas a `merge` names, lie in a band allocated earlier and still in scope; so do the
  logical-ancilla blocks a delivery fills and every logical-ancilla block an operand names.
* **Sized.**  The helper is one qubit; a merge has one check ancilla per check measurement (two
  per round, as many as its outcome bits); an extraction's workspace has one qubit per
  stabilizer measurement (as many as its syndrome bits).

A runtime guard's body is walked unconditionally and its allocations leave scope after it, so
one walk covers every run: a run takes a subset of the walk's allocation sites, and each use it
makes is covered by an allocation it also makes.  Loops (whose trip counts are parameters) and
calls always run their bodies.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Allocation

open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Compile.Passes.QecSemantics (Env enter)

/-- A half-open interval `[lo, hi)` of absolute indices; empty when `hi ≤ lo`. -/
abbrev Iv := Nat × Nat

def Iv.empty (i : Iv) : Bool := decide (i.2 ≤ i.1)

/-- Two intervals share no index. -/
def Iv.apart (i j : Iv) : Bool := i.empty || j.empty || decide (i.2 ≤ j.1) || decide (j.2 ≤ i.1)

/-- Every index of `i` lies in `j`. -/
def Iv.inside (i j : Iv) : Bool := i.empty || (decide (j.1 ≤ i.1) && decide (i.2 ≤ j.2))

/-- What has been allocated: every physical and logical-ancilla band so far, and those a use
may name here. -/
structure Ledger where
  phys : List Iv := []
  log : List Iv := []
  physLive : List Iv := []
  logLive : List Iv := []

inductive AllocError where
  | reused (what : String)
  | unallocated (what : String)
  | size (what : String)
  | unsupported (what : String)
  | callFuel (name : String)
  | missingGadget (name : String)
  | callArity (name : String)
  deriving Repr

abbrev AResult := Except AllocError Ledger

def physIv (env : Env) (b : Band) : Iv := (env.physAt b.lo, env.physAt b.hi)

def logIv (env : Env) (b : Band) : Iv :=
  (env.frame.logical + env.eval b.lo, env.frame.logical + env.eval b.hi)

def width (env : Env) (b : Band) : Nat := env.eval b.hi - env.eval b.lo

def allocPhys (what : String) (i : Iv) (L : Ledger) : AResult :=
  if L.phys.all (Iv.apart i) then .ok { L with phys := i :: L.phys, physLive := i :: L.physLive }
  else .error (.reused what)

def allocLog (what : String) (i : Iv) (L : Ledger) : AResult :=
  if L.log.all (Iv.apart i) then .ok { L with log := i :: L.log, logLive := i :: L.logLive }
  else .error (.reused what)

def usePhys (what : String) (i : Iv) (L : Ledger) : AResult :=
  if L.physLive.any (Iv.inside i) then .ok L else .error (.unallocated what)

def useLog (what : String) (i : Iv) (L : Ledger) : AResult :=
  if L.logLive.any (Iv.inside i) then .ok L else .error (.unallocated what)

/-- Every logical-ancilla block an operand names is allocated and in scope. -/
def useTarget (what : String) (env : Env) (t : LTarget) (L : Ledger) : AResult :=
  if (env.target t).all (fun f ↦ f.1 != env.logicalFamily ||
      L.logLive.any (Iv.inside (f.2.1, f.2.1 + 1))) then .ok L
  else .error (.unallocated what)

def sized (what : String) (ok : Bool) (L : Ledger) : AResult :=
  if ok then .ok L else .error (.size what)

/-- One statement's allocations and uses. -/
def allocStmt (env : Env) : Stmt → Ledger → AResult
  | .alloc .phys b, L => allocPhys "alloc ancilla" (physIv env b) L
  | .alloc .logical b, L => allocLog "alloc LogicalAncilla" (logIv env b) L
  | .prepPlus b, L => do
      let L ← sized "prepare |+>: the surgery helper is one qubit" (width env b == 1) L
      usePhys "prepare |+>: helper" (physIv env b) L
  | .mergeOp t (some m), L => do
      let L ← sized "merge: the helper is one qubit" (width env m.manc == 1) L
      let L ← sized "merge: one check ancilla per check measurement"
        (width env m.mcheckAnc == width env m.mout) L
      let L ← usePhys "merge: helper" (physIv env m.manc) L
      let L ← usePhys "merge: check ancillas" (physIv env m.mcheckAnc) L
      useTarget "merge: operand block" env t L
  | .extract _ (some site), L =>
      match site.eanc with
      | some a => do
          let L ← sized "extract: one workspace qubit per stabilizer measurement"
            (width env a == width env site.edst) L
          allocPhys "extract workspace" (physIv env a) L
      | none => .error (.unallocated "extract: no workspace")
  | .split (some s), L => useTarget "split: operand block" env s.yields L
  | .decode _ _, L => .ok L
  | .frame t, L => useTarget "frame: operand block" env t L
  | .condFrame _ t, L => useTarget "frame: operand block" env t L
  | .ppmRot spec, L => do
      let L ← useTarget "ppmrot: axis block" env spec.raxis L
      allocPhys "ppmrot workspace" (physIv env spec.ranc) L
  | .magic _ _ (some b), L => useLog "magic: delivery blocks" (logIv env b) L
  | .prepState _ b, L => useLog "prepare state: delivery blocks" (logIv env b) L
  | .storeSrc _ _ _, L => .ok L
  | .measLogical f _, L => useTarget "measure: readout block" env [f] L
  | _, _ => .error (.unsupported "statement outside the R1 fragment")

abbrev ACall := Env → String → List IdxExpr → Ledger → AResult

def allocTrips (f : Nat → Ledger → AResult) : List Nat → Ledger → AResult
  | [], L => .ok L
  | j :: js, L => match f j L with
    | .error e => .error e
    | .ok L₁ => allocTrips f js L₁

/-- A program's allocations: a guard's body is walked, and its bands leave scope after it. -/
def allocBody (call : ACall) (env : Env) : Prog → Ledger → AResult
  | .skip, L => .ok L
  | .stmt i, L => allocStmt env i L
  | .seq a b, L => match allocBody call env a L with
    | .error e => .error e
    | .ok L₁ => allocBody call env b L₁
  | .forRange v lo hi body, L =>
      allocTrips (fun j ↦ allocBody call (env.bind v (env.eval lo + j)) body)
        (List.range (env.eval hi - env.eval lo)) L
  | .guard _ body, L => match allocBody call env body L with
    | .error e => .error e
    | .ok L₁ => .ok { L₁ with physLive := L.physLive, logLive := L.logLive }
  | .call name args, L => call env name args L

/-- Whole programs, calls entering the callee's frame as the quantum semantics does. -/
def allocRun (gadgets : List Gadget) : Nat → Env → Prog → Ledger → AResult
  | 0, env, p => allocBody (fun _ name _ _ ↦ .error (.callFuel name)) env p
  | fuel + 1, env, p => allocBody (fun caller name args L ↦
      match gadgets.find? (fun g ↦ g.gname == name) with
      | none => .error (.missingGadget name)
      | some g => match enter caller g args with
        | none => .error (.callArity name)
        | some callee => allocRun gadgets fuel callee g.gbody L) env p

/-- Every band allocated lies below the declared totals: `anc` physical ancillas and `blocks`
logical-ancilla blocks. -/
def withinTotals (anc blocks : Nat) (L : Ledger) : Bool :=
  L.phys.all (fun i ↦ i.empty || decide (i.2 ≤ anc)) &&
    L.log.all (fun i ↦ i.empty || decide (i.2 ≤ blocks))

/-- The logical-ancilla blocks a program header declares: the size of its logical-ancilla
family formal. -/
def logicalBlocks (formals : List Formal) : Option IdxExpr :=
  formals.findSome? fun f ↦ match f with
    | .fam _ count name => if name == "LogicalAncilla" then some count else none
    | .idx _ => none

/-- **The ledger of a printed program at a parameter point**: the walk succeeds and every band
fits the header's totals. -/
def ledgerOK (f : File) (env : Env) (fuel : Nat) : Bool :=
  match allocRun f.gadgets fuel env f.body {} with
  | .error _ => false
  | .ok L => withinTotals (f.progAnc.map env.eval |>.getD 0)
      ((logicalBlocks f.progFormals).map env.eval |>.getD 0) L

end FormalRV.Compile.Passes.Allocation
