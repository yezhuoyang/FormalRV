import FormalRV.Compile.Lowering.Scoped.OriginAllocationLedger
import FormalRV.Compile.Lowering.Walk.FamilyCompilerContext

/-!
# Scoped compiler context with allocation origins

This module defines the scoped compiler `State`, which keeps allocation origins and individual
reservations alongside retained record families, with the allocation invariant `Allocated` and the
combined `Invariant`. Preparation updates all of them together, even on a skipped guard
(`State.prepare`, `lowerPrepare`, `State.write`, `State.writeFamily`, `State.enter`, `State.place`,
with matching `Allocated` and `Invariant` lemmas). Erasure (`State.toFamily`,
`State.prepare_toFamily`, `State.write_toFamily`, `State.writeFamily_toFamily`) connects its
operations to the checked family-context semantics.
-/

namespace FormalRV.Compile.ScopedAllocationContext

open FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open OriginAllocationLedger (Reservation Covers Separated)

structure State where
  ports : List ScopedPortRelocation.Export := []
  records : List RecordFamilies.Export := []
  next : IdxExpr := .lit 0
  ledger : List Reservation := []

def State.toFamily (state : State) : FamilyCompilerContext.State :=
  ⟨ScopedPortRelocation.erase state.ports, state.records, state.next⟩

def State.prepare (state : State) (depth : Nat) (certain : Bool) (species : MagicSpecies)
    (source : IdxExpr) : State :=
  let count := PreparationExecution.arity species
  { state with
    ports := ScopedPortRelocation.prepare depth certain source state.next count ++ state.ports
    next := .add state.next (.lit count)
    ledger := OriginAllocationLedger.reserve depth state.next count :: state.ledger }

def lowerPrepare (state : State) (depth : Nat) (certain : Bool) : QParamPPMAST → Option State
  | .prepMagic species source => do
      let index ← SourceIndex.lower source
      return state.prepare depth certain species index
  | _ => none

def State.write (state : State) (entry : SymbolicRecordLookup.Entry) : State :=
  { state with records := .scalar entry :: state.records }

def State.writeFamily (state : State) (family : RecordFamilies.Family) : State :=
  { state with records := .loop family :: state.records }

structure Allocated (env : Environment) (above depth : Nat) (state : State) : Prop where
  covered : Covers env state.ledger state.ports
  separated : Separated env above state.ledger
  room : ∀ r ∈ state.ledger, (above < r.depth ↔ above < depth) →
    env.eval r.band.hi ≤ env.eval state.next

theorem allocated_empty (env : Environment) (above depth : Nat) :
    Allocated env above depth ({} : State) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [Covers, Separated]

theorem Allocated.prepare (valid : Allocated env above depth state) (certain : Bool)
    (species : MagicSpecies) (source : IdxExpr) :
    Allocated env above depth (state.prepare depth certain species source) := by
  refine ⟨OriginAllocationLedger.covers_prepare env state.ledger state.ports valid.covered
    depth certain source state.next _,
    OriginAllocationLedger.separated_prepare env above state.ledger valid.separated depth
      state.next _ valid.room, ?_⟩
  intro r member region
  rcases List.mem_cons.mp member with rfl | member
  · exact le_rfl
  · have old := valid.room r member region
    change env.eval r.band.hi ≤ env.eval state.next + PreparationExecution.arity species
    omega

theorem Allocated.lowerPrepare (valid : Allocated env above depth state) (certain : Bool)
    (program : QParamPPMAST) (after : State)
    (accepted : ScopedAllocationContext.lowerPrepare state depth certain program = some after) :
    Allocated env above depth after := by
  cases program <;> try { cases accepted }
  rename_i species source
  cases indexed : SourceIndex.lower source with
  | none => simp [ScopedAllocationContext.lowerPrepare, indexed] at accepted
  | some index =>
      have equal : state.prepare depth certain species index = after := by
        simpa [ScopedAllocationContext.lowerPrepare, indexed] using accepted
      rw [← equal]
      exact valid.prepare certain species index

theorem Allocated.write (valid : Allocated env above depth state)
    (entry : SymbolicRecordLookup.Entry) : Allocated env above depth (state.write entry) :=
  ⟨valid.covered, valid.separated, valid.room⟩

theorem Allocated.writeFamily (valid : Allocated env above depth state)
    (family : RecordFamilies.Family) : Allocated env above depth (state.writeFamily family) :=
  ⟨valid.covered, valid.separated, valid.room⟩

theorem Allocated.redepth (valid : Allocated env above depth state) (newDepth : Nat)
    (region : above < depth ↔ above < newDepth) : Allocated env above newDepth state :=
  ⟨valid.covered, valid.separated, fun r member same ↦
    valid.room r member (same.trans region.symm)⟩

def State.enter (state : State) : State := { state with next := .lit 0 }

theorem Allocated.enter (valid : Allocated env above oldDepth state) (depth : Nat)
    (freshDepth : above < depth) (imported : ∀ r ∈ state.ledger, r.depth ≤ above) :
    Allocated env above depth state.enter := by
  refine ⟨valid.covered, valid.separated, ?_⟩
  intro r member same
  have old := imported r member
  have new := same.mpr freshDepth
  omega

theorem Allocated.imports (valid : Allocated env above depth state) (oldDepth : depth ≤ above) :
    OriginAllocationLedger.Imports env above state.next state.ledger := by
  intro r member old
  exact valid.room r member (by omega)

def State.place (state : State) (base : IdxExpr) (above : Nat) : State :=
  { state with
    ports := state.ports.map (ScopedPortRelocation.move base above)
    ledger := state.ledger.map (OriginAllocationLedger.move base above)
    next := .add base state.next }

theorem Allocated.place (valid : Allocated env above depth state) (base : IdxExpr)
    (nextAbove nextDepth : Nat) (freshDepth : above < depth)
    (imports : OriginAllocationLedger.Imports env above base state.ledger) :
    Allocated env nextAbove nextDepth (state.place base above) := by
  refine ⟨OriginAllocationLedger.covers_move env base above state.ledger state.ports valid.covered,
    OriginAllocationLedger.separated_move env base above nextAbove state.ledger
      valid.separated imports, ?_⟩
  intro r member _
  exact OriginAllocationLedger.ceiling_move env base state.next above state.ledger imports
    (fun r member shifted ↦ valid.room r member (by simp [shifted, freshDepth])) r member

theorem State.prepare_toFamily (state : State) (depth : Nat) (certain : Bool)
    (species : MagicSpecies) (source : IdxExpr) :
    (state.prepare depth certain species source).toFamily =
      state.toFamily.prepare certain species source := by
  have ports : ScopedPortRelocation.erase
      (ScopedPortRelocation.prepare depth certain source state.next
        (PreparationExecution.arity species) ++ state.ports) =
      PortPreparation.exports certain source state.next (PreparationExecution.arity species) ++
        ScopedPortRelocation.erase state.ports := by
    rw [ScopedPortRelocation.erase, List.map_append]
    rw [← ScopedPortRelocation.erase, ScopedPortRelocation.erase_prepare]
    rfl
  dsimp [State.prepare, State.toFamily, FamilyCompilerContext.State.prepare]
  rw [ports]

theorem State.write_toFamily (state : State) (entry : SymbolicRecordLookup.Entry) :
    (state.write entry).toFamily = state.toFamily.write entry := rfl

theorem State.writeFamily_toFamily (state : State) (family : RecordFamilies.Family) :
    (state.writeFamily family).toFamily = state.toFamily.writeFamily family := rfl

structure Invariant (env : Environment) (ctx : Instrument.Context) (base : IdxExpr)
    (above depth : Nat) (state : State) (cursor : Cursor) : Prop where
  semantics : FamilyCompilerContext.Invariant env ctx base state.toFamily cursor
  allocation : Allocated env above depth state

theorem Invariant.prepare (valid : Invariant env ctx base above depth state cursor)
    (certain taken : Bool) (species : MagicSpecies) (source : IdxExpr)
    (executes : certain = true → taken = true) :
    Invariant env ctx base above depth (state.prepare depth certain species source)
      (cursor.prepare taken species (env.eval source)) := by
  refine ⟨?_, valid.allocation.prepare certain species source⟩
  rw [State.prepare_toFamily]
  exact valid.semantics.prepare certain taken species source executes

theorem Invariant.write (valid : Invariant env ctx base above depth state cursor)
    (entry : SymbolicRecordLookup.Entry) (taken : Bool)
    (executes : entry.certain = true → taken = true) :
    Invariant env ctx base above depth (state.write entry)
      (cursor.write taken entry.reg (env.eval entry.index) (entry.band.at env)) :=
  ⟨valid.semantics.write entry taken executes, valid.allocation.write entry⟩

theorem Invariant.writeFamily (valid : Invariant env ctx base above depth state cursor)
    (family : RecordFamilies.Family) (taken : RecordFamilies.Outcomes)
    (executes : RecordFamilies.Known env (.loop family) taken) :
    Invariant env ctx base above depth (state.writeFamily family)
      (FamilyCompilerContext.writeFamily cursor env family taken) :=
  ⟨valid.semantics.writeFamily family taken executes, valid.allocation.writeFamily family⟩

theorem Invariant.factors (valid : Invariant env ctx base above depth state cursor)
    (code : FormalRV.QParamQEC.Syntax.CodeBlock) (positive : 0 < code.k)
    (family : cursor.family = "LogicalAncilla") (source : List PFactorS)
    (target : FormalRV.QParamQEC.Syntax.LTarget)
    (accepted : source.mapM (ScopedPortRelocation.lower code cursor.addressing.dataFamily base
      state.ports) = .ok target) :
    ExecutionMatch.groundSource code cursor.addressing ctx source =
      some (TranslationValidation.groundTarget env target) :=
  ScopedPortRelocation.list_sound code positive env ctx cursor base state.ports
    valid.semantics.scope family source target accepted

theorem Invariant.selector (valid : Invariant env ctx base above depth state cursor)
    {band : FormalRV.QParamQEC.Syntax.Band}
    (accepted : RecordFamilies.resolve env reg index state.records = .ok (some (band.at env))) :
    cursor.records.lookup reg (env.eval index) = some (band.at env) :=
  valid.semantics.selector accepted

#verify_clean allocated_empty
#verify_clean Allocated.prepare
#verify_clean Allocated.lowerPrepare
#verify_clean Allocated.write
#verify_clean Allocated.writeFamily
#verify_clean Allocated.redepth
#verify_clean Allocated.enter
#verify_clean Allocated.imports
#verify_clean Allocated.place
#verify_clean State.prepare_toFamily
#verify_clean State.write_toFamily
#verify_clean State.writeFamily_toFamily
#verify_clean Invariant.prepare
#verify_clean Invariant.write
#verify_clean Invariant.writeFamily
#verify_clean Invariant.factors
#verify_clean Invariant.selector

end FormalRV.Compile.ScopedAllocationContext
