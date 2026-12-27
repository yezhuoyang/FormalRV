import FormalRV.Compile.Lowering.Walk.FamilyCompilerContext
import FormalRV.Compile.Lowering.Walk.Hierarchical.HierarchicalSparse

/-!
# Sparse compiler context with record families

This module defines a joint sparse compiler context with parametric record families (`State`, `Invariant`).
The allocation boundary is separate from the ports active on each branch, as `staticCursor` shows. Factor and
record lookup use the actual cursor (`Invariant.factors`, `Invariant.selector`), while all four resource
floors are retained for subsequent compilation; `join` builds the invariant from the hierarchical sparse
invariant and port and record tracking.
-/

namespace FormalRV.Compile.FamilySparseContext

open FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.QParamQEC.Syntax (LTarget Band)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open LocalLowering (Config)

structure State where
  bindings : FamilyCompilerContext.State := {}
  physical : IdxExpr := .lit 0
  syndrome : IdxExpr := .lit 0
  record : IdxExpr := .lit 0
  serial : Nat := 0

def ofLocal (position : LocalLowering.State) (ports : List SymbolicPorts.Export)
    (records : List RecordFamilies.Export) : State :=
  { bindings := ⟨ports, records, position.bindings.next⟩
    physical := position.physical
    syndrome := position.syndrome
    record := position.record
    serial := position.serial }

def staticCursor (env : Environment) (state : State) (cursor : Cursor) : Cursor :=
  { cursor with reserved := env.eval state.bindings.next }

structure Invariant (cfg : Config) (env : Environment) (ctx : Instrument.Context)
    (state : State) (cursor : Cursor) : Prop where
  bound : cursor.reserved ≤ env.eval state.bindings.next
  bindings : FamilyCompilerContext.Invariant env ctx cfg.base state.bindings
    (staticCursor env state cursor)
  family : cursor.family = cfg.ancillaFamily
  dataFamily : cursor.addressing.dataFamily = cfg.dataFamily
  recordCeiling : ∀ pair ∈ cursor.records.used, pair.2 ≤ env.eval state.record
  physicalFloor : ∀ pair ∈ env.usedAncilla, pair.2 ≤ env.eval state.physical
  syndromeFloor : ∀ pair ∈ env.usedSyndrome, pair.2 ≤ env.eval state.syndrome
  recordFloor : ∀ pair ∈ env.usedRecord, pair.2 ≤ env.eval state.record
  names : ∀ serial : Nat, cfg.dataFamily ++ "Merged" ++ toString serial ≠ cfg.ancillaFamily

theorem join (cfg : Config) (env : Environment) (ctx : Instrument.Context)
    (position : LocalLowering.State) (cursor : Cursor)
    (valid : HierarchicalLowering.SparseInvariant cfg env ctx position cursor)
    (ports : List SymbolicPorts.Export) (records : List RecordFamilies.Export)
    (portHistory : SymbolicPorts.Tracks env cursor.family ports cursor.addressing.ancilla)
    (recordHistory : RecordFamilies.Tracks env records cursor.records) :
    Invariant cfg env ctx (ofLocal position ports records) cursor :=
  ⟨valid.bound,
    ⟨⟨valid.exact.bindings.scope.scalars, valid.exact.bindings.scope.arrays,
      valid.exact.bindings.scope.placement, portHistory⟩, recordHistory, rfl⟩,
    valid.exact.family, valid.exact.dataFamily, valid.exact.recordCeiling,
    valid.exact.physicalFloor, valid.exact.syndromeFloor, valid.exact.recordFloor,
    valid.exact.names⟩

theorem Invariant.scope (valid : Invariant cfg env ctx state cursor) :
    FactorCompilation.Scope env ctx cursor cfg.base state.bindings.ports :=
  ⟨valid.bindings.scope.scalars, valid.bindings.scope.arrays,
    valid.bindings.scope.placement, valid.bindings.scope.ports⟩

theorem Invariant.factors (valid : Invariant cfg env ctx state cursor)
    (positive : 0 < cfg.code.k) (source : List PFactorS) (target : LTarget)
    (accepted : source.mapM (FactorCompilation.lower cfg.code cfg.dataFamily cfg.ancillaFamily
      cfg.base state.bindings.ports) = .ok target) :
    ExecutionMatch.groundSource cfg.code cursor.addressing ctx source =
      some (TranslationValidation.groundTarget env target) := by
  apply FactorCompilation.list_sound cfg.code positive env ctx cursor cfg.base
    state.bindings.ports valid.scope source target
  simpa only [valid.family, valid.dataFamily] using! accepted

theorem Invariant.selector (valid : Invariant cfg env ctx state cursor)
    (reg : CReg) (index : IdxExpr) (band : Band)
    (accepted : RecordFamilies.resolve env reg index state.bindings.records =
      .ok (some (band.at env))) :
    cursor.records.lookup reg (env.eval index) = some (band.at env) :=
  valid.bindings.records.selector accepted

#verify_clean join
#verify_clean Invariant.scope
#verify_clean Invariant.factors
#verify_clean Invariant.selector

end FormalRV.Compile.FamilySparseContext
