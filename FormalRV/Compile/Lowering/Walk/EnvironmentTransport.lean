import FormalRV.Compile.Lowering.Walk.Choice.ChoiceLowering

/-!
# Transport across administrative scalar bindings

This module defines extensional transport across administrative scalar bindings: `Equivalent` relates two
environments with the same scalar values, tables and resource counters, and `bind` adds an administrative
binding (`bind_equivalent`). The target environment is retained in measurement actions; only index-dependent
context assertions are transported (`Equivalent.ports`, `Equivalent.records`, `Equivalent.invariant`,
`Equivalent.sparse`, `Equivalent.conditions`, `Equivalent.branches`).
-/

namespace FormalRV.Compile.EnvironmentTransport

open TranslationValidation (Environment)
open FormalRV.QParamQEC.Syntax (Band)
open FormalRV.QEC.Parametric (IdxExpr)

structure Equivalent (a b : Environment) : Prop where
  scalars : (fun name ↦ (a.vars.lookup name).getD 0) =
    (fun name ↦ (b.vars.lookup name).getD 0)
  arrays : a.arrays = b.arrays
  physical : a.usedAncilla = b.usedAncilla
  syndrome : a.usedSyndrome = b.usedSyndrome
  record : a.usedRecord = b.usedRecord

theorem Equivalent.symm (h : Equivalent a b) : Equivalent b a :=
  ⟨h.scalars.symm, h.arrays.symm, h.physical.symm, h.syndrome.symm, h.record.symm⟩

theorem Equivalent.eval (h : Equivalent a b) (index : IdxExpr) : a.eval index = b.eval index := by
  simp only [Environment.eval, h.scalars, h.arrays]

theorem Equivalent.band (h : Equivalent a b) (band : Band) : band.at a = band.at b := by
  simp only [Band.at, h.eval]

def bind (env : Environment) (name : String) (value : Nat) : Environment :=
  { env with vars := (name, value) :: env.vars }

theorem bind_equivalent (env : Environment) (name : String) (value : Nat)
    (same : (env.vars.lookup name).getD 0 = value) : Equivalent (bind env name value) env := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  funext key
  by_cases equal : key = name
  · subst key
    simpa [bind, List.lookup] using! same.symm
  · simp [bind, List.lookup, beq_eq_false_iff_ne.mpr equal]

theorem Equivalent.represents (h : Equivalent a b) (entry : SymbolicPorts.Export) :
    SymbolicPorts.Represents a family entry writes ↔
      SymbolicPorts.Represents b family entry writes := by
  cases entry with
  | prepared source patch => simp only [SymbolicPorts.Represents, h.eval]
  | barrier source => cases source <;> simp only [SymbolicPorts.Represents, h.eval]

theorem Equivalent.ports (h : Equivalent a b) :
    SymbolicPorts.Tracks a family exports portMap ↔
      SymbolicPorts.Tracks b family exports portMap := by
  simp only [SymbolicPorts.Tracks, h.represents]

theorem Equivalent.record_history (h : Equivalent a b) (history) :
    SymbolicRecordLookup.history a history = SymbolicRecordLookup.history b history := by
  simp only [SymbolicRecordLookup.history, SymbolicRecordLookup.writes, h.eval, h.band]

theorem Equivalent.records (h : Equivalent a b) :
    RecordComposition.Tracks a entries cursor ↔ RecordComposition.Tracks b entries cursor := by
  simp only [RecordComposition.Tracks, h.record_history]

theorem Equivalent.invariant (h : Equivalent a b)
    (valid : LocalLowering.Invariant cfg a ctx state cursor) :
    LocalLowering.Invariant cfg b ctx state cursor := by
  refine ⟨⟨⟨valid.bindings.scope.scalars.trans h.scalars,
    valid.bindings.scope.arrays.trans h.arrays, ?_, h.ports.mp valid.bindings.scope.ports⟩,
    h.records.mp valid.bindings.records, ?_⟩, valid.family, valid.dataFamily, ?_, ?_, ?_, ?_,
    valid.names⟩
  · simpa only [h.eval] using! valid.bindings.scope.placement
  · simpa only [h.eval] using! valid.bindings.reserved
  · simpa only [h.eval] using! valid.recordCeiling
  · simpa only [h.eval, h.physical] using! valid.physicalFloor
  · simpa only [h.eval, h.syndrome] using! valid.syndromeFloor
  · simpa only [h.eval, h.record] using! valid.recordFloor

theorem Equivalent.sparse (h : Equivalent a b)
    (valid : HierarchicalLowering.SparseInvariant cfg a ctx state cursor) :
    HierarchicalLowering.SparseInvariant cfg b ctx state cursor := by
  refine ⟨by simpa only [h.eval] using! valid.bound, ?_⟩
  simpa only [HierarchicalLowering.staticCursor, h.eval] using! h.invariant valid.exact

theorem Equivalent.conditions (h : Equivalent a b) (op : LocalLowering.Op) :
    LocalLowering.LocalConditions cfg a decls op ↔
      LocalLowering.LocalConditions cfg b decls op := by
  have grounded : TranslationValidation.groundFactor a = TranslationValidation.groundFactor b := by
    funext factor
    simp only [TranslationValidation.groundFactor, h.eval]
  cases op <;> simp only [LocalLowering.LocalConditions, TranslationValidation.groundTarget,
    grounded, h.eval]

theorem Equivalent.branches (h : Equivalent a b)
    (histories : ContextHistory.Branches a before after inputs outputs) :
    ContextHistory.Branches b before after inputs outputs := by
  intro output member
  obtain ⟨input, inputMember, history, related⟩ := histories output member
  refine ⟨input, inputMember, history, ⟨⟨?_, related.valid.records⟩, related.ports,
    related.records, related.family, related.addressing, ?_⟩⟩
  · intro item member
    exact (h.represents item.1).mp (related.valid.ports item member)
  · simpa only [h.record_history] using! related.ledger

#verify_clean Equivalent.symm
#verify_clean Equivalent.eval
#verify_clean Equivalent.band
#verify_clean bind_equivalent
#verify_clean Equivalent.represents
#verify_clean Equivalent.ports
#verify_clean Equivalent.record_history
#verify_clean Equivalent.records
#verify_clean Equivalent.invariant
#verify_clean Equivalent.sparse
#verify_clean Equivalent.conditions
#verify_clean Equivalent.branches

end FormalRV.Compile.EnvironmentTransport
