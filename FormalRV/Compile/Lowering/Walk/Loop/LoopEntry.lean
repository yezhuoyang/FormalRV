import FormalRV.Compile.Lowering.Walk.PortPreparation
import FormalRV.Compile.Lowering.Records.RecordComposition

/-!
# Invalidated exports at loop entry

A repeated loop cannot inherit a pre-loop writer when a preceding iteration may replace it. `port`
and `record` invalidate an export; invalidated exports describe no known writes, so they are sound
for every incoming branch state (`empty_represents`, `ports`, `records`), and
`exported_port_refused` shows that lookup refuses them. A new unconditional preparation or write can
subsequently establish a usable binding (`prepare`).
-/

namespace FormalRV.Compile.LoopEntry

open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open SymbolicPorts (Export Represents)

def port : Export → Export
  | .prepared source _ => .barrier (some source)
  | .barrier source => .barrier source

theorem empty_represents (env : Environment) (family : String) (e : Export) :
    Represents env family (port e) [] := by
  cases e with
  | prepared source patch => simp [port, Represents]
  | barrier source => cases source <;> simp [port, Represents]

theorem ports (env : Environment) (family : String) (exports : List Export)
    (active : PortHistory.Map) : SymbolicPorts.Tracks env family (exports.map port) active := by
  refine ⟨exports.map (fun e ↦ (port e, [])), active, ?_, ?_, ?_⟩
  · simp
  · intro item hi
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hi
    exact empty_represents env family e
  · have empty : exports.flatMap (fun _ ↦ ([] : List PortHistory.Write)) = [] := by
      induction exports <;> simp_all
    simp [SymbolicPorts.history, List.flatMap_map, empty, PortHistory.apply]

theorem exported_port_refused (index : IdxExpr) (exports : List Export) :
    SymbolicPorts.resolve index (exports.map port) = .error () := by
  induction exports with
  | nil => rfl
  | cons e rest ih =>
      cases e with
      | prepared source patch =>
          cases hc : SymbolicRecordLookup.compare source index <;>
            simp [port, SymbolicPorts.resolve, hc, ih]
      | barrier source =>
          cases source with
          | none => rfl
          | some source =>
              cases hc : SymbolicRecordLookup.compare source index <;>
                simp [port, SymbolicPorts.resolve, hc, ih]

def record (e : SymbolicRecordLookup.Entry) : SymbolicRecordLookup.Entry :=
  { e with certain := false }

theorem records (env : Environment) (exports : List SymbolicRecordLookup.Entry)
    (cursor : Cursor) : RecordComposition.Tracks env (exports.map record) cursor := by
  refine ⟨exports.map (fun e ↦ (record e, false)), cursor.records, ?_, ?_, ?_⟩
  · simp
  · intro item hi
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hi
    simp [record]
  · have empty : exports.flatMap (fun _ ↦ ([] : List RecordLedger.Write)) = [] := by
      induction exports <;> simp_all
    simp [SymbolicRecordLookup.history, SymbolicRecordLookup.writes,
      List.flatMap_map, empty, RecordLedger.apply]

theorem prepare (env : Environment) (cursor : Cursor) (exports : List Export)
    (source patch : IdxExpr) (species : FormalRV.QParamPPM.MagicSpecies)
    (base : env.eval patch = cursor.reserved) :
    SymbolicPorts.Tracks env cursor.family
      (PortPreparation.exports true source patch (PreparationExecution.arity species) ++
        exports.map port)
      (cursor.prepare true species (env.eval source)).addressing.ancilla :=
  PortPreparation.prepare env cursor (exports.map port)
    (ports env cursor.family exports cursor.addressing.ancilla)
    true true source patch species (by simp) base

#verify_clean empty_represents
#verify_clean ports
#verify_clean exported_port_refused
#verify_clean records
#verify_clean prepare

end FormalRV.Compile.LoopEntry
