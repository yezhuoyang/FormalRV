import FormalRV.Compile.Lowering.Records.CallSubstitution
import FormalRV.Compile.Lowering.Walk.CompilerContext

/-!
# Returning exported port and record bindings to the caller

This module returns exported bindings from a gadget to its caller: `port` and `record` rebase only the new
callee writes, and older caller bindings remain in their original frame. `represents`, `port_history` and
`ports` prove the returned port exports track the caller's active ports, and `record_writes`, `record_history`
and `records` do the same for records. Histories retain skipped writes and uncertain barriers, so the
statements cover all permitted outcome branches.
-/

namespace FormalRV.Compile.CallReturn

open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open CallSubstitution (index bind)

def port (args : List (String × IdxExpr)) (base : IdxExpr) :
    SymbolicPorts.Export → SymbolicPorts.Export
  | .prepared source patch => .prepared (index args source) (.add base (index args patch))
  | .barrier source => .barrier (source.map (index args))

def portWrite (base : Nat) (w : PortHistory.Write) : PortHistory.Write :=
  { w with port := (w.port.1, base + w.port.2.1, w.port.2.2) }

def portChunk (args : List (String × IdxExpr)) (base : IdxExpr) (env : Environment)
    (item : SymbolicPorts.Export × List PortHistory.Write) :=
  (port args base item.1, item.2.map (portWrite (env.eval base)))

theorem represents (env : Environment) (args : List (String × IdxExpr))
    (base : IdxExpr) (family : String) (e : SymbolicPorts.Export)
    (writes : List PortHistory.Write)
    (valid : SymbolicPorts.Represents (bind env args) family e writes) :
    SymbolicPorts.Represents env family (port args base e)
      (writes.map (portWrite (env.eval base))) := by
  cases e with
  | prepared source patch =>
      change writes = [_] at valid
      subst writes
      change ([⟨(bind env args).eval source,
        family, env.eval base + (bind env args).eval patch, 0⟩] : List PortHistory.Write) =
        [⟨env.eval (index args source), family,
          env.eval base + env.eval (index args patch), 0⟩]
      rw [CallSubstitution.index_eval, CallSubstitution.index_eval]
  | barrier source =>
      cases source with
      | none => trivial
      | some source =>
          intro w hw
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
          change v.source = env.eval (index args source)
          rw [CallSubstitution.index_eval]
          exact valid v hv

theorem port_history (env : Environment) (args : List (String × IdxExpr)) (base : IdxExpr)
    (actual : List (SymbolicPorts.Export × List PortHistory.Write)) :
    SymbolicPorts.history (actual.map (portChunk args base env)) =
      (SymbolicPorts.history actual).map (portWrite (env.eval base)) := by
  induction actual with
  | nil => rfl
  | cons item rest ih => simp_all [SymbolicPorts.history, portChunk]

theorem ports (env : Environment) (args : List (String × IdxExpr)) (base : IdxExpr)
    (family : String) (older : List SymbolicPorts.Export) (active : PortHistory.Map)
    (tracked : SymbolicPorts.Tracks env family older active)
    (actual : List (SymbolicPorts.Export × List PortHistory.Write))
    (valid : ∀ item ∈ actual, SymbolicPorts.Represents (bind env args) family item.1 item.2) :
    SymbolicPorts.Tracks env family (actual.map (fun item ↦ port args base item.1) ++ older)
      (PortHistory.apply ((SymbolicPorts.history actual).map (portWrite (env.eval base)))
        active) := by
  have result := tracked.prepend env family older active
    (actual.map (portChunk args base env)) (by
      intro item hi
      obtain ⟨original, ho, rfl⟩ := List.mem_map.mp hi
      exact represents env args base family original.1 original.2 (valid original ho))
  simpa only [List.map_map, portChunk, Function.comp_def, port_history] using! result

def record (args : List (String × IdxExpr)) (base : IdxExpr)
    (entry : SymbolicRecordLookup.Entry) : SymbolicRecordLookup.Entry :=
  { entry with
    index := index args entry.index
    band := ⟨.add base (index args entry.band.lo), .add base (index args entry.band.hi)⟩ }

def recordChunk (args : List (String × IdxExpr)) (base : IdxExpr)
    (item : SymbolicRecordLookup.Entry × Bool) := (record args base item.1, item.2)

theorem record_writes (env : Environment) (args : List (String × IdxExpr)) (base : IdxExpr)
    (entry : SymbolicRecordLookup.Entry) (taken : Bool) :
    SymbolicRecordLookup.writes env (record args base entry) taken =
      (SymbolicRecordLookup.writes (bind env args) entry taken).map
        (RecordLedger.shifted (env.eval base)) := by
  cases taken with
  | false => rfl
  | true =>
      change ([⟨entry.reg, env.eval (index args entry.index),
        env.eval base + env.eval (index args entry.band.lo),
        env.eval base + env.eval (index args entry.band.hi)⟩] : List RecordLedger.Write) =
        [⟨entry.reg, (bind env args).eval entry.index,
          env.eval base + (bind env args).eval entry.band.lo,
          env.eval base + (bind env args).eval entry.band.hi⟩]
      simp only [CallSubstitution.index_eval]

theorem record_history (env : Environment) (args : List (String × IdxExpr)) (base : IdxExpr)
    (actual : List (SymbolicRecordLookup.Entry × Bool)) :
    SymbolicRecordLookup.history env (actual.map (recordChunk args base)) =
      (SymbolicRecordLookup.history (bind env args) actual).map
        (RecordLedger.shifted (env.eval base)) := by
  induction actual with
  | nil => rfl
  | cons item rest ih =>
      simp_all [SymbolicRecordLookup.history, recordChunk, record_writes]

theorem records (env : Environment) (args : List (String × IdxExpr)) (base : IdxExpr)
    (older : List SymbolicRecordLookup.Entry) (cursor : Cursor)
    (tracked : RecordComposition.Tracks env older cursor)
    (actual : List (SymbolicRecordLookup.Entry × Bool))
    (known : ∀ item ∈ actual, item.1.certain = true → item.2 = true) :
    RecordComposition.Tracks env (actual.map (fun item ↦ record args base item.1) ++ older)
      { cursor with
        records := RecordLedger.apply
          ((SymbolicRecordLookup.history (bind env args) actual).map
            (RecordLedger.shifted (env.eval base))) cursor.records } := by
  obtain ⟨previous, initial, shape, certain, same⟩ := tracked
  refine ⟨actual.map (recordChunk args base) ++ previous, initial, ?_, ?_, ?_⟩
  · simp [recordChunk, shape, Function.comp_def]
  · intro item hi
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨original, ho, rfl⟩ := List.mem_map.mp hi
      exact known original ho
    · exact certain item hi
  · simp only [SymbolicRecordLookup.history, List.flatMap_append,
      RecordLedger.apply_append]
    change (RecordLedger.apply _ cursor.records).lookup = (RecordLedger.apply
      (SymbolicRecordLookup.history env (actual.map (recordChunk args base))) _).lookup
    rw [record_history]
    exact RecordComposition.apply_lookup_congr _ _ _ same

#verify_clean represents
#verify_clean port_history
#verify_clean ports
#verify_clean record_writes
#verify_clean record_history
#verify_clean records

end FormalRV.Compile.CallReturn
