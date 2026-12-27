import FormalRV.Compile.Lowering.Records.PortHistory
import FormalRV.Compile.Lowering.Records.SymbolicRecordLookup

/-!
# Symbolic prepared-port lookup with uncertainty barriers

This module defines symbolic prepared-port lookup with R1's uncertain-write barriers: an `Export` is a
prepared port or a barrier, and `Represents` makes each barrier stand for all writes it can hide, including
an empty skipped branch. `resolve` with `sound`, and `Tracks` with `Tracks.empty`, `Tracks.prepend` and
`Tracks.lookup`, show that a successful lookup is valid for every such history, not only the history where
a guard executes.
-/

namespace FormalRV.Compile.SymbolicPorts

open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open PortHistory (Write Map)

inductive Export where
  | prepared (source patch : IdxExpr)
  | barrier (source : Option IdxExpr)

def Represents (env : Environment) (family : String) : Export → List Write → Prop
  | .prepared source patch, writes =>
      writes = [⟨env.eval source, family, env.eval patch, 0⟩]
  | .barrier (some source), writes => ∀ w ∈ writes, w.source = env.eval source
  | .barrier none, _ => True

def resolve (index : IdxExpr) : List Export → Except Unit IdxExpr
  | [] => .error ()
  | .prepared source patch :: rest =>
      match SymbolicRecordLookup.compare source index with
      | .same _ => .ok patch
      | .apart _ => resolve index rest
      | .unknown => .error ()
  | .barrier (some source) :: rest =>
      match SymbolicRecordLookup.compare source index with
      | .apart _ => resolve index rest
      | _ => .error ()
  | .barrier none :: _ => .error ()

def history (actual : List (Export × List Write)) : List Write := actual.flatMap Prod.snd

theorem sound (env : Environment) (family : String) (index patch : IdxExpr)
    (actual : List (Export × List Write)) (initial : Map)
    (valid : ∀ item ∈ actual, Represents env family item.1 item.2)
    (accepted : resolve index (actual.map Prod.fst) = .ok patch) :
    PortHistory.apply (history actual) initial (env.eval index) =
      some (family, env.eval patch, 0) := by
  induction actual with
  | nil => simp [resolve] at accepted
  | cons item rest ih =>
      obtain ⟨e, writes⟩ := item
      have here := valid (e, writes) (by simp)
      have tail := ih (fun item hi ↦ valid item (by simp [hi]))
      change PortHistory.apply (writes ++ history rest) initial (env.eval index) = _
      rw [PortHistory.apply_append]
      cases e with
      | prepared source allocated =>
          change writes = [⟨env.eval source, family, env.eval allocated, 0⟩] at here
          subst writes
          cases hc : SymbolicRecordLookup.compare source index with
          | same law =>
              have equal : allocated = patch := by simpa [resolve, hc] using! accepted
              subst patch
              have indexEq : env.eval source = env.eval index := law _ _
              simp [PortHistory.apply, PortHistory.bind, indexEq]
          | apart law =>
              have different : env.eval index ≠ env.eval source := Ne.symm (law _ _)
              simpa [PortHistory.apply, PortHistory.bind, different] using!
                tail (by simpa [resolve, hc] using! accepted)
          | unknown => simp [resolve, hc] at accepted
      | barrier source =>
          cases source with
          | none => simp [resolve] at accepted
          | some source =>
              cases hc : SymbolicRecordLookup.compare source index with
              | same law => simp [resolve, hc] at accepted
              | unknown => simp [resolve, hc] at accepted
              | apart law =>
                  rw [PortHistory.absent writes _ _ (by
                    intro w hw
                    rw [here w hw]
                    exact Ne.symm (law _ _))]
                  exact tail (by simpa [resolve, hc] using! accepted)

def Tracks (env : Environment) (family : String) (exports : List Export) (ports : Map) : Prop :=
  ∃ actual initial, actual.map Prod.fst = exports ∧
    (∀ item ∈ actual, Represents env family item.1 item.2) ∧
    ports = PortHistory.apply (history actual) initial

theorem Tracks.empty (env : Environment) (family : String) (ports : Map) :
    Tracks env family [] ports := ⟨[], ports, rfl, by simp, rfl⟩

theorem Tracks.prepend (env : Environment) (family : String) (exports : List Export) (ports : Map)
    (tracked : Tracks env family exports ports) (newer : List (Export × List Write))
    (valid : ∀ item ∈ newer, Represents env family item.1 item.2) :
    Tracks env family (newer.map Prod.fst ++ exports)
      (PortHistory.apply (history newer) ports) := by
  obtain ⟨older, initial, shape, represented, same⟩ := tracked
  refine ⟨newer ++ older, initial, by simp [shape], ?_, ?_⟩
  · intro item hi
    rcases List.mem_append.mp hi with hi | hi
    · exact valid item hi
    · exact represented item hi
  · rw [same]
    simp [history, PortHistory.apply_append]

theorem Tracks.lookup (env : Environment) (family : String) (exports : List Export) (ports : Map)
    (tracked : Tracks env family exports ports) (index patch : IdxExpr)
    (accepted : resolve index exports = .ok patch) :
    ports (env.eval index) = some (family, env.eval patch, 0) := by
  obtain ⟨actual, initial, shape, represented, same⟩ := tracked
  rw [same]
  exact sound env family index patch actual initial represented (shape ▸ accepted)

#verify_clean sound
#verify_clean Tracks.empty
#verify_clean Tracks.prepend
#verify_clean Tracks.lookup

end FormalRV.Compile.SymbolicPorts
