import FormalRV.Compile.Lowering.Loops.LoopPortBarriers
import FormalRV.Compile.Lowering.Loops.CompiledLoopRecords
import FormalRV.Compile.Artifact.ArtifactSurface

/-!
# Port uncertainty barriers at loop exit

This module proves that the production loop exit keeps uncertainty barriers for newly prepared ports: constant
source slots keep precise barriers, and symbolic slots hide arbitrary writes. `prepend`, `tracked` and
`lookup` preserve the actual active ports, including skipped branches, while definite caller reads must cross
every barrier; `lookup_summary` shows that repeated iterations have the same lookup barrier as one symbolic
body `summary`.
-/

namespace FormalRV.Compile.LoopPortReturn

open TranslationValidation (Environment)
open FormalRV.QEC.Parametric (IdxExpr)
open GuardedPreparationCursor (Cursor)
open LocalLowering (State)
open SymbolicPorts (Export Tracks Represents)

theorem prepend (inside outside : Environment) (before after : State)
    (input output : Cursor) (history : ContextHistory.History)
    (related : ContextHistory.Relates inside before after input output history)
    (older : List Export) (tracked : Tracks outside input.family older input.addressing.ancilla) :
    Tracks outside output.family ((ChoiceContext.ports before after).map escape ++ older)
      output.addressing.ancilla := by
  let lifted := history.ports.map (fun item ↦ (escape item.1, item.2))
  have valid : ∀ item ∈ lifted, Represents outside input.family item.1 item.2 := by
    intro item member
    obtain ⟨original, present, rfl⟩ := List.mem_map.mp member
    exact represented inside outside input.family _ _ (related.valid.ports original present)
  have h := tracked.prepend outside input.family older input.addressing.ancilla lifted valid
  rw [related.family, related.addressing]
  simpa only [lifted, SymbolicPorts.history, List.map_map, List.flatMap_map,
    Function.comp_def, ChoiceContext.ports_prefix related.ports] using! h

theorem tracked (envs : Nat → Environment) (outside : Environment) (before after : State)
    (nodes : Nat → Cursor) (histories : Nat → ContextHistory.History) (count : Nat)
    (steps : ∀ i < count, ContextHistory.Relates (envs i) before after
      (nodes i) (nodes (i + 1)) (histories i))
    (older : List Export)
    (initial : Tracks outside (nodes 0).family older (nodes 0).addressing.ancilla) :
    Tracks outside (nodes count).family
      (repeated ((ChoiceContext.ports before after).map escape) count older)
      (nodes count).addressing.ancilla := by
  induction count with
  | zero => exact initial
  | succ count ih =>
      exact prepend (envs count) outside before after _ _ _
        (steps count (by omega)) _ (ih (fun i hi ↦ steps i (by omega)))

/-- The single body barrier used by production is sound for every final execution branch. -/
theorem lookup (envs : Nat → Environment) (outside : Environment) (before after : State)
    (cursors : Nat → List Cursor) (count : Nat)
    (steps : ∀ i < count, ContextHistory.Branches (envs i) before after
      (cursors i) (cursors (i + 1)))
    (older : List Export)
    (initial : ∀ c ∈ cursors 0, Tracks outside c.family older c.addressing.ancilla)
    (index patch : IdxExpr)
    (accepted : SymbolicPorts.resolve index
      ((ChoiceContext.ports before after).map escape ++ older) = .ok patch) :
    ∀ output ∈ cursors count, output.addressing.ancilla (outside.eval index) =
      some (output.family, outside.eval patch, 0) := by
  intro output member
  obtain ⟨nodes, histories, input, last, runs⟩ :=
    CompiledLoopRecords.path envs before after cursors count steps output member
  have valid := tracked envs outside before after nodes histories count runs older
    (initial (nodes 0) input)
  have accepted := accepted_repeat index patch
    ((ChoiceContext.ports before after).map source) older
    (by simpa only [List.map_map, Function.comp_def, escape] using! accepted) count
  have result := SymbolicPorts.Tracks.lookup outside (nodes count).family _ _ valid index patch
    (by simpa only [List.map_map, Function.comp_def, escape] using! accepted)
  simpa only [last] using! result

/-- Omit barriers only when the compiler proves that the loop is statically empty. -/
def summary (lo hi : IdxExpr) (before after : State) (older : List Export) : List Export :=
  if ArtifactSurface.foldIndex (.sub hi lo) = .lit 0 then older
  else (ChoiceContext.ports before after).map escape ++ older

theorem lookup_summary (envs : Nat → Environment) (outside : Environment)
    (lo hi : IdxExpr) (before after : State) (cursors : Nat → List Cursor)
    (steps : ∀ i < outside.eval hi - outside.eval lo, ContextHistory.Branches (envs i)
      before after (cursors i) (cursors (i + 1)))
    (older : List Export)
    (initial : ∀ c ∈ cursors 0, Tracks outside c.family older c.addressing.ancilla)
    (index patch : IdxExpr)
    (accepted : SymbolicPorts.resolve index (summary lo hi before after older) = .ok patch) :
    ∀ output ∈ cursors (outside.eval hi - outside.eval lo),
      output.addressing.ancilla (outside.eval index) =
        some (output.family, outside.eval patch, 0) := by
  unfold summary at accepted
  split at accepted
  · rename_i empty
    have zero : outside.eval hi - outside.eval lo = 0 := literal outside (.sub hi lo) 0 empty
    intro output member
    rw [zero] at member
    exact SymbolicPorts.Tracks.lookup outside output.family older output.addressing.ancilla
      (initial output member) index patch accepted
  · exact lookup envs outside before after cursors _ steps older initial index patch accepted

#verify_clean prepend
#verify_clean tracked
#verify_clean lookup
#verify_clean lookup_summary

end FormalRV.Compile.LoopPortReturn
