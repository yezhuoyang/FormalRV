import FormalRV.Compile.Lowering.Loops.PortBarrierCollapse
import FormalRV.Compile.Lowering.Loops.LoopPortReturn

/-!
# Returned port context of a production loop

This module constructs the production loop's single returned port context from every real iteration history.
`copies` and `repeated_eq` describe the repeated barriers, `compress` collapses them to one copy, and
`returned` and `summary_tracks` supply the full tracking witness that factor compilation and later writes
require.
-/

namespace FormalRV.Compile.LoopPortContext

open TranslationValidation (Environment)
open FormalRV.QEC.Parametric (IdxExpr)
open LocalLowering (State)
open GuardedPreparationCursor (Cursor)
open SymbolicPorts (Export Tracks)

def copies (markers : List Export) : Nat → List Export
  | 0 => []
  | n + 1 => markers ++ copies markers n

theorem repeated_eq (markers older : List Export) (count : Nat) :
    LoopPortReturn.repeated markers count older = copies markers count ++ older := by
  induction count with
  | zero => rfl
  | succ n ih => simp only [LoopPortReturn.repeated, copies, ih, List.append_assoc]

theorem copy_member (markers : List (Option IdxExpr)) (count : Nat) (e : Export)
    (member : e ∈ copies (markers.map Export.barrier) count) :
    ∃ marker ∈ markers, e = .barrier marker := by
  induction count with
  | zero => simp [copies] at member
  | succ n ih =>
      rcases List.mem_append.mp member with here | rest
      · obtain ⟨marker, present, rfl⟩ := List.mem_map.mp here
        exact ⟨marker, present, rfl⟩
      · exact ih rest

theorem compress (env : Environment) (family : String) (markers : List (Option IdxExpr))
    (count : Nat) (older : List Export) (ports : PortHistory.Map)
    (tracked : Tracks env family
      (LoopPortReturn.repeated (markers.map Export.barrier) count older) ports) :
    Tracks env family (markers.map Export.barrier ++ older) ports := by
  rw [repeated_eq] at tracked
  exact PortBarrierCollapse.collapse env family markers _ older ports
    (copy_member markers count) tracked

theorem returned (envs : Nat → Environment) (outside : Environment) (before after : State)
    (cursors : Nat → List Cursor) (count : Nat)
    (steps : ∀ i < count, ContextHistory.Branches (envs i) before after
      (cursors i) (cursors (i + 1)))
    (older : List Export)
    (initial : ∀ c ∈ cursors 0, Tracks outside c.family older c.addressing.ancilla) :
    ∀ output ∈ cursors count, Tracks outside output.family
      ((ChoiceContext.ports before after).map LoopPortReturn.escape ++ older)
      output.addressing.ancilla := by
  intro output member
  obtain ⟨nodes, histories, input, last, runs⟩ :=
    CompiledLoopRecords.path envs before after cursors count steps output member
  have valid := LoopPortReturn.tracked envs outside before after nodes histories count runs
    older (initial (nodes 0) input)
  have collapsed := compress outside (nodes count).family
    ((ChoiceContext.ports before after).map LoopPortReturn.source) count older
    (nodes count).addressing.ancilla
    (by simpa only [List.map_map, Function.comp_def, LoopPortReturn.escape] using! valid)
  simpa only [List.map_map, Function.comp_def, LoopPortReturn.escape, last] using! collapsed

theorem summary_tracks (envs : Nat → Environment) (outside : Environment)
    (lo hi : IdxExpr) (before after : State) (cursors : Nat → List Cursor)
    (steps : ∀ i < outside.eval hi - outside.eval lo, ContextHistory.Branches (envs i)
      before after (cursors i) (cursors (i + 1)))
    (older : List Export)
    (initial : ∀ c ∈ cursors 0, Tracks outside c.family older c.addressing.ancilla) :
    ∀ output ∈ cursors (outside.eval hi - outside.eval lo), Tracks outside output.family
      (LoopPortReturn.summary lo hi before after older) output.addressing.ancilla := by
  unfold LoopPortReturn.summary
  split
  · rename_i empty
    have zero : outside.eval hi - outside.eval lo = 0 :=
      LoopPortReturn.literal outside (.sub hi lo) 0 empty
    simpa only [zero] using! initial
  · exact returned envs outside before after cursors _ steps older initial

#verify_clean repeated_eq
#verify_clean copy_member
#verify_clean compress
#verify_clean returned
#verify_clean summary_tracks

end FormalRV.Compile.LoopPortContext
