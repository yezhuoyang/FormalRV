import FormalRV.Compile.Lowering.Loops.PortBarrierHistory
import FormalRV.Compile.Lowering.Scoped.Port.ScopedPortHistoryChoices

/-!
# Loop-port summary from exact scoped body histories

This module justifies the production loop-port summary from the common scoped body's exact histories: one
finite barrier list (`markers`, `ports`) accounts for arbitrarily many iterations and all guarded outcomes
(`supported`, `step`, `repeated`, `returned`). Caller ports retain their origins (`source_move`, `placed`,
`prepared_member`), and possibly overwritten ports cannot be read through barriers.
-/

namespace FormalRV.Compile.ScopedLoopPortReturn

open TranslationValidation (Environment)
open FormalRV.QEC.Parametric (IdxExpr)
open ScopedSequenceRecords (State)
open GuardedPreparationCursor (Cursor)
open SymbolicPorts (Tracks)

def markers (before after : State) : List (Option IdxExpr) :=
  (ScopedGuardReturn.ports before after).map (fun item ↦ LoopPortReturn.source item.entry)

def ports (depth : Nat) (lo hi : IdxExpr) (before after : State)
    (older : List ScopedPortRelocation.Export) : List ScopedPortRelocation.Export :=
  if ArtifactSurface.foldIndex (.sub hi lo) = .lit 0 then older
  else (markers before after).map (fun key ↦ ⟨.barrier key, depth⟩) ++ older

theorem source_move (offset : IdxExpr) (above : Nat) (entry : ScopedPortRelocation.Export) :
    LoopPortReturn.source (ScopedPortRelocation.move offset above entry).entry =
      LoopPortReturn.source entry.entry := by
  obtain ⟨entry, depth⟩ := entry
  cases entry <;> rfl

theorem supported (insideEnv outside : Environment)
    (delta : ScopedPortHistory.Delta insideEnv offset above family
      before.position.bindings.ports after.position.bindings.ports input output) :
    ∃ writes, PortBarrierHistory.Supported outside (markers before after) writes ∧
      output = PortHistory.apply writes input := by
  obtain ⟨actual, shape, valid, active⟩ := delta
  refine ⟨ScopedPortHistory.writes actual, ?_, active⟩
  intro w member
  obtain ⟨item, itemMember, writeMember⟩ := List.mem_flatMap.mp member
  have escaped := LoopPortReturn.represented insideEnv outside family
    (ScopedPortRelocation.move offset above item.1).entry item.2 (valid item itemMember)
  rw [LoopPortReturn.escape, source_move] at escaped
  refine ⟨LoopPortReturn.source item.1.entry, ?_, ?_⟩
  · rw [markers, ScopedGuardReturn.ports_prefix shape]
    exact List.mem_map.mpr ⟨item.1, List.mem_map.mpr ⟨item, itemMember, rfl⟩, rfl⟩
  · cases key : LoopPortReturn.source item.1.entry with
    | none => rfl
    | some source =>
        rw [key] at escaped
        exact decide_eq_true (escaped w writeMember)

theorem step (insideEnv outside : Environment)
    (related : ScopedPortHistory.Relates insideEnv offset above
      before.position.bindings.ports after.position.bindings.ports input output)
    (tracked : Tracks outside input.family
      ((markers before after).map SymbolicPorts.Export.barrier ++ older) input.addressing.ancilla) :
    Tracks outside output.family
      ((markers before after).map SymbolicPorts.Export.barrier ++ older) output.addressing.ancilla
        :=
  by
  obtain ⟨writes, allowed, active⟩ := supported insideEnv outside related.2
  rw [related.1, active]
  exact PortBarrierHistory.absorb tracked writes allowed

theorem repeated (envs : Nat → Environment) (outside : Environment)
    (before after : State) (offset : IdxExpr) (above : Nat)
    (cursors : Nat → List Cursor) (count : Nat)
    (steps : ∀ i < count, ScopedPortHistory.Branches (envs i) offset above
      before.position.bindings.ports after.position.bindings.ports (cursors i) (cursors (i + 1)))
    (older : List SymbolicPorts.Export)
    (initial : ∀ c ∈ cursors 0, Tracks outside c.family older c.addressing.ancilla) :
    ∀ c ∈ cursors count, Tracks outside c.family
      ((markers before after).map SymbolicPorts.Export.barrier ++ older) c.addressing.ancilla := by
  induction count with
  | zero => exact fun c member ↦ PortBarrierHistory.initial (initial c member) _
  | succ count ih =>
      intro c member
      obtain ⟨input, inputMember, related⟩ := steps count (by omega) c member
      exact step (envs count) outside related
        (ih (fun i hi ↦ steps i (by omega)) input inputMember)

theorem placed (depth : Nat) (lo hi : IdxExpr) (before after : State)
    (older : List ScopedPortRelocation.Export) (offset : IdxExpr) (above : Nat) :
    ScopedPortRelocation.erase ((ports depth lo hi before after older).map
      (ScopedPortRelocation.move offset above)) =
      if ArtifactSurface.foldIndex (.sub hi lo) = .lit 0 then
        ScopedPortRelocation.erase (older.map (ScopedPortRelocation.move offset above))
      else (markers before after).map SymbolicPorts.Export.barrier ++
        ScopedPortRelocation.erase (older.map (ScopedPortRelocation.move offset above)) := by
  unfold ports
  split <;> simp [ScopedPortRelocation.erase, ScopedPortRelocation.move, List.map_map]

theorem returned (envs : Nat → Environment) (outside : Environment)
    (before after : State) (offset : IdxExpr) (above depth : Nat) (lo hi : IdxExpr)
    (cursors : Nat → List Cursor)
    (steps : ∀ i < outside.eval hi - outside.eval lo,
      ScopedPortHistory.Branches (envs i) offset above before.position.bindings.ports
        after.position.bindings.ports (cursors i) (cursors (i + 1)))
    (older : List ScopedPortRelocation.Export)
    (initial : ∀ c ∈ cursors 0, Tracks outside c.family
      (ScopedPortRelocation.erase (older.map (ScopedPortRelocation.move offset above)))
      c.addressing.ancilla) :
    ∀ c ∈ cursors (outside.eval hi - outside.eval lo), Tracks outside c.family
      (ScopedPortRelocation.erase ((ports depth lo hi before after older).map
        (ScopedPortRelocation.move offset above))) c.addressing.ancilla := by
  intro c member
  rw [placed]
  split
  · rename_i empty
    have zero : outside.eval hi - outside.eval lo = 0 :=
      LoopPortReturn.literal outside (.sub hi lo) 0 empty
    exact initial c (by simpa only [zero] using! member)
  · exact repeated envs outside before after offset above cursors _ steps _ initial c member

theorem prepared_member (depth : Nat) (lo hi : IdxExpr) (before after : State)
    (older : List ScopedPortRelocation.Export) (source patch : IdxExpr) (origin : Nat)
    (member : (⟨.prepared source patch, origin⟩ : ScopedPortRelocation.Export) ∈
      ports depth lo hi before after older) :
    (⟨.prepared source patch, origin⟩ : ScopedPortRelocation.Export) ∈ older := by
  unfold ports at member
  split at member
  · exact member
  · rcases List.mem_append.mp member with marker | old
    · obtain ⟨key, _, impossible⟩ := List.mem_map.mp marker
      have equal := congrArg ScopedPortRelocation.Export.entry impossible
      cases equal
    · exact old

#verify_clean source_move
#verify_clean supported
#verify_clean step
#verify_clean repeated
#verify_clean placed
#verify_clean returned
#verify_clean prepared_member

end FormalRV.Compile.ScopedLoopPortReturn
