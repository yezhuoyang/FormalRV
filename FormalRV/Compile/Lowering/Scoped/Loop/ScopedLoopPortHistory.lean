import FormalRV.Compile.Lowering.Scoped.Loop.ScopedLoopPortReturn

/-! Exact active maps at retained-loop return. The fixed barrier exports represent the
actual accumulated writes from each predecessor path, including skipped preparations.
The returned history is generated from iteration deltas, not supplied by the caller. -/
namespace FormalRV.Compile.ScopedLoopPortHistory

open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open ScopedSequenceRecords (State)
open ScopedLoopPortReturn (markers ports)

theorem accumulated (envs : Nat → Environment) (outside : Environment)
    (before after : State) (offset : FormalRV.QEC.Parametric.IdxExpr) (above : Nat)
    (cursors : Nat → List Cursor) (count : Nat)
    (steps : ∀ i < count, ScopedPortHistory.Branches (envs i) offset above
      before.position.bindings.ports after.position.bindings.ports (cursors i) (cursors (i + 1))) :
    ∀ final ∈ cursors count, ∃ initial ∈ cursors 0, ∃ writes,
      final.family = initial.family ∧
      PortBarrierHistory.Supported outside (markers before after) writes ∧
      final.addressing.ancilla = PortHistory.apply writes initial.addressing.ancilla := by
  induction count with
  | zero =>
      intro final member
      exact ⟨final, member, [], rfl, by simp [PortBarrierHistory.Supported], rfl⟩
  | succ count ih =>
      intro final member
      obtain ⟨previous, present, family, delta⟩ := steps count (by omega) final member
      obtain ⟨initial, initialMember, old, oldFamily, oldSupport, oldMap⟩ :=
        ih (fun i inside ↦ steps i (by omega)) previous present
      obtain ⟨newer, newSupport, newMap⟩ :=
        ScopedLoopPortReturn.supported (envs count) outside delta
      exact ⟨initial, initialMember, newer ++ old, family.trans oldFamily,
        newSupport.append oldSupport, by rw [PortHistory.apply_append, ← oldMap]; exact newMap⟩

theorem pack_delta (env : Environment) (offset : FormalRV.QEC.Parametric.IdxExpr)
    (above depth : Nat) (markers : List (Option FormalRV.QEC.Parametric.IdxExpr))
    (older : List ScopedPortRelocation.Export) (writes : List PortHistory.Write)
    (support : PortBarrierHistory.Supported env markers writes) (family : String)
    (initial : PortHistory.Map) :
    ScopedPortHistory.Delta env offset above family older
      (markers.map (fun key ↦ ⟨.barrier key, depth⟩) ++ older) initial
      (PortHistory.apply writes initial) := by
  let actual := (PortBarrierHistory.pack env markers writes).map
    (fun item ↦ ((⟨item.1, depth⟩ : ScopedPortRelocation.Export), item.2))
  refine ⟨actual, ?_, ?_, ?_⟩
  · have shape := PortBarrierHistory.shape env markers writes
    simpa only [actual, List.map_map, Function.comp_def] using!
      congrArg (fun xs ↦ xs.map (fun e ↦ (⟨e, depth⟩ : ScopedPortRelocation.Export)) ++ older)
        shape.symm
  · intro item member
    obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp member
    have valid := PortBarrierHistory.valid env family markers writes original originalMember
    have tagged : original.1 ∈ markers.map SymbolicPorts.Export.barrier := by
      rw [← PortBarrierHistory.shape env markers writes]
      exact List.mem_map.mpr ⟨original, originalMember, rfl⟩
    obtain ⟨key, _, shape⟩ := List.mem_map.mp tagged
    rw [← shape] at valid ⊢
    exact valid
  · simpa only [actual, ScopedPortHistory.writes, List.flatMap_map, Function.comp_def] using!
      (PortBarrierHistory.apply env markers writes support initial).symm

theorem returned (envs : Nat → Environment) (outside : Environment)
    (before after : State) (offset : FormalRV.QEC.Parametric.IdxExpr) (above depth : Nat)
    (lo hi : FormalRV.QEC.Parametric.IdxExpr) (cursors : Nat → List Cursor)
    (steps : ∀ i < outside.eval hi - outside.eval lo,
      ScopedPortHistory.Branches (envs i) offset above before.position.bindings.ports
        after.position.bindings.ports (cursors i) (cursors (i + 1)))
    (older : List ScopedPortRelocation.Export) :
    ScopedPortHistory.Branches outside offset above older
      (ports depth lo hi before after older) (cursors 0)
      (cursors (outside.eval hi - outside.eval lo)) := by
  unfold ports
  split
  · rename_i empty
    have zero : outside.eval hi - outside.eval lo = 0 :=
      LoopPortReturn.literal outside (.sub hi lo) 0 empty
    intro final member
    exact ⟨final, by simpa only [zero] using! member, rfl,
      ScopedPortHistory.refl outside offset above final.family older final.addressing.ancilla⟩
  · intro final member
    obtain ⟨initial, initialMember, writes, family, support, same⟩ :=
      accumulated envs outside before after offset above cursors _ steps final member
    exact ⟨initial, initialMember, family, same ▸
      pack_delta outside offset above depth _ older writes support initial.family
        initial.addressing.ancilla⟩

#verify_clean accumulated
#verify_clean pack_delta
#verify_clean returned

end FormalRV.Compile.ScopedLoopPortHistory
