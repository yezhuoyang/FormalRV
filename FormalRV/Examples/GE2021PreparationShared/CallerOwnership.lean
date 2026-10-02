import FormalRV.Examples.GE2021PreparationShared.CallerSource

/-! Six caller actions compose through ready-port Hoare rules. Preparation bodies
remain behind their contracts, and both explicit releases preserve the historical peak. -/
namespace FormalRV.Examples.GE2021PreparationShared.CallerOwnership
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Lifetimes
open CallMemoryRuleAssembly CallerMemory CallerSource
open EncoderInput (env)
set_option autoImplicit false
set_option Elab.async false

theorem ports_unique (base : Nat) : (ports base).Nodup := by
  apply List.Nodup.map _ List.nodup_range
  intro i j same
  exact Nat.add_left_cancel (congrArg Prod.snd same)

theorem gate_rule (base epoch : Nat) :
    Rule Input.timing env (CallMemory.events env [.primitive (gate base epoch)])
      (ports base) (ports base) epoch (epoch+40) 1358 := by
  have used : usedKeys env (gate base epoch) = [(.anc, base)] := by
    simp [gate, usedKeys, keysOf, siteKeys, siteKeysAt, nexpr_eval]
  apply OwnedUseRule.use_ports Input.timing env (gate base epoch) (ports base) epoch 1358
  · simp [shapeOK, gate, keysOf, siteKeys, siteKeysAt, workspaceKeys, validSites,
      nexpr_eval, unique]
  · rfl
  · rfl
  · rfl
  · rw [used]
    intro key member
    have same : key = (.anc, base) := List.mem_singleton.mp member
    rw [same]
    exact List.mem_map.mpr ⟨0, by simp, by simp⟩
  · rfl
  · exact Nat.zero_lt_succ _

theorem release_rule (base epoch : Nat) :
    Rule Input.timing env (CallMemory.events env [.primitive (release base epoch)])
      (ports base) [] epoch epoch 1358 := by
  have width : base + 728 + 1 - base = 729 := by omega
  apply OwnedReleaseRule.release_all Input.timing env (release base epoch) (.lit 729)
    (ports base) epoch 1358
  · rfl
  · rfl
  · decide
  · simp [release, keysOf, siteKeys, siteKeysAt, nexpr_eval, width, ports]
  · simp [ports, nexpr_eval]
  · simp [release, validSites, siteKeys, siteKeysAt, nexpr_eval, width]
  · exact ports_unique base
  · rfl

noncomputable def phase : Nat → List CallMemory.Action
  | 0 => [.call (summary 17 13 7)]
  | 1 => [.primitive (gate 17 11396327)]
  | 2 => [.primitive (release 17 11396367)]
  | 3 => [.call (summary 30000 40000 11396367)]
  | 4 => [.primitive (gate 30000 22792687)]
  | _ => [.primitive (release 30000 22792727)]

def boundaryPorts : Nat → List Key
  | 1 | 2 => ports 17
  | 4 | 5 => ports 30000
  | _ => []

def boundaryTime : Nat → Nat
  | 0 => 0
  | 1 => 11396327
  | 2 | 3 => 11396367
  | 4 => 22792687
  | _ => 22792727

theorem times_ordered : Monotone boundaryTime := by
  apply monotone_nat_of_le_succ
  intro i
  rcases i with _ | _ | _ | _ | _ | i <;> simp [boundaryTime]

theorem phase_rule (i : Nat) (inside : i < 6) :
    Rule Input.timing env (CallMemory.events env (phase i))
      (boundaryPorts i) (boundaryPorts (i+1)) (boundaryTime i) (boundaryTime (i+1)) 1358 := by
  interval_cases i
  · intro before incoming coherent
    exact prepare 17 13 7 before (incoming.later (by decide)) coherent
  · exact gate_rule 17 11396327
  · exact release_rule 17 11396367
  · exact prepare 30000 40000 11396367
  · exact gate_rule 30000 22792687
  · exact release_rule 30000 22792727

theorem exact_actions : CallMemoryIterations.actions phase 6 = CallerSource.block.actions := by
  rw [CallerSource.actions]
  rfl

theorem rule : Rule Input.timing env (CallMemory.events env CallerSource.block.actions)
    [] [] 0 22792727 1358 := by
  rw [← exact_actions]
  apply iterations phase boundaryPorts boundaryTime 1358 6 times_ordered
  · intro i inside
    interval_cases i <;> simp [boundaryPorts, ports]
  · exact phase_rule

/-- Canonical opaque ownership execution for the complete parsed two-call caller. -/
noncomputable def certificate :
    CallMemory.Certificate Input.timing env CallerSource.block.actions [] :=
  let saved := rule (CallMemory.initial [])
    (CallMemoryPortTransport.Boundary.of_closed
      (CallMemoryClosedFamily.initial_closed [] 1358 (by decide)))
    (PrimitiveCallMemoryPorts.initial [])
  let final := Classical.choose saved
  let facts := Classical.choose_spec saved
  ⟨final, facts.1, by rfl, facts.2.1.closed.frames⟩

theorem bounded_and_released : ∃ final,
    CallMemory.run Input.timing env (CallMemory.events env CallerSource.block.actions)
        (CallMemory.initial []) = some final ∧
      final.peak ≤ 1358 ∧ final.outside.live = [] ∧ final.frames = [] := by
  obtain ⟨final, ran, ready, _⟩ := rule (CallMemory.initial [])
    (CallMemoryPortTransport.Boundary.of_closed
      (CallMemoryClosedFamily.initial_closed [] 1358 (by decide)))
    (PrimitiveCallMemoryPorts.initial [])
  refine ⟨final, ran, ready.closed.peak, ?_, ready.closed.frames⟩
  exact List.map_eq_nil_iff.mp (List.perm_nil.mp ready.ports)

#verify_clean ports_unique
#verify_clean gate_rule
#verify_clean release_rule
#verify_clean times_ordered
#verify_clean phase_rule
#verify_clean exact_actions
#verify_clean rule
#verify_clean certificate
#verify_clean bounded_and_released
end FormalRV.Examples.GE2021PreparationShared.CallerOwnership
