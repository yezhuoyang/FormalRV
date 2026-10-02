import FormalRV.Examples.NestedCompactRouting.SourceLink

/-! Assemble nested source services from the already certified closed leaf. Inner and outer
loops reuse its memory, return, service and completion contracts without replaying its body.
-/
namespace FormalRV.Examples.NestedCompactRouting.SourceAdmission
open QParamSpecSys FormalRV.System.SysProg Materialize CompactRouting.AllCounts SourceLink
open CompactRouting.ScopedSourceAdmission (seed seed_registry seed_completion seedMemory)
open FormalRV.QParamSys.Parser
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 3200000

noncomputable def inScope (limited : Bool) (n m i j : Nat) :=
  SourceEnvironmentLayout.block (targetGlobals := globals n m) (seed limited)
    (BindingExtension.empty _) [("j", j), ("i", i)] (BindingExtension.empty _)
    (seed_registry limited) 8 (period limited) (seed_completion limited)

theorem declared_agreement (limited : Bool) (n m : Nat) :
    SourceServicesFields.DeclaredAgreement (CompactRouting.SourceLink.output limited).gadgets
      (CompactRouting.SourceLink.fields limited 0) (fields limited n m) := by
  rw [fields_same]
  exact CompactRouting.ScopedSourceAdmission.declared_agreement limited (n * m)

theorem registry_agreement (limited : Bool) (n m i j : Nat) :
    ∀ name ∈ SourceServicesFields.registryNames (inScope limited n m i j).registry,
      SourceServicesFields.Agreement (CompactRouting.SourceLink.fields limited 0)
        (fields limited n m) name := by
  intro name member
  have names : SourceServicesFields.registryNames (inScope limited n m i j).registry =
      ["internalRoute"] := by cases limited <;> rfl
  rw [names, List.mem_singleton] at member
  subst name
  rw [fields_same]
  exact CompactRouting.ScopedSourceAdmission.named_agreement limited (n * m)

noncomputable def localBlock (limited : Bool) (n m i j : Nat) :=
  SourceServicesFields.block (inScope limited n m i j) (declared_agreement limited n m)
    (registry_agreement limited n m i j)

theorem local_actions (limited : Bool) (n m i j : Nat) :
    (localBlock limited n m i j).actions = (seed limited).actions := rfl

theorem local_groups (limited : Bool) (n m i j : Nat) :
    (localBlock limited n m i j).groups = (localBlock limited n m 0 0).groups := rfl

noncomputable def localMemory (limited : Bool) (n m : Nat) :
    CallMemory.Certificate timing (file limited n m).env (localBlock limited n m 0 0).actions
      inputs :=
  ClosedOperationEnvironment.memory env (file limited n m).env (seedMemory limited)
    (SourceEnvironmentLayout.actions_closed (seed limited).layout)

theorem local_return (limited : Bool) (n m : Nat) :
    ClosedCallMemoryEpoch.Boundary inputs (period limited) 4 (localMemory limited n m).final :=
  CompactRouting.BoundaryCounts.returned limited

theorem local_deadline (limited : Bool) (n m : Nat) :
    ∀ item ∈ CallMemory.unsorted (localBlock limited n m 0 0).actions,
      item.time (file limited n m).env ≤ period limited := by
  apply ClosedEnvironmentClock.deadline env (file limited n m).env (seed limited).actions
    (SourceEnvironmentLayout.actions_closed (seed limited).layout) (period limited)
  rw [CompactRouting.ScopedSourceAdmission.seed_actions]
  exact CompactRouting.BoundaryCounts.deadline limited

theorem local_envelope (limited : Bool) (n m : Nat) :
    ReservationAdmission.parentFits (localBlock limited n m 0 0).groups
      (group limited).reservation = true := by
  change ReservationAdmission.parentFits
    (SourceEnvironmentGroups.groups (seed limited).groups
      (SourceEnvironmentLayout.groups_closed (seed limited).layout)) _ = true
  rw [SourceEnvironmentGroups.parent_fit]
  cases limited <;> decide +kernel

noncomputable def family (limited : Bool) (n m i j : Nat) :
    SourceServices.Block timing (CompactRouting.SourceLink.output limited).gadgets (globals n m)
      (fields limited n m) (VerifiedResources.factoryDemand []) [("j", 0 + j), ("i", i)] []
      (i * (m * period limited) + j * period limited) (body limited) where
  groups := (localBlock limited n m i (0 + j)).groups.map
    (ClockTranslation.group (i * (m * period limited) + j * period limited))
  actions := (localBlock limited n m i (0 + j)).actions.map
    (CallMemoryClock.action (envOf (globals n m))
      (i * (m * period limited) + j * period limited))
  registry := (SourceServicesClock.block (localBlock limited n m i (0 + j))
    (i * (m * period limited) + j * period limited)).registry
  layout := by
    simpa only [Nat.zero_add] using (SourceServicesClock.block
      (localBlock limited n m i (0 + j))
      (i * (m * period limited) + j * period limited)).layout

noncomputable def inner (limited : Bool) (n m i : Nat) :
    SourceServices.Block timing (CompactRouting.SourceLink.output limited).gadgets (globals n m)
      (fields limited n m) (VerifiedResources.factoryDemand []) [("i", i)] []
      (i * (m * period limited))
      (.forRange "j" (.lit 0) (.var "m") ⟨.lit (period limited), .ns⟩ (body limited)) where
  groups := (SourceLoopAssembly.collect (family limited n m i) (List.range m)).groups
  actions := (SourceLoopAssembly.collect (family limited n m i) (List.range m)).actions
  registry := (SourceLoopAssembly.collect (family limited n m i) (List.range m)).registry
  layout := .loop rfl (SourceLoopAssembly.collect (family limited n m i) (List.range m)).trips

noncomputable def outerFamily (limited : Bool) (n m i : Nat) :
    SourceServices.Block timing (CompactRouting.SourceLink.output limited).gadgets (globals n m)
      (fields limited n m) (VerifiedResources.factoryDemand []) [("i", 0 + i)] []
      (0 + i * (m * period limited))
      (.forRange "j" (.lit 0) (.var "m") ⟨.lit (period limited), .ns⟩ (body limited)) where
  groups := (inner limited n m i).groups
  actions := (inner limited n m i).actions
  registry := (inner limited n m i).registry
  layout := by simpa only [Nat.zero_add] using (inner limited n m i).layout

noncomputable def block (limited : Bool) (n m : Nat) :
    SourceServices.Block timing (file limited n m).gadgets (file limited n m).witness
      (fields limited n m) (VerifiedResources.factoryDemand []) [] [] 0
      (file limited n m).body where
  groups := (SourceLoopAssembly.collect (outerFamily limited n m) (List.range n)).groups
  actions := (SourceLoopAssembly.collect (outerFamily limited n m) (List.range n)).actions
  registry := (SourceLoopAssembly.collect (outerFamily limited n m) (List.range n)).registry
  layout := by
    change SourceServices.Layout _ (output limited).gadgets _ _ _ _ _ _ (output limited).body _ _
    rw [source_shape, gadgets_same]
    exact .loop rfl (SourceLoopAssembly.collect (outerFamily limited n m) (List.range n)).trips

theorem block_actions (limited : Bool) (n m : Nat) :
    (block limited n m).actions = CallMemoryIterations.actions
      (ClosedCallMemoryIterations.body (file limited n m).env (period limited)
        (localBlock limited n m 0 0).actions) (n * m) := by
  simp only [block, SourceLoopAssembly.collect_actions, outerFamily, inner, family,
    SourceServicesClock.block, local_actions, CallMemoryIterations.actions,
    ClosedCallMemoryIterations.body]
  exact RectangularIterations.flatMap_clock n m (period limited)
    (fun epoch ↦ (seed limited).actions.map (CallMemoryClock.action (envOf (globals n m)) epoch))

theorem block_groups (limited : Bool) (n m : Nat) :
    (block limited n m).groups =
      ClosedReservationIterations.groups (localBlock limited n m 0 0).groups
        (period limited) (n * m) := by
  simp only [block, SourceLoopAssembly.collect_groups, outerFamily, inner, family,
    SourceServicesClock.block, local_groups, ClosedReservationIterations.groups]
  exact RectangularIterations.flatMap_clock n m (period limited)
    (fun epoch ↦ (localBlock limited n m 0 0).groups.map (ClockTranslation.group epoch))

theorem source_services (limited : Bool) (n m : Nat) :
    Nonempty (SourceServices.Certificate timing (VerifiedResources.factoryDemand [])
      (fields limited n m) (supply limited) (file limited n m)) := by
  obtain ⟨checked, boundary⟩ := ClosedCallMemoryIterations.certificate
    (localMemory limited n m) (local_return limited n m) (local_deadline limited n m) (n * m)
  let memory := SourceAdmissionAssembly.copyMemoryActions checked
    (block limited n m).actions (block_actions limited n m).symm
  have peak : memory.final.peak = 4 := Nat.le_antisymm boundary.peak boundary.sane
  refine ⟨SourceAdmissionAssembly.ofPeak timing (VerifiedResources.factoryDemand [])
    (fields limited n m) (supply limited) (file limited n m) (block limited n m)
    (by cases limited <;> rfl) ?_ ⟨.lit 4, .lit 0, .lit 0, .lit 0⟩
    (by cases limited <;> rfl) rfl ⟨4, n * m * period limited⟩ (written_bounds limited n m).1
    memory 4 peak (by cases limited <;> decide +kernel) (Nat.le_refl _)⟩
  rw [block_groups]
  exact ClosedReservationIterations.fits (localBlock limited n m 0 0).groups
    (group limited).reservation (local_envelope limited n m) (period limited)
    ⟨rfl, rfl⟩ (supply limited)
    (by intro axis; cases limited <;> cases axis <;> decide +kernel) (n * m)

theorem local_completion (limited : Bool) (n m i j : Nat) :
    SourceCompletion.check timing (output limited).gadgets (globals n m) (fields limited n m)
      8 [("j", j), ("i", i)] [] 0 (body limited) (period limited) = true := by
  rw [gadgets_same, SourceServicesFields.completion (declared_agreement limited n m)]
  exact SourceCompletionExtension.preserve (BindingExtension.empty _)
    (BindingExtension.empty _) (seed_completion limited)

theorem source_completion (limited : Bool) (n m : Nat) :
    SourceCompletion.check timing (file limited n m).gadgets (file limited n m).witness
      (fields limited n m) 10 [] [] 0 (file limited n m).body
      (n * m * period limited) = true := by
  change SourceCompletion.check _ (output limited).gadgets (globals n m) _ _ _ _ _
    (output limited).body _ = true
  rw [source_shape]
  change (List.range n).all (fun i ↦ (List.range m).all (fun j ↦
    SourceCompletion.check timing (output limited).gadgets (globals n m) (fields limited n m)
      8 [("j", 0 + j), ("i", 0 + i)] [] (0 + i * (m * period limited) + j * period limited)
      (body limited) (n * m * period limited))) = true
  simp only [List.all_eq_true, Nat.zero_add]
  intro i hi j hj
  have checked : SourceCompletion.check timing (output limited).gadgets (globals n m)
      (fields limited n m) 8 [("j", j), ("i", i)] []
      (0 + (i * (m * period limited) + j * period limited)) (body limited)
      (period limited + (i * (m * period limited) + j * period limited)) = true := by
    rw [SourceCompletionTransport.shift]
    exact local_completion limited n m i j
  simp only [Nat.zero_add] at checked
  apply SourceCompletionTransport.deadline_mono checked
  have index : i * m + j < n * m := calc
    _ < i * m + m := Nat.add_lt_add_left (List.mem_range.mp hj) _
    _ = (i + 1) * m := by simp only [Nat.add_mul, Nat.one_mul]
    _ ≤ n * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt (List.mem_range.mp hi))
  have room := Nat.mul_le_mul_right (period limited) (Nat.succ_le_of_lt index)
  simpa only [RectangularIterations.clock, Nat.succ_mul, Nat.add_comm] using room

#verify_clean inScope
#verify_clean declared_agreement
#verify_clean registry_agreement
#verify_clean localBlock
#verify_clean localMemory
#verify_clean local_return
#verify_clean local_deadline
#verify_clean local_envelope
#verify_clean family
#verify_clean inner
#verify_clean outerFamily
#verify_clean block
#verify_clean block_actions
#verify_clean block_groups
#verify_clean source_services
#verify_clean local_completion
#verify_clean source_completion
end FormalRV.Examples.NestedCompactRouting.SourceAdmission
