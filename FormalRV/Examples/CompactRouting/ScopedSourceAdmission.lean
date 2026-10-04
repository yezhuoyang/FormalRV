import FormalRV.Examples.CompactRouting.BoundaryCounts
import FormalRV.QParamSpecSys.CallContracts.SourceEnvironmentLayout
import FormalRV.QParamSpecSys.CallContracts.SourceServicesFields
import FormalRV.QParamSpecSys.CallContracts.SourceServicesClock
import FormalRV.QParamSpecSys.SourceAssembly.SourceLoopAssembly
import FormalRV.QParamSpecSys.SourceAssembly.SourceAdmissionAssembly
import FormalRV.QParamSpecSys.Closed.ClosedEnvironmentClock

/-! Construct the compact mixed source loop from one closed seed per machine. Caller scope,
named specifications and clock offsets transport its saved local contracts before iteration.
-/
namespace FormalRV.Examples.CompactRouting.ScopedSourceAdmission
open QParamSpecSys FormalRV.System.SysProg Materialize AllCounts SourceLink
open FormalRV.QParamSys.Parser
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 3200000

def file (limited : Bool) (n : Nat) : SysFile := {output limited with witness := [("n", n)]}

def seedOption (limited : Bool) :=
  SourceServices.compile timing (output limited).gadgets [] (fields limited 0)
    (VerifiedResources.factoryDemand []) 8 [] [] 0 (body limited)

theorem seed_exists (limited : Bool) : (seedOption limited).isSome = true := by
  cases limited <;> decide +kernel

def seed (limited : Bool) := (seedOption limited).get (seed_exists limited)

theorem seed_completion (limited : Bool) :
    SourceCompletion.check timing (output limited).gadgets [] (fields limited 0)
      8 [] [] 0 (body limited) (period limited) = true := by
  cases limited <;> decide +kernel

theorem seed_registry (limited : Bool) :
    SourceEnvironmentGroups.registryClosed (seed limited).registry = true := by
  cases limited <;> decide +kernel

noncomputable def inScope (limited : Bool) (n i : Nat) :=
  SourceEnvironmentLayout.block (targetGlobals := [("n", n)]) (seed limited)
    (BindingExtension.empty _) [("i", i)] (BindingExtension.empty _)
    (seed_registry limited) 8 (period limited) (seed_completion limited)

theorem named_agreement (limited : Bool) (n : Nat) :
    SourceServicesFields.Agreement (fields limited 0) (fields limited n) "internalRoute" := by
  cases limited <;> constructor <;> rfl

theorem declared_agreement (limited : Bool) (n : Nat) :
    SourceServicesFields.DeclaredAgreement (output limited).gadgets
      (fields limited 0) (fields limited n) := by
  intro name found
  by_cases same : name = "internalRoute"
  · subst name
    exact named_agreement limited n
  have absent : ("internalRoute" == name) = false := by simp [Ne.symm same]
  have missing : ((output limited).gadgets.find? (fun gadget ↦ gadget.name == name)).isSome =
      false := by
    cases limited <;> simp [output, fast.program, slow.program, List.find?, absent]
  rw [missing] at found
  contradiction

theorem registry_agreement (limited : Bool) (n i : Nat) :
    ∀ name ∈ SourceServicesFields.registryNames (inScope limited n i).registry,
      SourceServicesFields.Agreement (fields limited 0) (fields limited n) name := by
  intro name member
  have names : SourceServicesFields.registryNames (inScope limited n i).registry =
      ["internalRoute"] := by cases limited <;> rfl
  rw [names, List.mem_singleton] at member
  subst name
  exact named_agreement limited n

noncomputable def localBlock (limited : Bool) (n i : Nat) :=
  SourceServicesFields.block (inScope limited n i) (declared_agreement limited n)
    (registry_agreement limited n i)

theorem local_actions (limited : Bool) (n i : Nat) :
    (localBlock limited n i).actions = (seed limited).actions := rfl

theorem local_groups (limited : Bool) (n i : Nat) :
    (localBlock limited n i).groups = (localBlock limited n 0).groups := rfl

theorem seed_actions (limited : Bool) :
    (seed limited).actions = BoundaryCounts.actions limited := by cases limited <;> rfl

def seedMemory (limited : Bool) :=
  SourceAdmissionAssembly.copyMemoryActions (BoundaryCounts.saved limited) (seed limited).actions
    (seed_actions limited).symm

noncomputable def localMemory (limited : Bool) (n : Nat) :
    CallMemory.Certificate timing (file limited n).env (localBlock limited n 0).actions inputs :=
  ClosedOperationEnvironment.memory env (file limited n).env (seedMemory limited)
    (SourceEnvironmentLayout.actions_closed (seed limited).layout)

theorem local_return (limited : Bool) (n : Nat) :
    ClosedCallMemoryEpoch.Boundary inputs (period limited) 4 (localMemory limited n).final :=
  BoundaryCounts.returned limited

theorem local_deadline (limited : Bool) (n : Nat) :
    ∀ item ∈ CallMemory.unsorted (localBlock limited n 0).actions,
      item.time (file limited n).env ≤ period limited := by
  apply ClosedEnvironmentClock.deadline env (file limited n).env (seed limited).actions
    (SourceEnvironmentLayout.actions_closed (seed limited).layout) (period limited)
  rw [seed_actions]
  exact BoundaryCounts.deadline limited

theorem local_envelope (limited : Bool) (n : Nat) :
    ReservationAdmission.parentFits (localBlock limited n 0).groups
      (AllCounts.group limited).reservation = true := by
  change ReservationAdmission.parentFits
    (SourceEnvironmentGroups.groups (seed limited).groups
      (SourceEnvironmentLayout.groups_closed (seed limited).layout)) _ = true
  rw [SourceEnvironmentGroups.parent_fit]
  cases limited <;> decide +kernel

noncomputable def family (limited : Bool) (n i : Nat) :
    SourceServices.Block timing (file limited n).gadgets (file limited n).witness
      (fields limited n) (VerifiedResources.factoryDemand []) [("i", 0 + i)] []
      (0 + i * period limited) (body limited) :=
  SourceServicesClock.block (localBlock limited n (0 + i)) (i * period limited)

noncomputable def block (limited : Bool) (n : Nat) :
    SourceServices.Block timing (file limited n).gadgets (file limited n).witness
      (fields limited n) (VerifiedResources.factoryDemand []) [] [] 0 (file limited n).body where
  groups := (SourceLoopAssembly.collect (family limited n) (List.range n)).groups
  actions := (SourceLoopAssembly.collect (family limited n) (List.range n)).actions
  registry := (SourceLoopAssembly.collect (family limited n) (List.range n)).registry
  layout := by
    change SourceServices.Layout _ _ _ _ _ _ _ _ (output limited).body _ _
    rw [source_shape]
    apply SourceServices.Layout.loop rfl
    exact (SourceLoopAssembly.collect (family limited n) (List.range n)).trips

theorem block_actions (limited : Bool) (n : Nat) :
    (block limited n).actions = CallMemoryIterations.actions
      (ClosedCallMemoryIterations.body (file limited n).env (period limited)
        (localBlock limited n 0).actions) n := by
  simp only [block, SourceLoopAssembly.collect_actions, family, SourceServicesClock.block,
    local_actions, CallMemoryIterations.actions, ClosedCallMemoryIterations.body]
  rfl

theorem block_groups (limited : Bool) (n : Nat) :
    (block limited n).groups =
      ClosedReservationIterations.groups (localBlock limited n 0).groups (period limited) n := by
  simp only [block, SourceLoopAssembly.collect_groups, family, SourceServicesClock.block,
    local_groups, ClosedReservationIterations.groups]
  rfl

theorem source_services (limited : Bool) (n : Nat) :
    Nonempty (SourceServices.Certificate timing (VerifiedResources.factoryDemand [])
      (fields limited n) (supply limited) (file limited n)) := by
  obtain ⟨checked, boundary⟩ := ClosedCallMemoryIterations.certificate
    (localMemory limited n) (local_return limited n) (local_deadline limited n) n
  let memory := SourceAdmissionAssembly.copyMemoryActions checked
    (block limited n).actions (block_actions limited n).symm
  have peak : memory.final.peak = 4 := Nat.le_antisymm boundary.peak boundary.sane
  refine ⟨SourceAdmissionAssembly.ofPeak timing (VerifiedResources.factoryDemand [])
    (fields limited n) (supply limited) (file limited n) (block limited n)
    (by cases limited <;> rfl) ?_ ⟨.lit 4, .lit 0, .lit 0, .lit 0⟩
    (by cases limited <;> rfl) rfl ⟨4, n * period limited⟩ (written_bounds limited n).1
    memory 4 peak (by cases limited <;> decide +kernel) (Nat.le_refl _)⟩
  rw [block_groups]
  exact ClosedReservationIterations.fits (localBlock limited n 0).groups
    (AllCounts.group limited).reservation (local_envelope limited n) (period limited)
    ⟨rfl, rfl⟩ (supply limited)
    (by intro axis; cases limited <;> cases axis <;> decide +kernel) n

theorem local_completion (limited : Bool) (n i : Nat) :
    SourceCompletion.check timing (output limited).gadgets [("n", n)] (fields limited n)
      8 [("i", i)] [] 0 (body limited) (period limited) = true := by
  rw [SourceServicesFields.completion (declared_agreement limited n)]
  exact SourceCompletionExtension.preserve (BindingExtension.empty _)
    (BindingExtension.empty _) (seed_completion limited)

theorem source_completion (limited : Bool) (n : Nat) :
    SourceCompletion.check timing (file limited n).gadgets (file limited n).witness
      (fields limited n) 9 [] [] 0 (file limited n).body (n * period limited) = true := by
  change SourceCompletion.check _ (output limited).gadgets [("n", n)] _ _ _ _ _
    (output limited).body _ = true
  rw [source_shape]
  change (List.range n).all (fun i ↦ SourceCompletion.check timing (output limited).gadgets
    [("n", n)] (fields limited n) 8 [("i", 0 + i)] [] (0 + i * period limited)
    (body limited) (n * period limited)) = true
  simp only [List.all_eq_true, Nat.zero_add]
  intro i member
  have moved : SourceCompletion.check timing (output limited).gadgets [("n", n)]
      (fields limited n) 8 [("i", i)] [] (0 + i * period limited) (body limited)
      (period limited + i * period limited) = true := by
    rw [SourceCompletionTransport.shift]
    exact local_completion limited n i
  simp only [Nat.zero_add] at moved
  apply SourceCompletionTransport.deadline_mono moved
  have room := Nat.mul_le_mul_right (period limited) (Nat.succ_le_of_lt (List.mem_range.mp member))
  simpa only [Nat.succ_mul, Nat.add_comm] using room

#verify_clean seed_exists
#verify_clean seed_completion
#verify_clean seed_registry
#verify_clean inScope
#verify_clean named_agreement
#verify_clean declared_agreement
#verify_clean registry_agreement
#verify_clean localBlock
#verify_clean local_actions
#verify_clean local_groups
#verify_clean seed_actions
#verify_clean seedMemory
#verify_clean localMemory
#verify_clean local_return
#verify_clean local_deadline
#verify_clean local_envelope
#verify_clean family
#verify_clean block
#verify_clean block_actions
#verify_clean block_groups
#verify_clean source_services
#verify_clean local_completion
#verify_clean source_completion

end FormalRV.Examples.CompactRouting.ScopedSourceAdmission
