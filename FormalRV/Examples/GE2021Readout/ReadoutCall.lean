import FormalRV.Examples.GE2021Readout.ReadoutStorage
import FormalRV.Examples.GE2021Readout.ReadoutReservations
import FormalRV.QParamSpecSys.SourceAssembly.ClosedCallSummaryValidity
import FormalRV.QParamSpecSys.CallMemory.ClosedCallMemoryOne
import FormalRV.QParamSpecSys.CallContracts.LocalContractOperations

/-! The whole readout is one source-bound call. Its caller checks one service reservation and
one private-memory frame, while the saved body retains all 243 certified extraction calls. -/
namespace FormalRV.Examples.GE2021Readout.ReadoutCall
open FormalRV.System.SysProg QParamSpecSys Materialize Lifetimes GadgetServices
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option Elab.async false

noncomputable def proof := LocalContractOperations.localProof ReadoutStorage.localProof
  (ReadoutSourceLayout.root.groups.flatMap CertifiedGroup.ops) ReadoutSourceLayout.root_exact.symm

noncomputable def contract : SymbolicCallContract.Contract
    (locals := []) (active := []) (offset := 0) (name := "readout")
    (args := ReadoutAssembly.arguments) (time := ⟨.lit 0, .ns⟩) (gadget := Input.readout)
    ReadoutSourceLayout.root where
  proof := proof
  profile := ExtractionContract.profile
  named := by decide +kernel
  admitted := ReadoutReservations.admitted

noncomputable def block : SourceServices.Block Input.timing Input.program.gadgets
    Input.program.witness Input.programFields (VerifiedResources.factoryDemand [])
    [] [] 0 Input.program.body :=
  SymbolicCallContract.closeProved (gadget := Input.readout) (by rfl) (by rfl)
    (by decide +kernel) (by decide +kernel) ReadoutSourceLayout.root contract

noncomputable def summary := SourceServices.memorySummary ReadoutStorage.storage ReadoutStorage.memory

theorem borrowed_eq : summary.borrowed =
    SourceServices.localInputs Input.program.env ReadoutAssembly.rootOps :=
  ClosedCallSummaryValidity.borrowed_eq ReadoutStorage.storage ReadoutStorage.memory

theorem private_eq : summary.privateKeys =
    (ReadoutAssembly.rootOps.flatMap (LifetimeFrame.opened Input.program.env)).eraseDups :=
  ClosedCallSummaryValidity.private_eq ReadoutStorage.storage ReadoutStorage.memory

theorem outputs_eq : summary.outputs = CallLifetimeContract.retained
    (SourceServices.localInputs Input.program.env ReadoutAssembly.rootOps)
    ReadoutStorage.storage.ledger :=
  ClosedCallSummaryValidity.outputs_eq ReadoutStorage.storage ReadoutStorage.memory

theorem slots_eq : summary.privateSlots = ReadoutStorage.memory.final.peak -
    (SourceServices.localInputs Input.program.env ReadoutAssembly.rootOps).length :=
  ClosedCallSummaryValidity.slots_eq ReadoutStorage.storage ReadoutStorage.memory

theorem actions : block.actions = [.call summary] :=
  congrArg (fun value ↦ [CallMemory.Action.call value])
    (LocalContractOperations.summary_preserved ReadoutStorage.localProof _
      ReadoutSourceLayout.root_exact.symm)

theorem reservations : block.groups.map CertifiedGroup.reservation = [ReadoutReservations.parent] :=
  rfl

theorem borrowed_count : summary.borrowed.length = 2187 := by
  rw [borrowed_eq]
  exact ReadoutPorts.exact_ports.length_eq.trans
    (by simp only [VerifiedResources.dataInputs, List.length_map, List.length_range])

theorem private_slots : summary.privateSlots = 684 := by
  rw [slots_eq, ReadoutStorage.memory_peak, ← borrowed_eq, borrowed_count]

theorem outputs : summary.outputs = [] :=
  ClosedCallSummaryValidity.outputs_nil ReadoutStorage.storage ReadoutStorage.memory rfl

theorem private_apart {key : Key} (opened : key ∈ summary.privateKeys)
    (input : key ∈ VerifiedResources.dataInputs 2187) : False := by
  rw [private_eq] at opened
  obtain ⟨op, member, allocated⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp opened)
  exact (LifetimeSelectionReturn.private_data 2187 ReadoutPorts.private_data
    op member key input).2 allocated

theorem valid : summary.valid = true := by
  apply ClosedCallSummaryValidity.valid ReadoutStorage.storage ReadoutStorage.memory outputs
  intro key borrowed opened
  apply private_apart (input := ReadoutPorts.exact_ports.mem_iff.mp borrowed)
  rw [private_eq]
  exact List.mem_eraseDups.mpr opened

theorem borrowed_in_data : summary.borrowed.all (ClosedCallMemoryOne.inData 2187) = true := by
  rw [borrowed_eq]
  apply List.all_eq_true.mpr
  intro key member
  have present := (ClosedCallMemoryOne.mem_data 2187 key).mp
    (ReadoutPorts.exact_ports.mem_iff.mp member)
  simp [ClosedCallMemoryOne.inData, present.1, present.2]

theorem private_outside_data : summary.privateKeys.all
    (fun key ↦ !ClosedCallMemoryOne.inData 2187 key) = true := by
  apply List.all_eq_true.mpr
  intro key member
  have absent : ¬ (key.1 = .data ∧ key.2 < 2187) := by
    intro present
    exact private_apart member ((ClosedCallMemoryOne.mem_data 2187 key).mpr present)
  cases value : ClosedCallMemoryOne.inData 2187 key with
  | false => rfl
  | true =>
      exact False.elim (absent (by simpa only [ClosedCallMemoryOne.inData,
        Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] using value))

noncomputable def memory := ClosedCallMemoryOne.certificate Input.timing Input.program.env 2187
  summary valid borrowed_in_data private_outside_data outputs

theorem peak : memory.final.peak = 2871 := by
  exact (ClosedCallMemoryOne.peak Input.timing Input.program.env 2187 summary valid
    borrowed_in_data private_outside_data outputs).trans (by rw [private_slots])

theorem services : ReservationAdmission.fits block.groups
    (MachineContract.capacity Input.supply) = true := by
  rw [← SourceReservationProjection.fits_eq _ _ reservations]
  decide +kernel

#verify_clean proof
#verify_clean contract
#verify_clean block
#verify_clean borrowed_eq
#verify_clean private_eq
#verify_clean outputs_eq
#verify_clean slots_eq
#verify_clean actions
#verify_clean reservations
#verify_clean borrowed_count
#verify_clean private_slots
#verify_clean outputs
#verify_clean private_apart
#verify_clean valid
#verify_clean borrowed_in_data
#verify_clean private_outside_data
#verify_clean memory
#verify_clean peak
#verify_clean services
end FormalRV.Examples.GE2021Readout.ReadoutCall
