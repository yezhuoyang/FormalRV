import FormalRV.Examples.GE2021PreparationShared.AncillaLeaf
import FormalRV.QParamSpecSys.Relocation.ResourceRelocationBoundary
import FormalRV.QParamSpecSys.Services.AlternativeServices
import FormalRV.QParamSpecSys.Public.PublicRoutingFromProtocol

/-! Bind the actual preparation helper's named public resource and ownership clauses to the
transported proof. The private identity range has 728 names but reserves 629 physical qubits.
All borrowed qubits survive, every private qubit is released, and no incoming route is needed. -/
namespace FormalRV.Examples.GE2021PreparationShared.AncillaBoundary
open FormalRV.System.SysProg QParamSpecSys GE2021Round
open AncillaLeaf (env placement images)
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false

def fields := ParametricResourceSpec.evaluate env Input.specExpressions
def declaration := ((Input.interfaces.find? (fun pair ↦
  pair.1 == "surfaceRoundLogicalAncilla")).get (by rfl)).2
def budget : AuthoredResourceSpec.Budget := ⟨1457, 2132000⟩
def profile : GadgetServices.Profile := ⟨96, 0, 12, 192, 12, 20⟩

theorem named_budget : AuthoredResourceSpec.readBudget fields
    "surfaceRoundLogicalAncilla_" = some budget := by rfl

theorem named_profile : GadgetServiceSpec.readProfile fields
    "surfaceRoundLogicalAncilla" = some profile := by rfl

def storage : CallLifetimeContract.Certificate Input.timing env fields
    "surfaceRoundLogicalAncilla" 0 353800 Input.operations :=
  ResourceTransport.namedContract AncillaLeaf.storage fields "surfaceRoundLogicalAncilla"
    budget named_budget (by rfl) (by decide +kernel) (by decide +kernel)

def localProof := CallContractAssembly.LocalProof.ofStorage storage
def borrowedKeys := LeafInput.borrowed.map placement.qubit
def privateKeys := LeafStorage.privateKeys.map placement.qubit
def summary : CallMemory.Summary := ⟨0, 353800, borrowedKeys, privateKeys,
  1358 - borrowedKeys.length, []⟩

theorem borrowed_exact : SourceServices.localInputs env Input.operations = borrowedKeys := by
  unfold SourceServices.localInputs
  rw [ResourceTransport.borrowed_image placement Resource.program.env env
    (ResourceTransport.operations_ordered placement Resource.program.env env images),
    LeafInput.ordered, LeafInput.borrowed_exact]
  rfl

theorem opened_exact : (Input.operations.flatMap (LifetimeFrame.opened env)).eraseDups =
    privateKeys := by
  rw [ResourceTransport.private_keys placement Resource.program.env env images,
    LeafStorage.opened_exact]
  rfl

theorem private_return : CallLifetimeContract.retained
    (SourceServices.localInputs env Input.operations) storage.ledger = [] :=
  List.eq_nil_of_length_eq_zero storage.returnedCount

theorem summary_exact : SourceServices.memorySummary storage localProof.memory = summary := by
  apply CallSummaryAssembly.summary_eq
  · exact borrowed_exact
  · exact opened_exact
  · exact AncillaLeaf.peak
  · exact private_return

theorem public_memory : GadgetInterfaceSpec.Matches declaration env summary := by
  constructor <;> decide +kernel

def memory : GadgetInterfaceSpec.MemoryEvidence declaration Input.timing env fields
    "surfaceRoundLogicalAncilla" 0 353800 Input.operations
    (Input.operations.map CallMemory.Action.primitive) where
  localProof := localProof
  publicInterface := by
    change GadgetInterfaceSpec.Matches declaration env
      (SourceServices.memorySummary storage localProof.memory)
    rw [summary_exact]
    exact public_memory

def services := AlternativeServices.reframe AncillaLeaf.services
  (⟨0, 353800, profile⟩ : GadgetServices.Reservation) (by decide +kernel)
  (by constructor <;> exact Nat.le_refl _)
  (by intro axis; cases axis <;> decide +kernel)

theorem ordered : CallLifetimeContract.ordered env Input.operations = Input.operations := by
  apply ResourceTransport.chronological placement Resource.program.env env images
  have chronological : Resource.raw.Pairwise (fun a b ↦
      a.startAt.toNs Resource.program.env ≤ b.startAt.toNs Resource.program.env) := by
    simpa only [Resource.schedule, ChronologicalIdentity.witness, IndexedSchedule.select,
      List.map_get_finRange] using Resource.schedule.chronological
  exact List.Pairwise.sublist (List.take_sublist _ _) chronological

theorem routing : PublicRoutingContract.Admitted Input.timing env
    (Input.operations.map CallMemory.Action.primitive) :=
  PublicRoutingFromProtocol.admitted AncillaLeaf.protocol rfl ordered

theorem compulsory_work (axis : MachineContract.Axis) :
    ProgramResourceBounds.work Input.timing env Resource.factories axis Input.operations =
      ProgramResourceBounds.work Resource.timing Resource.program.env Resource.factories
        axis LeafInput.leafOps :=
  ResourceTransport.work placement Resource.program.env env images axis

#verify_clean named_budget
#verify_clean named_profile
#verify_clean storage
#verify_clean borrowed_exact
#verify_clean opened_exact
#verify_clean private_return
#verify_clean summary_exact
#verify_clean public_memory
#verify_clean memory
#verify_clean services
#verify_clean ordered
#verify_clean routing
#verify_clean compulsory_work
end FormalRV.Examples.GE2021PreparationShared.AncillaBoundary
