import FormalRV.Examples.GE2021Round.LeafStorage
import FormalRV.Examples.GE2021Round.LeafServices
import FormalRV.QParamSpecSys.Relocation.RegisterOffsetAdmission
import FormalRV.QParamSpecSys.SourceAssembly.IdentitySourceSummary
import FormalRV.QParamSpecSys.SourceAssembly.ClockLifetimeContract
import FormalRV.QParamSpecSys.Services.ClockServices

/-! The real extraction leaf's proved resource interface at arbitrary register bases and
entry times. These constructors transport saved proofs; they do not run a resource checker
or expand a paper loop. A caller must still bind these transported operations to its actual
source call and establish whole-call exclusion, protocol composition and global SSA. -/
namespace FormalRV.Examples.GE2021Round.LeafReuse
open FormalRV.System.SysProg QParamSpecSys Resource LeafInput
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false

variable (quantum : Reg → Nat) (classical : CReg → Nat) (entry : Nat)

def relocated := leafOps.map (RegisterOffset.operation program.env quantum classical)
def operations := (relocated quantum classical).map (ClockTranslation.operation program.env entry)

def relocatedStorage := IdentityTransport.lifetimeContract
  (RegisterOffset.frameRenaming quantum classical) program.env program.env
  (RegisterOffset.images program.env quantum classical leafOps) LeafStorage.storage

noncomputable def storage : CallLifetimeContract.Certificate timing program.env specFields
    "surfaceRound" (0 + entry) (353800 + entry) (operations quantum classical entry) :=
  ClockLifetimeContract.shift (relocatedStorage quantum classical) entry

noncomputable def localProof := CallContractAssembly.LocalProof.ofStorage
  (storage quantum classical entry)

def services : GadgetServices.CertifiedGroup timing program.env
    (VerifiedResources.factoryDemand factories) :=
  ClockTranslation.group entry (IdentityTransport.group
    (RegisterOffset.frameRenaming quantum classical) timing factories
    ⟨LeafServices.parent, leafOps, LeafServices.admitted⟩ (relocated quantum classical)
    (RegisterOffset.images program.env quantum classical leafOps))

theorem services_operations : (services quantum classical entry).ops =
    operations quantum classical entry := rfl

theorem peak : (storage quantum classical entry).ledger.peak = 1358 := by
  rw [storage, ClockLifetimeContract.shift_peak]
  rfl

theorem borrowed_count :
    (SourceServices.localInputs program.env (operations quantum classical entry)).length = 729 := by
  rw [operations, ClockLifetimeContract.local_inputs, relocated]
  rw [IdentityTransport.local_inputs (RegisterOffset.frameRenaming quantum classical)
    program.env program.env (RegisterOffset.images program.env quantum classical leafOps),
    List.length_map]
  change (CallLifetimeContract.borrowed program.env
    (CallLifetimeContract.ordered program.env leafOps)).length = 729
  rw [ordered, borrowed_exact]
  exact borrowed_data.length_eq.trans (by simp [VerifiedResources.dataInputs])

theorem private_qubits : (storage quantum classical entry).ledger.peak -
    (SourceServices.localInputs program.env (operations quantum classical entry)).length = 629 := by
  rw [peak, borrowed_count]

theorem returns : (storage quantum classical entry).returned = 0 := rfl

theorem service_profile : (services quantum classical entry).reservation.profile =
    LeafServices.profile := rfl

#verify_clean storage
#verify_clean localProof
#verify_clean services
#verify_clean services_operations
#verify_clean peak
#verify_clean borrowed_count
#verify_clean private_qubits
#verify_clean returns
#verify_clean service_profile
end FormalRV.Examples.GE2021Round.LeafReuse
