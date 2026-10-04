import FormalRV.Examples.GE2021PreparationShared.PlacementTemplate
import FormalRV.Examples.GE2021Round.LeafStorage
import FormalRV.Examples.GE2021Round.LeafServices
import FormalRV.QParamSpecSys.Relocation.ResourceRelocationBoundary
import FormalRV.QParamSpecSys.SourceAssembly.ClockLifetimeContract
import FormalRV.QParamSpecSys.Services.ClockServices
import FormalRV.QParamSpecSys.CallContracts.CallContractCoordinates
import FormalRV.QParamSpecSys.SourceAssembly.ClosedOperationEnvironment
import FormalRV.QParamSpecSys.CallContracts.SourceEnvironmentLayout
import FormalRV.QParamSpecSys.SourceAssembly.PrimitiveCallAssembly
import FormalRV.QParamSpecSys.Services.AlternativeServices

/-! Source-linked storage and service contracts for every preparation extraction call.
The caller supplies scope and disjoint placement; all internal obligations come from the saved
leaf proof. Each call exposes one reservation and one ownership summary, without loop expansion. -/
namespace FormalRV.Examples.GE2021PreparationShared.PlacementContract
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Materialize GE2021Round
open PlacementTemplate (ops relocated reference)
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false

def fields (globals : Bindings) :=
  ParametricResourceSpec.evaluate (envOf globals) Input.specExpressions
def budget : AuthoredResourceSpec.Budget := ⟨1457, 2132000⟩
def profile : GadgetServices.Profile := ⟨96, 0, 12, 192, 12, 20⟩
def parent (epoch : Nat) : GadgetServices.Reservation := ⟨epoch, epoch + 353800, profile⟩

theorem named (globals : Bindings) : AuthoredResourceSpec.readBudget (fields globals)
    "surfaceRoundLogicalAncilla_" = some budget := by rfl
theorem named_profile (globals : Bindings) : GadgetServiceSpec.readProfile (fields globals)
    "surfaceRoundLogicalAncilla" = some profile := by rfl

theorem closed (globals : Bindings) (data ancilla syndrome epoch : Nat) :
    (ops globals data ancilla syndrome epoch).all (opClosed []) = true :=
  SourceEnvironmentLayout.expanded_closed (PlacementTemplate.source globals data ancilla syndrome epoch [])

def relocatedStorage (data ancilla syndrome : Nat) (separate : data + 729 ≤ ancilla) :=
  ResourceTransport.lifetimeContract
    (BorrowedAncillaOperations.placement 729 data ancilla syndrome separate)
    Resource.program.env Resource.program.env (PlacementBounds.images data ancilla syndrome separate)
    LeafStorage.storage

noncomputable def shiftedStorage (data ancilla syndrome epoch : Nat)
    (separate : data + 729 ≤ ancilla) :=
  ClockLifetimeContract.shift (relocatedStorage data ancilla syndrome separate) epoch

noncomputable def normalizedStorage (globals : Bindings) (data ancilla syndrome epoch : Nat)
    (separate : data + 729 ≤ ancilla) :=
  CallContractCoordinates.operands (shiftedStorage data ancilla syndrome epoch separate)
    (ops globals data ancilla syndrome epoch)
    (PlacementTemplate.normalized globals data ancilla syndrome epoch)

noncomputable def scopedStorage (globals : Bindings) (data ancilla syndrome epoch : Nat)
    (separate : data + 729 ≤ ancilla) :=
  IdentityTransport.lifetimeContract OperandNormalization.identity Resource.program.env (envOf globals)
    (ClosedOperationEnvironment.images _ _ (ops globals data ancilla syndrome epoch)
      (closed globals data ancilla syndrome epoch))
    (normalizedStorage globals data ancilla syndrome epoch separate)

noncomputable def storage (globals : Bindings) (data ancilla syndrome epoch : Nat)
    (separate : data + 729 ≤ ancilla) :
    CallLifetimeContract.Certificate Input.timing (envOf globals) (fields globals)
      "surfaceRoundLogicalAncilla" epoch (epoch + 353800) (ops globals data ancilla syndrome epoch) :=
  ResourceTransport.namedContract
    (CallContractCoordinates.interval (scopedStorage globals data ancilla syndrome epoch separate)
      epoch (epoch + 353800) (Nat.zero_add _).symm (Nat.add_comm _ _))
    (fields globals) "surfaceRoundLogicalAncilla" budget (named globals) (by rfl)
    (by change 1457 ≤ 1457; decide +kernel) (by change 400000 ≤ 2132000; decide +kernel)

theorem peak (globals : Bindings) (data ancilla syndrome epoch : Nat)
    (separate : data + 729 ≤ ancilla) :
    (storage globals data ancilla syndrome epoch separate).ledger.peak = 1358 := by
  unfold storage ResourceTransport.namedContract
  rw [CallContractCoordinates.interval_ledger]
  unfold scopedStorage
  rw [CallContractCoordinates.identity_peak]
  unfold normalizedStorage
  rw [CallContractCoordinates.operands_ledger]
  unfold shiftedStorage
  rw [ClockLifetimeContract.shift_peak]
  rfl

noncomputable def localProof (globals : Bindings) (data ancilla syndrome epoch : Nat)
    (separate : data + 729 ≤ ancilla) :=
  CallContractAssembly.LocalProof.ofStorage (storage globals data ancilla syndrome epoch separate)

def relocatedServices (data ancilla syndrome : Nat) (separate : data + 729 ≤ ancilla) :=
  ResourceTransport.group (BorrowedAncillaOperations.placement 729 data ancilla syndrome separate)
    Resource.timing Resource.factories ⟨LeafServices.parent, LeafInput.leafOps, LeafServices.admitted⟩
    (relocated data ancilla syndrome) (PlacementBounds.images data ancilla syndrome separate)

def shiftedServices (data ancilla syndrome epoch : Nat) (separate : data + 729 ≤ ancilla) :=
  ClockTranslation.group epoch (relocatedServices data ancilla syndrome separate)

theorem services (globals : Bindings) (data ancilla syndrome epoch : Nat)
    (separate : data + 729 ≤ ancilla) :
    GadgetServices.check Input.timing (envOf globals) (VerifiedResources.factoryDemand [])
      (parent epoch) (ops globals data ancilla syndrome epoch) = true := by
  change GadgetServices.check Resource.timing (envOf globals) _ _ _ = true
  rw [IdentityTransport.service_check OperandNormalization.identity Resource.timing []
    (ClosedOperationEnvironment.images Resource.program.env (envOf globals)
      (ops globals data ancilla syndrome epoch) (closed globals data ancilla syndrome epoch))]
  rw [IdentityTransport.service_check OperandNormalization.identity Resource.timing []
    (OperandNormalization.images Resource.program.env (ops globals data ancilla syndrome epoch)),
    PlacementTemplate.normalized]
  exact (AlternativeServices.reframe (shiftedServices data ancilla syndrome epoch separate)
    (parent epoch) (by simp [parent])
    (by constructor <;> simp [shiftedServices, relocatedServices, ResourceTransport.group,
      ClockTranslation.group, ClockTranslation.reservation, LeafServices.parent, parent, Nat.add_comm])
    (by intro axis
        change LeafServices.profile.capacity axis ≤ profile.capacity axis
        cases axis <;> decide +kernel)).accepted

noncomputable def call (globals locals : Bindings) (active : List String) (offset : Nat)
    (data ancilla syndrome : IdxExpr) (time : Time)
    (fresh : active.contains "surfaceRoundLogicalAncilla" = false)
    (scope : ([data, ancilla, syndrome].all (exprClosed (locals ++ globals)) &&
      exprClosed (locals ++ globals) time.value) = true)
    (separate : data.eval (envOf (locals ++ globals)) + 729 ≤ ancilla.eval (envOf (locals ++ globals))) :
    SourceServices.Block Input.timing Input.program.gadgets globals (fields globals)
      (VerifiedResources.factoryDemand []) locals active offset
      (.call "surfaceRoundLogicalAncilla" [data, ancilla, syndrome] time) :=
  PrimitiveCallAssembly.close (gadget := Input.ancilla) (profile := profile)
    fresh (by rfl) scope (by rfl)
    (PlacementTemplate.source globals (data.eval (envOf (locals ++ globals)))
      (ancilla.eval (envOf (locals ++ globals))) (syndrome.eval (envOf (locals ++ globals)))
      (SourceCompletion.start globals locals offset time) ("surfaceRoundLogicalAncilla" :: active))
    (by rfl) (named_profile globals)
    (localProof globals _ _ _ _ separate) (services globals _ _ _ _ separate)

theorem no_private_returns (globals : Bindings) (data ancilla syndrome epoch : Nat)
    (separate : data + 729 ≤ ancilla) :
    CallLifetimeContract.retained
      (SourceServices.localInputs (envOf globals) (ops globals data ancilla syndrome epoch))
      (storage globals data ancilla syndrome epoch separate).ledger = [] :=
  List.eq_nil_of_length_eq_zero (storage globals data ancilla syndrome epoch separate).returnedCount

#verify_clean named
#verify_clean named_profile
#verify_clean closed
#verify_clean relocatedStorage
#verify_clean shiftedStorage
#verify_clean normalizedStorage
#verify_clean scopedStorage
#verify_clean storage
#verify_clean peak
#verify_clean localProof
#verify_clean relocatedServices
#verify_clean shiftedServices
#verify_clean services
#verify_clean call
#verify_clean no_private_returns
end FormalRV.Examples.GE2021PreparationShared.PlacementContract
