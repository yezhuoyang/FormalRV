import FormalRV.Examples.GE2021Round.RepetitionSource
import FormalRV.QParamSpecSys.CallContracts.CallContractCoordinates
import FormalRV.QParamSpecSys.SourceAssembly.PrimitiveCallAssembly

/-! The actual parametric source call reuses the saved extraction storage and service
proofs. Its caller sees one opaque reservation and one memory summary at every index. -/
namespace FormalRV.Examples.GE2021Round.RepetitionCall
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Materialize Resource
open RepetitionSource (file globals args callTime callOps)
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem closed (n i : Nat) : (callOps n i).all (opClosed []) = true :=
  SourceEnvironmentLayout.expanded_closed (RepetitionSource.call_source n i)

theorem callee_source (n i : Nat) : Expands (file n).gadgets (globals n)
    (SourceCompletion.arguments (globals n) [("i", i)] LeafInput.gadget args)
    ["surfaceRound"] (353800 * i) LeafInput.gadget.body (callOps n i) := by
  have saved := LeafTemplate.source (file n).gadgets (globals n)
    0 (728 * i) (728 * i) (353800 * i) ["surfaceRound"]
  simpa only [SourceCompletion.arguments, args, nexpr_eval, envOf, List.map_cons,
    List.map_nil, List.zip_cons_cons, List.zip_nil_left, List.find?_cons,
    Bool.true_eq, if_true, Option.map_some, Option.getD_some] using saved

noncomputable def originalStorage (n i : Nat) :=
  CallContractCoordinates.operands
    (LeafReuse.storage (Repetition.quantum i) (Repetition.classical i) (353800 * i))
    (callOps n i) (RepetitionSource.call_normalized n i)

noncomputable def movedStorage (n i : Nat) :=
  IdentityTransport.lifetimeContract OperandNormalization.identity program.env (file n).env
    (ClosedOperationEnvironment.images program.env (file n).env (callOps n i) (closed n i))
    (originalStorage n i)

noncomputable def storage (n i : Nat) : CallLifetimeContract.Certificate timing (file n).env
    specFields "surfaceRound" (353800 * i) (353800 * i + 353800) (callOps n i) :=
  CallContractCoordinates.interval (movedStorage n i) (353800 * i) (353800 * i + 353800)
    (Nat.zero_add _).symm (Nat.add_comm _ _)

theorem storage_peak (n i : Nat) : (storage n i).ledger.peak = 1358 := by
  unfold storage
  rw [CallContractCoordinates.interval_ledger]
  unfold movedStorage
  rw [CallContractCoordinates.identity_peak]
  unfold originalStorage
  rw [CallContractCoordinates.operands_ledger]
  exact LeafReuse.peak _ _ _

noncomputable def localProof (n i : Nat) : CallContractAssembly.LocalProof timing (file n).env
    (RepetitionInput.fields n) "surfaceRound" (353800 * i) (353800 * i + 353800)
    (callOps n i) ((callOps n i).map CallMemory.Action.primitive) :=
  (CallContractAssembly.LocalProof.ofStorage (storage n i)).withFields
    (RepetitionInput.fields n) (by rfl) (by rfl)

theorem exact_peak (n i : Nat) : (localProof n i).memory.final.peak = 1358 := storage_peak n i

theorem private_returns (n i : Nat) : CallLifetimeContract.retained
    (SourceServices.localInputs (file n).env (callOps n i))
      (localProof n i).storage.ledger = [] := by
  apply List.eq_nil_of_length_eq_zero
  exact (localProof n i).storage.returnedCount

def parent (i : Nat) : GadgetServices.Reservation :=
  ⟨353800 * i, 353800 * i + 353800, LeafServices.profile⟩

theorem services (n i : Nat) : GadgetServices.check timing (file n).env
    (VerifiedResources.factoryDemand []) (parent i) (callOps n i) = true := by
  rw [IdentityTransport.service_check OperandNormalization.identity timing []
    (ClosedOperationEnvironment.images program.env (file n).env (callOps n i) (closed n i))]
  rw [IdentityTransport.service_check OperandNormalization.identity timing []
    (OperandNormalization.images program.env (callOps n i)), RepetitionSource.call_normalized]
  have accepted := (LeafReuse.services (Repetition.quantum i) (Repetition.classical i)
    (353800 * i)).accepted
  simpa only [LeafReuse.services, IdentityTransport.group, ClockTranslation.group,
    ClockTranslation.reservation, LeafServices.parent, parent, Nat.zero_add, Nat.add_comm]
    using accepted

noncomputable def call (n i : Nat) : SourceServices.Block timing (file n).gadgets (globals n)
    (RepetitionInput.fields n) (VerifiedResources.factoryDemand []) [("i", i)] []
    (353800 * i) RepetitionSource.loopBody :=
  PrimitiveCallAssembly.close (gadget := LeafInput.gadget) (profile := LeafServices.profile)
    (by rfl) (RepetitionSource.found n) (by rfl) (by rfl)
    (by simpa only [SourceCompletion.start, callTime, Time.toNs, nexpr_eval, Nat.add_zero]
      using callee_source n i)
    LeafInput.plain (by rfl) (localProof n i) (services n i)

theorem exact_ops (n i : Nat) : (call n i).groups.flatMap GadgetServices.CertifiedGroup.ops =
    callOps n i := rfl

theorem one_reservation (n i : Nat) : (call n i).groups.map
    GadgetServices.CertifiedGroup.reservation = [parent i] := rfl

#verify_clean closed
#verify_clean callee_source
#verify_clean storage
#verify_clean storage_peak
#verify_clean localProof
#verify_clean exact_peak
#verify_clean private_returns
#verify_clean services
#verify_clean call
#verify_clean exact_ops
#verify_clean one_reservation
end FormalRV.Examples.GE2021Round.RepetitionCall
