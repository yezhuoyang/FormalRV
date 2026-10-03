import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Source.Surface25ParsedSpec
import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Source.Surface25SourceCall
import FormalRV.QParamSpecSys.ClockLifetimeContract
import FormalRV.QParamSpecSys.CallContractCoordinates

/-! A complete source-bound opaque extraction call for every loop index. Named storage,
returned ancillas and all six service reservations are transported from one saved gadget.
Each call still owns its entire declared interval; caller composition remains separate. -/
namespace FormalRV.Audit.SystemPaperInputs.Surface25RepeatedCall
open FormalRV.System.SysProg FormalRV.QEC.Parametric FormalRV.QParamSpecSys Materialize
open Surface25Completion Surface25ServiceBounds
open Surface25RepeatedSource (file localOps args callTime)
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 64000000

def coordinateMap (i : Nat) := RegisterOffset.frameRenaming
  (Surface25RepeatedProtocol.quantum i) (Surface25RepeatedProtocol.classical i)

def relocated (i : Nat) := Surface25LocalMemory.bodyOps.map
  (RegisterOffset.operation program.env (Surface25RepeatedProtocol.quantum i)
    (Surface25RepeatedProtocol.classical i))

def shifted (i : Nat) := (relocated i).map (ClockTranslation.operation program.env (212175 * i))

theorem normalized (i : Nat) :
    (localOps i).map (OperandNormalization.operation program.env) = shifted i := by
  have q : Surface25SourceNormalization.qDelta 0 (624 * i) =
      Surface25RepeatedProtocol.quantum i := by
    funext reg; cases reg <;> rfl
  have c : Surface25SourceNormalization.cDelta 0 (624 * i) =
      Surface25RepeatedProtocol.classical i := by
    funext reg; cases reg <;> rfl
  unfold localOps shifted relocated
  rw [Surface25SourceNormalization.gadget, q, c]
#verify_clean normalized

def moved (i : Nat) := IdentityTransport.lifetimeContract (coordinateMap i) program.env program.env
  (RegisterOffset.images program.env (Surface25RepeatedProtocol.quantum i)
    (Surface25RepeatedProtocol.classical i) Surface25LocalMemory.bodyOps) Surface25LocalContract.storage
#verify_clean moved

noncomputable def storage (i : Nat) : CallLifetimeContract.Certificate timing program.env
    Surface25Completion.fields "surfaceRound" (212175 * i) (212175 * i + 202175) (localOps i) :=
  CallContractCoordinates.interval
    (CallContractCoordinates.operands (ClockLifetimeContract.shift (moved i) (212175 * i))
      (localOps i) (normalized i))
    (212175 * i) (212175 * i + 202175) (Nat.zero_add _).symm (Nat.add_comm _ _)
#verify_clean storage

theorem storage_peak (i : Nat) : (storage i).ledger.peak = 1133 := by
  unfold storage
  rw [CallContractCoordinates.interval_ledger, CallContractCoordinates.operands_ledger,
    ClockLifetimeContract.shift_peak]
  unfold moved
  rw [CallContractCoordinates.identity_peak]
  exact (CallContractCoordinates.primitive_peak Surface25LocalContract.storage).symm.trans
    Surface25LocalContract.exact_peak
#verify_clean storage_peak

noncomputable def localProof (i : Nat) : CallContractAssembly.LocalProof timing program.env
    Surface25ParsedSpec.fields "surfaceRound" (212175 * i) (212175 * i + 202175)
    (localOps i) ((localOps i).map CallMemory.Action.primitive) :=
  (CallContractAssembly.LocalProof.ofStorage (storage i)).withFields Surface25ParsedSpec.fields
    (by rfl) (by rfl)
#verify_clean localProof

theorem exact_peak (i : Nat) : (localProof i).memory.final.peak = 1133 := storage_peak i
#verify_clean exact_peak

theorem private_returns (i : Nat) : CallLifetimeContract.retained
    (SourceServices.localInputs program.env (localOps i)) (localProof i).storage.ledger = [] := by
  apply List.eq_nil_of_length_eq_zero
  exact (localProof i).storage.returnedCount
#verify_clean private_returns

def parent (i : Nat) : GadgetServices.Reservation :=
  ⟨212175 * i, 212175 * i + 202175, Surface25LocalServices.profile⟩

theorem services (i : Nat) : GadgetServices.check timing program.env
    (VerifiedResources.factoryDemand factories) (parent i) (localOps i) = true := by
  rw [IdentityTransport.service_check OperandNormalization.identity timing factories
    (OperandNormalization.images program.env (localOps i)), normalized]
  have translated := ClockTranslation.check_shift timing program.env (212175 * i) factories
    Surface25LocalServices.parent (relocated i)
  have rebase := IdentityTransport.service_check (coordinateMap i) timing factories
    (RegisterOffset.images program.env (Surface25RepeatedProtocol.quantum i)
      (Surface25RepeatedProtocol.classical i) Surface25LocalMemory.bodyOps) Surface25LocalServices.parent
  have accepted : GadgetServices.check timing program.env (VerifiedResources.factoryDemand factories)
      (ClockTranslation.reservation (212175 * i) Surface25LocalServices.parent) (shifted i) = true :=
    translated.trans (rebase.trans Surface25LocalServices.accepted)
  simpa only [ClockTranslation.reservation, Surface25LocalServices.parent, parent,
    Nat.zero_add, Nat.add_comm] using accepted
#verify_clean services

noncomputable def call (i : Nat) : SourceServices.Block timing file.gadgets file.witness
    Surface25ParsedSpec.fields (VerifiedResources.factoryDemand factories) [("i", i)] []
    (212175 * i) (.call "surfaceRound" args callTime) :=
  PrimitiveCallAssembly.close (gadget := Surface25LocalSource.gadget)
    (profile := Surface25LocalServices.profile) (by rfl)
    (by rw [Surface25RepeatedSource.same_gadgets]; exact Surface25LocalSource.found)
    (by rfl) (by rfl)
    (by
      have source := Surface25PrimitiveTemplate.source 0 (624 * i) (624 * i) (212175 * i)
        ["surfaceRound"]
      rw [Surface25RepeatedSource.same_gadgets, Surface25RepeatedSource.same_globals]
      simpa only [SourceCompletion.arguments, SourceCompletion.start, args, callTime,
        Time.toNs, nexpr_eval, envOf, List.map_cons, List.map_nil, List.zip_cons_cons,
        List.zip_nil_left, List.find?_cons, List.find?_nil, Bool.true_eq, if_true,
        Option.map_some, Option.getD_some, Nat.add_zero] using source)
    Surface25SourceCall.primitive_body (by rfl) (localProof i) (services i)
#verify_clean call

theorem exact_ops (i : Nat) : (call i).groups.flatMap GadgetServices.CertifiedGroup.ops = localOps i := rfl

theorem one_reservation (i : Nat) : (call i).groups.map GadgetServices.CertifiedGroup.reservation =
    [parent i] := rfl

#verify_clean exact_ops
#verify_clean one_reservation
end FormalRV.Audit.SystemPaperInputs.Surface25RepeatedCall
