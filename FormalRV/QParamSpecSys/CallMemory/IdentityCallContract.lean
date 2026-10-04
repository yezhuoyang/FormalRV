import FormalRV.QParamSpecSys.CallMemory.ActionTransport
import FormalRV.QParamSpecSys.CallMemory.ResourceTransportLifetime

/-! Reuse a complete local lifetime contract after injective address rebinding. Borrowing,
returns, readiness and the peak are derived from local instruction images, not supplied as
new execution premises. The canonical lifetime checker and its source ordering stay unchanged.
-/
namespace FormalRV.QParamSpecSys.IdentityTransport
open FormalRV.System.SysProg Lifetimes CallLifetimeContract
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable (ρ : Renaming) (fromEnv toEnv : String → Nat)

theorem qubit_eraseDups (keys : List Key) :
    (keys.map ρ.qubit).eraseDups = keys.eraseDups.map ρ.qubit :=
  ResourceTransport.qubit_eraseDups ρ.resource keys

theorem borrowed_image {sources targets : List SysOp}
    (images : List.Forall₂ (OpImage ρ fromEnv toEnv) sources targets) :
    borrowed toEnv targets = (borrowed fromEnv sources).map ρ.qubit :=
  ResourceTransport.borrowed_image ρ.resource fromEnv toEnv (resource_images images)

@[simp] theorem memory_initial (inputs : List Key) :
    memory ρ (initial inputs) = initial (inputs.map ρ.qubit) :=
  ResourceTransport.memory_initial ρ.resource inputs

theorem retained_image (inputs : List Key) (state : Ledger) :
    retained (inputs.map ρ.qubit) (memory ρ state) = (retained inputs state).map (lease ρ) :=
  ResourceTransport.retained_image ρ.resource inputs state

theorem preserves_image {sources targets : List SysOp}
    (images : List.Forall₂ (OpImage ρ fromEnv toEnv) sources targets)
    (inputs : List Key) (state : Ledger) :
    preservesInputs toEnv (inputs.map ρ.qubit) targets (memory ρ state) =
      preservesInputs fromEnv inputs sources state :=
  ResourceTransport.preserves_image ρ.resource fromEnv toEnv (resource_images images) inputs state

theorem windows_image (timing : SysParams) (start finish : Nat) {sources targets : List SysOp}
    (images : List.Forall₂ (OpImage ρ fromEnv toEnv) sources targets) :
    targets.all (fun op ↦ decide (start ≤ op.startAt.toNs toEnv ∧
      op.startAt.toNs toEnv + opHoldNsAt timing toEnv op.kind ≤ finish)) =
    sources.all (fun op ↦ decide (start ≤ op.startAt.toNs fromEnv ∧
      op.startAt.toNs fromEnv + opHoldNsAt timing fromEnv op.kind ≤ finish)) :=
  ResourceTransport.windows_image ρ.resource fromEnv toEnv timing start finish (resource_images images)

/-- Local images transport the full canonical contract, including explicit returned ancillas. -/
def lifetimeContract {timing : SysParams} {fields : List (String × Nat)}
    {name : String} {start finish : Nat} {sources targets : List SysOp}
    (images : List.Forall₂ (OpImage ρ fromEnv toEnv) sources targets)
    (source : CallLifetimeContract.Certificate timing fromEnv fields name start finish sources) :
    CallLifetimeContract.Certificate timing toEnv fields name start finish targets := by
  have sorted : List.Forall₂ (OpImage ρ fromEnv toEnv)
      (ordered fromEnv sources) (ordered toEnv targets) :=
    operations_ordered ρ fromEnv toEnv images
  have inputs := borrowed_image ρ fromEnv toEnv sorted
  refine { source with
    ledger := memory ρ source.ledger
    lifetime := ?_
    inputsUnique := ?_
    windows := ?_
    inputsPreserved := ?_
    returnedCount := ?_
    returnReady := ?_ }
  · rw [inputs, ← memory_initial, memory_run ρ timing sorted, source.lifetime]
    rfl
  · rw [inputs, unique]; exact source.inputsUnique
  · rw [windows_image ρ fromEnv toEnv timing start finish sorted]; exact source.windows
  · rw [inputs, preserves_image ρ fromEnv toEnv sorted]; exact source.inputsPreserved
  · rw [inputs, retained_image, List.length_map]; exact source.returnedCount
  · simpa only [memory, List.all_map, Function.comp_def, lease] using source.returnReady

#verify_clean qubit_eraseDups
#verify_clean borrowed_image
#verify_clean retained_image
#verify_clean preserves_image
#verify_clean windows_image
#verify_clean lifetimeContract
end FormalRV.QParamSpecSys.IdentityTransport
