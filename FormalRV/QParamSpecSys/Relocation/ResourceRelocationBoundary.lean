import FormalRV.QParamSpecSys.CallMemory.ResourceTransportLifetime
import FormalRV.QParamSpecSys.Services.ResourceTransportServices
import FormalRV.QParamSpecSys.Certificate.ProgramResourceBounds

/-! Boundary projections for physical-resource relocation. Saved private identities,
chronology and compulsory work are transported without sorting or simulating a callee.
An implementation can also discharge a differently named authored budget after checking it. -/
namespace FormalRV.QParamSpecSys.ResourceTransport
open FormalRV.System.SysProg
set_option autoImplicit false

variable (ρ : Renaming) (fromEnv toEnv : String → Nat)

theorem private_keys {sources targets : List SysOp}
    (images : List.Forall₂ (OpImage ρ fromEnv toEnv) sources targets) :
    (targets.flatMap (LifetimeFrame.opened toEnv)).eraseDups =
      ((sources.flatMap (LifetimeFrame.opened fromEnv)).eraseDups).map ρ.qubit := by
  have opened : targets.flatMap (LifetimeFrame.opened toEnv) =
      (sources.flatMap (LifetimeFrame.opened fromEnv)).map ρ.qubit := by
    induction images with
    | nil => rfl
    | cons h tail ih =>
      simp only [List.flatMap_cons, LifetimeFrame.opened, h.allocation, h.work, ih,
        List.map_append]
  rw [opened, qubit_eraseDups]

theorem starts {sources targets : List SysOp}
    (images : List.Forall₂ (OpImage ρ fromEnv toEnv) sources targets) :
    targets.map (fun op ↦ op.startAt.toNs toEnv) =
      sources.map (fun op ↦ op.startAt.toNs fromEnv) := by
  induction images with
  | nil => rfl
  | cons h tail ih => simp only [List.map_cons, h.start, ih]

theorem chronological {sources targets : List SysOp}
    (images : List.Forall₂ (OpImage ρ fromEnv toEnv) sources targets)
    (saved : sources.Pairwise (fun a b ↦ a.startAt.toNs fromEnv ≤ b.startAt.toNs fromEnv)) :
    CallLifetimeContract.ordered toEnv targets = targets := by
  rw [CallLifetimeContract.ordered, StableSort.byTime_eq]
  apply List.Pairwise.insertionSort_eq
  have times := List.pairwise_map.mpr saved
  rw [← starts ρ fromEnv toEnv images] at times
  exact List.pairwise_map.mp times

/-- The scheduling-independent service work is preserved on every axis, not just gate time. -/
theorem work {timing : SysParams} {factories : List VerifiedResources.FactoryFootprint}
    {sources targets : List SysOp}
    (images : List.Forall₂ (OpImage ρ fromEnv toEnv) sources targets)
    (axis : MachineContract.Axis) :
    ProgramResourceBounds.work timing toEnv factories axis targets =
      ProgramResourceBounds.work timing fromEnv factories axis sources := by
  induction images with
  | nil => rfl
  | cons h tail ih =>
    simp only [ProgramResourceBounds.work, List.map_cons, List.sum_cons] at ih ⊢
    rw [h.weight timing factories axis, h.hold timing, ih]

/-- Naming a transported implementation requires the actual public budget and return count.
The source operations, physical ledger, readiness and release proofs remain unchanged. -/
def namedContract {timing : SysParams} {env : String → Nat}
    {fields : List (String × Nat)} {name : String} {start finish : Nat} {ops : List SysOp}
    (saved : CallLifetimeContract.Certificate timing env fields name start finish ops)
    (actualFields : List (String × Nat)) (actualName : String)
    (budget : AuthoredResourceSpec.Budget)
    (named : AuthoredResourceSpec.readBudget actualFields (actualName ++ "_") = some budget)
    (returned : CallLifetimeContract.returnCount actualFields actualName = some saved.returned)
    (space : saved.budget.qubits ≤ budget.qubits)
    (time : saved.budget.runtimeNs ≤ budget.runtimeNs) :
    CallLifetimeContract.Certificate timing env actualFields actualName start finish ops :=
  {saved with
    budget := budget
    named := named
    namedReturn := returned
    peakBound := saved.peakBound.trans space
    runtimeBound := saved.runtimeBound.trans time}

#verify_clean private_keys
#verify_clean starts
#verify_clean chronological
#verify_clean work
#verify_clean namedContract
end FormalRV.QParamSpecSys.ResourceTransport
