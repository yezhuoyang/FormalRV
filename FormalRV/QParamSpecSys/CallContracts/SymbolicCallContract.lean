import FormalRV.QParamSpecSys.CallContracts.CallContractAssembly
import FormalRV.QParamSpecSys.Services.IterationResources

/-!
Seal arbitrary work/time-dependent gadget bodies from their local proofs. Service admission is
proved from complete reservation intervals; neither the physical trace nor its opaque-memory
execution is rechecked at the call site. The resulting evidence is the existing source Layout.
-/
namespace FormalRV.QParamSpecSys.SymbolicCallContract
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize SourceServices
open GadgetServices ReservationAdmission CallContractAssembly
set_option autoImplicit false

variable {timing : SysParams} {gadgets : List SysGadget} {globals : Bindings}
  {fields : List (String × Nat)} {extra : MachineContract.Axis → SysOp → Nat}

theorem fits_of_bound (groups : Groups timing globals extra)
    (capacity : MachineContract.Axis → Nat)
    (bound : ∀ axis time, load groups axis time ≤ capacity axis) :
    fits groups capacity = true := by
  simp only [fits, List.all_eq_true, decide_eq_true_eq]
  intro group _ axis _
  exact bound axis group.reservation.startNs

theorem parentFits_of_bound (groups : Groups timing globals extra) (parent : Reservation)
    (interval : parent.startNs ≤ parent.finishNs)
    (contained : ∀ group ∈ groups, parent.startNs ≤ group.reservation.startNs ∧
      group.reservation.finishNs ≤ parent.finishNs)
    (bound : ∀ axis time, load groups axis time ≤ parent.profile.capacity axis) :
    parentFits groups parent = true := by
  simp only [parentFits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨⟨interval, contained⟩, fits_of_bound groups _ bound⟩

/-- Arbitrarily many sequential child calls reuse each of the six service capacities. -/
theorem parentFits_iterations (group : Nat → CertifiedGroup timing (envOf globals) extra)
    (n : Nat) (parent : Reservation) (interval : parent.startNs ≤ parent.finishNs)
    (contained : ∀ i, i < n → parent.startNs ≤ (group i).reservation.startNs ∧
      (group i).reservation.finishNs ≤ parent.finishNs)
    (ordered : ∀ i j, i < j → j < n →
      (group i).reservation.finishNs ≤ (group j).reservation.startNs)
    (budget : ∀ i, i < n → ∀ axis,
      (group i).reservation.profile.capacity axis ≤ parent.profile.capacity axis) :
    parentFits ((List.range n).map group) parent = true := by
  apply parentFits_of_bound _ parent interval
  · intro g member
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp member
    exact contained i (List.mem_range.mp hi)
  · intro axis time
    apply sequential_load_bound _ (IterationResources.ordered_groups group n ordered)
      axis time _
    intro g member
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp member
    exact budget i (List.mem_range.mp hi) axis

variable {locals : Bindings} {active : List String} {offset : Nat}
  {name : String} {args : List IdxExpr} {time : Time} {gadget : SysGadget}

structure Contract (child : Block timing gadgets globals fields extra
    (SourceCompletion.arguments globals locals gadget args) (name :: active)
    (SourceCompletion.start globals locals offset time) gadget.body) where
  proof : LocalProof timing (envOf globals) fields name
    (SourceCompletion.start globals locals offset time)
    (SourceCompletion.start globals locals offset time +
      SourceCompletion.span globals locals gadget args)
    (child.groups.flatMap CertifiedGroup.ops) child.actions
  profile : Profile
  named : GadgetServiceSpec.readProfile fields name = some profile
  admitted : parentFits child.groups
    ⟨SourceCompletion.start globals locals offset time,
      SourceCompletion.start globals locals offset time +
        SourceCompletion.span globals locals gadget args, profile⟩ = true

/-- The actual source arguments, full span, and local implementation must all agree. -/
def closeProved
    (fresh : active.contains name = false)
    (found : gadgets.find? (fun g ↦ g.name == name) = some gadget)
    (closed : (args.length == gadget.formals.length &&
      args.all (exprClosed (locals ++ globals)) &&
      exprClosed (locals ++ globals) time.value) = true)
    (spanClosed : exprClosed
      (SourceCompletion.arguments globals locals gadget args ++ globals) gadget.span.value = true)
    (child : Block timing gadgets globals fields extra
      (SourceCompletion.arguments globals locals gadget args) (name :: active)
      (SourceCompletion.start globals locals offset time) gadget.body)
    (contract : Contract child) :
    Block timing gadgets globals fields extra locals active offset (.call name args time) := by
  let group := composed child.groups _ contract.admitted
  let proof := contract.proof
  exact ⟨[group], [.call (memorySummary proof.storage proof.memory)],
    .call (group := group) fresh found closed child.layout contract.named rfl rfl rfl
      contract.admitted
      proof.storage proof.memory proof.memoryBound proof.physicalBound proof.returns,
    .cons (.call group name child.actions proof.storage proof.memory proof.physicalBound) .nil⟩

theorem closeProved_accepted
    (fresh : active.contains name = false)
    (found : gadgets.find? (fun g ↦ g.name == name) = some gadget)
    (closed : (args.length == gadget.formals.length &&
      args.all (exprClosed (locals ++ globals)) &&
      exprClosed (locals ++ globals) time.value) = true)
    (spanClosed : exprClosed
      (SourceCompletion.arguments globals locals gadget args ++ globals) gadget.span.value = true)
    (child : Block timing gadgets globals fields extra
      (SourceCompletion.arguments globals locals gadget args) (name :: active)
      (SourceCompletion.start globals locals offset time) gadget.body)
    (contract : Contract child) :
    CallContractAssembly.closeBody fresh found closed child contract.proof =
      some (closeProved fresh found closed spanClosed child contract) := by
  simp only [CallContractAssembly.closeBody, spanClosed, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte]
  split
  · rename_i absent
    rw [contract.named] at absent
    cases absent
  · rename_i profile foundProfile
    have equal := Option.some.inj (foundProfile.symm.trans contract.named)
    subst profile
    simp only [contract.admitted, ↓reduceDIte]
    rfl

#verify_clean fits_of_bound
#verify_clean parentFits_of_bound
#verify_clean parentFits_iterations
#verify_clean closeProved
#verify_clean closeProved_accepted
end FormalRV.QParamSpecSys.SymbolicCallContract
