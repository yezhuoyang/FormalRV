import FormalRV.Examples.GE2021PreparationShared.RelocatedCall
import FormalRV.QParamSpecSys.CallExecution.ReturningCallBoundary
import FormalRV.QParamSpecSys.CallExecution.OwnedUseRule
import FormalRV.QParamSpecSys.CallExecution.OwnedReleaseRule

/-! Caller ownership is proved from the public preparation contract. Each invocation
contributes one opaque action, independently of its implementation size. -/
namespace FormalRV.Examples.GE2021PreparationShared.CallerMemory
open FormalRV.System.SysProg QParamSpecSys Lifetimes
open EncoderInput (env)
set_option autoImplicit false
set_option Elab.async false

noncomputable def summary (abase sbase epoch : Nat) : CallMemory.Summary :=
  let proof := (RelocatedCall.certificate abase sbase epoch).resources.proof
  SourceServices.memorySummary proof.storage proof.memory

def ports (abase : Nat) : List Key := (List.range 729).map (fun i ↦ (.anc, abase + i))

theorem interface (abase sbase epoch : Nat) :
    GadgetInterfaceSpec.Matches (RetainedRelocation.declaration abase sbase) env
      (summary abase sbase epoch) := by
  have saved := (RelocatedCall.certificate abase sbase epoch).memory
  change GadgetInterfaceSpec.Matches
    (RelocationInput.declaration.instantiate
      (Materialize.envOf (RelocatedSource.bindings abase sbase))) env _ at saved
  rw [RelocatedPublic.interface] at saved
  exact saved

#verify_clean interface

theorem borrowed (abase sbase epoch : Nat) : (summary abase sbase epoch).borrowed = [] := by
  have same := (interface abase sbase epoch).borrows
  change List.Perm [] _ at same
  exact List.perm_nil.mp same.symm

#verify_clean borrowed

theorem valid (abase sbase epoch : Nat) : (summary abase sbase epoch).valid = true := by
  apply ReturningCallBoundary.summary_valid
    (RelocatedCall.certificate abase sbase epoch).resources.proof
  intro key member
  change key ∈ (summary abase sbase epoch).borrowed at member
  rw [borrowed] at member
  exact False.elim (List.not_mem_nil member)

#verify_clean valid

theorem reserved (abase sbase epoch : Nat) :
    (summary abase sbase epoch).privateSlots = 1358 := by
  have same := (interface abase sbase epoch).privateQubits
  exact same.symm

#verify_clean reserved

theorem returns (abase sbase epoch : Nat) :
    ((summary abase sbase epoch).outputs.map Lease.key).Perm (ports abase) := by
  have same := (interface abase sbase epoch).returns.symm
  have keys : Lifetimes.keysOf env 1 (RetainedRelocation.declaration abase sbase).returns =
      ports abase := by
    change ((List.range (728 + abase + 1 - (0 + abase))).map
      (fun i ↦ ((Reg.anc, 0 + abase + i) : Key)) ++ []) = ports abase
    have width : 728 + abase + 1 - abase = 729 := by omega
    simp only [List.append_nil, Nat.zero_add, width, ports]
  exact keys ▸ same

#verify_clean returns

theorem entry (abase sbase epoch : Nat) : (summary abase sbase epoch).start = epoch := by
  change SourceCompletion.start [] [] (0+epoch) RelocatedPublic.time = epoch
  change (0+epoch)+0 = epoch
  omega

#verify_clean entry

theorem finish (abase sbase epoch : Nat) :
    (summary abase sbase epoch).finish = epoch + 11396320 := by
  change SourceCompletion.start [] [] (0+epoch) RelocatedPublic.time +
    SourceCompletion.span [] [] RelocationInput.gadget (RelocatedPublic.args abase sbase) = _
  rw [RelocatedPublic.span]
  have start := entry abase sbase epoch
  change SourceCompletion.start [] [] (0+epoch) RelocatedPublic.time = epoch at start
  rw [start]

#verify_clean finish

theorem prepare (abase sbase epoch : Nat) :
    CallMemoryRuleAssembly.Rule Input.timing env
      (CallMemory.events env [.call (summary abase sbase epoch)]) [] (ports abase)
      epoch (epoch + 11396320) 1358 :=
  ReturningCallBoundary.from_empty Input.timing env (summary abase sbase epoch)
    (ports abase) epoch (epoch+11396320) 1358 (valid abase sbase epoch)
    (borrowed abase sbase epoch) (reserved abase sbase epoch).le (returns abase sbase epoch)
    (entry abase sbase epoch) (finish abase sbase epoch)

#verify_clean prepare
end FormalRV.Examples.GE2021PreparationShared.CallerMemory
