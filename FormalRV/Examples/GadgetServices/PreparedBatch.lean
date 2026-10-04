import FormalRV.QParamSpecSys.CallContracts.PreparedCallAssembly
import FormalRV.Examples.GadgetServices.ResolvedBatch
import FormalRV.Examples.GadgetServices.ResolvedBatchFile
import FormalRV.Examples.GadgetServices.BatchSummary

/-! The batch supplies its symbolic body, complete local proof and all-axis service theorem.
The caller does not require a pulse provider or enough source fuel to reconstruct batch internals.
-/
namespace FormalRV.Examples.GadgetServices.PreparedBatch
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open Materialize SourceServices PreparedCallAssembly
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

def prepared (count q abase epoch : Nat) (time : count * 1000 ≤ 1000000000) :
    Prepared QuantifiedNested.timing QuantifiedNested.program.gadgets
      QuantifiedNested.program.witness QuantifiedNested.specFields
      (VerifiedResources.factoryDemand []) ResolvedBatch.gadget
      (BatchSourceFamily.locals count q abase) epoch where
  implementation := ResolvedBatch.implementationAt count q abase epoch time
  profile := BatchSourceServices.profile
  named := BatchSourceServices.named_profile
  admitted := BatchSourceServices.admitted count q abase epoch
  summary := BatchSummary.summary count q abase epoch
  exactSummary := BatchSummary.implementation count q abase epoch time

def provider : Provider QuantifiedNested.timing QuantifiedNested.program.gadgets
    QuantifiedNested.program.witness QuantifiedNested.specFields
      (VerifiedResources.factoryDemand []) where
  gadget := ResolvedBatch.gadget
  found := by decide +kernel
  prepare arguments start := match arguments with
    | [("count", count), ("q", q), ("abase", abase)] =>
        if time : count * 1000 ≤ 1000000000 then some (prepared count q abase start time)
        else none
    | _ => none

def build := assemble [provider] 12 (fun _ _ _ _ ↦ none) 2

theorem no_child_provider_needed :
    (build [("left", 2), ("shift", 7), ("when", 31)] ["outer"] 100
      ResolvedBatch.request).isSome = true := by decide +kernel

theorem descendant_recursion_refused :
    (build [("left", 2), ("shift", 7), ("when", 31)] ["pulse"] 100
      ResolvedBatch.request).isSome = false := by decide +kernel

theorem unknown_actual_refused :
    (build [("left", 2), ("when", 31)] [] 100
      ResolvedBatch.request).isSome = false := by decide +kernel

theorem loop_count_does_not_expand_stack_check (n : Nat) :
    StaticCallSafety.check QuantifiedNested.program.gadgets 12 []
      (.forRange "outer" (.lit 0) (.lit n) ⟨.lit 1000, .ns⟩
        (.call "batch" [.lit n, .lit 0, .lit 0] ⟨.lit 0, .ns⟩)) = true := by
  change StaticCallSafety.check QuantifiedNested.program.gadgets 11 []
    (.call "batch" [.lit n, .lit 0, .lit 0] ⟨.lit 0, .ns⟩) = true
  change StaticCallSafety.check QuantifiedNested.program.gadgets 11 []
    (.call "batch" [.lit 0, .lit 0, .lit 0] ⟨.lit 0, .ns⟩) = true
  decide +kernel

def caller := (build [] [] 0 ResolvedBatchFile.program.body).get (by decide +kernel)

def admission := (certifyBlock ResolvedBatchFile.timing (VerifiedResources.factoryDemand [])
  ResolvedBatchFile.specFields ResolvedBatchFile.supply ResolvedBatchFile.program caller).get
    (by decide +kernel)

theorem same_source : Materialize.Expands ResolvedBatchFile.program.gadgets
    ResolvedBatchFile.program.witness [] [] 0 ResolvedBatchFile.program.body
    (caller.groups.flatMap GadgetServices.CertifiedGroup.ops) := caller.layout.expands

theorem every_service (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load caller.groups axis time ≤
      MachineContract.capacity ResolvedBatchFile.supply axis := admission.services_fit axis time

#verify_clean prepared
#verify_clean no_child_provider_needed
#verify_clean descendant_recursion_refused
#verify_clean unknown_actual_refused
#verify_clean loop_count_does_not_expand_stack_check
#verify_clean admission
#verify_clean same_source
#verify_clean every_service
end FormalRV.Examples.GadgetServices.PreparedBatch
