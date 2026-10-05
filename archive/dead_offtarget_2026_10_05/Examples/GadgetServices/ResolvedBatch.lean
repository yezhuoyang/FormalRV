import FormalRV.Examples.GadgetServices.BatchLocalContract
import FormalRV.Examples.GadgetServices.BatchIdentityFamily
import FormalRV.QParamSpecSys.CallContracts.ResolvedCallFamily

/-! One symbolic batch implementation reused through computed arguments and caller scopes.
The borrowed data index, private frame base and loop count are all resolved in the caller.
-/
namespace FormalRV.Examples.GadgetServices.ResolvedBatch
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open Materialize SourceServices ResolvedCallFamily GadgetServices
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def gadget : SysGadget := (QuantifiedNested.program.gadgets.find?
  (fun g ↦ g.name == "batch")).get (by decide +kernel)

def implementation (count abase epoch : Nat) (time : count * 1000 ≤ 1000000000) :
    Implementation QuantifiedNested.timing QuantifiedNested.program.gadgets
      QuantifiedNested.program.witness QuantifiedNested.specFields
      (VerifiedResources.factoryDemand []) gadget (BatchSourceFamily.locals count 0 abase) epoch
    where
  block := BatchSourceFamily.block count 0 abase epoch
  proof := by
    change CallContractAssembly.LocalProof QuantifiedNested.timing _ QuantifiedNested.specFields
      "batch" epoch (epoch + count * 1000)
      ((BatchSourceFamily.block count 0 abase epoch).groups.flatMap CertifiedGroup.ops)
      (BatchSourceFamily.block count 0 abase epoch).actions
    rw [BatchSourceFamily.block_ops, BatchSourceFamily.block_actions, ← BatchLocalContract.trace_eq]
    exact BatchLocalContract.proof _ abase epoch count QuantifiedNested.specFields "batch"
      ⟨2, 1000000000⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) time

def implementationAt (count q abase epoch : Nat) (time : count * 1000 ≤ 1000000000) :
    Implementation QuantifiedNested.timing QuantifiedNested.program.gadgets
      QuantifiedNested.program.witness QuantifiedNested.specFields
      (VerifiedResources.factoryDemand []) gadget (BatchSourceFamily.locals count q abase) epoch
    where
  block := BatchSourceFamily.block count q abase epoch
  proof := by
    change CallContractAssembly.LocalProof QuantifiedNested.timing _ QuantifiedNested.specFields
      "batch" epoch (epoch + count * 1000)
      ((BatchSourceFamily.block count q abase epoch).groups.flatMap CertifiedGroup.ops)
      (BatchSourceFamily.block count q abase epoch).actions
    rw [BatchIdentityFamily.block_ops, BatchSourceFamily.block_actions]
    exact BatchIdentityFamily.proof _ q abase epoch count QuantifiedNested.specFields "batch"
      ⟨2, 1000000000⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) time

def provider : Provider QuantifiedNested.timing QuantifiedNested.program.gadgets
    QuantifiedNested.program.witness QuantifiedNested.specFields
      (VerifiedResources.factoryDemand [])
    where
  gadget := gadget
  found := by decide +kernel
  provide arguments start := match arguments with
    | [("count", count), ("q", q), ("abase", abase)] =>
        if time : count * 1000 ≤ 1000000000 then
          some (implementationAt count q abase start time)
        else none
    | _ => none

def build := QuantifiedCallSynthesis.assemble
  [SingleGateContractFamily.family BatchSourceFamily.context, provider.family]
  (fun _ _ _ _ ↦ none) 12

def request : SysProg := .call "batch"
  [.add (.var "left") (.lit 1), .lit 0, .var "shift"] ⟨.var "when", .ns⟩

theorem unrelated_caller_bindings :
    (build [("count", 999), ("left", 2), ("shift", 7), ("when", 31)]
      ["outer", "middle"] 100 request).isSome = true := by decide +kernel

theorem shadowed_actual_values :
    (build [("left", 0), ("left", 80), ("shift", 4), ("when", 0)]
      ["differentCaller"] 250 request).isSome = true := by decide +kernel

theorem recursive_stack_refused :
    (build [("left", 2), ("shift", 7), ("when", 31)] ["batch"] 100 request).isSome = false := by
  decide +kernel

theorem computed_borrowed_input :
    (build [("left", 2), ("dataBase", 6), ("shift", 7), ("when", 31)]
      ["outer", "middle"] 100
      (.call "batch" [.add (.var "left") (.lit 1), .add (.var "dataBase") (.lit 1),
        .var "shift"] ⟨.var "when", .ns⟩)).isSome = true := by decide +kernel

theorem missing_actual_refused :
    (build [("left", 2), ("when", 31)] [] 100 request).isSome = false := by decide +kernel

theorem over_budget_refused :
    (provider.provide (BatchSourceFamily.locals 1000001 0 0) 0).isSome = false := by
  decide +kernel

#verify_clean implementation
#verify_clean implementationAt
#verify_clean provider
#verify_clean unrelated_caller_bindings
#verify_clean shadowed_actual_values
#verify_clean computed_borrowed_input
#verify_clean recursive_stack_refused
#verify_clean missing_actual_refused
#verify_clean over_budget_refused
end FormalRV.Examples.GadgetServices.ResolvedBatch
