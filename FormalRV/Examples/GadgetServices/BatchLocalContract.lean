import FormalRV.Examples.GadgetServices.BatchStorageFamily
import FormalRV.Examples.GadgetServices.BatchSourceServices

/-! Seal the batch's physical and opaque lifetime proofs once, for every loop count.
The proof handles inferred empty inputs separately and preserves exact returned identities.
-/
namespace FormalRV.Examples.GadgetServices.BatchLocalContract
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open MachineBatchFamily
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def context : Context where
  timing := QuantifiedNested.timing
  supply := QuantifiedNested.supply
  resetPositive := by decide +kernel
  gatePositive := by decide +kernel
  qubits := by decide +kernel
  admitted := by intro axis; cases axis <;> decide +kernel

@[simp] theorem period_value : period context = 1000 := by decide +kernel

theorem trace_eq (abase epoch n : Nat) :
    trace context abase epoch n = BatchExecutionFamily.trace abase epoch n := by
  apply congrArg (fun f ↦ (List.range n).flatMap f)
  funext i
  simp only [body, BatchExecutionFamily.body, period_value]

theorem inputs (env : String → Nat) (abase epoch n : Nat) :
    SourceServices.localInputs env (trace context abase epoch n) =
      if n = 0 then [] else [(.data, 0)] := by
  rw [SourceServices.localInputs, BatchStorageFamily.ordered, BatchBorrowedFamily.borrowed]

def memoryProof (env : String → Nat) (abase epoch n : Nat) :
    CallMemory.Certificate context.timing env
      (CallMemoryIterations.actions (BatchMemoryFamily.body 0 abase epoch) n)
      (SourceServices.localInputs env (trace context abase epoch n)) where
  final := match n with
    | 0 => CallMemory.initial []
    | n + 1 => BatchMemoryFamily.boundary 0 epoch (n + 1)
  executed := by
    rw [inputs]
    cases n with
    | zero => rfl
    | succ n => exact (BatchMemoryFamily.certificate env 0 abase epoch (n + 1)).executed
  uniqueInputs := by rw [inputs]; cases n <;> rfl
  closed := by cases n <;> rfl

def proof (env : String → Nat) (abase epoch n : Nat)
    (fields : List (String × Nat)) (name : String) (budget : AuthoredResourceSpec.Budget)
    (named : AuthoredResourceSpec.readBudget fields (name ++ "_") = some budget)
    (namedReturn : CallLifetimeContract.returnCount fields name = some 0)
    (space : 2 ≤ budget.qubits) (time : n * 1000 ≤ budget.runtimeNs) :
    CallContractAssembly.LocalProof context.timing env fields name epoch (epoch + n * 1000)
      (trace context abase epoch n)
      (CallMemoryIterations.actions (BatchMemoryFamily.body 0 abase epoch) n) where
  storage := BatchStorageFamily.storage context env abase epoch n fields name budget
    named namedReturn space (by simpa using time)
  memory := memoryProof env abase epoch n
  memoryBound := by
    cases n with
    | zero => exact Nat.zero_le _
    | succ n => exact space
  physicalBound := by cases n <;> exact Nat.le_refl _
  returns := by cases n <;> exact List.Perm.refl _

theorem source_proof (count abase epoch : Nat)
    (time : count * 1000 ≤ 1000000000) :
    Nonempty (CallContractAssembly.LocalProof QuantifiedNested.timing
      (Materialize.envOf QuantifiedNested.program.witness) QuantifiedNested.specFields
      "batch" epoch (epoch + count * 1000)
      ((BatchSourceFamily.block count 0 abase epoch).groups.flatMap
        GadgetServices.CertifiedGroup.ops)
      (BatchSourceFamily.block count 0 abase epoch).actions) := by
  rw [BatchSourceFamily.block_ops, BatchSourceFamily.block_actions, ← trace_eq]
  exact ⟨proof _ abase epoch count QuantifiedNested.specFields "batch" ⟨2, 1000000000⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) time⟩

#verify_clean memoryProof
#verify_clean proof
#verify_clean source_proof
end FormalRV.Examples.GadgetServices.BatchLocalContract
