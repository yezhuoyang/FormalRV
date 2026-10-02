import FormalRV.Examples.GadgetServices.BatchLocalContract

/-! Uniform resource-identity transport for every batch length and borrowed data index.
The existing complete local proof is transported once; neither ledger is rerun at the new index.
-/
namespace FormalRV.Examples.GadgetServices.BatchIdentityFamily
open FormalRV.System.SysProg FormalRV.QEC.Parametric FormalRV.QParamSpecSys
open IdentityTransport Materialize SourceServices GadgetServices
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def shift (q : Nat) : Renaming :=
  .ofIndices (fun reg i ↦ if reg = .data then i + q else i) (fun _ i ↦ i)
    (by intro reg a b h; cases reg <;> simpa using h) (fun _ _ _ h ↦ h)

theorem allocation_image (env : String → Nat) (q abase i time : Nat) (release : Bool) :
    OpImage (shift q) env env
      (BatchMemoryFamily.operation (BatchSourceFamily.kind release) abase i time)
      (BatchMemoryFamily.operation (BatchSourceFamily.kind release) abase i time) := by
  cases release <;> constructor <;>
    simp [BatchMemoryFamily.operation, BatchSourceFamily.kind, shift, Renaming.ofIndices,
      Time.toNs, nexpr_eval, kindExprs, Lifetimes.keysOf, Lifetimes.siteKeys, siteKeysAt,
      Lifetimes.allocationKeys, Lifetimes.releasedKeys, Lifetimes.workspaceKeys,
      Lifetimes.shapeOK, Lifetimes.validSites, Protocol.recordKeys, Protocol.bandsValid]

theorem gate_image (env : String → Nat) (q time : Nat) :
    OpImage (shift q) env env (SingleGateCall.operation 0 time)
      (SingleGateCall.operation q time) := by
  constructor <;>
    simp [SingleGateCall.operation, shift, Renaming.ofIndices, Time.toNs, nexpr_eval,
      kindExprs, Lifetimes.keysOf, Lifetimes.siteKeys, siteKeysAt, Lifetimes.allocationKeys,
      Lifetimes.releasedKeys, Lifetimes.workspaceKeys, Lifetimes.shapeOK, Lifetimes.validSites,
      Protocol.recordKeys, Protocol.bandsValid, Lifetimes.unique]

def body (q abase epoch i : Nat) : List SysOp :=
  [BatchMemoryFamily.operation (.requestAncilla (.lit 1)) abase i (epoch + i * 1000),
    SingleGateCall.operation q (epoch + i * 1000),
    BatchMemoryFamily.operation (.releaseAncilla (.lit 1)) abase i (epoch + (i + 1) * 1000)]

def trace (q abase epoch n : Nat) : List SysOp := (List.range n).flatMap (body q abase epoch)

theorem operation_images (env : String → Nat) (q abase epoch n : Nat) :
    List.Forall₂ (OpImage (shift q) env env) (BatchExecutionFamily.trace abase epoch n)
      (trace q abase epoch n) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
      simp only [BatchExecutionFamily.trace, trace, List.range_succ, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil] at ⊢
      exact List.rel_append ih (.cons (allocation_image env q abase n _ false)
        (.cons (gate_image env q _) (.cons (allocation_image env q abase n _ true) .nil)))

theorem action_images (env : String → Nat) (q abase epoch n : Nat) :
    List.Forall₂ (ActionImage (shift q) env env)
      (CallMemoryIterations.actions (BatchMemoryFamily.body 0 abase epoch) n)
      (CallMemoryIterations.actions (BatchMemoryFamily.body q abase epoch) n) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
      simp only [CallMemoryIterations.actions, List.range_succ, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil] at ⊢
      apply List.rel_append ih
      refine .cons (allocation_image env q abase n _ false) (.cons ?_
        (.cons (allocation_image env q abase n _ true) .nil))
      simp [ActionImage, BatchMemoryFamily.summary, frameSummary, shift, Renaming.ofIndices]

theorem trip_ops (count q abase epoch i : Nat) :
    (BatchSourceFamily.trip count q abase epoch i).groups.flatMap CertifiedGroup.ops =
      body q abase epoch i := by
  simp [BatchSourceFamily.trip, BatchSourceFamily.direct, BatchSourceFamily.pulse,
    SingleGateCall.instantiate, ReservationAdmission.composed, GadgetServices.composeWithin,
    GadgetServices.compose, BatchSourceFamily.primitive, SingleGateCall.primitive, body,
    BatchSourceFamily.kind, SourceCompletion.start, Time.toNs, nexpr_eval, Nat.add_mul,
    Nat.add_assoc, List.flatMap_cons, List.flatMap_nil]
  rfl

theorem block_ops (count q abase epoch : Nat) :
    (BatchSourceFamily.block count q abase epoch).groups.flatMap CertifiedGroup.ops =
      trace q abase epoch count := by
  change (SourceLoopAssembly.collect (BatchSourceFamily.family count q abase epoch)
    (List.range count)).groups.flatMap _ = _
  rw [SourceLoopAssembly.collect_groups, List.flatMap_assoc]
  simp only [BatchSourceFamily.family, trip_ops, trace]

def proof (env : String → Nat) (q abase epoch n : Nat)
    (fields : List (String × Nat)) (name : String) (budget : AuthoredResourceSpec.Budget)
    (named : AuthoredResourceSpec.readBudget fields (name ++ "_") = some budget)
    (namedReturn : CallLifetimeContract.returnCount fields name = some 0)
    (space : 2 ≤ budget.qubits) (time : n * 1000 ≤ budget.runtimeNs) :
    CallContractAssembly.LocalProof QuantifiedNested.timing env fields name epoch (epoch + n * 1000)
      (trace q abase epoch n)
      (CallMemoryIterations.actions (BatchMemoryFamily.body q abase epoch) n) :=
  (BatchLocalContract.proof env abase epoch n fields name budget named namedReturn space time)
    |>.rebind
    (shift q) (by rw [BatchLocalContract.trace_eq]; exact operation_images env q abase epoch n)
    (action_images env q abase epoch n)

#verify_clean shift
#verify_clean operation_images
#verify_clean action_images
#verify_clean block_ops
#verify_clean proof
end FormalRV.Examples.GadgetServices.BatchIdentityFamily
