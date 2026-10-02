import FormalRV.Examples.GadgetServices.BatchBorrowedFamily

/-! A named local storage contract assembled from symbolic batch proofs, including zero trips.
The runtime budget is an explicit side condition, never an assumed execution conclusion.
-/
namespace FormalRV.Examples.GadgetServices.BatchStorageFamily
open FormalRV.System.SysProg FormalRV.QEC.Parametric FormalRV.QParamSpecSys
open MachineBatchFamily
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem ordered (c : Context) (env : String → Nat) (abase epoch n : Nat) :
    CallLifetimeContract.ordered env (trace c abase epoch n) = trace c abase epoch n := by
  have pairs : (trace c abase epoch n).Pairwise
      (fun a b ↦ a.startAt.toNs env ≤ b.startAt.toNs env) := by
    induction n with
    | zero => simp [trace]
    | succ n ih =>
        simp only [trace, List.range_succ, List.flatMap_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, List.pairwise_append] at ⊢
        refine ⟨ih, ?_, ?_⟩
        · simp [body, BatchMemoryFamily.operation, SingleGateCall.operation,
            Time.toNs, nexpr_eval, Nat.add_mul]
        · intro a ha b hb
          obtain ⟨i, hi, hai⟩ := List.mem_flatMap.mp ha
          have lt := List.mem_range.mp hi
          have times := Nat.mul_le_mul_right (period c) (Nat.succ_le_of_lt lt)
          simp only [Nat.succ_mul] at times
          simp only [body, List.mem_cons, List.not_mem_nil, or_false] at hai hb
          rcases hai with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
            simp only [BatchMemoryFamily.operation, SingleGateCall.operation, Time.toNs,
              nexpr_eval, Nat.add_mul, Nat.one_mul] <;> omega
  rw [CallLifetimeContract.ordered, StableSort.byTime_eq]
  change (trace c abase epoch n).insertionSort
    (fun a b ↦ a.startAt.toNs env ≤ b.startAt.toNs env) = _
  generalize trace c abase epoch n = ops at *
  induction ops with
  | nil => rfl
  | cons op rest ih =>
      obtain ⟨first, tail⟩ := List.pairwise_cons.mp pairs
      rw [List.insertionSort_cons_of_forall_rel _ first, ih tail]

theorem run (c : Context) (env : String → Nat) (abase epoch n : Nat) :
    Lifetimes.run c.timing env (trace c abase epoch n) (memory c epoch 0) =
      some (memory c epoch n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [trace, List.range_succ, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, Lifetimes.run_append] at ⊢
      change (Lifetimes.run c.timing env (trace c abase epoch n) (memory c epoch 0) >>=
        Lifetimes.run c.timing env (body c abase epoch n)) = _
      rw [ih]
      exact local_memory c env abase epoch n

def ledger (c : Context) (epoch n : Nat) : Lifetimes.Ledger :=
  if n = 0 then Lifetimes.initial [] else memory c epoch n

theorem inferred_run (c : Context) (env : String → Nat) (abase epoch n : Nat) :
    Lifetimes.run c.timing env (CallLifetimeContract.ordered env (trace c abase epoch n))
      (Lifetimes.initial (CallLifetimeContract.borrowed env
        (CallLifetimeContract.ordered env (trace c abase epoch n)))) =
      some (ledger c epoch n) := by
  rw [ordered, BatchBorrowedFamily.borrowed]
  cases n with
  | zero => rfl
  | succ n => simpa only [ledger, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
      if_false] using run c env abase epoch (n + 1)

def storage (c : Context) (env : String → Nat) (abase epoch n : Nat)
    (fields : List (String × Nat)) (name : String) (budget : AuthoredResourceSpec.Budget)
    (named : AuthoredResourceSpec.readBudget fields (name ++ "_") = some budget)
    (namedReturn : CallLifetimeContract.returnCount fields name = some 0)
    (space : 2 ≤ budget.qubits) (time : n * period c ≤ budget.runtimeNs) :
    CallLifetimeContract.Certificate c.timing env fields name epoch
      (epoch + n * period c) (trace c abase epoch n) where
  budget := budget
  named := named
  returned := 0
  namedReturn := namedReturn
  ledger := ledger c epoch n
  lifetime := inferred_run c env abase epoch n
  inputsUnique := by rw [ordered, BatchBorrowedFamily.borrowed]; cases n <;> rfl
  peakBound := by cases n <;> simp [ledger, memory, Lifetimes.initial] <;> omega
  interval := Nat.le_add_right _ _
  runtimeBound := by simpa using time
  windows := by
    rw [ordered]
    apply IterationResources.all_trips
    intro i hi
    have hr := reset_le c
    have hg := gate_le c
    have times := Nat.mul_le_mul_right (period c) (Nat.succ_le_of_lt hi)
    simp only [Nat.succ_mul] at times
    simp [body, BatchMemoryFamily.operation, SingleGateCall.operation, Time.toNs,
      nexpr_eval, opHoldNsAt, opHoldNs, Nat.add_mul] <;> omega
  inputsPreserved := by
    rw [ordered, BatchBorrowedFamily.borrowed]
    cases n with
    | zero => rfl
    | succ n =>
        simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, if_false,
          CallLifetimeContract.preservesInputs, Bool.and_eq_true]
        constructor
        · apply IterationResources.all_trips
          intro i _
          simp [body, BatchMemoryFamily.operation, SingleGateCall.operation,
            Lifetimes.releasedKeys, Lifetimes.keysOf, Lifetimes.siteKeys, siteKeysAt,
            nexpr_eval]
        · simp [ledger, memory]
  returnedCount := by
    rw [ordered, BatchBorrowedFamily.borrowed]
    cases n <;> simp [ledger, memory, Lifetimes.initial, CallLifetimeContract.retained,
      List.filter]
  returnReady := by
    cases n with
    | zero => rfl
    | succ n =>
        have hg := gate_le c
        simp [ledger, memory, Nat.add_mul] <;> omega

#verify_clean inferred_run
#verify_clean storage
end FormalRV.Examples.GadgetServices.BatchStorageFamily
