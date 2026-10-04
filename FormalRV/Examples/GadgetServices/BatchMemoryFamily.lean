import FormalRV.QParamSpecSys.CallMemory.CallMemoryIterations
import FormalRV.Examples.GadgetServices.QuantifiedNested

/-! Uniform opaque-memory execution for the allocation / pulse / release batch.
The actions below are an explicit resolved boundary model. Source association is a separate
obligation; the memory theorem does not assume a successful whole-loop checker run.
-/
namespace FormalRV.Examples.GadgetServices.BatchMemoryFamily
open FormalRV.System.SysProg FormalRV.QEC.Parametric FormalRV.QParamSpecSys
open CallMemory
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

@[simp] theorem reset_time : QuantifiedNested.timing.resetNs = 1000 := by decide +kernel

def operation (kind : SysOpKind) (base index time : Nat) : SysOp :=
  {kind := kind, qubits := [⟨.anc, .add (.lit base) (.lit index), none, none⟩],
   startAt := ⟨.lit time, .ns⟩}

def summary (q epoch i : Nat) : Summary :=
  ⟨epoch + i * 1000, epoch + (i + 1) * 1000, [(.data, q)], [], 0, []⟩

def body (q abase epoch i : Nat) : List Action :=
  [.primitive (operation (.requestAncilla (.lit 1)) abase i (epoch + i * 1000)),
   .call (summary q epoch i),
   .primitive (operation (.releaseAncilla (.lit 1)) abase i
     (epoch + (i + 1) * 1000))]

def boundary (q epoch : Nat) : Nat → State
  | 0 => initial [(.data, q)]
  | i + 1 => ⟨⟨[⟨(.data, q), epoch + (i + 1) * 1000⟩], 2,
      epoch + (i + 1) * 1000⟩, [], 2⟩

theorem action_count (q abase epoch n : Nat) :
    (CallMemoryIterations.actions (body q abase epoch) n).length = n * 3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [CallMemoryIterations.actions, List.range_succ, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append] at *
      simp [body, ih, Nat.add_mul]

theorem chunk_eq (q abase epoch i : Nat) :
    CallMemoryIterations.chunk (body q abase epoch) i =
      [.primitive (operation (.requestAncilla (.lit 1)) abase i (epoch + i * 1000)),
       .enter (i * 3 + 1) (summary q epoch i),
       .leave (i * 3 + 1) (summary q epoch i),
       .primitive (operation (.releaseAncilla (.lit 1)) abase i
         (epoch + (i + 1) * 1000))] := by
  simp [CallMemoryIterations.chunk, CallMemoryIterations.offset, action_count,
    CallMemoryIterations.indexed, body, List.zipIdx_cons]

theorem local_order (env : String → Nat) (q abase epoch i : Nat) :
    (CallMemoryIterations.chunk (body q abase epoch) i).Pairwise
      (CallMemoryIterations.before env) := by
  rw [chunk_eq]
  simp [List.pairwise_cons, CallMemoryIterations.before, Event.time, Event.rank,
    summary, operation, Time.toNs, nexpr_eval, Nat.add_mul]

theorem between (env : String → Nat) (q abase epoch i j : Nat) (less : i < j)
    (a b : Event) (ha : a ∈ CallMemoryIterations.chunk (body q abase epoch) i)
    (hb : b ∈ CallMemoryIterations.chunk (body q abase epoch) j) :
    CallMemoryIterations.before env a b := by
  rw [chunk_eq] at ha hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl <;>
    simp [CallMemoryIterations.before, Event.time, Event.rank, summary, operation,
      Time.toNs, nexpr_eval, Nat.add_mul] <;> omega

theorem local_run (env : String → Nat) (q abase epoch i : Nat) :
    run QuantifiedNested.timing env (CallMemoryIterations.chunk (body q abase epoch) i)
      (boundary q epoch i) = some (boundary q epoch (i + 1)) := by
  rw [chunk_eq]
  cases i <;>
    simp [run, step, transition, Summary.valid, Summary.footprint, unprotected, demand,
      initial, boundary, summary, operation, LifetimeFrame.touched, LifetimeFrame.opened,
      Lifetimes.step, Lifetimes.validStep, Lifetimes.shapeOK, Lifetimes.validSites,
      Lifetimes.keysOf, Lifetimes.siteKeys, siteKeysAt, Lifetimes.unique,
      Lifetimes.allocationKeys, Lifetimes.workspaceKeys, Lifetimes.usedKeys,
      Lifetimes.releasedKeys, Lifetimes.available, Lifetimes.advance, Lifetimes.initial,
      Time.toNs, nexpr_eval, opHoldNsAt, opHoldNs,
      Nat.add_mul, Nat.add_assoc]

def certificate (env : String → Nat) (q abase epoch n : Nat) :
    Certificate QuantifiedNested.timing env
      (CallMemoryIterations.actions (body q abase epoch) n) [(.data, q)] :=
  CallMemoryIterations.certificate _ env (body q abase epoch) (boundary q epoch)
    [(.data, q)] n rfl (by simp [Lifetimes.unique])
    (by cases n <;> rfl) (fun i _ ↦ local_order env q abase epoch i)
    (fun i j hij _ a ha b hb ↦ between env q abase epoch i j hij a b ha hb)
    (fun i _ ↦ local_run env q abase epoch i)

theorem final_peak (env : String → Nat) (q abase epoch n : Nat) :
    (certificate env q abase epoch n).final.peak = if n = 0 then 1 else 2 := by
  cases n <;> rfl

theorem final_live (env : String → Nat) (q abase epoch n : Nat) :
    (certificate env q abase epoch n).final.outside.live.map Lifetimes.Lease.key =
      [(.data, q)] := by
  cases n <;> rfl

#verify_clean certificate
#verify_clean final_peak
#verify_clean final_live
end FormalRV.Examples.GadgetServices.BatchMemoryFamily
