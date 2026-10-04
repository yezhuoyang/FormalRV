import FormalRV.QParamSpecSys.CallMemory.ClosedCallMemoryCaller
import FormalRV.QParamSpecSys.CallMemory.ClosedCallerPrimitiveSuffix
import FormalRV.QParamSpecSys.CallMemory.CallMemoryRules

/-! Compose a compact loop of closed calls with a quantum-passive service. Canonical event
sorting is derived from call windows; the caller provides only its actual boundary state.
Decoder record readiness, latency and bandwidth admission remain independent obligations. -/
namespace FormalRV.QParamSpecSys.ClosedCallMemoryDecoded
open FormalRV.System.SysProg CallMemory CallMemoryIterations CallMemoryClosedFamily
set_option autoImplicit false

theorem ordered (env : String → Nat) (summaries : Nat → Summary) (n : Nat)
    (positive : ∀ i, (summaries i).start < (summaries i).finish)
    (separated : ∀ i j, i < j → (summaries i).finish ≤ (summaries j).start) :
    (indexed 0 (actions (body summaries) n)).Pairwise (before env) := by
  rw [indexed_iterations]
  exact chunks_ordered env (body summaries) n
    (fun i _ ↦ local_order env summaries i (positive i))
    (fun i j less _ a ha b hb ↦ between env summaries i j (positive i) (positive j)
      (separated i j less) a b ha hb)

theorem later (env : String → Nat) (summaries : Nat → Summary) (n : Nat) (op : SysOp)
    (positive : ∀ i, (summaries i).start < (summaries i).finish)
    (afterCalls : ∀ i, i < n → (summaries i).finish ≤ op.startAt.toNs env) :
    ∀ event ∈ indexed 0 (actions (body summaries) n), before env event (.primitive op) := by
  rw [indexed_iterations]
  intro event member
  obtain ⟨i, index, present⟩ := List.mem_flatMap.mp member
  have last := afterCalls i (List.mem_range.mp index)
  have span := positive i
  rw [chunk_eq] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl
  · exact Or.inl (span.trans_le last)
  · simp only [before, Event.time, Event.rank, if_pos span]
    omega

theorem canonical_events (env : String → Nat) (summaries : Nat → Summary) (n : Nat) (op : SysOp)
    (positive : ∀ i, (summaries i).start < (summaries i).finish)
    (separated : ∀ i j, i < j → (summaries i).finish ≤ (summaries j).start)
    (afterCalls : ∀ i, i < n → (summaries i).finish ≤ op.startAt.toNs env) :
    events env (actions (body summaries) n ++ [.primitive op]) =
      events env (actions (body summaries) n) ++ [.primitive op] :=
  ClosedCallerPrimitiveSuffix.append_events env _ op (ordered env summaries n positive separated)
    (later env summaries n op positive afterCalls)

theorem from_caller {inputs : List Lifetimes.Key} {entry finish bound : Nat}
    {initial : State} (timing : SysParams) (env : String → Nat) (summaries : Nat → Summary)
    (n : Nat) (op : SysOp) (incoming : Closed inputs entry bound initial)
    (scopes : ∀ i, Scope inputs (summaries i)) (first : entry ≤ (summaries 0).start)
    (positive : ∀ i, (summaries i).start < (summaries i).finish)
    (separated : ∀ i j, i < j → (summaries i).finish ≤ (summaries j).start)
    (room : ∀ i, inputs.length+(summaries i).privateSlots ≤ bound)
    (afterCalls : ∀ i, i < n → (summaries i).finish ≤ op.startAt.toNs env)
    (afterReady : ClosedCallMemoryCaller.readyAt entry summaries n ≤ op.startAt.toNs env)
    (ends : op.startAt.toNs env ≤ finish)
    (empty : LifetimePassiveSuffix.emptyFootprint env op)
    (shape : Lifetimes.shapeOK env op = true)
    (duration : (match op.kind with
      | .releaseAncilla _ => true
      | _ => decide (0 < opHoldNsAt timing env op.kind)) = true) :
    ∃ final, run timing env (events env (actions (body summaries) n ++ [.primitive op])) initial =
      some final ∧ Closed inputs finish bound final := by
  have callRun : CallMemoryRules.Triple timing env (events env (actions (body summaries) n))
      (Closed inputs entry bound)
      (Closed inputs (ClosedCallMemoryCaller.readyAt entry summaries n) bound) := by
    intro state ready
    exact ClosedCallMemoryCaller.run_from_caller timing env summaries ready scopes first positive
      separated room n
  have space : inputs.length ≤ bound := (Nat.le_add_right _ _).trans (room 0)
  have combined := CallMemoryRules.sequence callRun
    (CallMemoryRules.passive timing env op inputs _ finish bound empty shape afterReady ends space
      duration) initial incoming
  exact (canonical_events env summaries n op positive separated afterCalls).symm ▸ combined

#verify_clean ordered
#verify_clean later
#verify_clean canonical_events
#verify_clean from_caller
end FormalRV.QParamSpecSys.ClosedCallMemoryDecoded
