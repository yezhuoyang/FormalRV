import FormalRV.Examples.GE2021Readout.ReadoutMemoryPlan
import FormalRV.Examples.GE2021Readout.ExtractionLoopMemory
import FormalRV.QParamSpecSys.CallMemory.ClosedCallMemoryCaller

/-! Opaque memory execution of the actual active extraction source loop. Its caller supplies
the resident allocation at entry; every call and return is constructed from the saved local
contract. Ancilla identities, the full resident register and earlier peaks are retained. -/
namespace FormalRV.Examples.GE2021Readout.ActiveExtractionMemory
open FormalRV.System.SysProg QParamSpecSys Materialize CallMemoryClosedFamily
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option Elab.async false

def summaries (globals locals : Bindings) (epoch i : Nat) :=
  let values := envOf (locals ++ globals)
  ExtractionMemory.summary (ActiveExtractionSource.data values)
    (ActiveExtractionSource.ancilla values+728*i) (epoch+267840+i*353800)

theorem projected (globals locals : Bindings) (epoch : Nat) :
    SourceActionProjection.actions globals (ReadoutMemoryPlan.calls globals) locals epoch
      ActiveExtractionSource.loop =
    CallMemoryIterations.actions (CallMemoryClosedFamily.body (summaries globals locals epoch)) 27 := by
  rw [ActiveExtractionSource.shape]
  simp only [SourceActionProjection.actions, CallMemoryIterations.actions,
    nexpr_eval, Time.toNs, Nat.sub_zero, Nat.zero_add]
  apply List.flatMap_congr
  intro i _
  have addresses := ActiveExtractionSource.addresses globals locals i
  simp only [ReadoutMemoryPlan.calls, CallMemoryClosedFamily.body, summaries,
    SourceCompletion.start, Time.toNs, nexpr_eval, addresses.1, addresses.2.1]
  rw [show epoch+i*353800+267840 = epoch+267840+i*353800 by omega]

noncomputable def block (globals locals : Bindings) (epoch : Nat) (active : List String)
    (fresh : active.contains "surfaceRound" = false)
    (supplied : ParameterScope.Supplies ActiveExtractionSource.scope (locals ++ globals)) :=
  SourceFamilyAssembly.assemble (ReadoutSourceLayout.family globals) ActiveExtractionSource.loop
    locals active epoch (by rfl)
    ⟨_, ActiveExtractionSource.source globals locals epoch active fresh supplied⟩

theorem actions_exact (globals locals : Bindings) (epoch : Nat) (active : List String)
    (fresh : active.contains "surfaceRound" = false)
    (supplied : ParameterScope.Supplies ActiveExtractionSource.scope (locals ++ globals)) :
    (block globals locals epoch active fresh supplied).actions =
      CallMemoryIterations.actions (CallMemoryClosedFamily.body (summaries globals locals epoch)) 27 :=
  (SourceActionProjection.exact (ReadoutSourceLayout.family globals) (ReadoutMemoryPlan.calls globals)
    (ReadoutMemoryPlan.local_exact globals) ActiveExtractionSource.loop locals active epoch _ _).trans
      (projected globals locals epoch)

theorem scopes (globals locals : Bindings) (epoch width base count : Nat)
    (patch : ActiveExtractionSource.data (envOf (locals ++ globals))+729 ≤ width)
    (separate : base+count ≤ ActiveExtractionSource.ancilla (envOf (locals ++ globals))) (i : Nat) :
    Scope (ExtractionLoopMemory.inputs width base count) (summaries globals locals epoch i) :=
  ExtractionLoopMemory.scope width base count _ _ _ patch
    (separate.trans (Nat.le_add_right _ _))

theorem ordered (globals locals : Bindings) (epoch i j : Nat) (less : i < j) :
    (summaries globals locals epoch i).finish ≤ (summaries globals locals epoch j).start := by
  change epoch+267840+i*353800+353800 ≤ epoch+267840+j*353800
  omega

theorem run_iterations (timing : SysParams) (globals locals : Bindings) (epoch n : Nat)
    (width base count bound : Nat) (before : CallMemory.State)
    (incoming : Closed (ExtractionLoopMemory.inputs width base count) (epoch+267840) bound before)
    (patch : ActiveExtractionSource.data (envOf (locals ++ globals))+729 ≤ width)
    (separate : base+count ≤ ActiveExtractionSource.ancilla (envOf (locals ++ globals)))
    (room : width+count+629 ≤ bound) :
    ∃ after, CallMemory.run timing (envOf globals)
      (CallMemory.events (envOf globals)
        (CallMemoryIterations.actions (CallMemoryClosedFamily.body (summaries globals locals epoch)) n))
      before = some after ∧
      Closed (ExtractionLoopMemory.inputs width base count)
        (ClosedCallMemoryCaller.readyAt (epoch+267840) (summaries globals locals epoch) n)
        bound after :=
  ClosedCallMemoryCaller.run_from_caller timing (envOf globals)
    (summaries globals locals epoch) incoming (scopes globals locals epoch width base count patch separate)
    (show epoch+267840 ≤ epoch+267840+0*353800 by omega)
    (by intro i; change epoch+267840+i*353800 < epoch+267840+i*353800+353800; omega)
    (ordered globals locals epoch)
    (by intro i; change (ExtractionLoopMemory.inputs width base count).length+629 ≤ bound
        rwa [ExtractionLoopMemory.input_count]) n

theorem summary_finish (globals locals : Bindings) (epoch i : Nat) :
    (summaries globals locals epoch i).finish = epoch+267840+i*353800+353800 := rfl

theorem return_time (globals locals : Bindings) (epoch : Nat) :
    ClosedCallMemoryCaller.readyAt (epoch+267840) (summaries globals locals epoch) 27 =
      epoch+9820440 :=
  (ClosedCallMemoryCaller.readyAt_succ (epoch+267840) (summaries globals locals epoch) 26).trans
    ((summary_finish globals locals epoch 26).trans
      ((congrArg (fun t ↦ t+353800) (Nat.add_assoc epoch 267840 (26*353800))).trans
        ((Nat.add_assoc epoch (267840+26*353800) 353800).trans
          (congrArg (epoch+·) (show 267840+26*353800+353800 = 9820440 by decide)))))

theorem run_actions (globals locals : Bindings) (epoch : Nat)
    (width base count bound : Nat) (before : CallMemory.State)
    (incoming : Closed (ExtractionLoopMemory.inputs width base count) (epoch+267840) bound before)
    (patch : ActiveExtractionSource.data (envOf (locals ++ globals))+729 ≤ width)
    (separate : base+count ≤ ActiveExtractionSource.ancilla (envOf (locals ++ globals)))
    (room : width+count+629 ≤ bound) :
    ∃ after, CallMemory.run Input.timing (envOf globals)
      (CallMemory.events (envOf globals)
        (CallMemoryIterations.actions (CallMemoryClosedFamily.body (summaries globals locals epoch)) 27))
      before = some after ∧
      Closed (ExtractionLoopMemory.inputs width base count) (epoch+9820440) bound after :=
  return_time globals locals epoch ▸ run_iterations Input.timing globals locals epoch 27 width base count
    bound before incoming patch separate room

/-- No fresh initial ledger is substituted for the state produced by preparation and surgery. -/
theorem from_caller (globals locals : Bindings) (epoch : Nat) (active : List String)
    (fresh : active.contains "surfaceRound" = false)
    (supplied : ParameterScope.Supplies ActiveExtractionSource.scope (locals ++ globals))
    (width base count bound : Nat) (before : CallMemory.State)
    (incoming : Closed (ExtractionLoopMemory.inputs width base count) (epoch+267840) bound before)
    (patch : ActiveExtractionSource.data (envOf (locals ++ globals))+729 ≤ width)
    (separate : base+count ≤ ActiveExtractionSource.ancilla (envOf (locals ++ globals)))
    (room : width+count+629 ≤ bound) :
    ∃ after, CallMemory.run Input.timing (envOf globals)
      (CallMemory.events (envOf globals) (block globals locals epoch active fresh supplied).actions)
      before = some after ∧
      Closed (ExtractionLoopMemory.inputs width base count) (epoch+9820440) bound after := by
  have same := actions_exact globals locals epoch active fresh supplied
  exact same.symm ▸ run_actions globals locals epoch width base count bound before incoming
    patch separate room

#verify_clean projected
#verify_clean block
#verify_clean actions_exact
#verify_clean scopes
#verify_clean ordered
#verify_clean run_iterations
#verify_clean summary_finish
#verify_clean return_time
#verify_clean run_actions
#verify_clean from_caller
end FormalRV.Examples.GE2021Readout.ActiveExtractionMemory
