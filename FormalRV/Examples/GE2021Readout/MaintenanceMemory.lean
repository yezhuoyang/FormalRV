import FormalRV.Examples.GE2021Readout.ReadoutMemoryPlan
import FormalRV.Examples.GE2021Readout.ExtractionLoopMemory
import FormalRV.Examples.GE2021Readout.MaintenanceNormalization
import FormalRV.QParamSpecSys.CallLeases.ClosedCallMemoryDecoded

/-! The actual maintenance source batch uses three opaque extraction calls followed by
the emitted decoder. Its memory proof retains the incoming allocation and earlier peaks;
existing maintenance service and protocol proofs check decoder traffic and records. -/
namespace FormalRV.Examples.GE2021Readout.MaintenanceMemory
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Materialize
open CallMemoryClosedFamily
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option Elab.async false

def summaries (globals locals : Bindings) (epoch j k : Nat) :=
  let values := envOf (locals ++ globals)
  ExtractionMemory.summary (MaintenanceNormalization.data values)
    (MaintenanceNormalization.ancilla values+2184*j+728*k)
    (epoch+j*1073400+k*353800+9820440)

def decoder (globals locals : Bindings) (epoch j : Nat) :=
  instantiateOp (MaintenanceExpansion.batchLocals locals j ++ globals) (epoch+j*1073400)
    MaintenanceSource.decoder

def actions (globals locals : Bindings) (epoch j : Nat) :=
  CallMemoryIterations.actions (CallMemoryClosedFamily.body (summaries globals locals epoch j)) 3 ++
    [.primitive (decoder globals locals epoch j)]

theorem projected_batch (globals locals : Bindings) (epoch j : Nat) (legal : j < 9) :
    SourceActionProjection.actions globals (ReadoutMemoryPlan.calls globals)
      (MaintenanceExpansion.batchLocals locals j) (epoch+j*1073400) MaintenanceSource.batch =
      actions globals locals epoch j := by
  change SourceActionProjection.actions _ _ _ _ (.seq
    (.forRange "rv_maint_round" (.lit 0) MaintenanceSource.rounds ⟨.lit 353800, .ns⟩
      MaintenanceSource.callSite) (.op MaintenanceSource.decoder)) = _
  simp only [SourceActionProjection.actions, nexpr_eval, Time.toNs,
    MaintenanceExpansion.batch_count globals locals j legal, Nat.sub_zero, Nat.zero_add,
    actions, CallMemoryIterations.actions]
  apply congrArg (fun xs : List CallMemory.Action ↦
    xs ++ [CallMemory.Action.primitive (decoder globals locals epoch j)])
  apply List.flatMap_congr
  intro k _
  rw [MaintenanceExpansion.call_shape]
  simp only [SourceActionProjection.actions, ReadoutMemoryPlan.calls, SourceCompletion.start,
    Time.toNs, nexpr_eval, CallMemoryClosedFamily.body, summaries]
  have addresses := MaintenanceNormalization.addresses globals locals j k
  change [CallMemory.Action.call (ExtractionMemory.summary
      (MaintenanceExpansion.dataExpr.eval
        (envOf (MaintenanceExpansion.roundLocals locals j k ++ globals)))
      (MaintenanceExpansion.ancillaExpr.eval
        (envOf (MaintenanceExpansion.roundLocals locals j k ++ globals)))
      (epoch+j*1073400+k*353800+9820440))] = _
  rw [addresses.1, addresses.2.1]

theorem decoder_start (globals locals : Bindings) (epoch j : Nat) (legal : j < 9) :
    (decoder globals locals epoch j).startAt.toNs (envOf globals) =
      epoch+j*1073400+10881840 := by
  change epoch+j*1073400+MaintenanceSource.decoder.startAt.toNs
    (envOf (MaintenanceExpansion.batchLocals locals j ++ globals)) = _
  exact congrArg (epoch+j*1073400+·)
    (MaintenanceSource.decoder_start _ (by
      simpa only [MaintenanceExpansion.batchLocals, List.cons_append, ScopeBindings.value_here]
        using legal))

theorem decoder_empty (globals locals : Bindings) (epoch j : Nat) :
    LifetimePassiveSuffix.emptyFootprint (envOf globals) (decoder globals locals epoch j) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem decoder_shape (globals locals : Bindings) (epoch j : Nat) :
    Lifetimes.shapeOK (envOf globals) (decoder globals locals epoch j) = true := rfl

theorem scopes (globals locals : Bindings) (epoch j width base count : Nat)
    (patch : MaintenanceNormalization.data (envOf (locals ++ globals))+729 ≤ width)
    (separate : base+count ≤ MaintenanceNormalization.ancilla (envOf (locals ++ globals)))
    (k : Nat) : Scope (ExtractionLoopMemory.inputs width base count)
      (summaries globals locals epoch j k) :=
  ExtractionLoopMemory.scope width base count _ _ _ patch
    (separate.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))

theorem ordered (globals locals : Bindings) (epoch j a b : Nat) (less : a < b) :
    (summaries globals locals epoch j a).finish ≤ (summaries globals locals epoch j b).start := by
  change epoch+j*1073400+a*353800+9820440+353800 ≤ epoch+j*1073400+b*353800+9820440
  omega

theorem last_finish (globals locals : Bindings) (epoch j : Nat) :
    (summaries globals locals epoch j 2).finish = epoch+j*1073400+10881840 :=
  (congrArg (fun t ↦ t+353800)
    (Nat.add_assoc (epoch+j*1073400) (2*353800) 9820440)).trans
      ((Nat.add_assoc (epoch+j*1073400) (2*353800+9820440) 353800).trans
        (congrArg (epoch+j*1073400+·)
          (show 2*353800+9820440+353800 = 10881840 by decide)))

theorem first_start (globals locals : Bindings) (epoch j : Nat) :
    epoch+j*1073400+9820440 ≤ (summaries globals locals epoch j 0).start :=
  (congrArg (fun t ↦ t+9820440)
    ((congrArg (epoch+j*1073400+·) (Nat.zero_mul 353800)).trans
      (Nat.add_zero (epoch+j*1073400)))).symm.le

theorem positive (globals locals : Bindings) (epoch j k : Nat) :
    (summaries globals locals epoch j k).start < (summaries globals locals epoch j k).finish :=
  Nat.lt_add_of_pos_right (by decide : 0 < (353800 : Nat))

theorem after_calls (globals locals : Bindings) (epoch j : Nat) (legal : j < 9)
    (k : Nat) (inside : k < 3) :
    (summaries globals locals epoch j k).finish ≤
      (decoder globals locals epoch j).startAt.toNs (envOf globals) := by
  rw [decoder_start globals locals epoch j legal]
  change epoch+j*1073400+k*353800+9820440+353800 ≤ epoch+j*1073400+10881840
  omega

theorem after_ready (globals locals : Bindings) (epoch j : Nat) (legal : j < 9) :
    ClosedCallMemoryCaller.readyAt (epoch+j*1073400+9820440)
      (summaries globals locals epoch j) 3 ≤
        (decoder globals locals epoch j).startAt.toNs (envOf globals) :=
  ((ClosedCallMemoryCaller.readyAt_succ _ _ 2).trans
    ((last_finish globals locals epoch j).trans (decoder_start globals locals epoch j legal).symm)).le

theorem ends (globals locals : Bindings) (epoch j : Nat) (legal : j < 9) :
    (decoder globals locals epoch j).startAt.toNs (envOf globals) ≤ epoch+j*1073400+10893840 :=
  (decoder_start globals locals epoch j legal).le.trans
    (Nat.add_le_add_left (by decide : (10881840 : Nat) ≤ 10893840) _)

theorem decoder_duration (globals locals : Bindings) (epoch j : Nat) :
    (match (decoder globals locals epoch j).kind with
      | .releaseAncilla _ => true
      | _ => decide (0 < opHoldNsAt Input.timing (envOf globals)
          (decoder globals locals epoch j).kind)) = true :=
  (by decide : decide (0 < (12000 : Nat)) = true)

theorem from_caller (globals locals : Bindings) (epoch j : Nat) (legal : j < 9)
    (width base count bound : Nat) (before : CallMemory.State)
    (incoming : Closed (ExtractionLoopMemory.inputs width base count)
      (epoch+j*1073400+9820440) bound before)
    (patch : MaintenanceNormalization.data (envOf (locals ++ globals))+729 ≤ width)
    (separate : base+count ≤ MaintenanceNormalization.ancilla (envOf (locals ++ globals)))
    (room : width+count+629 ≤ bound) :
    ∃ after, CallMemory.run Input.timing (envOf globals)
      (CallMemory.events (envOf globals) (actions globals locals epoch j)) before = some after ∧
      Closed (ExtractionLoopMemory.inputs width base count) (epoch+j*1073400+10893840) bound after := by
  apply ClosedCallMemoryDecoded.from_caller Input.timing (envOf globals)
    (summaries globals locals epoch j) 3 (decoder globals locals epoch j) incoming
    (scopes globals locals epoch j width base count patch separate)
  · exact first_start globals locals epoch j
  · exact positive globals locals epoch j
  · exact ordered globals locals epoch j
  · intro k
    change (ExtractionLoopMemory.inputs width base count).length+629 ≤ bound
    rwa [ExtractionLoopMemory.input_count]
  · exact after_calls globals locals epoch j legal
  · exact after_ready globals locals epoch j legal
  · exact ends globals locals epoch j legal
  · exact decoder_empty globals locals epoch j
  · exact decoder_shape globals locals epoch j
  · exact decoder_duration globals locals epoch j

#verify_clean projected_batch
#verify_clean decoder_start
#verify_clean decoder_empty
#verify_clean decoder_shape
#verify_clean scopes
#verify_clean ordered
#verify_clean last_finish
#verify_clean first_start
#verify_clean positive
#verify_clean after_calls
#verify_clean after_ready
#verify_clean ends
#verify_clean decoder_duration
#verify_clean from_caller
end FormalRV.Examples.GE2021Readout.MaintenanceMemory
