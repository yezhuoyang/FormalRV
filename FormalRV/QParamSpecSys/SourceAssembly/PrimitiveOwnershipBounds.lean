import FormalRV.QParamSpecSys.SourceAssembly.PrimitiveSourceOwnership
import FormalRV.QParamSpecSys.SourceChecks.OwnershipIntervals

/-! Bound the canonical ownership regions using a saved primitive source and service proof.
The primitive body is never evaluated; arbitrary loop counts follow by induction. -/
namespace FormalRV.QParamSpecSys.PrimitiveOwnershipBounds
open FormalRV.System.SysProg Materialize SourceOwnership OwnershipAssembly
set_option autoImplicit false

def actual (timing : SysParams) (env : String → Nat) (op : SysOp) : Region :=
  ⟨op.startAt.toNs env, op.startAt.toNs env + opHoldNsAt timing env op.kind,
    LifetimeFrame.touched env op, false⟩

theorem expose {timing : SysParams} {gadgets : List SysGadget} {globals locals : Bindings}
    {active : List String} {offset : Nat} {program : SysProg} {ops : List SysOp}
    (source : Expands gadgets globals locals active offset program ops) :
    PrimitiveSourceAssembly.noCalls program = true →
    Exposes timing gadgets globals locals active offset program
      (ops.map (actual timing (envOf globals))) := by
  induction source using Expands.rec
      (motive_2 := fun locals active offset binder first step body indices ops _ ↦
        PrimitiveSourceAssembly.noCalls body = true →
        ∃ blocks : List (Nat × List Region), blocks.map Prod.fst = indices ∧
          ExposedTrips timing gadgets globals locals active offset binder first step body blocks ∧
          blocks.flatMap Prod.snd = ops.map (actual timing (envOf globals))) with
  | skip => exact fun _ ↦ .skip
  | op => exact fun _ ↦ .op
  | seq _ _ first second =>
      intro plain
      have parts := Bool.and_eq_true_iff.mp plain
      simpa only [List.map_append] using Exposes.seq (first parts.1) (second parts.2)
  | loop _ _ trips =>
      intro plain
      obtain ⟨blocks, indices, exposed, same⟩ := trips plain
      rw [← same]
      exact .loop indices exposed
  | call => intro plain; contradiction
  | nil => exact ⟨[], rfl, by simp [ExposedTrips], rfl⟩
  | @cons locals active offset binder firstIndex step body j js head tail _ _ first second =>
      rename_i plain
      obtain ⟨blocks, indices, exposed, same⟩ := second plain
      refine ⟨(j, head.map (actual timing (envOf globals))) :: blocks, ?_, ?_, ?_⟩
      · simpa only [List.map_cons] using congrArg (_ :: ·) indices
      · exact exposed_cons _ _ _ _ _ _ _ _ _ _ _ _ _ (first plain) exposed
      · simpa only [List.flatMap_cons, List.map_append] using congrArg
          (head.map (actual timing (envOf globals)) ++ ·) same

theorem safe (timing : SysParams) (env : String → Nat) (ops : List SysOp) :
    Safe (ops.map (actual timing env)) := by
  apply safe_primitives
  simp only [List.all_map, Function.comp_def, actual, Bool.not_false]
  exact List.all_eq_true.mpr (by intros; rfl)

theorem bounds {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {extra : MachineContract.Axis → SysOp → Nat} {parent : GadgetServices.Reservation}
    (accepted : GadgetServices.check timing env extra parent ops = true) :
    OwnershipIntervals.Bounds (ops.map (actual timing env)) parent.startNs parent.finishNs := by
  have windows := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp accepted).1).2
  intro region member
  obtain ⟨op, inside, rfl⟩ := List.mem_map.mp member
  have limits := of_decide_eq_true
    (List.all_eq_true.mp windows _ (List.mem_map.mpr ⟨op, inside, rfl⟩))
  exact ⟨limits.1, Nat.le_add_right _ _, limits.2⟩

#verify_clean expose
#verify_clean safe
#verify_clean bounds
end FormalRV.QParamSpecSys.PrimitiveOwnershipBounds
