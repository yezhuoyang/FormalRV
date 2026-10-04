import FormalRV.QParamSpecSys.SourceAssembly.PrimitiveSourceAssembly
import FormalRV.QParamSpecSys.SourceChecks.CompletionAssembly

/-! Recover the canonical completion check from a saved primitive source expansion and
proved operation deadlines. Primitive loops are supported; opaque calls remain excluded and
must use the separate named-span rule. No operation or source interpreter is run again. -/
namespace FormalRV.QParamSpecSys.PrimitiveSourceCompletion
open FormalRV.System.SysProg Materialize SourceCompletion
set_option autoImplicit false

theorem primitive {timing : SysParams} {gadgets : List SysGadget} {globals locals : Bindings}
    {fields : List (String × Nat)} {active : List String} {offset : Nat}
    {program : SysProg} {ops : List SysOp} (deadline : Nat)
    (source : Expands gadgets globals locals active offset program ops) :
    PrimitiveSourceAssembly.noCalls program = true →
    (∀ op ∈ ops, op.startAt.toNs (envOf globals) + opHoldNsAt timing (envOf globals) op.kind ≤ deadline) →
    ∀ fuel, program.nodes < fuel →
      check timing gadgets globals fields fuel locals active offset program deadline = true := by
  induction source using Expands.rec
      (motive_2 := fun locals active offset binder first step body indices ops _ ↦
        PrimitiveSourceAssembly.noCalls body = true →
        (∀ op ∈ ops, op.startAt.toNs (envOf globals) +
          opHoldNsAt timing (envOf globals) op.kind ≤ deadline) →
        ∀ fuel, body.nodes < fuel → indices.all (fun j ↦ check timing gadgets globals fields fuel
          ((binder, first + j) :: locals) active (offset + j * step) body deadline) = true) with
  | skip =>
      intro _ _ fuel enough
      cases fuel with
      | zero => omega
      | succ fuel => rfl
  | op closed =>
      intro _ ends fuel enough
      cases fuel with
      | zero => omega
      | succ fuel => exact Bool.and_eq_true_iff.mpr ⟨closed, decide_eq_true (ends _ (by simp))⟩
  | @seq locals active offset a b left right _ _ first second =>
      intro plain ends fuel enough
      have parts := Bool.and_eq_true_iff.mp plain
      cases fuel with
      | zero => omega
      | succ fuel =>
          apply CompletionAssembly.sequence
          · exact first parts.1 (fun op member ↦ ends op (List.mem_append_left _ member)) fuel
              (by change 1 + a.nodes + b.nodes < fuel + 1 at enough; omega)
          · exact second parts.2 (fun op member ↦ ends op (List.mem_append_right _ member)) fuel
              (by change 1 + a.nodes + b.nodes < fuel + 1 at enough; omega)
  | @loop locals active offset binder lo hi period body ops closed _ trips =>
      intro plain ends fuel enough
      cases fuel with
      | zero => omega
      | succ fuel =>
          apply CompletionAssembly.loop
          · exact closed
          · exact trips plain ends fuel (by change 1 + body.nodes < fuel + 1 at enough; omega)
  | call =>
      intro plain
      contradiction
  | nil => rfl
  | cons _ _ first second =>
      rename_i plain ends fuel enough
      exact Bool.and_eq_true_iff.mpr
        ⟨first plain (fun op member ↦ ends op (List.mem_append_left _ member)) fuel enough,
          second plain (fun op member ↦ ends op (List.mem_append_right _ member)) fuel enough⟩

theorem ends_of_services {timing : SysParams} {env : String → Nat}
    {extra : MachineContract.Axis → SysOp → Nat} {parent : GadgetServices.Reservation}
    {ops : List SysOp} (accepted : GadgetServices.check timing env extra parent ops = true) :
    ∀ op ∈ ops, op.startAt.toNs env + opHoldNsAt timing env op.kind ≤ parent.finishNs := by
  have windows := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp accepted).1).2
  intro op member
  exact (of_decide_eq_true (List.all_eq_true.mp windows _ (List.mem_map.mpr ⟨op, member, rfl⟩))).2

#verify_clean primitive
#verify_clean ends_of_services
end FormalRV.QParamSpecSys.PrimitiveSourceCompletion
