import FormalRV.QParamSpecSys.SourceAssembly.SourceServices
import FormalRV.QParamSpecSys.SourceAssembly.PrimitiveSourceCompletion

/-! Recover the canonical completion checker from saved source service contracts.
The proof composes bounds and named call spans; it never runs a source interpreter.
Fuel is an existential traversal witness, not a request to unroll a loop. -/
namespace FormalRV.QParamSpecSys.SourceServiceCompletion
open FormalRV.System.SysProg Materialize SourceServices GadgetServices SourceCompletion
set_option autoImplicit false

/-- Call spans must be well scoped. Argument and arity obligations are kept explicit. -/
def SpansClosed (gadgets : List SysGadget) (globals : Bindings) : Prop :=
  ∀ locals name args gadget,
    gadgets.find? (fun g ↦ g.name == name) = some gadget →
    args.length = gadget.formals.length → args.all (exprClosed (locals ++ globals)) = true →
    exprClosed (arguments globals locals gadget args ++ globals) gadget.span.value = true

theorem completion {timing : SysParams} {gadgets : List SysGadget} {globals : Bindings}
    {fields : List (String × Nat)} {extra : MachineContract.Axis → SysOp → Nat}
    {locals : Bindings} {active : List String} {offset : Nat} {program : SysProg}
    {groups : Groups timing globals extra} {actions : List CallMemory.Action}
    (spans : SpansClosed gadgets globals)
    (layout : Layout timing gadgets globals fields extra locals active offset program groups actions) :
    ∃ depth, ∀ fuel, depth ≤ fuel → ∀ deadline,
      (∀ group ∈ groups, group.reservation.finishNs ≤ deadline) →
      check timing gadgets globals fields fuel locals active offset program deadline = true := by
  induction layout using Layout.rec
      (motive_2 := fun locals active offset binder first step body indices groups _ _ ↦
        ∃ depth, ∀ fuel, depth ≤ fuel → ∀ deadline,
          (∀ group ∈ groups, group.reservation.finishNs ≤ deadline) →
          indices.all (fun j ↦ check timing gadgets globals fields fuel
            ((binder, first+j) :: locals) active (offset+j*step) body deadline) = true) with
  | skip =>
      refine ⟨1, ?_⟩
      intro fuel enough deadline ends
      cases fuel with
      | zero => omega
      | succ => rfl
  | @op locals active offset op group closed actual =>
      refine ⟨1, ?_⟩
      intro fuel enough deadline ends
      cases fuel with
      | zero => omega
      | succ fuel =>
          have endBound := PrimitiveSourceCompletion.ends_of_services group.accepted
            (instantiateOp (locals ++ globals) offset op) (by rw [actual]; exact List.mem_singleton_self _)
          exact Bool.and_eq_true_iff.mpr ⟨closed,
            decide_eq_true (endBound.trans (ends group List.mem_cons_self))⟩
  | @seq locals active offset a b left right leftActions rightActions _ _ first second =>
      obtain ⟨leftDepth, leftDone⟩ := first
      obtain ⟨rightDepth, rightDone⟩ := second
      refine ⟨max leftDepth rightDepth + 1, ?_⟩
      intro fuel enough deadline ends
      cases fuel with
      | zero => omega
      | succ fuel =>
          exact Bool.and_eq_true_iff.mpr
            ⟨leftDone fuel (by omega) deadline (fun group member ↦ ends group (List.mem_append_left _ member)),
             rightDone fuel (by omega) deadline (fun group member ↦ ends group (List.mem_append_right _ member))⟩
  | loop closed _ trips =>
      obtain ⟨depth, done⟩ := trips
      refine ⟨depth+1, ?_⟩
      intro fuel enough deadline ends
      cases fuel with
      | zero => omega
      | succ fuel => exact Bool.and_eq_true_iff.mpr ⟨closed, done fuel (by omega) deadline ends⟩
  | @call locals active offset name args time gadget actions children group fresh found closed body
      named starts finishes exactOps contained storage memory memoryBound physicalBound returned child =>
      obtain ⟨depth, done⟩ := child
      refine ⟨depth+1, ?_⟩
      intro fuel enough deadline ends
      cases fuel with
      | zero => omega
      | succ fuel =>
          apply CompletionAssembly.call _ _ _ _ _ _ _ _ _ _ _ _ gadget storage.budget fresh found storage.named
          · have exprs := Bool.and_eq_true_iff.mp closed
            have argsClosed := Bool.and_eq_true_iff.mp exprs.1
            have spanClosed := spans locals name args gadget found
              (by simpa using argsClosed.1) argsClosed.2
            have bound := storage.runtimeBound
            have finish := ends group List.mem_cons_self
            rw [finishes] at finish
            exact Bool.and_eq_true_iff.mpr
              ⟨Bool.and_eq_true_iff.mpr ⟨closed, spanClosed⟩,
                decide_eq_true ⟨finish, by simpa using bound⟩⟩
          · apply done fuel (by omega)
            intro item member
            have bound := (ReservationAdmission.parentFits_sound contained).2.1 item member
            rw [← finishes]
            exact bound.2
  | nil => exact ⟨0, by intros; rfl⟩
  | cons _ _ first second =>
      obtain ⟨leftDepth, leftDone⟩ := first
      obtain ⟨rightDepth, rightDone⟩ := second
      refine ⟨max leftDepth rightDepth, ?_⟩
      intro fuel enough deadline ends
      exact Bool.and_eq_true_iff.mpr
        ⟨leftDone fuel (by omega) deadline (fun group member ↦ ends group (List.mem_append_left _ member)),
         rightDone fuel (by omega) deadline (fun group member ↦ ends group (List.mem_append_right _ member))⟩

#verify_clean completion
end FormalRV.QParamSpecSys.SourceServiceCompletion
