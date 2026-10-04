import FormalRV.QParamSpecSys.Parametric.ParametricCallAssembly

/-! Full source deadlines, including empty calls and all nested returns. Bounding physical
operations alone would omit these events. Per-call span checks already belong to the local
storage contract; this rule transports full reservation deadlines through source structure.
-/
namespace FormalRV.QParamSpecSys.ParametricCallAssembly
open FormalRV.System.SysProg Materialize SourceServices GadgetServices ReservationAdmission
set_option autoImplicit false

theorem Layout.completion_bound {timing : SysParams} {gadgets : List SysGadget}
    {globals : Bindings} {specs : Specifications} {extra : MachineContract.Axis → SysOp → Nat}
    {locals : Bindings} {active : List String} {offset : Nat} {program : SysProg}
    {groups : Groups timing globals extra}
    {items : List (CallPlanAssembly.Item timing (envOf globals))}
    (layout : Layout timing gadgets globals specs extra locals active offset program groups items) :
    ∀ deadline, (∀ group ∈ groups, group.reservation.finishNs ≤ deadline) →
      ∀ finish, SourceCompletion.Event timing gadgets globals locals offset program finish →
        finish ≤ deadline := by
  induction layout using Layout.rec
      (motive_2 := fun ls _ base binder first step body indices gs _ _ ↦
        ∀ deadline, (∀ group ∈ gs, group.reservation.finishNs ≤ deadline) →
          ∀ j ∈ indices, ∀ finish, SourceCompletion.Event timing gadgets globals
            ((binder, first + j) :: ls) (base + j * step) body finish → finish ≤ deadline) with
  | skip => intro _ _ _ event; cases event
  | op closed =>
      intro deadline bound finish event
      cases event
      exact bound _ (List.mem_cons_self ..)
  | seq _ _ first second =>
      intro deadline bound finish event
      cases event with
      | left event => exact first deadline (fun g hg ↦ bound g (List.mem_append_left _ hg)) _ event
      | right event => exact second deadline (fun g hg ↦ bound g (List.mem_append_right _ hg)) _ event
  | loop _ _ trips =>
      intro deadline bound finish event
      cases event with
      | loop member event => exact trips deadline bound _ member _ event
  | call fresh found closed spanClosed fieldsClosed child named admitted proof body =>
      intro deadline bound finish event
      have parentBound := bound _ (List.mem_cons_self ..)
      have contained := (parentFits_sound admitted).2.1
      cases event with
      | callReturn other =>
          have same := Option.some.inj (found.symm.trans other)
          subst same
          exact parentBound
      | callBody other event =>
          have same := Option.some.inj (found.symm.trans other)
          subst same
          exact (body _ (fun g hg ↦ (contained g hg).2) _ event).trans parentBound
  | nil => rename_i deadline bound j member finish event; cases member
  | cons _ _ first rest =>
      rename_i deadline bound j member finish event
      rcases List.mem_cons.mp member with rfl | later
      · exact first deadline (fun g hg ↦ bound g (List.mem_append_left _ hg)) _ event
      · exact rest deadline (fun g hg ↦ bound g (List.mem_append_right _ hg)) j later _ event

#verify_clean Layout.completion_bound
end FormalRV.QParamSpecSys.ParametricCallAssembly
