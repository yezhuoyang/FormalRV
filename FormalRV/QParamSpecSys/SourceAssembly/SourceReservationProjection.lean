import FormalRV.QParamSpecSys.SourceAssembly.SourceFamilyAssembly

/-! Project caller reservations without materializing callee operations. The call projection
is justified by the saved source-bound contracts. Primitive weights and whole-call spans remain
the canonical ones; this theorem changes only the representation of the admission problem. -/
namespace FormalRV.QParamSpecSys.SourceReservationProjection
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize SourceServices SourceFamilyAssembly
open GadgetServices
set_option autoImplicit false

abbrev Calls := Bindings → Nat → String → List IdxExpr → Time → List Reservation

def reservations (timing : SysParams) (globals : Bindings)
    (extra : MachineContract.Axis → SysOp → Nat) (calls : Calls) :
    Bindings → Nat → SysProg → List Reservation
  | _, _, .skip | _, _, .guard _ _ => []
  | locals, offset, .op op =>
      [PrimitiveServiceGroups.reservation timing (envOf globals) extra
        (instantiateOp (locals ++ globals) offset op)]
  | locals, offset, .call name args time => calls locals offset name args time
  | locals, offset, .seq a b => reservations timing globals extra calls locals offset a ++
      reservations timing globals extra calls locals offset b
  | locals, offset, .forRange binder lo hi period body =>
      let first := lo.eval (envOf (locals ++ globals))
      (List.range (hi.eval (envOf (locals ++ globals))-first)).flatMap (fun j ↦
        reservations timing globals extra calls ((binder, first+j) :: locals)
          (offset+j*period.toNs (envOf (locals ++ globals))) body)

variable {timing : SysParams} {gadgets : List SysGadget} {globals : Bindings}
  {fields : List (String × Nat)} {extra : MachineContract.Axis → SysOp → Nat}
  {allowed : String → Bool}

theorem collect_reservations {locals : Bindings} {active : List String} {offset : Nat}
    {binder : String} {first step : Nat} {body : SysProg} (count : Nat)
    (family : ∀ j, j < count → Block timing gadgets globals fields extra
      ((binder, first+j) :: locals) active (offset+j*step) body)
    (indices : List Nat) (legal : ∀ j ∈ indices, j < count) :
    ((collect count family indices legal).groups.map CertifiedGroup.reservation) =
      indices.flatMap (fun j ↦ if h : j < count then
        (family j h).groups.map CertifiedGroup.reservation else []) := by
  induction indices with
  | nil => rfl
  | cons j rest ih =>
      simp only [SourceFamilyAssembly.collect, List.flatMap_cons,
        dif_pos (legal j List.mem_cons_self), List.map_append]
      rw [ih]

theorem exact (family : Family timing gadgets globals fields extra allowed) (calls : Calls)
    (localProof : ∀ locals active offset name args time accepted source,
      (family locals active offset name args time accepted source).groups.map
        CertifiedGroup.reservation = calls locals offset name args time) (program : SysProg) :
    ∀ locals active offset accepted source,
      (assemble family program locals active offset accepted source).groups.map
        CertifiedGroup.reservation = reservations timing globals extra calls locals offset program := by
  induction program with
  | skip | op => intros; rfl
  | guard => intro _ _ _ _ source; exact (no_guard source).elim
  | call => intros; apply localProof
  | seq a b left right =>
      intro locals active offset accepted source
      simp only [assemble, SourceFamilyAssembly.sequence, reservations, List.map_append]
      rw [left, right]
  | forRange binder lo hi period body ih =>
      intro locals active offset accepted source
      simp only [assemble, reservations]
      rw [collect_reservations]
      apply List.flatMap_congr
      intro i member
      rw [dif_pos (List.mem_range.mp member)]
      exact ih _ _ _ _ _

private theorem reservation_eq (reservation : Reservation) (start finish : Nat) (profile : Profile)
    (first : reservation.startNs = start) (last : reservation.finishNs = finish)
    (capacity : reservation.profile = profile) : reservation = ⟨start, finish, profile⟩ := by
  cases reservation
  cases first
  cases last
  cases capacity
  rfl

/-- Only the named contract and actual call header determine the caller's reservation. -/
theorem call_reservation {locals : Bindings} {active : List String} {offset : Nat}
    {name : String} {args : List IdxExpr} {time : Time} {gadget : SysGadget}
    {profile : Profile} {groups : Groups timing globals extra} {actions : List CallMemory.Action}
    (layout : Layout timing gadgets globals fields extra locals active offset
      (.call name args time) groups actions)
    (found : gadgets.find? (fun g ↦ g.name == name) = some gadget)
    (named : GadgetServiceSpec.readProfile fields name = some profile) :
    groups.map CertifiedGroup.reservation =
      [⟨SourceCompletion.start globals locals offset time,
        SourceCompletion.start globals locals offset time +
          SourceCompletion.span globals locals gadget args, profile⟩] := by
  cases layout with
  | call fresh actual closed body declared start finish exactOps admitted storage memory
      memoryBound physicalBound memoryReturns =>
      have same := Option.some.inj (actual.symm.trans found)
      subst gadget
      have sameProfile := Option.some.inj (declared.symm.trans named)
      simp only [List.map_cons, List.map_nil]
      apply congrArg List.singleton
      apply reservation_eq <;> assumption

def fits (items : List Reservation) (capacity : MachineContract.Axis → Nat) : Bool :=
  MachineContract.Axis.all.all (fun axis ↦ ServiceSweep.check (capacity axis)
    (ServiceSweepAdmission.reservations axis items))

theorem member_capacity {items : List Reservation} {capacity : MachineContract.Axis → Nat}
    {item : Reservation} (accepted : fits items capacity = true) (member : item ∈ items)
    (positive : item.startNs < item.finishNs) (axis : MachineContract.Axis) :
    item.profile.capacity axis ≤ capacity axis := by
  have bounded := ServiceSweep.check_iff _ _ |>.mp
    (List.all_eq_true.mp accepted axis axis.mem_all)
  apply le_trans (b := ServiceSweep.load (ServiceSweepAdmission.reservations axis items) item.startNs)
  · apply List.le_sum_of_mem
    apply List.mem_map.mpr
    refine ⟨⟨item.startNs, item.finishNs, item.profile.capacity axis⟩,
      List.mem_map.mpr ⟨item, member, rfl⟩, ?_⟩
    simp [positive]
  · exact bounded item.startNs

theorem fits_eq (groups : Groups timing globals extra) (items : List Reservation)
    (same : groups.map CertifiedGroup.reservation = items) (capacity : MachineContract.Axis → Nat) :
    fits items capacity = ReservationAdmission.fits groups capacity := by
  rw [← ServiceSweepAdmission.caller_eq]
  simp only [fits, ServiceSweepAdmission.caller, same]

def within (items : List Reservation) (parent : Reservation) : Bool :=
  decide (parent.startNs ≤ parent.finishNs) &&
    items.all (fun item ↦ decide
      (parent.startNs ≤ item.startNs ∧ item.finishNs ≤ parent.finishNs)) &&
    fits items parent.profile.capacity

theorem within_eq (groups : Groups timing globals extra) (items : List Reservation)
    (same : groups.map CertifiedGroup.reservation = items) (parent : Reservation) :
    within items parent = ReservationAdmission.parentFits groups parent := by
  rw [← same]
  simp only [within, fits_eq groups _ rfl, List.all_map, ReservationAdmission.parentFits,
    Function.comp_def]

#verify_clean collect_reservations
#verify_clean exact
#verify_clean call_reservation
#verify_clean member_capacity
#verify_clean fits_eq
#verify_clean within_eq
end FormalRV.QParamSpecSys.SourceReservationProjection
