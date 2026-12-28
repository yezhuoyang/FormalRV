import FormalRV.QParamSpecSys.SourceAssembly.SourceServices
import FormalRV.QParamSpecSys.Services.ServiceSweepAdmission

/-!
# Primitive service groups

This module packages primitive services using the canonical instruction weights: `reservation`,
`group`, `groups` and `registry`, with `profile_capacity`, `singleton_peak`, `accepted`,
`exact_ops`, `exact_claims`, `parent_eq` and `registry_primitive`. This service-only view does not
erase opaque calls or discharge lifetime, timing-validity, source or protocol obligations.
-/
namespace FormalRV.QParamSpecSys.PrimitiveServiceGroups
open FormalRV.System.SysProg MachineContract GadgetServices
set_option autoImplicit false

def reservation (timing : SysParams) (env : String → Nat) (extra : Axis → SysOp → Nat)
    (op : SysOp) : Reservation :=
  ⟨op.startAt.toNs env, op.startAt.toNs env + opHoldNsAt timing env op.kind,
    SourceServices.instructionProfile timing env extra op⟩

theorem profile_capacity (timing : SysParams) (env : String → Nat)
    (extra : Axis → SysOp → Nat) (op : SysOp) (axis : Axis) :
    (reservation timing env extra op).profile.capacity axis =
      weight timing env axis op (extra := extra) := by cases axis <;> rfl

theorem singleton_peak (weight : SysOp → Nat) (start finish : Nat) (op : SysOp) :
    Laws.peakSpec weight [(start, finish, op)] ≤ weight op := by
  cases covered : Laws.covers start (start, finish, op) <;>
    simp [Laws.peakSpec, Laws.loadAt, covered]

theorem accepted (timing : SysParams) (env : String → Nat) (extra : Axis → SysOp → Nat)
    (op : SysOp) : GadgetServices.check timing env extra (reservation timing env extra op) [op] =
      true := by
  simp only [GadgetServices.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨Nat.le_add_right _ _, ?_⟩, ?_⟩
  · intro window member
    simp only [traceWindows, List.map_cons, List.map_nil, List.mem_singleton] at member
    subst window
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · intro axis _
    rw [profile_capacity]
    exact singleton_peak _ _ _ _

def group (timing : SysParams) (env : String → Nat) (extra : Axis → SysOp → Nat) (op : SysOp) :
    CertifiedGroup timing env extra :=
  ⟨reservation timing env extra op, [op], accepted timing env extra op⟩

def groups (timing : SysParams) (env : String → Nat) (extra : Axis → SysOp → Nat)
    (ops : List SysOp) : List (CertifiedGroup timing env extra) := ops.map (group timing env extra)

theorem exact_ops (timing : SysParams) (env : String → Nat) (extra : Axis → SysOp → Nat)
    (ops : List SysOp) : (groups timing env extra ops).flatMap CertifiedGroup.ops = ops := by
  simp [groups, group, List.flatMap_map]

theorem exact_claims (timing : SysParams) (env : String → Nat) (extra : Axis → SysOp → Nat)
    (ops : List SysOp) (axis : Axis) :
    ServiceSweepAdmission.reservations axis
        ((groups timing env extra ops).map CertifiedGroup.reservation) =
      ServiceSweep.windows (weight timing env axis (extra := extra))
      (traceWindows timing env ops) := by
  simp only [ServiceSweepAdmission.reservations, groups, List.map_map, Function.comp_def,
    group, profile_capacity, ServiceSweep.windows, traceWindows]
  rfl

/-- Parent admission for primitive children is exactly the existing gadget service check. -/
theorem parent_eq (timing : SysParams) (env : String → Nat) (extra : Axis → SysOp → Nat)
    (ops : List SysOp) (parent : Reservation) :
    ReservationAdmission.parentFits (groups timing env extra ops) parent =
      GadgetServices.check timing env extra parent ops := by
  rw [← ServiceSweepAdmission.parent_eq, ← ServiceSweepAdmission.gadget_eq]
  simp only [ServiceSweepAdmission.parent, ServiceSweepAdmission.gadget,
    ServiceSweepAdmission.caller, exact_claims]
  simp only [groups, List.all_map, Function.comp_def, group, reservation, traceWindows]
  rfl

def registry (timing : SysParams) (globals : Materialize.Bindings)
    (fields : List (String × Nat)) (extra : Axis → SysOp → Nat) :
    (ops : List SysOp) → SourceServices.Registry timing globals fields extra
      (groups timing (Materialize.envOf globals) extra ops) (ops.map CallMemory.Action.primitive)
  | [] => .nil
  | op :: ops => .cons (.primitive _ op rfl) (registry timing globals fields extra ops)

theorem registry_primitive (timing : SysParams) (globals : Materialize.Bindings)
    (fields : List (String × Nat)) (extra : Axis → SysOp → Nat) (ops : List SysOp) :
    (registry timing globals fields extra ops).isPrimitive = true := by
  induction ops with
  | nil => rfl
  | cons op ops ih => exact ih

#verify_clean profile_capacity
#verify_clean singleton_peak
#verify_clean accepted
#verify_clean exact_ops
#verify_clean exact_claims
#verify_clean parent_eq
#verify_clean registry
#verify_clean registry_primitive
end FormalRV.QParamSpecSys.PrimitiveServiceGroups
