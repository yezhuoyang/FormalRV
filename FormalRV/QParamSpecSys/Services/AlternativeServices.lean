import FormalRV.QParamSpecSys.Services.GadgetServiceComposition
import FormalRV.QParamSpecSys.Services.ReservationAdmission

/-! Opaque service contracts for mutually exclusive implementations. Each alternative proves
its own complete implementation, including any control-evaluation work. The caller reserves
one common envelope regardless of the selected implementation. This service rule does not
invent a guard-evaluation instruction or discharge quantum ownership and return-state proofs. -/
namespace FormalRV.QParamSpecSys.AlternativeServices

open FormalRV.System.SysProg MachineContract GadgetServices
set_option autoImplicit false

def join (a b : Profile) : Profile :=
  ⟨max a.gates b.gates, max a.factories b.factories, max a.decoders b.decoders,
    max a.classicalBitsPerUs b.classicalBitsPerUs,
    max a.routingQubitsPerUs b.routingQubitsPerUs,
    max a.ancillaQubitsPerUs b.ancillaQubitsPerUs⟩

theorem join_capacity (a b : Profile) (axis : Axis) :
    (join a b).capacity axis = max (a.capacity axis) (b.capacity axis) := by
  cases axis <;> rfl

theorem reservation_mono (child parent : Reservation)
    (inside : parent.startNs ≤ child.startNs ∧ child.finishNs ≤ parent.finishNs)
    (profile : ∀ axis, child.profile.capacity axis ≤ parent.profile.capacity axis)
    (axis : Axis) (time : Nat) : child.load axis time ≤ parent.load axis time := by
  unfold Reservation.load
  split
  · rename_i active
    rw [if_pos (by omega)]
    exact profile axis
  · exact Nat.zero_le _

/-- The callee may enlarge its declared envelope without exposing its implementation. -/
def reframe {timing : SysParams} {env : String → Nat} {extra : Axis → SysOp → Nat}
    (child : CertifiedGroup timing env extra) (parent : Reservation)
    (ordered : parent.startNs ≤ parent.finishNs)
    (inside : parent.startNs ≤ child.reservation.startNs ∧
      child.reservation.finishNs ≤ parent.finishNs)
    (profile : ∀ axis, child.reservation.profile.capacity axis ≤ parent.profile.capacity axis) :
    CertifiedGroup timing env extra := by
  let grouped := composeWithin [child] parent ordered
    (by intro group member; obtain rfl := List.mem_singleton.mp member; exact inside)
    (by intro axis time; simpa [load] using reservation_mono child.reservation parent
          inside profile axis time)
  exact ⟨parent, child.ops, by
    simpa only [grouped, composeWithin, compose, List.flatMap_cons, List.flatMap_nil,
      List.append_nil] using grouped.accepted⟩

/-- Alternatives may be indexed by arbitrary parameters, not just an enumerated branch list. -/
structure Family (α : Type*) (timing : SysParams) (env : String → Nat)
    (extra : Axis → SysOp → Nat) where
  envelope : Reservation
  ordered : envelope.startNs ≤ envelope.finishNs
  implementation : α → CertifiedGroup timing env extra
  inside : ∀ value, envelope.startNs ≤ (implementation value).reservation.startNs ∧
    (implementation value).reservation.finishNs ≤ envelope.finishNs
  profile : ∀ value axis, (implementation value).reservation.profile.capacity axis ≤
    envelope.profile.capacity axis

/-- Two exclusive implementations share the componentwise maximum, never their sum. -/
def binary {timing : SysParams} {env : String → Nat} {extra : Axis → SysOp → Nat}
    (first second : CertifiedGroup timing env extra) (start finish : Nat)
    (ordered : start ≤ finish)
    (firstInside : start ≤ first.reservation.startNs ∧ first.reservation.finishNs ≤ finish)
    (secondInside : start ≤ second.reservation.startNs ∧ second.reservation.finishNs ≤ finish) :
    Family Bool timing env extra where
  envelope := ⟨start, finish, join first.reservation.profile second.reservation.profile⟩
  ordered := ordered
  implementation := fun chosen ↦ if chosen then second else first
  inside := by intro chosen; cases chosen <;> assumption
  profile := by
    intro chosen axis
    cases chosen
    · exact (join_capacity first.reservation.profile second.reservation.profile axis) ▸
        Nat.le_max_left _ _
    · exact (join_capacity first.reservation.profile second.reservation.profile axis) ▸
        Nat.le_max_right _ _

def Family.select {α : Type*} {timing : SysParams} {env : String → Nat}
    {extra : Axis → SysOp → Nat} (family : Family α timing env extra) (value : α) :
    CertifiedGroup timing env extra :=
  reframe (family.implementation value) family.envelope family.ordered
    (family.inside value) (family.profile value)

theorem selected_ops {α : Type*} {timing : SysParams} {env : String → Nat}
    {extra : Axis → SysOp → Nat} (family : Family α timing env extra) (value : α) :
    (family.select value).ops = (family.implementation value).ops := rfl

/-- Even a branch with no work occupies the caller's complete reservation. -/
theorem selection_independent {α : Type*} {timing : SysParams} {env : String → Nat}
    {extra : Axis → SysOp → Nat} (family : Family α timing env extra) (a b : α) :
    (family.select a).reservation = (family.select b).reservation := rfl

theorem load_independent {ι α : Type*} {timing : SysParams} {env : String → Nat}
    {extra : Axis → SysOp → Nat} (families : ι → Family α timing env extra)
    (calls : List ι) (chosen other : ι → α) (axis : Axis) (time : Nat) :
    load (calls.map fun i ↦ (families i).select (chosen i)) axis time =
      load (calls.map fun i ↦ (families i).select (other i)) axis time := by
  simp only [load, List.map_map, Family.select, reframe, Function.comp_def]

/-- One envelope admission covers all simultaneous branch selections. Exact occurrence
accounting, qubit bounds and valid durations remain mandatory independent premises. -/
theorem machine_all_choices {ι α : Type*} {timing : SysParams} {env : String → Nat}
    {extra : Axis → SysOp → Nat} (families : ι → Family α timing env extra)
    (calls : List ι) (reference chosen : ι → α) (supply : Supply)
    (admitted : ReservationAdmission.fits
      (calls.map fun i ↦ (families i).select (reference i)) (capacity supply) = true)
    (ops : List SysOp)
    (accounted : ops.Perm
      (calls.flatMap fun i ↦ ((families i).implementation (chosen i)).ops))
    (peak : Nat) (qubits : peak ≤ supply.qubits)
    (durations : ops.all (timed timing env) = true) :
    MachineContract.check timing env supply peak ops extra = true := by
  apply machine_check_of_reservations (calls.map fun i ↦ (families i).select (chosen i))
    (by simpa only [List.flatMap_map, selected_ops] using accounted) supply
    ?_ peak qubits durations
  intro axis time
  rw [load_independent families calls chosen reference]
  exact ReservationAdmission.fits_sound admitted axis time

#verify_clean join_capacity
#verify_clean reservation_mono
#verify_clean reframe
#verify_clean binary
#verify_clean selected_ops
#verify_clean selection_independent
#verify_clean load_independent
#verify_clean machine_all_choices

end FormalRV.QParamSpecSys.AlternativeServices
