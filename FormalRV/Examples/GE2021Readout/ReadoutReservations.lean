import FormalRV.Examples.GE2021Readout.ReadoutSourceLayout
import FormalRV.Examples.GE2021Readout.ReadoutCallNames
import FormalRV.QParamSpecSys.SourceAssembly.SourceReservationProjection
import FormalRV.QParamSpecSys.CallContracts.SymbolicCallContract

/-! Admission of the complete caller's opaque service envelopes. Each extraction contributes
one reservation; its physical implementation is never evaluated by the caller capacity check.
The projected list is proved equal to the existing canonical source-bound service groups. -/
namespace FormalRV.Examples.GE2021Readout.ReadoutReservations
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Materialize GadgetServices
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

def calls (globals : Bindings) : SourceReservationProjection.Calls
  | locals, offset, "surfaceRound", _, time =>
      [ExtractionContract.parent (SourceCompletion.start globals locals offset time)]
  | _, _, _, _, _ => []

theorem local_exact (globals locals : Bindings) (active : List String) (offset : Nat)
    (name : String) (args : List IdxExpr) (time : Time) (allowed : (name == "surfaceRound") = true)
    (source : SourceFamilyAssembly.HasSource Input.program.gadgets globals locals active offset
      (.call name args time)) :
    (ReadoutSourceLayout.family globals locals active offset name args time allowed source).groups.map
      CertifiedGroup.reservation = calls globals locals offset name args time := by
  have same : name = "surfaceRound" := of_decide_eq_true allowed
  subst name
  exact SourceReservationProjection.call_reservation
    (ReadoutSourceLayout.family globals locals active offset "surfaceRound" args time
      allowed source).layout (gadget := Input.extraction) (by rfl)
    (ExtractionContract.named_profile globals)

def items := SourceReservationProjection.reservations Input.timing Input.program.witness
  (VerifiedResources.factoryDemand []) (calls Input.program.witness)
  ReadoutAssembly.locals 0 Input.readout.body

theorem exact_items : ReadoutSourceLayout.root.groups.map CertifiedGroup.reservation = items :=
  SourceReservationProjection.exact (ReadoutSourceLayout.family Input.program.witness)
    (calls Input.program.witness) (local_exact Input.program.witness)
    Input.readout.body ReadoutAssembly.locals ["readout"] 0 ReadoutCallNames.allowed
    ⟨_, ReadoutAssembly.source _ _ _ _ (by rfl) ReadoutAssembly.root_scope⟩

def parent : Reservation := ⟨0, 116787945, ExtractionContract.profile⟩

theorem compact_size : items.length = 3336 := by decide +kernel

theorem compact_admission : SourceReservationProjection.within items parent = true := by
  decide +kernel

theorem admitted : ReservationAdmission.parentFits ReadoutSourceLayout.root.groups parent = true :=
  (SourceReservationProjection.within_eq _ _ exact_items parent).symm.trans compact_admission

/-- Machine sensitivity reuses the source theorem; only six scalar inequalities change. -/
theorem machine (supply : MachineContract.Supply)
    (room : ∀ axis, parent.profile.capacity axis ≤ MachineContract.capacity supply axis) :
    ReservationAdmission.fits ReadoutSourceLayout.root.groups
      (MachineContract.capacity supply) = true := by
  apply SymbolicCallContract.fits_of_bound
  intro axis time
  have bounded := (ReservationAdmission.parentFits_sound admitted).2.2 axis time
  have envelope : parent.load axis time ≤ parent.profile.capacity axis := by
    unfold Reservation.load
    split <;> omega
  exact (bounded.trans envelope).trans (room axis)

theorem baseline : ReservationAdmission.fits ReadoutSourceLayout.root.groups
    (MachineContract.capacity Input.supply) = true :=
  machine Input.supply (by intro axis; cases axis <;> decide +kernel)

/-- The first active extraction really occupies the authored envelope for a positive interval. -/
theorem first_extraction : ExtractionContract.parent 267840 ∈ items := by decide +kernel

theorem service_capacities_iff (supply : MachineContract.Supply) :
    ReservationAdmission.fits ReadoutSourceLayout.root.groups
      (MachineContract.capacity supply) = true ↔
    ∀ axis, parent.profile.capacity axis ≤ MachineContract.capacity supply axis := by
  constructor
  · intro accepted axis
    have projected : SourceReservationProjection.fits items (MachineContract.capacity supply) =
        true := (SourceReservationProjection.fits_eq _ _ exact_items _).trans accepted
    exact SourceReservationProjection.member_capacity projected first_extraction (by decide) axis
  · exact machine supply

#verify_clean local_exact
#verify_clean exact_items
#verify_clean compact_size
#verify_clean compact_admission
#verify_clean admitted
#verify_clean machine
#verify_clean baseline
#verify_clean first_extraction
#verify_clean service_capacities_iff
end FormalRV.Examples.GE2021Readout.ReadoutReservations
