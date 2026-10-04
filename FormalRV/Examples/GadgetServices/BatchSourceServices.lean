import FormalRV.Examples.GadgetServices.BatchSourceFamily
import FormalRV.QParamSpecSys.CallContracts.ReservationComposition

/-! Admit the actual mixed source groups using whole-call pulse reservations, for every batch
length. All six service axes use the canonical machine capacities and authored gadget profile.
-/
namespace FormalRV.Examples.GadgetServices.BatchSourceServices
open FormalRV.System.SysProg FormalRV.QEC.Parametric FormalRV.QParamSpecSys
open GadgetServices ReservationAdmission BatchSourceFamily
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def profile : Profile := ⟨1, 0, 0, 0, 0, 1⟩

theorem named_profile : GadgetServiceSpec.readProfile QuantifiedNested.specFields "batch" =
    some profile := by decide +kernel

def parent (epoch count : Nat) : Reservation := ⟨epoch, epoch + count * 1000, profile⟩

theorem trip_fits (count q abase epoch i : Nat) :
    parentFits (trip count q abase epoch i).groups
      (BatchExecutionFamily.reservation epoch i) = true := by
  simp (disch := omega) [parentFits, fits, trip, direct, pulse,
    SingleGateCall.instantiate, ReservationAdmission.composed, GadgetServices.composeWithin,
    GadgetServices.compose,
    primitive, SingleGateCall.parent, SingleGateCall.profile, context, QuantifiedNested.context,
    BatchExecutionFamily.reservation, SourceCompletion.start, Time.toNs, IdxExpr.eval,
    GadgetServices.load, Reservation.load, Profile.capacity, MachineContract.Axis.all,
    Nat.add_mul, Nat.add_assoc]

def tripGroup (count q abase epoch i : Nat) := composed (trip count q abase epoch i).groups
  (BatchExecutionFamily.reservation epoch i) (trip_fits count q abase epoch i)

theorem admitted (count q abase epoch : Nat) :
    parentFits (block count q abase epoch).groups (parent epoch count) = true := by
  change parentFits (SourceLoopAssembly.collect (family count q abase epoch)
    (List.range count)).groups _ = _
  rw [SourceLoopAssembly.collect_groups]
  change parentFits ((List.range count).flatMap (fun i ↦ (trip count q abase epoch i).groups))
    _ = _
  apply ReservationComposition.parentFits_flattened
    (fun i ↦ (trip count q abase epoch i).groups) (BatchExecutionFamily.reservation epoch)
    (trip_fits count q abase epoch) (List.range count) (parent epoch count)
  apply SymbolicCallContract.parentFits_iterations (tripGroup count q abase epoch) count
    (parent epoch count) (by simp [parent])
  · intro i hi
    change epoch ≤ epoch + i * 1000 ∧ epoch + (i + 1) * 1000 ≤ epoch + count * 1000
    omega
  · intro i j hij _
    change epoch + (i + 1) * 1000 ≤ epoch + j * 1000
    omega
  · intro i hi axis
    exact Nat.le_refl _

theorem every_service (count q abase epoch : Nat) (axis : MachineContract.Axis) (time : Nat) :
    load (block count q abase epoch).groups axis time ≤
      MachineContract.capacity QuantifiedNested.supply axis := by
  have bound := (parentFits_sound (admitted count q abase epoch)).2.2 axis time
  have capacity : profile.capacity axis ≤ MachineContract.capacity QuantifiedNested.supply axis :=
    by cases axis <;> decide +kernel
  apply bound.trans
  change (parent epoch count).load axis time ≤ _
  unfold Reservation.load
  split
  · exact capacity
  · exact Nat.zero_le _

#verify_clean named_profile
#verify_clean admitted
#verify_clean every_service
end FormalRV.Examples.GadgetServices.BatchSourceServices
