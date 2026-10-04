import FormalRV.Examples.GE2021Round.LeafReuse
import FormalRV.Examples.GE2021Round.RepetitionClosed
import FormalRV.QParamSpecSys.Services.IterationResources
import FormalRV.QParamSpecSys.SourceAssembly.PrimitiveServiceGroups
import FormalRV.QParamSpecSys.Decode.SizedDecode
import FormalRV.QParamSpecSys.Machine.MachineRates

/-! All six service axes for any number of real extraction calls and one sized decoder.
The local profile is reused for each nonoverlapping call. Decoder transfer time is derived
from the unchanged 192 bits/us capacity; decoder latency remains an additional 12,000 ns. -/
namespace FormalRV.Examples.GE2021Round.RepetitionServices
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Resource
open MachineContract GadgetServices RepetitionDecode
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false

def inputNs (n : Nat) := DecoderInputTime.transfer (728 * n) 192
def finish (n : Nat) := 353800 * n + inputNs n + 12000
def operations (n : Nat) := RepetitionClosed.operations n (inputNs n)
def roundGroup (i : Nat) : CertifiedGroup timing program.env (VerifiedResources.factoryDemand []) :=
  LeafReuse.services
  (Repetition.quantum i) (Repetition.classical i) (353800 * i)
def decoderGroup (n : Nat) := PrimitiveServiceGroups.group timing program.env
  (VerifiedResources.factoryDemand []) (decoder n (inputNs n))
def groups (n : Nat) := (List.range n).map roundGroup ++ [decoderGroup n]

theorem input_positive {n : Nat} (positive : 0 < n) : 0 < inputNs n :=
  DecoderInputTime.positive_transfer (by omega) (by decide +kernel)

theorem exact_ops (n : Nat) : (groups n).flatMap CertifiedGroup.ops = operations n := by
  simp only [groups, List.flatMap_append, List.flatMap_map, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]
  rfl

theorem ordered (n : Nat) : (groups n).Pairwise
    (fun a b ↦ a.reservation.finishNs ≤ b.reservation.startNs) := by
  rw [groups, List.pairwise_append]
  refine ⟨IterationResources.ordered_groups roundGroup n ?_, by simp, ?_⟩
  · intro i j earlier _
    change 353800 + 353800 * i ≤ 0 + 353800 * j
    omega
  · intro a member b last
    obtain ⟨i, present, rfl⟩ := List.mem_map.mp member
    have same : b = decoderGroup n := List.mem_singleton.mp last
    subst b
    have earlier := List.mem_range.mp present
    change 353800 + 353800 * i ≤ 353800 * n
    omega

theorem decoder_bits (n : Nat) (positive : 0 < n) :
    bandBits program.env (decoder n (inputNs n)).reads +
      bandBits program.env (decoder n (inputNs n)).writes = 728 * n := by
  simp [decoder, bandBits, RecordBand.lenOf, nexpr_eval]
  omega

theorem decoder_reserved (n : Nat) (positive : 0 < n) (axis : Axis) :
    (decoderGroup n).reservation.profile.capacity axis ≤ capacity supply axis := by
  rw [show (decoderGroup n).reservation.profile.capacity axis =
      weight timing program.env axis (decoder n (inputNs n))
        (VerifiedResources.factoryDemand []) from
    PrimitiveServiceGroups.profile_capacity _ _ _ _ _]
  have time := input_positive positive
  have bits := decoder_bits n positive
  cases axis with
  | classical =>
      change ratePerUs _ (max 1 (inputNs n)) + 0 ≤ 192
      rw [Nat.add_zero, max_eq_right (by omega), bits]
      exact DecoderInputTime.reservation_fits (by omega) (by decide +kernel)
  | decoders => change 1 ≤ 12; decide +kernel
  | ancilla =>
      change ratePerUs 0 (12000 + inputNs n) + 0 ≤ 20
      rw [ratePerUs_zero _ (by omega)]
      decide +kernel
  | gates => change 0 ≤ 96; omega
  | factories => change 0 ≤ 28; omega
  | routing => change 0 ≤ 12; omega

theorem reserved (n : Nat) (positive : 0 < n) (axis : Axis) (time : Nat) :
    GadgetServices.load (groups n) axis time ≤ capacity supply axis := by
  apply sequential_load_bound _ (ordered n) axis time _
  intro group member
  rcases List.mem_append.mp member with call | final
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp call
    change LeafServices.profile.capacity axis ≤ capacity supply axis
    cases axis <;> decide +kernel
  · have same := List.mem_singleton.mp final
    subst group
    exact decoder_reserved n positive axis

theorem local_static : LeafInput.leafOps.all (VerifiedResources.supported program.env) = true ∧
    LeafInput.leafOps.all (VerifiedResources.factoryFits timing program.env []) = true ∧
    LeafInput.leafOps.all (MachineContract.timed timing program.env) = true := by decide +kernel

theorem call_static (i : Nat) :
    (roundGroup i).ops.all (VerifiedResources.supported program.env) = true ∧
    (roundGroup i).ops.all (VerifiedResources.factoryFits timing program.env []) = true ∧
    (roundGroup i).ops.all (MachineContract.timed timing program.env) = true := by
  change ((Repetition.body i).map (ClockTranslation.operation program.env (353800 * i))).all _ =
    true ∧ _ ∧ _
  have supportShift (op : SysOp) : VerifiedResources.supported program.env
      (ClockTranslation.operation program.env (353800 * i) op) =
        VerifiedResources.supported program.env op := rfl
  have factoryShift (op : SysOp) : VerifiedResources.factoryFits timing program.env []
      (ClockTranslation.operation program.env (353800 * i) op) =
        VerifiedResources.factoryFits timing program.env [] op := rfl
  have timedShift (op : SysOp) : MachineContract.timed timing program.env
      (ClockTranslation.operation program.env (353800 * i) op) =
        MachineContract.timed timing program.env op := rfl
  have timedOffset (op : SysOp) : MachineContract.timed timing program.env
      (RegisterOffset.operation program.env (Repetition.quantum i) (Repetition.classical i) op) =
        MachineContract.timed timing program.env op := by
    cases kind : op.kind <;> simp [MachineContract.timed, RegisterOffset.operation, kind]
  simp only [Repetition.body, List.all_map, Function.comp_def, supportShift, factoryShift,
    timedShift, RegisterOffsetAdmission.supported, RegisterOffsetAdmission.factory, timedOffset]
  exact local_static

theorem static (n : Nat) (positive : 0 < n) :
    (operations n).all (VerifiedResources.supported program.env) = true ∧
    (operations n).all (VerifiedResources.factoryFits timing program.env []) = true ∧
    (operations n).all (MachineContract.timed timing program.env) = true := by
  have time := input_positive positive
  have calls : (Repetition.operations n).all (VerifiedResources.supported program.env) = true ∧
      (Repetition.operations n).all (VerifiedResources.factoryFits timing program.env []) = true ∧
      (Repetition.operations n).all (MachineContract.timed timing program.env) = true :=
    ⟨IterationResources.all_trips _ n _ (fun i _ ↦ (call_static i).1),
      IterationResources.all_trips _ n _ (fun i _ ↦ (call_static i).2.1),
      IterationResources.all_trips _ n _ (fun i _ ↦ (call_static i).2.2)⟩
  simp only [operations, RepetitionClosed.operations, List.all_append, Bool.and_eq_true,
    List.all_cons, List.all_nil, Bool.and_true]
  refine ⟨⟨calls.1, ?_⟩, ⟨calls.2.1, ?_⟩, ⟨calls.2.2, ?_⟩⟩
  · simpa [VerifiedResources.supported, decoder, nexpr_eval] using time
  · rfl
  · simp [MachineContract.timed, decoder, opHoldNsAt, nexpr_eval, time, timing]

theorem admitted (n : Nat) (positive : 0 < n) :
    MachineContract.check timing program.env supply 1358 (operations n)
      (VerifiedResources.factoryDemand []) = true :=
  machine_check_of_reservations (groups n) ((exact_ops n).symm ▸ List.Perm.refl _) supply
    (reserved n positive) 1358 (by decide +kernel) (static n positive).2.2

theorem completion (n : Nat) : TextResourceAudit.completionNs timing program.env (operations n) ≤
    finish n := by
  apply (TextResourceAudit.completion_le_iff _ _ _ _).mpr
  rw [← exact_ops]
  have within := windows_within_parent (groups n) ⟨0, finish n, LeafServices.profile⟩ (by
    intro group member
    rcases List.mem_append.mp member with call | final
    · obtain ⟨i, index, rfl⟩ := List.mem_map.mp call
      have earlier := List.mem_range.mp index
      change 0 ≤ 0 + 353800 * i ∧ 353800 + 353800 * i ≤ finish n
      unfold finish
      omega
    · have same := List.mem_singleton.mp final
      subst group
      change 0 ≤ 353800 * n ∧ 353800 * n + (12000 + inputNs n) ≤ finish n
      unfold finish
      omega)
  exact fun window member ↦ (within window member).2

#verify_clean exact_ops
#verify_clean input_positive
#verify_clean ordered
#verify_clean decoder_reserved
#verify_clean reserved
#verify_clean local_static
#verify_clean call_static
#verify_clean static
#verify_clean admitted
#verify_clean completion
end FormalRV.Examples.GE2021Round.RepetitionServices
