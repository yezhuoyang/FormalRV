import FormalRV.QParamSpec.Hoare.KrausCommutation
import FormalRV.QParamSpecSys.Materialize.IndexedCommutation
import FormalRV.QParamSpecSys.Certificate.ScheduleIndependence

/-!
The existing instruction-ID schedule theorem specialized to existing Kraus channels. A
measurement may supply only the Kraus operators for its selected outcome: the conclusion
then preserves that joint branch, including its weight, rather than just an outcome average.
The input is an arbitrary matrix, so spectators and entanglement need no caller-side lemma.

These are composition rules. The caller must connect each supplied Kraus list to its actual
instruction and prove the local matrix premises. Resource and protocol admission remain the
existing independent obligations; this module does not give physical releases identity semantics.
-/

namespace FormalRV.QParamSpecSys.ChannelSchedule

open FormalRV.Framework FormalRV.QParamSpec.Hoare FormalRV.System.SysProg

variable {env : String → Nat} {raw : List SysOp} {dim : Nat}

/-- Only inverted pairs require local quantum proofs; preserved dependent pairs need none. -/
theorem of_inversions (schedule : IndexedSchedule.Witness env raw)
    (ks : Fin raw.length → List (Square dim))
    (commutes : ∀ i j, i.val < j.val →
      (schedule.position j).val < (schedule.position i).val →
      ∀ A ∈ ks i, ∀ B ∈ ks j, Commute A B) (ρ : DensityMat dim) :
    schedule.order.foldl (fun state i ↦ krausApply (ks i) state) ρ =
      (List.finRange raw.length).foldl (fun state i ↦ krausApply (ks i) state) ρ := by
  apply IndexedCommutation.fold_eq_of_inversion_commute
  intro i j before reversed
  exact KrausCommutation.apply_commute (ks i) (ks j) (commutes i j before reversed)

/-- Actual footprint admission reduces scheduled quantum equality to local disjoint cases. -/
theorem of_footprints (schedule : IndexedSchedule.Witness env raw)
    (accepted : ScheduledResources.preservesNamedOrder env raw schedule = true)
    (ks : Fin raw.length → List (Square dim))
    (separated : ∀ i j,
      List.Disjoint (ScheduledResources.quantumKeys env (raw.get i))
        (ScheduledResources.quantumKeys env (raw.get j)) →
      List.Disjoint (ScheduledResources.recordKeys env (raw.get i))
        (ScheduledResources.recordKeys env (raw.get j)) →
      ∀ A ∈ ks i, ∀ B ∈ ks j, Commute A B) (ρ : DensityMat dim) :
    schedule.order.foldl (fun state i ↦ krausApply (ks i) state) ρ =
      (List.finRange raw.length).foldl (fun state i ↦ krausApply (ks i) state) ρ := by
  apply of_inversions
  intro i j before reversed
  obtain ⟨quantum, records⟩ :=
    ScheduleIndependence.inverted_disjoint schedule accepted i j before reversed
  exact separated i j quantum records

/-- Uniformity over retained outcome assignments preserves the entire joint instrument. -/
theorem every_branch {Outcome : Type*} (schedule : IndexedSchedule.Witness env raw)
    (ks : Outcome → Fin raw.length → List (Square dim))
    (commutes : ∀ outcome i j, i.val < j.val →
      (schedule.position j).val < (schedule.position i).val →
      ∀ A ∈ ks outcome i, ∀ B ∈ ks outcome j, Commute A B)
    (ρ : DensityMat dim) :
    (fun outcome ↦ schedule.order.foldl
      (fun state i ↦ krausApply (ks outcome i) state) ρ) =
    (fun outcome ↦ (List.finRange raw.length).foldl
      (fun state i ↦ krausApply (ks outcome i) state) ρ) := by
  funext outcome
  exact of_inversions schedule (ks outcome) (commutes outcome) ρ

#verify_clean of_inversions
#verify_clean of_footprints
#verify_clean every_branch

end FormalRV.QParamSpecSys.ChannelSchedule
