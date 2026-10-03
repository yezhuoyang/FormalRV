import FormalRV.Audit.Gidney2025.Resource.System.Surface25.RepeatedCalls.Surface25RepeatedLowerBounds
import FormalRV.QParamSpecSys.IterationResources

/-! Whole-window service admission for arbitrary repetitions of the saved component.
Every invocation reserves an explicit profile for its full interval. This closes all-time
machine-service bounds and the concrete deadline, while caller lifetime/source admission
remains a separate obligation; the supplied peak is not a proof of physical memory execution. -/
namespace FormalRV.Audit.SystemPaperInputs.Surface25RepeatedServices
open FormalRV.System.SysProg FormalRV.QParamSpecSys GadgetServices MachineContract
open Surface25Completion Surface25ServiceBounds Surface25RepeatedProtocol
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 64000000

def profile : Profile := ⟨64, 6, 8, 128, 16, 16⟩

theorem profile_capacity (axis : Axis) : profile.capacity axis = capacity supply axis := by
  cases axis <;> rfl

def original : CertifiedGroup timing program.env (VerifiedResources.factoryDemand factories) where
  reservation := ⟨0, 212175, profile⟩
  ops := Surface25Trace.ops
  accepted := by
    simp only [GadgetServices.check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨⟨by decide, ?_⟩, ?_⟩
    · intro window member
      exact ⟨Nat.zero_le _,
        (TextResourceAudit.completion_le_iff timing program.env Surface25Trace.ops 212175).mp
          (by rw [Surface25ResourceCertificate.physical_finish]) window member⟩
    · intro axis _
      rw [profile_capacity]
      have accepted := Surface25ServiceBounds.canonical
      simp only [MachineContract.check, Bool.and_eq_true, List.all_eq_true,
        decide_eq_true_eq] at accepted
      exact accepted.2 axis axis.mem_all

def group (i : Nat) : CertifiedGroup timing program.env (VerifiedResources.factoryDemand factories) :=
  ClockTranslation.group (212175 * i)
    (IdentityTransport.group (RegisterOffset.frameRenaming (quantum i) (classical i))
      timing factories original (Surface25RegisterFamily.relocated (quantum i) (classical i))
      (RegisterOffset.images program.env (quantum i) (classical i) Surface25Trace.ops))

theorem group_ops (i : Nat) : (group i).ops = body i := rfl

theorem ordered (n : Nat) : ((List.range n).map group).Pairwise
    (fun a b ↦ a.reservation.finishNs ≤ b.reservation.startNs) := by
  apply IterationResources.ordered_groups
  intro i j earlier _
  change 212175 + 212175 * i ≤ 0 + 212175 * j
  omega

theorem reservations (n : Nat) (axis : Axis) (time : Nat) :
    GadgetServices.load ((List.range n).map group) axis time ≤ capacity supply axis := by
  apply GadgetServices.sequential_load_bound _ (ordered n) axis time (capacity supply axis)
  intro item member
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
  exact (profile_capacity axis).le

theorem all_service_times (n : Nat) (axis : Axis) (time : Nat) :
    Laws.loadAt (weight timing program.env axis (extra := VerifiedResources.factoryDemand factories))
      (traceWindows timing program.env (operations n)) time ≤ capacity supply axis := by
  exact admitted_load_bound ((List.range n).map group)
    (by simp only [List.flatMap_map, group_ops]; exact List.Perm.refl _)
    supply (reservations n) axis time

theorem body_timed (i : Nat) : (body i).all (timed timing program.env) = true := by
  have accepted := Surface25ServiceBounds.canonical
  simp only [MachineContract.check, Bool.and_eq_true] at accepted
  have base := accepted.1.1
  apply List.all_eq_true.mpr
  intro op member
  change op ∈ (Surface25RegisterFamily.relocated (quantum i) (classical i)).map
    (ClockTranslation.operation program.env (212175 * i)) at member
  obtain ⟨moved, present, equal⟩ := List.mem_map.mp member
  subst op
  change moved ∈ Surface25Trace.ops.map
    (RegisterOffset.operation program.env (quantum i) (classical i)) at present
  obtain ⟨source, inside, equal⟩ := List.mem_map.mp present
  subst moved
  have valid := List.all_eq_true.mp base source inside
  cases kind : source.kind <;>
    simpa [timed, ClockTranslation.operation, RegisterOffset.operation, kind] using valid

theorem machine_check (n : Nat) : MachineContract.check timing program.env supply 1133
    (operations n) (VerifiedResources.factoryDemand factories) = true :=
  machine_check_of_reservations ((List.range n).map group)
    (by simp only [List.flatMap_map, group_ops]; exact List.Perm.refl _)
    supply (reservations n) 1133 (by decide +kernel)
    (IterationResources.all_trips body n _ (fun i _ ↦ body_timed i))

theorem deadline (n : Nat) :
    TextResourceAudit.completionNs timing program.env (operations n) ≤ 212175 * n := by
  exact IterationResources.completion group n (212175 * n) (by
    intro i inside
    change 212175 + 212175 * i ≤ 212175 * n
    omega)

theorem lower_domain_witness (n : Nat) :
    189000 * n ≤ TextResourceAudit.completionNs timing program.env (operations n) :=
  Surface25RepeatedLowerBounds.every_machine_schedule n (List.Perm.refl _) (machine_check n)

theorem operation_count (n : Nat) : (operations n).length = 5209 * n := by
  have originalCount : Surface25Trace.ops.length = 5209 := by decide +kernel
  have localCount (i : Nat) : (body i).length = 5209 := by
    simp only [body, Surface25ProtocolHistory.scheduledOps, Surface25RegisterFamily.relocated,
      List.length_map, originalCount]
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold operations at ih ⊢
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append, ih, localCount, Nat.mul_succ]

#verify_clean profile_capacity
#verify_clean original
#verify_clean group_ops
#verify_clean ordered
#verify_clean reservations
#verify_clean all_service_times
#verify_clean body_timed
#verify_clean machine_check
#verify_clean deadline
#verify_clean lower_domain_witness
#verify_clean operation_count
end FormalRV.Audit.SystemPaperInputs.Surface25RepeatedServices
