import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Source.Surface25ParsedResources
import FormalRV.QParamSpecSys.RegisterBoundsTransport

/-! Declared register bounds for every repeated source instance, followed by the actual
parsed file's StructuredResources certificate. Virtual SSA address ranges grow with the
number of calls while physical storage is reused. Opaque call contracts remain mandatory
before promoting this physical/source certificate to final VMResources admission. -/
namespace FormalRV.Audit.SystemPaperInputs.Surface25ParsedFile
open FormalRV.System.SysProg FormalRV.QEC.Parametric FormalRV.QParamSpecSys
open Surface25Completion Surface25ServiceBounds
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 64000000

def totals (n : Nat) : Totals := ⟨.lit 625, .lit (624 * n), .lit 0, .lit (624 * n)⟩

theorem original_bounds : Surface25Trace.ops.all
    (VerifiedResources.withinDeclarations program.env (totals 1)) = true := by decide +kernel

theorem body_bounds (n i : Nat) (inside : i < n) :
    (Surface25RepeatedProtocol.body i).all
      (VerifiedResources.withinDeclarations program.env (totals n)) = true := by
  have last : 624 * i + 624 ≤ 624 * n := by
    simpa only [Nat.mul_succ] using Nat.mul_le_mul_left 624 inside
  unfold Surface25RepeatedProtocol.body Surface25ProtocolHistory.scheduledOps
    Surface25RegisterFamily.relocated
  simp only [List.all_map, Function.comp_def, List.all_eq_true]
  intro op member
  rw [RegisterBoundsTransport.clock]
  apply RegisterBoundsTransport.image
    (RegisterOffset.image program.env (Surface25RepeatedProtocol.quantum i)
      (Surface25RepeatedProtocol.classical i) op) (totals 1) (totals n)
  · intro key good
    rcases key with ⟨reg, index⟩
    cases reg <;>
      simp only [RegisterBoundsTransport.quantum, totals, nexpr_eval,
        RegisterOffset.frameRenaming, IdentityTransport.Renaming.ofIndices,
        Surface25RepeatedProtocol.quantum, Nat.add_zero, Nat.mul_one, decide_eq_true_eq]
        at good ⊢ <;> omega
  · intro key good
    rcases key with ⟨reg, index⟩
    cases reg with
    | syndrome =>
      change decide (index < 624) = true at good
      change decide (index + 624 * i < 624 * n) = true
      simp only [decide_eq_true_eq] at good ⊢
      exact (Nat.add_lt_add_right good (624 * i)).trans_le (by
        simpa only [Nat.add_comm] using last)
    | c =>
      change decide (index < 0) = true at good
      simp at good
  · exact List.all_eq_true.mp original_bounds op member

theorem all_bounds (n : Nat) : (Surface25RepeatedSource.ops n).all
    (VerifiedResources.withinDeclarations program.env (totals n)) = true := by
  apply List.all_eq_true.mpr
  intro op member
  apply RegisterBoundsTransport.normalized
  have present : OperandNormalization.operation program.env op ∈
      (Surface25RepeatedSource.ops n).map (OperandNormalization.operation program.env) :=
    List.mem_map.mpr ⟨op, member, rfl⟩
  rw [Surface25SourceNormalization.iterations] at present
  obtain ⟨i, inRange, inBody⟩ := List.mem_flatMap.mp present
  exact List.all_eq_true.mp (body_bounds n i (List.mem_range.mp inRange)) _ inBody

noncomputable def certificate : StructuredResources.FileCertificate timing supply factories
    Surface25RepeatedSource.file where
  totals := totals 21
  declared := by rfl
  parameterPoint := by decide +kernel
  widthsClosed := by decide +kernel
  timingDeclared := by decide +kernel
  fuel := Classical.choose Surface25RepeatedSource.executable
  ops := Surface25RepeatedSource.ops 21
  materialized := Classical.choose_spec Surface25RepeatedSource.executable
  region := Surface25ParsedResources.region 21
  bounds := all_bounds 21

theorem exact_peak : certificate.region.ledger.peak = 1133 :=
  Surface25ParsedResources.exact_peak 21

theorem time_bounds :
    3969000 ≤ TextResourceAudit.completionNs timing program.env certificate.ops ∧
    TextResourceAudit.completionNs timing program.env certificate.ops ≤ 4455675 :=
  ⟨(Surface25ParsedResources.lower_domain_nonempty 21).2, (Surface25ParsedResources.upper 21).2⟩

#verify_clean original_bounds
#verify_clean body_bounds
#verify_clean all_bounds
#verify_clean certificate
#verify_clean exact_peak
#verify_clean time_bounds
end FormalRV.Audit.SystemPaperInputs.Surface25ParsedFile
