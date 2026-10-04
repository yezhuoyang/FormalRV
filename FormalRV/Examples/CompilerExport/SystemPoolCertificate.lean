import FormalRV.QParamSpecSys.Certificate.PoolRealization
import FormalRV.QParamSpecSys.Composition.Composition
import FormalRV.Examples.CompilerExport.SystemResourceCertificate
import FormalRV.Examples.CompilerExport.StructuredSystemCertificate
import FormalRV.Examples.CompilerExport.SurgeryConsumerResourceCertificate

/-!
Physical-slot realization for three actual compiler artifacts. Every predicate below uses the
existing certificate's instruction list, initial data ownership and final lifetime ledger.
The generic pool theorem keeps every retained name stationary through the same checked run.

These are exact homogeneous-slot requirements, including factory workspace. They do not assert
geometric packing, a physical routing implementation, or an implementation of the reset channel.
-/

namespace FormalRV.Examples.CompilerExport.SystemPoolCertificate

open FormalRV.QParamSpecSys
open FormalRV.QParamSpecSys.PoolRealization

/-- Actual extraction/factory artifact, including the output port and factory workspace. -/
def FactoryPool (capacity : Nat) : Prop :=
  ∃ incoming : Placement capacity (Lifetimes.initial (VerifiedResources.dataInputs 9)),
    ∃ outgoing : Placement capacity SystemResourceCertificate.certificate.ledger,
      Realizes SystemResourceCertificate.timing SystemResourceCertificate.env capacity
        incoming SystemResourceCertificate.certificate.ops outgoing

/-- Actual finite loops and calls, using their existing fully materialized trace. -/
def StructuredPool (capacity : Nat) : Prop :=
  ∃ incoming : Placement capacity (Lifetimes.initial (VerifiedResources.dataInputs 9)),
    ∃ outgoing : Placement capacity StructuredSystemCertificate.certificate.region.ledger,
      Realizes StructuredSystemCertificate.timing StructuredSystemCertificate.emitted.env capacity
        incoming StructuredSystemCertificate.certificate.ops outgoing

/-- Actual surgery followed by its decoded-result consumer, including the final releases. -/
def ConsumerPool (capacity : Nat) : Prop :=
  ∃ incoming : Placement capacity (Lifetimes.initial (VerifiedResources.dataInputs 7)),
    ∃ outgoing : Placement capacity SurgeryConsumerResourceCertificate.certificate.region.ledger,
      Realizes SurgeryConsumerResourceCertificate.timing
        SurgeryConsumerResourceCertificate.emitted.env capacity incoming
        SurgeryConsumerResourceCertificate.certificate.ops outgoing

theorem factory_pool_exact (capacity : Nat) : FactoryPool capacity ↔ 36 ≤ capacity := by
  simpa only [FactoryPool, SystemResourceCertificate.physical_peak] using
    certificate_pool_minimal SystemResourceCertificate.certificate capacity

theorem structured_pool_exact (capacity : Nat) : StructuredPool capacity ↔ 10 ≤ capacity := by
  have peak : StructuredSystemCertificate.certificate.region.ledger.peak = 10 :=
    StructuredSystemCertificate.physical_peak
  simpa only [StructuredPool, peak] using
    certificate_pool_minimal StructuredSystemCertificate.certificate.region capacity

theorem consumer_pool_exact (capacity : Nat) : ConsumerPool capacity ↔ 15 ≤ capacity := by
  have peak : SurgeryConsumerResourceCertificate.certificate.region.ledger.peak = 15 :=
    SurgeryConsumerResourceCertificate.physical_peak
  simpa only [ConsumerPool, peak] using
    certificate_pool_minimal SurgeryConsumerResourceCertificate.certificate.region capacity

theorem factory_pool_realized : FactoryPool 36 := (factory_pool_exact 36).mpr (by omega)
theorem structured_pool_realized : StructuredPool 10 := (structured_pool_exact 10).mpr (by omega)
theorem consumer_pool_realized : ConsumerPool 15 := (consumer_pool_exact 15).mpr (by omega)

theorem factory_pool_undersized : ¬ FactoryPool 35 := by rw [factory_pool_exact]; omega
theorem structured_pool_undersized : ¬ StructuredPool 9 := by rw [structured_pool_exact]; omega
theorem consumer_pool_undersized : ¬ ConsumerPool 14 := by rw [consumer_pool_exact]; omega

/-- The already-checked parametric loop reuses one slot for arbitrarily many virtual names. -/
def ReusePool (iterations capacity : Nat) : Prop :=
  ∃ incoming : Placement capacity (Lifetimes.initial []),
    ∃ outgoing : Placement capacity (Composition.reuseBoundary iterations),
      Realizes (⟨1, 1, 1, 1, 1, 1, 1, 1⟩ : SysParams) (fun _ ↦ 0) capacity incoming
        ((List.range iterations).flatMap Composition.reuseBody) outgoing

theorem reuse_pool_exact (iterations capacity : Nat) :
    ReusePool iterations capacity ↔ (if iterations = 0 then 0 else 1) ≤ capacity := by
  have checked : Lifetimes.run (⟨1, 1, 1, 1, 1, 1, 1, 1⟩ : SysParams) (fun _ ↦ 0)
      ((List.range iterations).flatMap Composition.reuseBody) (Lifetimes.initial []) =
        some (Composition.reuseBoundary iterations) := Composition.reuse_loop_checked iterations
  simpa only [ReusePool, Composition.reuseBoundary] using
    initial_pool_minimal (by decide : Lifetimes.unique [] = true) checked capacity

theorem reuse_pool_realized (iterations : Nat) : ReusePool iterations 1 :=
  (reuse_pool_exact iterations 1).mpr (by split <;> omega)

theorem empty_loop_needs_no_slots : ReusePool 0 0 :=
  (reuse_pool_exact 0 0).mpr (by simp)

theorem nonempty_loop_needs_a_slot (iterations : Nat) (positive : 0 < iterations) :
    ¬ ReusePool iterations 0 := by
  rw [reuse_pool_exact]
  simp [Nat.ne_of_gt positive]

#verify_clean factory_pool_exact
#verify_clean structured_pool_exact
#verify_clean consumer_pool_exact
#verify_clean factory_pool_realized
#verify_clean structured_pool_realized
#verify_clean consumer_pool_realized
#verify_clean factory_pool_undersized
#verify_clean structured_pool_undersized
#verify_clean consumer_pool_undersized
#verify_clean reuse_pool_exact
#verify_clean reuse_pool_realized
#verify_clean empty_loop_needs_no_slots
#verify_clean nonempty_loop_needs_a_slot

end FormalRV.Examples.CompilerExport.SystemPoolCertificate
