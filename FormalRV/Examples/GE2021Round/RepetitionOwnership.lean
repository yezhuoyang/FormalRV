import FormalRV.Examples.GE2021Round.RepetitionSource
import FormalRV.QParamSpecSys.SourceAssembly.PrimitiveSourceOwnership
import FormalRV.QParamSpecSys.SourceChecks.OwnershipLoopAssembly

/-! Opaque whole-call ownership for the actual parsed loop. The caller compares only
call intervals; it does not inspect overlapping internal uses to relax encapsulation. -/
namespace FormalRV.Examples.GE2021Round.RepetitionOwnership
open FormalRV.System.SysProg QParamSpecSys Materialize SourceOwnership Resource
open RepetitionSource
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false

def region (n i : Nat) := callRegion (globals n) [("i", i)] (353800 * i) callTime
  LeafInput.gadget args (callOps n i)
def regions (n i : Nat) := [region n i]
def decoderRegion (n : Nat) := primitive timing (globals n) [] 0 decoder

theorem call_source (n i : Nat) : Exposes timing (file n).gadgets (globals n) [("i", i)] []
    (353800 * i) loopBody (regions n i) :=
  PrimitiveSourceOwnership.call_exposed (found n) (RepetitionSource.call_source n i) LeafInput.plain

theorem bounds (n i : Nat) : OwnershipIntervals.Bounds (regions n i) (353800 * i)
    (353800 * i + 353800) := by
  intro item member
  obtain rfl := List.mem_singleton.mp member
  change 353800 * i ≤ 353800 * i ∧ 353800 * i ≤ 353800 * i + 353800 ∧
    353800 * i + 353800 ≤ 353800 * i + 353800
  omega

theorem calls_safe (n : Nat) : Safe ((List.range n).flatMap (regions n)) :=
  OwnershipLoopAssembly.ordered (regions n) (fun i ↦ 353800 * i)
    (fun i ↦ 353800 * i + 353800) n
    (fun _ _ ↦ List.pairwise_singleton _ _) (fun i _ ↦ bounds n i)
    (by intro i j earlier _; change 353800 * i + 353800 ≤ 353800 * j; omega)

theorem safe (n : Nat) :
    Safe ((List.range n).flatMap (regions n) ++ [decoderRegion n]) := by
  apply List.pairwise_append.mpr
  refine ⟨calls_safe n, List.pairwise_singleton _ _, ?_⟩
  intro a member b last
  obtain ⟨i, inside, member⟩ := List.mem_flatMap.mp member
  obtain rfl := List.mem_singleton.mp last
  obtain ⟨_, valid, finish⟩ := bounds n i a member
  have earlier := List.mem_range.mp inside
  apply OwnershipIntervals.before_compatible a (decoderRegion n) valid
  change a.finish ≤ 0 + 353800 * n
  omega

theorem source (n : Nat) : Exposes timing (file n).gadgets (file n).witness [] [] 0
    (file n).body ((List.range n).flatMap (regions n) ++ [decoderRegion n]) := by
  rw [file_shape]
  apply Exposes.seq
  · apply OwnershipLoopAssembly.exposed (first := 0) (step := 353800) (regions n) rfl rfl rfl
    intro i _
    simpa only [Nat.zero_add, Nat.mul_comm] using call_source n i
  · exact .op

def certificate (n : Nat) : SourceOwnership.Certificate timing (file n) where
  regions := (List.range n).flatMap (regions n) ++ [decoderRegion n]
  source := source n
  safe := safe n

theorem whole_call_exclusion (n : Nat) : (certificate n).regions.Pairwise
    (fun a b ↦ interferes a b = true → List.Disjoint a.footprint b.footprint) :=
  (certificate n).pairwise_disjoint

#verify_clean call_source
#verify_clean bounds
#verify_clean calls_safe
#verify_clean safe
#verify_clean source
#verify_clean certificate
#verify_clean whole_call_exclusion
end FormalRV.Examples.GE2021Round.RepetitionOwnership
