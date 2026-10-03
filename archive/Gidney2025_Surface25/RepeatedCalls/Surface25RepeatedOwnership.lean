import FormalRV.Audit.Gidney2025.Resource.System.Surface25.RepeatedCalls.Surface25RepeatedCompletion
import FormalRV.QParamSpecSys.PrimitiveSourceOwnership
import FormalRV.QParamSpecSys.OwnershipLoopAssembly

/-! Whole-call quantum exclusion for the actual repeated mixed source. Every call footprint
comes from its full saved expansion. Local primitive ownership is inherited once; successive
caller intervals establish exclusion without inspecting or comparing the callee footprints. -/
namespace FormalRV.Audit.SystemPaperInputs.Surface25RepeatedOwnership
open FormalRV.System.SysProg FormalRV.QEC.Parametric FormalRV.QParamSpecSys Materialize SourceOwnership
open Surface25Completion
open Surface25RepeatedSource (file args callTime loopBody decoder localOps)
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 64000000

def callRegionAt (i : Nat) := callRegion file.witness [("i", i)] (212175 * i) callTime
  Surface25LocalSource.gadget args (localOps i)

def decoderRegionAt (i : Nat) := primitive timing file.witness [("i", i)] (212175 * i) decoder

def regions (i : Nat) := [callRegionAt i, decoderRegionAt i]

theorem expanded (i : Nat) : Expands file.gadgets file.witness [("i", i)] [] (212175 * i)
    (.call "surfaceRound" args callTime) (localOps i) := by
  have source := (Surface25RepeatedCall.call i).layout.expands
  rw [Surface25RepeatedCall.exact_ops] at source
  exact source

theorem body_source (i : Nat) : Exposes timing file.gadgets file.witness [("i", i)] []
    (212175 * i) loopBody (regions i) := by
  rw [Surface25RepeatedSource.body_shape]
  exact .seq (PrimitiveSourceOwnership.call_exposed
    (by rw [Surface25RepeatedSource.same_gadgets]; exact Surface25LocalSource.found)
    (expanded i) Surface25SourceCall.primitive_body) .op

theorem body_safe (i : Nat) : Safe (regions i) := by
  apply List.pairwise_cons.mpr
  refine ⟨?_, List.pairwise_singleton _ _⟩
  intro region member
  obtain rfl := List.mem_singleton.mp member
  apply OwnershipIntervals.before_compatible
  · change 212175 * i ≤ 212175 * i + 202175
    omega
  · exact Nat.le_refl _

theorem bounds (i : Nat) : OwnershipIntervals.Bounds (regions i) (212175 * i)
    (212175 * i + 212175) := by
  intro region member
  rcases List.mem_cons.mp member with rfl | member
  · change 212175 * i ≤ 212175 * i ∧ 212175 * i ≤ 212175 * i + 202175 ∧
      212175 * i + 202175 ≤ 212175 * i + 212175
    omega
  · obtain rfl := List.mem_singleton.mp member
    change 212175 * i ≤ 212175 * i + 202175 ∧
      212175 * i + 202175 ≤ 212175 * i + 202175 + 10000 ∧
      212175 * i + 202175 + 10000 ≤ 212175 * i + 212175
    omega

theorem safe (n : Nat) : Safe ((List.range n).flatMap regions) :=
  OwnershipLoopAssembly.ordered regions (fun i ↦ 212175 * i) (fun i ↦ 212175 * i + 212175) n
    (fun i _ ↦ body_safe i) (fun i _ ↦ bounds i)
    (by intro i j earlier _; change 212175 * i + 212175 ≤ 212175 * j; omega)

theorem source (n : Nat) : Exposes timing file.gadgets file.witness [] [] 0
    (Surface25RepeatedSource.program n) ((List.range n).flatMap regions) := by
  apply OwnershipLoopAssembly.exposed (first := 0) (step := 212175) regions rfl rfl rfl
  intro i _
  simpa only [Nat.zero_add, Nat.mul_comm] using body_source i

def certificate : SourceOwnership.Certificate timing file where
  regions := (List.range 21).flatMap regions
  source := by rw [Surface25RepeatedSource.file_shape]; exact source 21
  safe := safe 21

theorem whole_call_exclusion : certificate.regions.Pairwise
    (fun a b ↦ interferes a b = true → List.Disjoint a.footprint b.footprint) :=
  certificate.pairwise_disjoint

#verify_clean expanded
#verify_clean body_source
#verify_clean body_safe
#verify_clean bounds
#verify_clean safe
#verify_clean source
#verify_clean certificate
#verify_clean whole_call_exclusion
end FormalRV.Audit.SystemPaperInputs.Surface25RepeatedOwnership
