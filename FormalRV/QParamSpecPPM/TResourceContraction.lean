import FormalRV.QParamSpecPPM.ConditionalResourceContraction
import FormalRV.QParamSpecPPM.ResourceContraction

/-! Unit operator-norm bounds for the actual positive and negative T resource channels.
The conditional correction uses a record disjoint from its own resource wires. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.TResourceContraction

open FormalRV.Framework FormalRV.Framework.BaseCom Matrix
open FormalRV.QParamPPM.QuarterRotEncapsulation FormalRV.QParamPPM.GenericQuarterProduction
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.ConditionalCapsule
open FormalRV.QParamSpecPPM.TFrameClosure
open scoped Matrix.Norms.L2Operator

theorem quarter_local {dim r B br b0 b1 : Nat} (hr : r < dim)
    (hf : r ∉ [B, br, b0, b1]) :
    ResourceLocal (BaseUCom.proj r dim true) (qrJunk dim B br b0 b1) := by
  have hh : r ≠ B ∧ r ≠ br ∧ r ≠ b0 ∧ r ≠ b1 := by
    simpa only [List.mem_cons, List.not_mem_nil, or_false, not_or] using hf
  exact qrJunk_resourceLocal hr hh.1 hh.2.1 hh.2.2.1 hh.2.2.2 proj1

/-- The correction is skipped on the false branch; its actual conditional map contracts. -/
theorem conditional_quarter_bound {dim r B M br b0 b1 : Nat}
    (hB : Resources dim B M br b0 b1) (hr : r < dim) (hf : r ∉ [B, br, b0, b1])
    (ρ : DensityMat dim) : ‖conditionalJ r (qrJunk dim B br b0 b1) ρ‖ ≤ ‖ρ‖ :=
  ConditionalResourceContraction.conditional_bound hr (quarter_local hr hf)
    (ResourceContraction.quarter_bound dim B br b0 b1
      hB.a_lt hB.rr_lt hB.r0_lt hB.r1_lt hB.arr hB.ar1) ρ

theorem conditional_quarter_lipschitz {dim r B M br b0 b1 : Nat}
    (hB : Resources dim B M br b0 b1) (hr : r < dim) (hf : r ∉ [B, br, b0, b1])
    (σ τ : DensityMat dim) :
    ‖conditionalJ r (qrJunk dim B br b0 b1) σ -
      conditionalJ r (qrJunk dim B br b0 b1) τ‖ ≤ ‖σ - τ‖ := by
  have hJ : ∀ s t, ‖qrJunk dim B br b0 b1 s - qrJunk dim B br b0 b1 t‖ ≤
      (1 : ℝ) * ‖s - t‖ := by
    simpa only [one_mul] using ResourceContraction.quarter_lipschitz dim B br b0 b1
      hB.a_lt hB.rr_lt hB.r0_lt hB.r1_lt hB.arr hB.ar1
  simpa only [max_self, one_mul] using
    ConditionalResourceContraction.conditional_lipschitz hr zero_le_one
      (quarter_local hr hf) hJ σ τ

theorem positive_bound {dim A M ar a0 a1 B br b0 b1 : Nat}
    (ha : Resources dim A M ar a0 a1) (hb : Resources dim B M br b0 b1)
    (hf : a0 ∉ [B, br, b0, b1]) (ρ : DensityMat dim) :
    ‖positiveJ dim A ar a0 a1 B br b0 b1 ρ‖ ≤ ‖ρ‖ :=
  (conditional_quarter_bound hb ha.r0_lt hf _).trans
    (ResourceContraction.quarter_bound dim A ar a0 a1
      ha.a_lt ha.rr_lt ha.r0_lt ha.r1_lt ha.arr ha.ar1 ρ)

theorem positive_lipschitz {dim A M ar a0 a1 B br b0 b1 : Nat}
    (ha : Resources dim A M ar a0 a1) (hb : Resources dim B M br b0 b1)
    (hf : a0 ∉ [B, br, b0, b1]) (σ τ : DensityMat dim) :
    ‖positiveJ dim A ar a0 a1 B br b0 b1 σ -
      positiveJ dim A ar a0 a1 B br b0 b1 τ‖ ≤ ‖σ - τ‖ :=
  (conditional_quarter_lipschitz hb ha.r0_lt hf _ _).trans
    (ResourceContraction.quarter_lipschitz dim A ar a0 a1
      ha.a_lt ha.rr_lt ha.r0_lt ha.r1_lt ha.arr ha.ar1 σ τ)

theorem negative_bound {dim A M ar a0 a1 B br b0 b1 C cr c0 c1 : Nat}
    (ha : Resources dim A M ar a0 a1) (hb : Resources dim B M br b0 b1)
    (hc : Resources dim C M cr c0 c1) (hf : a0 ∉ [B, br, b0, b1])
    (ρ : DensityMat dim) : ‖negativeJ dim A ar a0 a1 B br b0 b1 C cr c0 c1 ρ‖ ≤ ‖ρ‖ :=
  (ResourceContraction.quarter_bound dim C cr c0 c1
    hc.a_lt hc.rr_lt hc.r0_lt hc.r1_lt hc.arr hc.ar1 _).trans (positive_bound ha hb hf ρ)

theorem negative_lipschitz {dim A M ar a0 a1 B br b0 b1 C cr c0 c1 : Nat}
    (ha : Resources dim A M ar a0 a1) (hb : Resources dim B M br b0 b1)
    (hc : Resources dim C M cr c0 c1) (hf : a0 ∉ [B, br, b0, b1])
    (σ τ : DensityMat dim) :
    ‖negativeJ dim A ar a0 a1 B br b0 b1 C cr c0 c1 σ -
      negativeJ dim A ar a0 a1 B br b0 b1 C cr c0 c1 τ‖ ≤ ‖σ - τ‖ :=
  (ResourceContraction.quarter_lipschitz dim C cr c0 c1
    hc.a_lt hc.rr_lt hc.r0_lt hc.r1_lt hc.arr hc.ar1 _ _).trans
    (positive_lipschitz ha hb hf σ τ)

#verify_clean quarter_local
#verify_clean conditional_quarter_bound
#verify_clean conditional_quarter_lipschitz
#verify_clean positive_bound
#verify_clean positive_lipschitz
#verify_clean negative_bound
#verify_clean negative_lipschitz

end FormalRV.QParamSpecPPM.TResourceContraction
