import FormalRV.Audit.Jacinto2026.Semantic.Validation.PaperPointRequires
import FormalRV.Audit.Jacinto2026.Semantic.Composition.TopCompl
import FormalRV.QParamSpec.Basis.Probability.PureEventComplement

/-!
# The coset deviation at the monolithic point, through the complement

`PaperPointRequires.source_row_at_point_full` reads a recoverable outcome with probability at least
`1 − ehTail − 2^{−3} ≥ 0.87`. The same parsed program and the same event have probability at least
`1 − (√ehTail + √(2K/2^28))² ≥ 0.9841`, `K = 2·606·418 = 506,616` (`source_recoverable_at_point`). The
paper's linear count `K·2^{−28} = 0.0019` on top of the tail gives `0.9940`.

**The paper's linear count is not implied** (`linear_count_not_implied_at_point`, an authors' gap). The
deviation theorems give two facts: the reference's failure and the squared distance `2K/2^28` of the
program's state from it. A reference failing with probability `0.0039` (below the tail's `0.004144`) and
a state at squared distance `0.0030 ≤ 2K/2^28` from it can fail with probability `0.0137`, more than the
paper's `0.0039 + K·2^{−28} = 0.0058`. So `1 − ehTail − K·2^{−28}` needs a fact the paper does not
state: that the coset deviation adds failure probability and does not interfere with the readout's
failure amplitude (for instance, that it is flagged or orthogonal to the success event). The cross term
`2D√f` of `0.9841` is what the distance alone gives.
-/

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 5000

namespace FormalRV.Audit.Jacinto2026.PaperPointRequires

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Audit.Jacinto2026.Driver (jc_requires_of_req)
open FormalRV.Audit.Jacinto2026.Semantic (jcDefs jcTop)
open FormalRV.Shor.Witness (witnessCtx_var)
open FormalRV.Shor.EkeraHastad.Recover (ehTail)

noncomputable section

/-- **The bound at the point is at least `0.9841`.** -/
theorem compl_bound_at_point :
    (9841 / 10000 : ℝ) ≤ GERunway.rwComplBound (ehTail 1003 1023 (2 ^ 1030) (2 ^ 1006))
      (2 * 606 * (416 + 2)) 28 := by
  have ht : ehTail 1003 1023 (2 ^ 1030) (2 ^ 1006) ≤ 4144 / 1000000 := by
    simp only [ehTail]
    norm_num
  have h1 : Real.sqrt (ehTail 1003 1023 (2 ^ 1030) (2 ^ 1006)) ≤ 6438 / 100000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  have h2 : Real.sqrt (2 * (((2 * 606 * (416 + 2) : ℕ) : ℝ) / (2 : ℝ) ^ 28)) ≤ 6144 / 100000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h10 := Real.sqrt_nonneg (ehTail 1003 1023 (2 ^ 1030) (2 ^ 1006))
  have h20 := Real.sqrt_nonneg (2 * (((2 * 606 * (416 + 2) : ℕ) : ℝ) / (2 : ℝ) ^ 28))
  have hs := pow_le_pow_left₀ (add_nonneg h10 h20) (add_le_add h1 h2) 2
  unfold GERunway.rwComplBound
  linarith [show ((6438 / 100000 + 6144 / 100000 : ℝ)) ^ 2 ≤ 1 - 9841 / 10000 by norm_num]

/-- **The parsed program at the monolithic point reads a recoverable outcome with probability
at least `0.9841`**, with both gadget contracts discharged. -/
theorem source_recoverable_at_point (F fuel : Nat) :
    ∃ B : FormalRV.Framework.BaseCom (v "dim"),
      (FormalRV.QParam.elabAt FormalRV.Audit.Jacinto2026.Semantic.jcGadgets aenv
          (fuel + (40 + 184) + 13) env
          FormalRV.Audit.Jacinto2026.Semantic.jcProgram).toBaseCom aenv (v "dim") [] 0 = some B ∧
      (9841 / 10000 : ℝ) ≤ FormalRV.Audit.Jacinto2026.Driver.jcRunEvent F contextR (v "dim") B := by
  have hreq : SProp'.holds jcDefs (F + 6) contextR jcTop.requires :=
    jc_requires_of_req F contextR v T KC KCbar (witnessCtx_var params arrs) (fun _ ↦ rfl)
      (fun _ ↦ rfl) (fun _ ↦ rfl) req req_rest
  obtain ⟨-, vbits, vcm, -, -, -, -, -, -, -, -, -, vM, vL, -, vnM, -, vnW, -, -, -, -, -, -, -, -,
    -, -, -, -, vtB, vA, vR⟩ := v_eq
  obtain ⟨B, hB, hbound⟩ := FormalRV.Audit.Jacinto2026.Driver.jc_recoverable_compl F fuel (40 + 184)
    env [] aenv contextR v T (witnessCtx_var params arrs) (fun name _ ↦ rfl)
    ⟨.add (.var "tBase") (.var "bits"), rfl, by
      show 8280 = toN (SExpr.evalF jcDefs (F + 6) contextR (.add (.var "tBase") (.var "bits")))
      rw [evalF_add_any, evalF_var_any, evalF_var_any,
        show contextR.lookupVar "tBase" = (v "tBase" : ℂ) from witnessCtx_var params arrs "tBase",
        show contextR.lookupVar "bits" = (v "bits" : ℂ) from witnessCtx_var params arrs "bits", vtB,
        vbits, ← Nat.cast_add, toN_natCast]⟩
    (fun _ ↦ rfl) hreq
    (FormalRV.Audit.Jacinto2026.Driver.jc_contracts_of_cosets req aenv_T
      (FormalRV.Audit.Jacinto2026.Driver.jc_coset_contracts req aenv (fun r hr ↦ req_rest.kc r hr)
        (fun r hr ↦ req_rest.kcbar r hr)))
  rw [vL, vM, vA, vR, vnM, vnW, vcm,
    show FormalRV.Shor.Witness.RSA2048.ehL = 1003 from rfl,
    show FormalRV.Shor.Witness.RSA2048.ehM = 1023 from rfl] at hbound
  exact ⟨B, hB, compl_bound_at_point.trans hbound⟩

/-- **The paper's linear count does not follow from the deviation bound** (Jacinto 2026, its
coset deviation `2^{-28}` per step). Two unit vectors: the reference fails with probability
`4096/1050625 ≈ 0.0039 ≤ 0.004144`, the state is at squared distance `18/5945 ≈ 0.0030`, within
`2K/2^28`, `K = 2·606·418`, and the state fails with probability `289/21025 ≈ 0.0137`, more than the
reference's failure plus `K·2^{−28}`. -/
theorem linear_count_not_implied_at_point :
    ∃ ψ φ : Matrix (Fin 2) (Fin 1) ℂ,
      (∑ i, Complex.normSq (ψ i 0)) = 1 ∧ (∑ i, Complex.normSq (φ i 0)) = 1 ∧
      (∑ i, Complex.normSq (ψ i 0 - φ i 0)) ≤ 2 * (((2 * 606 * (416 + 2) : ℕ) : ℝ) / (2 : ℝ) ^ 28) ∧
      1 - (∑ i ∈ ({0} : Finset (Fin 2)), Complex.normSq (φ i 0)) ≤ 4144 / 1000000 ∧
      (1 - (∑ i ∈ ({0} : Finset (Fin 2)), Complex.normSq (φ i 0))) +
          ((2 * 606 * (416 + 2) : ℕ) : ℝ) / (2 : ℝ) ^ 28 <
        1 - ∑ i ∈ ({0} : Finset (Fin 2)), Complex.normSq (ψ i 0) := by
  obtain ⟨ψ, φ, hψ, hφ, hd, hf, hgap⟩ :=
    FormalRV.QParamSpec.BasisPureEventDistance.no_linear_count (1023 / 1025) (64 / 1025)
      (144 / 145) (17 / 145) 1 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨ψ, φ, hψ, hφ, ?_, ?_, ?_⟩
  · rw [hd]; norm_num
  · rw [hf]; norm_num
  · rw [hd] at hgap
    rw [hf] at hgap ⊢
    have : ((2 * 606 * (416 + 2) : ℕ) : ℝ) / (2 : ℝ) ^ 28 ≤
        1 * ((144 / 145 - 1023 / 1025) ^ 2 + (17 / 145 - 64 / 1025) ^ 2) := by norm_num
    linarith

end

end FormalRV.Audit.Jacinto2026.PaperPointRequires

#verify_clean FormalRV.Audit.Jacinto2026.PaperPointRequires.compl_bound_at_point
#verify_clean FormalRV.Audit.Jacinto2026.PaperPointRequires.source_recoverable_at_point
#verify_clean FormalRV.Audit.Jacinto2026.PaperPointRequires.linear_count_not_implied_at_point
#print axioms FormalRV.Audit.Jacinto2026.PaperPointRequires.linear_count_not_implied_at_point
