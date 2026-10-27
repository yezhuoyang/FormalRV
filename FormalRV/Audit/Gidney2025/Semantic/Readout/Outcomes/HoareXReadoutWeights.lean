import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.HoareXReadoutBranches
import FormalRV.QParamSpec.Hoare.Record.RecordNormalization

/-!
# Weights and scaled kets of the X-readout branches

This module shows that the actual X-readout branches have weights determined by their phase-bearing family
(`chain_family_weight`) and admit the explicit square-root ket scaling intended for conditional source
assertions (`chain_family_scaled_ket`). These are instrument facts, not implementations of a parsed
conditional contract.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareXReadoutWeights

open scoped BigOperators Classical
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec (BasisFn)
open FormalRV.QParamSpec.QParamSpec.Meaning (bandReadsProb)
open FormalRV.QParamSpec.BasisRail (strideWires)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.QParamSpec.Hoare
open HoareReadoutContracts HoareXReadoutInstrument HoareXReadoutBranches

theorem chain_family_weight (dim W base stride cb : Nat) (hst : 0 < stride)
    (hdata : ∀ k < W, base + stride * k < dim) (hrec : cb + W ≤ dim)
    (hsep : ∀ i j, i < W → j < W → base + stride * i ≠ cb + j)
    {I : Type} (S : Finset I) (a : I → ℂ) (f : I → BasisFn)
    (hf : ∀ i ∈ S, ∀ k < W, f i (cb + k) = false) (m : Fin (2 ^ W)) :
    bandReadsProb dim (strideWires cb 1 W) m.val
        (c_eval (mxChain dim base stride cb W) (superOf dim S a f)) =
      (1 / 2 : ℂ) ^ W * Matrix.trace (familyState dim base stride cb W S a f m) := by
  exact RecordPartition.born_weight_of_branch m _ _ _
    (chain_family_selected dim W base stride cb hst hdata hrec hsep S a f hf m)

theorem chain_family_scaled_ket (dim W base stride cb : Nat) (hst : 0 < stride)
    (hdata : ∀ k < W, base + stride * k < dim) (hrec : cb + W ≤ dim)
    (hsep : ∀ i j, i < W → j < W → base + stride * i ≠ cb + j)
    {I : Type} (S : Finset I) (a : I → ℂ) (f : I → BasisFn)
    (hf : ∀ i ∈ S, ∀ k < W, f i (cb + k) = false) (m : Fin (2 ^ W)) :
    let v := ∑ i ∈ S, (a i * phase base stride W m.val (f i)) •
      f_to_vec dim (branch base stride cb W m.val (f i))
    let u := (Real.sqrt ((1 / 2 : ℝ) ^ W) : ℂ) • v
    RecordPartition.branch dim cb W m
      (c_eval (mxChain dim base stride cb W) (superOf dim S a f)) = u * uᴴ := by
  dsimp only
  rw [chain_family_selected dim W base stride cb hst hdata hrec hsep S a f hf m,
    familyState, superOf_eq_ket, RecordPartition.density_sqrt_weight _ (by positivity)]
  norm_num

#verify_clean chain_family_weight
#verify_clean chain_family_scaled_ket

end FormalRV.Audit.Gidney2025.HoareXReadoutWeights
