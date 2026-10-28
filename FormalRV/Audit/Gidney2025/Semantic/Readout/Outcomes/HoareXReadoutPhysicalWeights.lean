import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.HoareXReadoutGraphWeights
import FormalRV.QParamSpec.Hoare.Physical

/-!
# Uniform physical readout weights with repeated indices

This module proves uniform physical readout weights for coherent graph families with repeated indices
(`family_trace`, `relative_weight`, `uniform_weight`). Coincident labels are allowed; the retained labels
must distinguish the input states. Normalization comes from the maintained `ValidState` judgment, not from a
new assumption about arbitrary amplitude tables or a weakened probability claim.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareXReadoutPhysicalWeights

open scoped BigOperators Classical
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec (BasisFn)
open FormalRV.QParamSpec.QParamSpec.Meaning (bandReadsProb)
open FormalRV.QParamSpec.Hoare (ValidState)
open FormalRV.QParamSpec.BasisRail (strideWires)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.Shor.ProgramAdapters.CircBornRail (trace_outerOf_delta)
open HoareReadoutContracts HoareXReadoutInstrument HoareXReadoutBranches

theorem family_trace (dim W base stride cb : Nat)
    (hdata : ∀ k < W, base + stride * k < dim)
    {I : Type} (S : Finset I) (a : I → ℂ) (f : I → BasisFn) (m : Fin (2 ^ W))
    (hretain : ∀ x ∈ S, ∀ y ∈ S,
      funbool_to_nat dim (branch base stride cb W m.val (f x)) =
        funbool_to_nat dim (branch base stride cb W m.val (f y)) ↔
      funbool_to_nat dim (f x) = funbool_to_nat dim (f y)) :
    Matrix.trace (familyState dim base stride cb W S a f m) =
      Matrix.trace (superOf dim S a f) := by
  simp only [familyState, superOf, Matrix.trace_sum, Matrix.trace_smul,
    trace_outerOf_delta, smul_eq_mul]
  refine Finset.sum_congr rfl (fun x hx ↦ Finset.sum_congr rfl (fun y hy ↦ ?_))
  simp only [hretain x hx y hy]
  by_cases he : funbool_to_nat dim (f x) = funbool_to_nat dim (f y)
  · have hphase : phase base stride W m.val (f x) = phase base stride W m.val (f y) := by
      unfold phase
      apply Finset.prod_congr rfl
      intro k hk
      rw [FormalRV.QParam.Ex1.funbool_to_nat_inj_lt dim (f x) (f y) he
        (base + stride * k) (hdata k (Finset.mem_range.mp hk))]
    simp only [if_pos he, mul_one, hphase, StarMul.star_mul, phase_star]
    calc
      _ = (a x * star (a y)) *
          (phase base stride W m.val (f y) * phase base stride W m.val (f y)) := by ring
      _ = _ := by rw [phase_square, mul_one]
  · simp only [if_neg he, mul_zero]

theorem relative_weight (dim W base stride cb : Nat) (hst : 0 < stride)
    (hdata : ∀ k < W, base + stride * k < dim) (hrec : cb + W ≤ dim)
    (hsep : ∀ i j, i < W → j < W → base + stride * i ≠ cb + j)
    {I : Type} (S : Finset I) (a : I → ℂ) (f : I → BasisFn)
    (hf : ∀ i ∈ S, ∀ k < W, f i (cb + k) = false) (m : Fin (2 ^ W))
    (hretain : ∀ x ∈ S, ∀ y ∈ S,
      funbool_to_nat dim (branch base stride cb W m.val (f x)) =
        funbool_to_nat dim (branch base stride cb W m.val (f y)) ↔
      funbool_to_nat dim (f x) = funbool_to_nat dim (f y)) :
    bandReadsProb dim (strideWires cb 1 W) m.val
        (c_eval (mxChain dim base stride cb W) (superOf dim S a f)) =
      (1 / 2 : ℂ) ^ W * Matrix.trace (superOf dim S a f) := by
  rw [HoareXReadoutWeights.chain_family_weight dim W base stride cb hst hdata hrec hsep
    S a f hf m, family_trace dim W base stride cb hdata S a f m hretain]

theorem uniform_weight (dim W base stride cb : Nat) (hst : 0 < stride)
    (hdata : ∀ k < W, base + stride * k < dim) (hrec : cb + W ≤ dim)
    (hsep : ∀ i j, i < W → j < W → base + stride * i ≠ cb + j)
    {I : Type} (S : Finset I) (a : I → ℂ) (f : I → BasisFn)
    (hf : ∀ i ∈ S, ∀ k < W, f i (cb + k) = false) (m : Fin (2 ^ W))
    (hretain : ∀ x ∈ S, ∀ y ∈ S,
      funbool_to_nat dim (branch base stride cb W m.val (f x)) =
        funbool_to_nat dim (branch base stride cb W m.val (f y)) ↔
      funbool_to_nat dim (f x) = funbool_to_nat dim (f y))
    (hvalid : ValidState (superOf dim S a f)) :
    bandReadsProb dim (strideWires cb 1 W) m.val
        (c_eval (mxChain dim base stride cb W) (superOf dim S a f)) = 1 / (2 : ℂ) ^ W := by
  rw [relative_weight dim W base stride cb hst hdata hrec hsep S a f hf m hretain,
    hvalid.2, mul_one, div_pow, one_pow]

#verify_clean family_trace
#verify_clean relative_weight
#verify_clean uniform_weight

end FormalRV.Audit.Gidney2025.HoareXReadoutPhysicalWeights
