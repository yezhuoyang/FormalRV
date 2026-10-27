import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.HoareXReadoutWeights
import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircBornRail

/-!
# Uniform X-readout weights on distinguished coherent families

This module proves uniform X-readout weights when the retained labels distinguish the coherent input family
(`family_trace`, `uniform_weight`). The labels must remain distinct after reset; unrestricted coherent
inputs need not have uniform weights. These are instrument facts toward a source row, not a parsed-row
proof.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareXReadoutGraphWeights

open scoped BigOperators Classical
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec (BasisFn)
open FormalRV.QParamSpec.QParamSpec.Meaning (bandReadsProb)
open FormalRV.QParamSpec.BasisRail (strideWires)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.Shor.ProgramAdapters.CircBornRail (trace_superOf)
open HoareReadoutContracts HoareXReadoutInstrument HoareXReadoutBranches

theorem family_trace (dim W base stride cb : Nat) {I : Type} (S : Finset I)
    (a : I → ℂ) (f : I → BasisFn) (m : Fin (2 ^ W))
    (hin : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → funbool_to_nat dim (f x) ≠ funbool_to_nat dim (f y))
    (hout : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      funbool_to_nat dim (branch base stride cb W m.val (f x)) ≠
        funbool_to_nat dim (branch base stride cb W m.val (f y))) :
    Matrix.trace (familyState dim base stride cb W S a f m) =
      Matrix.trace (superOf dim S a f) := by
  rw [familyState, trace_superOf _ _ _ _ hout, trace_superOf _ _ _ _ hin]
  apply Finset.sum_congr rfl
  intro x _
  rw [StarMul.star_mul, phase_star]
  calc
    _ = (a x * star (a x)) *
        (phase base stride W m.val (f x) * phase base stride W m.val (f x)) := by ring
    _ = _ := by rw [phase_square, mul_one]

theorem uniform_weight (dim W base stride cb : Nat) (hst : 0 < stride)
    (hdata : ∀ k < W, base + stride * k < dim) (hrec : cb + W ≤ dim)
    (hsep : ∀ i j, i < W → j < W → base + stride * i ≠ cb + j)
    {I : Type} (S : Finset I) (a : I → ℂ) (f : I → BasisFn)
    (hf : ∀ i ∈ S, ∀ k < W, f i (cb + k) = false) (m : Fin (2 ^ W))
    (hin : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → funbool_to_nat dim (f x) ≠ funbool_to_nat dim (f y))
    (hout : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      funbool_to_nat dim (branch base stride cb W m.val (f x)) ≠
        funbool_to_nat dim (branch base stride cb W m.val (f y))) :
    bandReadsProb dim (strideWires cb 1 W) m.val
        (c_eval (mxChain dim base stride cb W) (superOf dim S a f)) =
      (1 / 2 : ℂ) ^ W * Matrix.trace (superOf dim S a f) := by
  rw [HoareXReadoutWeights.chain_family_weight dim W base stride cb hst hdata hrec hsep
    S a f hf m, family_trace dim W base stride cb S a f m hin hout]

#verify_clean family_trace
#verify_clean uniform_weight

end FormalRV.Audit.Gidney2025.HoareXReadoutGraphWeights
