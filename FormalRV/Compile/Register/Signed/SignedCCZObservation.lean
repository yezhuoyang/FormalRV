import FormalRV.Compile.Register.Signed.SignedResourceObservation

/-!
# Joint CCZ resource observation

This module decodes an active CCZ resource. The decoder `decode` keeps all three resource ports
jointly and traces only the unused logical slots of their distinct blocks (`tripleIndex`, `regroup`,
`block`). `prepared_eq_encoder` shows that the delivered ket is the actual entangled CCZ encoder,
and `fresh_correct` states the joint reset of the three ports, never three independent CCZ
marginals.
-/

namespace FormalRV.Compile.SignedCCZObservation

open PreparationExecution PreparationObservation SignedResourceObservation
open scoped Matrix BigOperators

def tripleIndex {n : Nat} : (Fin n × (Fin n × Fin n)) ≃ Fin (n * (n * n)) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

def regroup (H L : Type*) :
    ((H × (H × H)) × (L × (L × L))) ≃ ((H × L) × ((H × L) × (H × L))) where
  toFun x := ((x.1.1, x.2.1), ((x.1.2.1, x.2.2.1), (x.1.2.2, x.2.2.2)))
  invFun x := ((x.1.1, (x.2.1.1, x.2.2.1)), (x.1.2, (x.2.1.2, x.2.2.2)))
  left_inv _ := rfl
  right_inv _ := rfl

variable {code : FormalRV.QParamQEC.Syntax.CodeBlock}

noncomputable def block (c : CertifiedCodeBlock.Certificate code) (hk : 0 < code.k) :=
  BlockEncoding.reindex
    (BlockEncoding.pair (splitBlock c hk)
      (BlockEncoding.pair (splitBlock c hk) (splitBlock c hk)))
    tripleIndex.symm
    ((Equiv.prodCongr (Equiv.refl _) (tripleIndex (n := 2)).symm).trans
      (regroup (Fin (2 ^ (code.k - 1))) (Fin 2)))

theorem zero_column (c : CertifiedCodeBlock.Certificate code) (hk : 0 < code.k)
    (i : Fin (2 ^ code.n * (2 ^ code.n * 2 ^ code.n))) (j : Fin 8) :
    (block c hk).matrix i ((0, (0, 0)), j) =
      SignedDelivery.encoder c hk .cczState i j := by
  simp [block, splitBlock, BlockEncoding.reindex, BlockEncoding.pair, tripleIndex,
    regroup, SignedDelivery.encoder, SignedDelivery.onePort, PreparationTensor.triple,
    PreparationTensor.pair, Matrix.reindex_apply, Matrix.kroneckerMap_apply, logicalSplit_zero]

theorem prepared_eq_encoder (c : CertifiedCodeBlock.Certificate code) (hk : 0 < code.k)
    (ψ : Fin 8 → ℂ) :
    (block c hk).matrix *ᵥ EncodedResourceReset.prepared (0, (0, 0)) ψ =
      SignedDelivery.encoder c hk .cczState *ᵥ ψ := by
  ext i
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, EncodedResourceReset.prepared, mul_ite]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun z ↦ z * ψ j) (zero_column c hk i j)

noncomputable def decode (c : CertifiedCodeBlock.Certificate code) (hk : 0 < code.k)
    {S : Type*} [Fintype S] [DecidableEq S]
    (ρ : Matrix (S × Fin (2 ^ code.n * (2 ^ code.n * 2 ^ code.n)))
      (S × Fin (2 ^ code.n * (2 ^ code.n * 2 ^ code.n))) ℂ) :
    Matrix (S × Fin 8) (S × Fin 8) ℂ := EncodedResourceReset.decode (block c hk).matrix ρ

/-- This is a joint reset of the three ports, never three independent CCZ marginals. -/
theorem fresh_correct (c : CertifiedCodeBlock.Certificate code) (hk : 0 < code.k)
    {S : Type*} [Fintype S] [DecidableEq S] (ψ : Fin 8 → ℂ)
    (ρ : Matrix ((S × Fin (2 ^ code.n * (2 ^ code.n * 2 ^ code.n))) ×
        Fin (2 ^ code.n * (2 ^ code.n * 2 ^ code.n)))
      ((S × Fin (2 ^ code.n * (2 ^ code.n * 2 ^ code.n))) ×
        Fin (2 ^ code.n * (2 ^ code.n * 2 ^ code.n))) ℂ)
    (h : ∀ A ∈ (BlockEncoding.pair (BlockEncoding.identity S) (block c hk)).checks,
      A * observeOld ρ = observeOld ρ ∧ observeOld ρ * A.conjTranspose = observeOld ρ) :
    decode c hk (observeFresh (deliver (SignedDelivery.encoder c hk .cczState *ᵥ ψ) ρ)) =
      deliver ψ (decode c hk (observeOld ρ)) := by
  have he := EncodedResourceReset.checked_fresh_correct (block c hk) (0, (0, 0)) ψ ρ h
  rw [prepared_eq_encoder] at he
  exact he

#verify_clean zero_column
#verify_clean prepared_eq_encoder
#verify_clean fresh_correct

end FormalRV.Compile.SignedCCZObservation
