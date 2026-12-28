import FormalRV.Compile.Register.Signed.SignedDelivery
import FormalRV.Compile.Register.Encoded.EncodedResourceReset

/-!
# Signed one-port resource observation

This module decodes a signed resource block using its full encoder, with the first logical bit
active and the remaining logical bits discarded (`logicalSplit`, `splitBlock`, `decode`).
`prepared_eq_onePort` and `fresh_correct` show that the physical ket is exactly the one used by
signed T/Y delivery, and `decode_trace` gives the trace law. This connects the emitted one-port ket
to the reset theorem for arbitrary positive declared `k`, including non-CSS codes.
-/

namespace FormalRV.Compile.SignedResourceObservation

open PreparationExecution PreparationObservation EncodedActiveReset
open scoped Matrix BigOperators

def logicalSplit {k : Nat} (hk : 0 < k) :
    (Fin (2 ^ (k - 1)) × Fin 2) ≃ Fin (2 ^ k) :=
  finProdFinEquiv.trans (finCongr (by
    rw [← Nat.pow_succ]
    congr 1
    omega))

theorem logicalSplit_zero {k : Nat} (hk : 0 < k) (i : Fin 2) :
    logicalSplit hk (0, i) = CanonicalDelivery.slot hk i := by
  apply Fin.ext
  simp [logicalSplit, finProdFinEquiv, CanonicalDelivery.slot]
  rfl

variable {code : FormalRV.QParamQEC.Syntax.CodeBlock}

noncomputable def splitBlock (c : CertifiedCodeBlock.Certificate code) (hk : 0 < code.k) :=
  BlockEncoding.reindex c.block (Equiv.refl _) (logicalSplit hk)

theorem prepared_eq_onePort (c : CertifiedCodeBlock.Certificate code) (hk : 0 < code.k)
    (ψ : Fin 2 → ℂ) :
    (splitBlock c hk).matrix *ᵥ EncodedResourceReset.prepared 0 ψ =
      SignedDelivery.onePort c hk *ᵥ ψ := by
  ext i
  simp [splitBlock, BlockEncoding.reindex, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, EncodedResourceReset.prepared, mul_ite, logicalSplit_zero,
    SignedDelivery.onePort]

noncomputable def decode (c : CertifiedCodeBlock.Certificate code) (hk : 0 < code.k)
    {S : Type*} [Fintype S] [DecidableEq S]
    (ρ : Matrix (S × Fin (2 ^ code.n)) (S × Fin (2 ^ code.n)) ℂ) :
    Matrix (S × Fin 2) (S × Fin 2) ℂ := EncodedResourceReset.decode (splitBlock c hk).matrix ρ

/-- The physical ket is exactly the one used by signed T/Y delivery, with no extra model. -/
theorem fresh_correct (c : CertifiedCodeBlock.Certificate code) (hk : 0 < code.k)
    {S : Type*} [Fintype S] [DecidableEq S] (ψ : Fin 2 → ℂ)
    (ρ : Matrix ((S × Fin (2 ^ code.n)) × Fin (2 ^ code.n))
      ((S × Fin (2 ^ code.n)) × Fin (2 ^ code.n)) ℂ)
    (h : ∀ A ∈ (BlockEncoding.pair (BlockEncoding.identity S) (splitBlock c hk)).checks,
      A * observeOld ρ = observeOld ρ ∧ observeOld ρ * A.conjTranspose = observeOld ρ) :
    decode c hk (observeFresh (deliver (SignedDelivery.onePort c hk *ᵥ ψ) ρ)) =
      deliver ψ (decode c hk (observeOld ρ)) := by
  have he := EncodedResourceReset.checked_fresh_correct (splitBlock c hk) 0 ψ ρ h
  rw [prepared_eq_onePort] at he
  exact he

theorem decode_trace (c : CertifiedCodeBlock.Certificate code) (hk : 0 < code.k)
    {S : Type*} [Fintype S] [DecidableEq S]
    (ρ : Matrix (S × Fin (2 ^ code.n)) (S × Fin (2 ^ code.n)) ℂ)
    (h : ∀ A ∈ (BlockEncoding.pair (BlockEncoding.identity S) (splitBlock c hk)).checks,
      A * ρ = ρ ∧ ρ * A.conjTranspose = ρ) :
    Matrix.trace (decode c hk ρ) = Matrix.trace ρ :=
  EncodedResourceReset.decode_trace (splitBlock c hk) ρ h

#verify_clean logicalSplit_zero
#verify_clean prepared_eq_onePort
#verify_clean fresh_correct
#verify_clean decode_trace

end FormalRV.Compile.SignedResourceObservation
