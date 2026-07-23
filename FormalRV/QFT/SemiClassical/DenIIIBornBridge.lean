import FormalRV.Shor.MainAlgorithm.PostProcessingAndMeasurement.PartialMeasurementBasis
import FormalRV.Core.DensitySem
import FormalRV.Verifier.ProofGate

/-!
# DEN-iii — the state → density Born bridge (Griffiths–Niu distribution equality, one endpoint)

This is a genuine **DEN-iii sub-step**, not a peripheral enabler: it converts the coherent state-vector
quantity `prob_partial_meas` (the RHS of the density Griffiths–Niu equality) into the **diagonal** of the
density matrix `c_eval (Com.embedU C) (ψ ψ†)` (the LHS shape of DEN-iii).  Concretely it supplies, in
operational form, the three pieces the feasibility audit found MISSING for even *stating* DEN-iii — the
pure-state constructor `ψ ψ†`, the "Born-probability = density diagonal" bridge, and the unitary
evolution-embed `c_eval (embedU C) (ψ ψ†) = (Cψ)(Cψ)†` — all on the REAL `prob_partial_meas`, the REAL
matrix `uc_eval`, and the REAL density `c_eval`/`embedU`.  No free `θ`, no lookalike, no `coherent =
semiclassical` fiat.

What remains open for the FULL end-to-end DEN-iii equality (honestly named, NOT closed here):
* the recycled-side reset/recycle composition (needs a density partial-trace / tensor-factor-reset operator
  that does not yet exist in `DensitySem`);
* the coherent cross-ladder regroup COH-1 (identifying `C` with the by-control decomposition the recycled
  circuit implements — blocked by the non-diagonal `H` gates of other ladders);
* the iterated-measurement ↔ `partial_meas_index` endianness bijection (index alignment).
See `SemiClassicalQFT.lean` for the full gap ledger.
-/

namespace FormalRV.QFT.SemiClassical.DenIIIBornBridge

open FormalRV.Framework
open FormalRV.SQIRPort (prob_partial_meas prob_partial_meas_basis_vector partial_meas_index)

/-- **★ DEN-iii Born bridge (coherent endpoint).**  For any real circuit `C`, pure input `ψ` (as a column
    vector), and first-register basis outcome `s < m_dim` with `m_dim ∣ 2^dim`, the REAL coherent
    `prob_partial_meas` of the evolved state `uc_eval C · ψ` equals the slice-sum of the DIAGONAL of the
    density matrix `c_eval (Com.embedU C) (ψ ψ†)`.  This is exactly `prob_partial_meas` re-expressed as a
    density-matrix quantity — one of the two endpoints DEN-iii equates. -/
theorem prob_partial_meas_eq_embed_density_diagonal
    {dim m_dim : Nat} (C : BaseUCom dim) (ψ : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ)
    (s : Nat) (h_s_lt : s < m_dim) (h_dvd : m_dim ∣ 2 ^ dim) :
    prob_partial_meas (FormalRV.SQIRPort.basis_vector m_dim s) (uc_eval C * ψ)
      = ∑ y : Fin (2 ^ dim / m_dim),
          ((BaseCom.c_eval (Com.embedU C) (ψ * ψ.conjTranspose))
              (partial_meas_index h_dvd ⟨s, h_s_lt⟩ y)
              (partial_meas_index h_dvd ⟨s, h_s_lt⟩ y)).re := by
  rw [prob_partial_meas_basis_vector s h_s_lt h_dvd, BaseCom.c_eval_embedU]
  have hφ : uc_eval C * (ψ * ψ.conjTranspose) * (uc_eval C).conjTranspose
      = (uc_eval C * ψ) * (uc_eval C * ψ).conjTranspose := by
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hφ]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  conv_rhs => rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply]
  rw [← starRingEnd_apply, Complex.mul_conj, Complex.ofReal_re]

#verify_clean FormalRV.QFT.SemiClassical.DenIIIBornBridge.prob_partial_meas_eq_embed_density_diagonal

end FormalRV.QFT.SemiClassical.DenIIIBornBridge
