/-
  FormalRV.QFT.SemiClassical.SemiClassicalQFTBornCapstone
  ════════════════════════════════════════════════════════════════════════════
  ★ THE SEMI-CLASSICAL ≡ COHERENT BORN-MARGINAL CAPSTONE (deferral half, end-to-end).

  Composes the three proven pillars into a SINGLE genuine equality of MEASUREMENT distributions
  between a REAL semi-classical `BaseCom` (with real `Com.meas` feed-forward) and a REAL coherent
  `BaseUCom` (the `controlled_Rz` fold), with NO fiat identification and NO free "same-distribution"
  hypothesis:

    • `SemiClassicalQFT.ladderLift_deferral` — the per-gate Griffiths–Niu measurement-deferral,
      lifted over the whole fold: `c_eval (fold-of-scCPhase ; measure ctrl) ρ`
        = `c_eval (fold-of-controlled_Rz ; measure ctrl) ρ`  (equal density matrices).
    • `SemiClassicalQFTMarginal.measure_diag_preserved` (n < dim) — the terminal forgetful measurement
      leaves the computational-basis DIAGONAL unchanged, so the outcome read of
      `(fold-of-controlled_Rz ; measure ctrl)` is the diagonal of `c_eval (fold-of-controlled_Rz) ρ`.
    • `DenIIIBornBridge.prob_partial_meas_eq_embed_density_diagonal` — that diagonal slice-sum, on a PURE
      input `ρ = ψψ†`, equals the coherent Born quantity `prob_partial_meas (basis s) (uc_eval C · ψ)`.

  HEADLINE `semiclassical_coherent_born_marginal`:
    the first-register outcome-`s` marginal (the `partial_meas_index`-sliced diagonal sum) of the REAL
    semi-classical measurement circuit `(⨟ᵢ scCPhase ctrl tgtᵢ θᵢ) ; measure ctrl` on the pure input
    `ψψ†` EQUALS the coherent `prob_partial_meas (basis s) (uc_eval (coherentFold ctrl stages) · ψ)`,
    where `coherentFold` is the genuine `controlled_Rz` fold `⨟ᵢ controlled_Rz ctrl tgtᵢ θᵢ`.  Both sides
    are computed on the REAL objects; the equality is derived, never assumed.

  ────────────────────────────────────────────────────────────────────────────
  HONEST SCOPE (marginal-only, and what is NOT closed):
  • This is the DEFERRAL half of the equivalence — semi-classical feed-forward ⇔ coherent
    `controlled_Rz` fold — at the MEASUREMENT-distribution level, at FIXED width `dim`.  It does NOT
    identify `coherentFold ctrl stages` with the specific named `liftedTwoRegQFT a b t` (that is COH-1 /
    O3: the cross-ladder by-control regroup, blocked by the non-diagonal `H` gates of other ladders),
    and it does NOT perform the RECYCLING / width-reduction to one control qubit (O1: needs a density
    partial-trace tensor-factor operator absent from `DensitySem`; only the |0⟩-support half is proven
    in `reset_forces_zero`).  It also does not model outcome-RECORDING across recycled stages.
  • Nothing here claims full density equality (that is FALSE); the claim is strictly at the Born diagonal
    marginal.  No `:= rfl`/`simp` equates the two circuits; the bridge is the composition above.
  See `SemiClassicalQFT.lean` (gap ledger) and `SemiClassicalQFTMarginal.lean` (O1–O3) for the residual.
-/
import FormalRV.QFT.SemiClassical.SemiClassicalQFTMarginal
import FormalRV.QFT.SemiClassical.DenIIIBornBridge
import FormalRV.Verifier.ProofGate

namespace FormalRV.QFT.SemiClassical.SemiClassicalQFTBornCapstone

open FormalRV.Framework
open FormalRV.SQIRPort (controlled_Rz prob_partial_meas partial_meas_index)
open FormalRV.QFT.SemiClassical.SemiClassicalQFT (scCPhase ladderLift_deferral)
open FormalRV.QFT.SemiClassical.SemiClassicalQFTMarginal (measure_diag_preserved)
open FormalRV.QFT.SemiClassical.DenIIIBornBridge (prob_partial_meas_eq_embed_density_diagonal)

/-! ### §1 — fold-of-embedU merges into embedU-of-fold (reusable density plumbing). -/

/-- **A `Com.useq`-chain of `Com.embedU (g sᵢ)` = the `Com.embedU` of the merged `UCom.seq` chain.**
    Density-level statement: applying the semantically-fused single unitary to `ρ` by `U ρ U†` matches
    the step-by-step density evolution.  Identity-seeded (`cskip` ↔ `SKIP`), so the base case is the
    genuine `uc_eval SKIP = 1` (needs `0 < dim`), NOT a vacuous coincidence.  Reused to turn the
    coherent `controlled_Rz` fold into a single `Com.embedU` the Born bridge consumes. -/
theorem embedU_fold_merge {dim : Nat} (hd : 0 < dim) {α : Type*} (g : α → BaseUCom dim)
    (l : List α) (ρ : DensityMat dim) :
    BaseCom.c_eval (l.foldl (fun c s => Com.useq c (Com.embedU (g s))) Com.cskip) ρ
      = BaseCom.c_eval
          (Com.embedU (l.foldl (fun u s => UCom.seq u (g s)) BaseUCom.SKIP)) ρ := by
  have hskip : uc_eval (BaseUCom.SKIP : BaseUCom dim) = 1 := by
    show pad_u dim 0 (rotation 0 0 0) = 1
    rw [rotation_I, pad_u_id hd]
  induction l using List.reverseRecOn with
  | nil =>
    show ρ = uc_eval (BaseUCom.SKIP : BaseUCom dim) * ρ * (uc_eval BaseUCom.SKIP).conjTranspose
    rw [hskip]
    simp
  | append_singleton xs x ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    show uc_eval (g x)
          * BaseCom.c_eval (xs.foldl (fun c s => Com.useq c (Com.embedU (g s))) Com.cskip) ρ
          * (uc_eval (g x)).conjTranspose
        = uc_eval (UCom.seq (xs.foldl (fun u s => UCom.seq u (g s)) BaseUCom.SKIP) (g x)) * ρ
          * (uc_eval (UCom.seq (xs.foldl (fun u s => UCom.seq u (g s)) BaseUCom.SKIP) (g x))).conjTranspose
    rw [ih]
    simp only [BaseCom.c_eval_embedU]
    rw [show uc_eval (UCom.seq (xs.foldl (fun u s => UCom.seq u (g s)) BaseUCom.SKIP) (g x))
          = uc_eval (g x) * uc_eval (xs.foldl (fun u s => UCom.seq u (g s)) BaseUCom.SKIP) from rfl,
        Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

/-! ### §2 — the coherent `controlled_Rz` fold as a genuine `BaseUCom`. -/

/-- **The coherent `controlled_Rz` fold** `⨟ᵢ controlled_Rz ctrl (tgtᵢ) (θᵢ)` (identity-seeded), the real
    coherent unitary whose Born distribution the semi-classical feed-forward circuit reproduces. -/
noncomputable def coherentFold {dim : Nat} (ctrl : Nat) (stages : List (Nat × ℝ)) : BaseUCom dim :=
  stages.foldl (fun u s => UCom.seq u (controlled_Rz ctrl s.1 s.2)) BaseUCom.SKIP

/-! ### §3 — ★ THE BORN-MARGINAL CAPSTONE. -/

/-- **★★★ Semi-classical ≡ coherent at the Born marginal (deferral half, end-to-end).**  The
    first-register outcome-`s` marginal (the `partial_meas_index`-sliced diagonal sum) of the REAL
    semi-classical measurement circuit `(⨟ᵢ scCPhase ctrl tgtᵢ θᵢ) ; measure ctrl` on the PURE input
    `ρ = ψψ†` equals the coherent Born probability `prob_partial_meas (basis s)
    (uc_eval (coherentFold ctrl stages) · ψ)`.  Composed from the proven deferral
    (`ladderLift_deferral`), diagonal preservation (`measure_diag_preserved`), fold-merge
    (`embedU_fold_merge`), and Born bridge (`prob_partial_meas_eq_embed_density_diagonal`) — no fiat,
    no assumed equivalence.  Marginal-only; does NOT identify `coherentFold` with `liftedTwoRegQFT`
    (COH-1) nor recycle the width (O1). -/
theorem semiclassical_coherent_born_marginal {dim m_dim : Nat}
    (ctrl : Nat) (hc : ctrl < dim)
    (stages : List (Nat × ℝ)) (hst : ∀ s ∈ stages, s.1 < dim ∧ ctrl ≠ s.1)
    (ψ : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ)
    (s : Nat) (hs : s < m_dim) (hdvd : m_dim ∣ 2 ^ dim) :
    (∑ y : Fin (2 ^ dim / m_dim),
        ((BaseCom.c_eval
            (Com.useq (stages.foldl (fun c st => Com.useq c (scCPhase ctrl st.1 st.2)) Com.cskip)
              (BaseCom.measure ctrl))
            (ψ * ψ.conjTranspose))
          (partial_meas_index hdvd ⟨s, hs⟩ y) (partial_meas_index hdvd ⟨s, hs⟩ y)).re)
      = prob_partial_meas (FormalRV.SQIRPort.basis_vector m_dim s)
          (uc_eval (coherentFold (dim := dim) ctrl stages) * ψ) := by
  rw [prob_partial_meas_eq_embed_density_diagonal
        (coherentFold (dim := dim) ctrl stages) ψ s hs hdvd]
  simp only [coherentFold]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  congr 1
  -- Rewrite the semi-classical density into the coherent controlled_Rz fold, past the measurement.
  rw [ladderLift_deferral stages hc hst (ψ * ψ.conjTranspose)]
  -- `c_eval (cofold ; measure ctrl) ρ = c_eval (measure ctrl) (c_eval cofold ρ)` (defeq).
  show (BaseCom.c_eval (BaseCom.measure ctrl)
          (BaseCom.c_eval
            (stages.foldl (fun u st => Com.useq u (Com.embedU (controlled_Rz ctrl st.1 st.2))) Com.cskip)
            (ψ * ψ.conjTranspose)))
        (partial_meas_index hdvd ⟨s, hs⟩ y) (partial_meas_index hdvd ⟨s, hs⟩ y) = _
  rw [measure_diag_preserved ctrl hc _ (partial_meas_index hdvd ⟨s, hs⟩ y),
      embedU_fold_merge (by omega) (fun st => controlled_Rz ctrl st.1 st.2) stages
        (ψ * ψ.conjTranspose)]

#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalQFTBornCapstone.embedU_fold_merge
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalQFTBornCapstone.semiclassical_coherent_born_marginal

end FormalRV.QFT.SemiClassical.SemiClassicalQFTBornCapstone
