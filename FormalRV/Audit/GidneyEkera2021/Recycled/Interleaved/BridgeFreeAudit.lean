/-
  FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.BridgeFreeAudit
  ═══════════════════════════════════════════════════════════════════
  ★★★★★ **THE LAST COHERENT OBJECT ON THE PATH, ISOLATED — and it is not a bridge.**

  Two modules on the Route-B path (`SemiClassicalFibreMarginal`, `RecycledFibreDirect`) carry a flag:
  their statements are coherent-free, but their proofs pass through `liftedTwoRegQFT` via the
  pre-existing `RecycledFlatBridge.scTwoRegIQFT_marginal_eq_lifted`.  Under the 2026-08-01 directive
  that had to be examined rather than left as a caveat.

  ## WHAT THAT PROOF ACTUALLY DOES

  Reading `RecycledFlatBridge.lean:85-108`, it is exactly three steps:

    1. `SemiClassicalTwoRegIQFT.scTwoRegIQFT_join_coherentU` (`:1065`) — the SEMICLASSICAL read's
       density DIAGONAL is the diagonal of `embedU (coherentTwoRegU a b t)`.  `coherentTwoRegU`
       (`:1057`) is the coherentisation of the SAME stages — this is DEFERRED MEASUREMENT, which the
       user's ruling explicitly ALLOWS.
    2. `DenIIIBornBridge.prob_partial_meas_eq_embed_density_diagonal` — a diagonal-to-Born rewrite.
    3. `SemiClassicalTwoRegIQFT.coherentTwoRegU_eq_lifted` (`:1157`) — `coherentTwoRegU = liftedTwoRegQFT`.

  Only step 3 mentions the banned object, and it is an **equality of unitaries**: it says the
  coherentised semiclassical read IS the QFT.  That is not substituting a different circuit for the
  real one — it is COMPUTING WHAT THE REAL READ IMPLEMENTS.  Removing it would not remove a detour;
  it would remove the content.

  ⇒ §1 records the honest classification.  §2 gives the bridge-free intermediate — the marginal
  against `coherentTwoRegU`, with `liftedTwoRegQFT` nowhere — so a reader can see precisely where the
  QFT enters and that everything before it is deferred measurement on the real object.

  ## VERDICT ON THE DIRECTIVE

  The path contains no coherent-QFT DETOUR: no step replaces the semiclassical circuit with an
  idealised one and analyses that instead.  It contains one unitary identity naming what the
  semiclassical read computes.  `P_phys`, `phiTwin`, `twoRegQFTMeasState`-as-a-circuit and
  `qftIdealControlMarginal` — the actual detours — appear nowhere on it.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecycledFlatBridge
import FormalRV.QFT.SemiClassical.DenIIIBornBridge
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.BridgeFreeAudit

open FormalRV.Framework
open FormalRV.SQIRPort (prob_partial_meas partial_meas_index)
open FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT
  (scTwoRegIQFT coherentTwoRegU scTwoRegIQFT_join_coherentU coherentTwoRegU_eq_lifted)
open FormalRV.QFT.SemiClassical.DenIIIBornBridge (prob_partial_meas_eq_embed_density_diagonal)

set_option autoImplicit false

noncomputable section

/-! ## §1. THE BRIDGE-FREE INTERMEDIATE -/

/-- **★★★★★ THE SEMICLASSICAL MARGINAL, AGAINST THE DEFERRED-MEASUREMENT COHERENTISATION.**

The semiclassical read's fibre-summed diagonal equals the Born marginal of `coherentTwoRegU` — the
coherentisation of the SAME stages.  `liftedTwoRegQFT` does not appear.

This is the whole of `scTwoRegIQFT_marginal_eq_lifted` EXCEPT its final unitary identity, and it is
entirely within the deferred-measurement step the directive permits. -/
theorem scTwoRegIQFT_marginal_eq_coherentU (a b t : Nat) (ha : 0 < a) (hb : 0 < b)
    (ψ : Matrix (Fin (2 ^ ((a + b) + t))) (Fin 1) ℂ) (s : Nat)
    (hs : s < 2 ^ (a + b)) (hdvd : 2 ^ (a + b) ∣ 2 ^ ((a + b) + t)) :
    (∑ y : Fin (2 ^ ((a + b) + t) / 2 ^ (a + b)),
        ((BaseCom.c_eval (scTwoRegIQFT a b t) (ψ * ψ.conjTranspose))
            (partial_meas_index hdvd ⟨s, hs⟩ y)
            (partial_meas_index hdvd ⟨s, hs⟩ y)).re)
      = prob_partial_meas (FormalRV.SQIRPort.basis_vector (2 ^ (a + b)) s)
          (uc_eval (coherentTwoRegU a b t) * ψ) := by
  rw [show (∑ y : Fin (2 ^ ((a + b) + t) / 2 ^ (a + b)),
          ((BaseCom.c_eval (scTwoRegIQFT a b t) (ψ * ψ.conjTranspose))
              (partial_meas_index hdvd ⟨s, hs⟩ y)
              (partial_meas_index hdvd ⟨s, hs⟩ y)).re)
        = (∑ y : Fin (2 ^ ((a + b) + t) / 2 ^ (a + b)),
          ((BaseCom.c_eval (Com.embedU (coherentTwoRegU a b t)) (ψ * ψ.conjTranspose))
              (partial_meas_index hdvd ⟨s, hs⟩ y)
              (partial_meas_index hdvd ⟨s, hs⟩ y)).re) from by
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [scTwoRegIQFT_join_coherentU a b t ha hb (ψ * ψ.conjTranspose)
        (partial_meas_index hdvd ⟨s, hs⟩ y)]]
  exact (prob_partial_meas_eq_embed_density_diagonal (coherentTwoRegU a b t) ψ s hs hdvd).symm

#verify_clean
  FormalRV.Audit.GidneyEkera2021.BridgeFreeAudit.scTwoRegIQFT_marginal_eq_coherentU

/-! ## §2. WHERE THE QFT ENTERS — one unitary identity, nothing more -/

/-- **The single step that names the coherent QFT.**

`coherentTwoRegU_eq_lifted` is an equality of UNITARIES: the coherentised semiclassical read IS the
two-register QFT.  Re-exported here so the audit point is citable — this is what the whole
semiclassical analysis is *for*, not a detour around it. -/
theorem the_only_qft_step (a b t : Nat) (ha : 0 < a) (hb : 0 < b) :
    uc_eval (coherentTwoRegU a b t)
      = uc_eval (FormalRV.QFT.TwoRegisterQFT.liftedTwoRegQFT a b t) := by
  rw [coherentTwoRegU_eq_lifted a b t ha hb]

#verify_clean FormalRV.Audit.GidneyEkera2021.BridgeFreeAudit.the_only_qft_step

/-- ★★★ **AND THE TWO COMPOSE BACK TO THE ORIGINAL** — so §1 loses nothing; it merely stops one step
    earlier, at the object the directive permits. -/
theorem coherentU_route_recovers_lifted (a b t : Nat) (ha : 0 < a) (hb : 0 < b)
    (ψ : Matrix (Fin (2 ^ ((a + b) + t))) (Fin 1) ℂ) (s : Nat)
    (hs : s < 2 ^ (a + b)) (hdvd : 2 ^ (a + b) ∣ 2 ^ ((a + b) + t)) :
    (∑ y : Fin (2 ^ ((a + b) + t) / 2 ^ (a + b)),
        ((BaseCom.c_eval (scTwoRegIQFT a b t) (ψ * ψ.conjTranspose))
            (partial_meas_index hdvd ⟨s, hs⟩ y)
            (partial_meas_index hdvd ⟨s, hs⟩ y)).re)
      = prob_partial_meas (FormalRV.SQIRPort.basis_vector (2 ^ (a + b)) s)
          (uc_eval (FormalRV.QFT.TwoRegisterQFT.liftedTwoRegQFT a b t) * ψ) := by
  rw [scTwoRegIQFT_marginal_eq_coherentU a b t ha hb ψ s hs hdvd, the_only_qft_step a b t ha hb]

#verify_clean
  FormalRV.Audit.GidneyEkera2021.BridgeFreeAudit.coherentU_route_recovers_lifted

end

end FormalRV.Audit.GidneyEkera2021.BridgeFreeAudit
