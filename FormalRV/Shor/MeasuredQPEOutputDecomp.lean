/-
  FormalRV.Shor.MeasuredQPEOutputDecomp — reduce the named measured-QPE OUTPUT equality (`h_output`)
  to a CONTROLLED-POWER LADDER obligation.
  ════════════════════════════════════════════════════════════════════════════════════════════

  The named measured-QPE object `measuredQPE_var_lsb_from_stageAt m anc stageAt` is
  `npar_H ; (measured controlled-power ladder) ; QFTinv`, and the reversible QPE `QPE_var_lsb m anc f`
  is `npar_H ; controlled_powers(qpeOracle f) ; QFTinv` (`QPE_def_unfold`).  The initial Hadamards and
  the final inverse-QFT are IDENTICAL unitary layers on both sides.  So the whole measured-QPE OUTPUT
  equals the reversible QPE OUTPUT (on a fixed input) as soon as the MIDDLE layer agrees there:

    `measuredQPE_output_eq_of_ladder_output_eq` — if the measured ladder and the reversible ladder
      `controlled_powers (qpeOracle …)` produce the same density AFTER the initial Hadamards, then the
      whole measured-QPE circuit's density output equals the reversible QPE circuit's.

  This is a real density (`BaseCom`) theorem (via `c_eval_useq` / `c_equiv_useq_embedU_embedU`), NOT a
  placeholder.  Combined with `c_eval_embedU_pureDensity` (unitary channel on a pure state), it gives
  the `pureDensity` form `measuredQPE_pureDensity_of_ladder_output_eq` — exactly the `h_output` shape a
  named measured-QPE factoring transport needs — reducing `h_output` to the LADDER coherence obligation
  (a smaller, more local gap than a full superoperator equality).  This is NOT type A on its own; the
  ladder obligation is the remaining hypothesis.

  No `sorry`, no `native_decide`, no axioms beyond the prelude (enforced by `#verify_clean`).
-/
import FormalRV.Shor.MeasuredQPECircuit
import FormalRV.Shor.MeasuredQPE
import FormalRV.Verifier

namespace FormalRV.Shor.MeasuredQPEOutputDecomp

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.SQIRPort
open FormalRV.Shor.MeasuredQPE
open FormalRV.Shor.MeasuredQPECircuit
open FormalRV.Shor.MeasuredANDUncompute (conj_outer_product)
open Matrix

/-- **The unitary channel on a pure state.**  `c_eval (embedU U) |ψ⟩⟨ψ| = |Uψ⟩⟨Uψ|`. -/
theorem c_eval_embedU_pureDensity {dim : Nat} (U : Framework.BaseUCom dim)
    (ψ : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    c_eval (Com.embedU U) (pureDensity ψ) = pureDensity (SQIRPort.uc_eval U ψ) := by
  rw [c_eval_embedU]
  unfold pureDensity SQIRPort.uc_eval
  rw [conj_outer_product]

/-- **★ THE OUTPUT DECOMPOSITION ★** — the named measured-QPE object's density output equals the
    reversible `QPE_var_lsb` density output on the SAME input, provided the measured controlled-power
    ladder and the reversible ladder `controlled_powers (qpeOracle …)` agree AFTER the initial
    Hadamards.  The `npar_H` prefix and `QFTinv` suffix are identical unitary layers, peeled off with
    `c_equiv_useq_embedU_embedU`. -/
theorem measuredQPE_output_eq_of_ladder_output_eq (m n anc : Nat)
    (stageAt : Nat → BaseCom (m + (n + anc))) (f : Nat → Framework.BaseUCom (n + anc))
    (ρ₀ : DensityMat (m + (n + anc)))
    (h_ladder : c_eval (controlledPowersMeasAt m (n + anc) stageAt)
          (c_eval (Com.embedU (Framework.BaseUCom.npar_H m)) ρ₀)
        = c_eval (Com.embedU (Framework.BaseUCom.controlled_powers (qpeOracle m n anc f) m))
          (c_eval (Com.embedU (Framework.BaseUCom.npar_H m)) ρ₀)) :
    c_eval (measuredQPE_var_lsb_from_stageAt m (n + anc) stageAt) ρ₀
      = c_eval (Com.embedU (QPE_var_lsb m (n + anc) f)) ρ₀ := by
  show c_eval (Com.embedU (Framework.BaseUCom.QFTinv m))
      (c_eval (controlledPowersMeasAt m (n + anc) stageAt)
        (c_eval (Com.embedU (Framework.BaseUCom.npar_H m)) ρ₀))
    = c_eval (Com.embedU (QPE_var_lsb m (n + anc) f)) ρ₀
  rw [h_ladder]
  have hqpe : c_eval (Com.embedU (QPE_var_lsb m (n + anc) f)) ρ₀
      = c_eval (Com.embedU (Framework.BaseUCom.QFTinv m))
          (c_eval (Com.embedU (Framework.BaseUCom.controlled_powers (qpeOracle m n anc f) m))
            (c_eval (Com.embedU (Framework.BaseUCom.npar_H m)) ρ₀)) := by
    rw [show QPE_var_lsb m (n + anc) f
          = Framework.BaseUCom.QPE m (n + anc) (qpeOracle m n anc f) from rfl,
        Framework.BaseUCom.QPE_def_unfold,
        ← c_equiv_useq_embedU_embedU (Framework.BaseUCom.npar_H m), c_eval_useq,
        ← c_equiv_useq_embedU_embedU (Framework.BaseUCom.controlled_powers (qpeOracle m n anc f) m),
        c_eval_useq]
  rw [hqpe]

/-- **★ THE `h_output` FORM ★** — on a pure input `|ψ₀⟩`, the named measured-QPE object's density
    output equals `pureDensity (uc_eval (QPE_var_lsb …) ψ₀)` — EXACTLY the `h_output` a named
    measured-QPE factoring transport requires — provided the ladder obligation holds.  Reduces
    `h_output` to the (smaller, local) controlled-power ladder coherence hypothesis. -/
theorem measuredQPE_pureDensity_of_ladder_output_eq (m n anc : Nat)
    (stageAt : Nat → BaseCom (m + (n + anc))) (f : Nat → Framework.BaseUCom (n + anc))
    (ψ₀ : Matrix (Fin (2 ^ (m + (n + anc)))) (Fin 1) ℂ)
    (h_ladder : c_eval (controlledPowersMeasAt m (n + anc) stageAt)
          (c_eval (Com.embedU (Framework.BaseUCom.npar_H m)) (pureDensity ψ₀))
        = c_eval (Com.embedU (Framework.BaseUCom.controlled_powers (qpeOracle m n anc f) m))
          (c_eval (Com.embedU (Framework.BaseUCom.npar_H m)) (pureDensity ψ₀))) :
    c_eval (measuredQPE_var_lsb_from_stageAt m (n + anc) stageAt) (pureDensity ψ₀)
      = pureDensity (SQIRPort.uc_eval (QPE_var_lsb m (n + anc) f) ψ₀) := by
  rw [measuredQPE_output_eq_of_ladder_output_eq m n anc stageAt f (pureDensity ψ₀) h_ladder,
      c_eval_embedU_pureDensity]

end FormalRV.Shor.MeasuredQPEOutputDecomp

-- ✅ the unitary channel on a pure state (|ψ⟩⟨ψ| ↦ |Uψ⟩⟨Uψ|):
#verify_clean FormalRV.Shor.MeasuredQPEOutputDecomp.c_eval_embedU_pureDensity
-- ✅ ★ the OUTPUT DECOMPOSITION: named measured-QPE density output = reversible QPE density output,
--    GIVEN the measured controlled-power ladder agrees with the reversible ladder after the Hadamards:
#verify_clean FormalRV.Shor.MeasuredQPEOutputDecomp.measuredQPE_output_eq_of_ladder_output_eq
-- ✅ ★ the h_output FORM: on a pure input, reduces the named measured-QPE `h_output` to exactly the
--    controlled-power ladder coherence obligation (a smaller, local gap):
#verify_clean FormalRV.Shor.MeasuredQPEOutputDecomp.measuredQPE_pureDensity_of_ladder_output_eq
