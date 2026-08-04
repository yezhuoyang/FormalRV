/-
  FormalRV.Audit.GidneyEkera2021.GE2021MeasuredWitness
  ════════════════════════════════════════════════════
  ★★★★★ **THE ANTI-VACUITY CERTIFICATE FOR THE PAPER-FAITHFUL (MEASURED) TARGET.**

  ## Why this file exists

  The frozen parametric program's seam (`ProgramAdapters/GE2021/Seam/MeasuredEndToEnd.lean`) is
  aimed at `EHMeasuredUnaryPCSCFused.ge2021_measuredUnaryPCSC_fused_factors_at_paper_count` — the
  MEASURED √-unlookup oracle fused with the paper's semi-classical QFT, which is the only capstone
  faithful on both the oracle and the QFT axis.

  **That capstone had ZERO instantiations.**  A target with an unsatisfiable hypothesis bundle is
  green, `#verify_clean`-clean, and worth nothing — and this repository has shipped exactly that
  failure before (`CFS.gidney25_welded_EH_end_to_end_unconditional`, withdrawn 2026-07-25, whose four
  hypotheses were jointly contradictory).  So before any more weight is put on the measured target,
  its bundle must be shown INHABITED.

  ## What is proved

  `EHMulConcreteSideConditions witnessS 5 81 67 13 1800 946` — all ten fields, at the SAME fully
  concrete configuration `GE2021JointWitness.joint_witness` already certifies for the coherent
  bundles (`N = 59 · 61 = 3599`, `wEmax = 5`, `wMmax = 81`, `cm = 67`, `rest = 13`).

  ⇒ The measured capstone's side-condition bundle is **not** vacuous, and it is satisfiable by the
  very configuration the rest of the GE2021 column already uses — so the two sides are not being
  witnessed at incompatible parameters.

  ## Method note — a re-bundling, not new arithmetic

  Eight of the ten fields are literally fields of `GE2021JointWitness`' existing bundles
  (`size_w`, `minv_w`, `dimb_w`).  The remaining two (`hfit0`, `hfitAll`) are linear consequences of
  `hbudget` together with `0 < N`, and are derived rather than re-assumed.  No numeral is re-chosen
  and no side condition is weakened.

  ⚠ SCOPE.  This certifies the SIDE-CONDITION BUNDLE.  It is not a claim that the frozen program
  realises the measured distribution — that is the seam's `ChannelAgreesAt` weld and it is open.
-/
import FormalRV.Audit.GidneyEkera2021.Capstone.GE2021JointWitness
import FormalRV.Audit.GidneyEkera2021.Modexp.MulCoset.EHMulConcreteCapstone
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.GE2021MeasuredWitness

open FormalRV.Audit.GidneyEkera2021.EHResourcePhysNonvacuous (witnessS)
open FormalRV.Audit.GidneyEkera2021.GE2021JointWitness (size_w minv_w dimb_w)
open FormalRV.Audit.GidneyEkera2021.EHMulConcreteCapstone (EHMulConcreteSideConditions)

set_option autoImplicit false

/-- The modulus is positive — the fact that turns `hbudget` into the two fit bounds. -/
theorem witnessS_N_pos : 0 < witnessS.N := by decide

/-- **★★★★★ THE MEASURED CAPSTONE'S SIDE-CONDITION BUNDLE IS INHABITED.**

All ten fields at the configuration `GE2021JointWitness` already certifies for the coherent side, so
the measured target is satisfiable AND satisfiable at compatible parameters.

⇒ `ge2021_measuredUnaryPCSC_fused_factors_at_paper_count` is not a vacuous target. -/
theorem measured_sideConditions_witness :
    EHMulConcreteSideConditions witnessS 5 81 67 13 1800 946 where
  hwEmax := by decide
  hwMmax := size_w.hwMmax
  hcm := size_w.hcmpos
  hgg := minv_w.hgg
  hyi := minv_w.hyi
  hbudget := size_w.hbudget
  hfit0 := by
    have hb := size_w.hbudget
    have hN := witnessS_N_pos
    omega
  hfitAll := by
    intro r
    have hb := size_w.hbudget
    have hr : r.val < witnessS.N := r.isLt
    omega
  hfitT := size_w.hfitT
  ht := dimb_w.ht

/-- **★★★ THE TWO EXTRA HYPOTHESES THE FUSED CAPSTONE ADDS**, at the same configuration.

`hw1` is the window-fits-pad bound and `hassoc` is pure `Nat` associativity — so the fused capstone
demands nothing beyond the bundle above that this configuration does not already meet. -/
theorem measured_fused_extras :
    (2 : Nat) ^ 5 ≤ 67 + 13
    ∧ ∀ a b c d : Nat, ((a + b) + c) + d = (a + b) + (c + d) := by
  refine ⟨by decide, fun a b c d => ?_⟩
  omega

/-- ⚠★★★ **NON-DEGENERACY OF THE WITNESS ITSELF** — the configuration is a genuine RSA-shaped
instance, not a collapsed one: `N` is odd, composite with two distinct prime factors, and not a
power of two.  (Restated here so this file's claim does not silently depend on a degenerate `N`.) -/
theorem witness_is_nondegenerate :
    witnessS.N % 2 = 1 ∧ witnessS.N = 59 * 61 ∧ 1 < 59 ∧ 1 < 61 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021MeasuredWitness.witnessS_N_pos
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021MeasuredWitness.measured_sideConditions_witness
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021MeasuredWitness.measured_fused_extras
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021MeasuredWitness.witness_is_nondegenerate

end FormalRV.Audit.GidneyEkera2021.GE2021MeasuredWitness
