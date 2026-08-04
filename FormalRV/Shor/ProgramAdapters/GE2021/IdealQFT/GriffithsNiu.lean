/-
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GriffithsNiu
  ══════════════════════════════════════════════════════════════════════════════
  ★★★★★★ **THE CONTROL-DISCIPLINE CONNECTION** — `ControlDisciplineIrrelevantOfRuns`,
  discharged at the repo's own Griffiths–Niu theorem.

  ## ⚠⚠ WHAT THIS IS FOR — THE FROZEN ARM, NOT THIS ONE

  **Griffiths–Niu is NOT an obligation of the ideal-QFT program.**  That program's read is COHERENT
  by construction (`gIdealIQFTRead` emits `Circ.cphase`, quantum control;
  `QFTSwap.idealRead_is_feedforward_free`), and GE2021 analyses correctness with the coherent QFT.
  There is nothing to reconcile with a semi-classical read.

  This module is the bridge to the FROZEN, recycled arm: it is what would justify the semi-classical
  program by reducing it to the coherent one.  Useful, and correct — but it belongs to that arm's
  story and to the RESOURCE comparison (`CertInstances.exponent_register_resource_gap`), not to this
  program's correctness.

  ⚠ I built it here because an obligation census reported `Spec.ControlDisciplineIrrelevant`
  undischarged.  It was undischarged because it does not belong to this arm — see the erratum at its
  definition.

  ## Why the theorem itself is worth having

  `Spec.ControlDisciplineIrrelevant k A B := ∀ x, A x = B x` had BOTH sides free, so it held for
  every program (numerics C1).  `GadgetSpecs.ControlDisciplineIrrelevantOfRuns` is the structural
  repair: ONE observable applied to TWO runs.

  The repo already proves the mathematics —
  `SemiClassicalTwoRegIQFT.semiClassicalTwoRegIQFT_bornMarginal_lifted_holds` — but it was never
  CONNECTED to any obligation.  This module is that connection, and it is a connection rather than
  a re-proof: every ingredient below already exists and is `#verify_clean`-gated.

  ## ⚠ The piece I initially thought was missing

  The repo theorem equates a FIBRE-SUMMED DIAGONAL (semi-classical side) with `prob_partial_meas`
  (coherent side).  Those are the same quantity written two ways, so "one observable, two runs"
  needs a bridge between the forms.  I reported that bridge as absent.  **It is not** —
  `DenIIIBornBridge.prob_partial_meas_eq_embed_density_diagonal` (`DenIIIBornBridge.lean:36`,
  `#verify_clean` at `:54`) is exactly it.  I had searched for it and missed it.

  ⇒ With that lemma the observable is literally the same function on both sides, and the
  instantiation is immediate.
-/
import FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetSpecs
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GriffithsNiu

open FormalRV.Framework
open FormalRV.SQIRPort (partial_meas_index)
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetSpecs

set_option autoImplicit false

/-! ## §1. THE OBSERVABLE — one function, applied to whatever density matrix it is given -/

/-- **The band Born marginal.**  The fibre-summed diagonal of a density matrix at control-register
outcome `x` — the quantity GE2021's measured-density weld reads.

★ This is the `dist` of `ControlDisciplineIrrelevantOfRuns`: a SINGLE function of the run.  Neither
side of the obligation can be chosen independently once it is fixed. -/
noncomputable def bornBandDist (a b t : Nat) (h_dvd : 2 ^ (a + b) ∣ 2 ^ ((a + b) + t))
    (ρ : DensityMat ((a + b) + t)) (x : Fin (2 ^ (a + b))) : Real :=
  ∑ y : Fin (2 ^ ((a + b) + t) / 2 ^ (a + b)),
    (ρ (partial_meas_index h_dvd x y) (partial_meas_index h_dvd x y)).re

/-- The control register divides the joint register — the side condition the observable needs. -/
theorem band_dvd (a b t : Nat) : 2 ^ (a + b) ∣ 2 ^ ((a + b) + t) :=
  pow_dvd_pow 2 (Nat.le_add_right _ _)

/-! ## §2. ★★★★★★ THE CONNECTION -/

/-- ★★★★★★ **`ControlDisciplineIrrelevantOfRuns` HOLDS FOR THE COHERENT AND SEMI-CLASSICAL READS.**

One observable (`bornBandDist`), two runs (the coherent two-register IQFT's density, and the
semi-classical channel's), agreeing at EVERY control outcome.

⇒ This is the repaired obligation discharged at the object it was written for.  The broken form
`∀ x, A x = B x` held for every program; this one is a statement about two specific runs, and it is
true because of Griffiths–Niu — not because the prover picked `B := A`.

Composition, nothing re-derived:
* `semiClassicalTwoRegIQFT_bornMarginal_lifted_holds` (`SemiClassicalTwoRegIQFT.lean:1226`) gives
  `semi-classical fibre sum = prob_partial_meas (coherent run)`;
* `DenIIIBornBridge.prob_partial_meas_eq_embed_density_diagonal` (`DenIIIBornBridge.lean:36`)
  rewrites the right-hand side into the SAME fibre sum on the coherent density.

⚠ Numerically corroborated twice: `.recycle_design/validate_idealqft_spec_chain.py` check C2 ("the
two reads are the SAME distribution", negative control TVD 0.282) and
`.recycle_design/validate_prover_chosen_specs.py` C4 (TVD 4.05e-16, two attributable negative
controls). -/
theorem controlDisciplineIrrelevantOfRuns_discharged
    (a b t : Nat) (ha : 0 < a) (hb : 0 < b)
    (ψ : Matrix (Fin (2 ^ ((a + b) + t))) (Fin 1) ℂ) :
    ∃ sc : BaseCom ((a + b) + t),
      ControlDisciplineIrrelevantOfRuns (a + b) (bornBandDist a b t (band_dvd a b t))
        (BaseCom.c_eval
          (Com.embedU (FormalRV.QFT.TwoRegisterQFT.liftedTwoRegQFT a b t))
          (ψ * ψ.conjTranspose))
        (BaseCom.c_eval sc (ψ * ψ.conjTranspose)) := by
  obtain ⟨sc, hsc⟩ :=
    FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.semiClassicalTwoRegIQFT_bornMarginal_lifted_holds
      a b t ha hb
  refine ⟨sc, ?_⟩
  intro x
  -- the semi-classical side, from the repo's theorem
  have h1 := hsc ψ x.val x.isLt (band_dvd a b t)
  -- the coherent side, from the Born bridge — same fibre sum, other run
  have h2 := FormalRV.QFT.SemiClassical.DenIIIBornBridge.prob_partial_meas_eq_embed_density_diagonal
    (FormalRV.QFT.TwoRegisterQFT.liftedTwoRegQFT a b t) ψ x.val x.isLt (band_dvd a b t)
  -- h1 : (semi-classical fibre sum) = prob_partial_meas (coherent run)
  -- h2 : prob_partial_meas (coherent run) = (coherent fibre sum)
  -- goal : (coherent fibre sum) = (semi-classical fibre sum)
  exact (h1.trans h2).symm

/-! ## §3. ⚠ WHAT THIS DOES AND DOES NOT CLOSE

It discharges the CONTROL-DISCIPLINE obligation: swapping a coherent read for a semi-classical one
does not change the outcome distribution.  That is the `cif → ctrl` swap's semantic content, and it
is the reason the ideal-QFT sibling is a legitimate re-implementation of the frozen program.

⚠ It does NOT close end-to-end correctness.  It is a statement about the READ, at the two-register
model the repo's theorem is proved for — not about GE2021's full program.  Quoting it as more than
that would repeat the overclaim this module's siblings record errata for. -/

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GriffithsNiu.band_dvd
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GriffithsNiu.controlDisciplineIrrelevantOfRuns_discharged

end FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GriffithsNiu
