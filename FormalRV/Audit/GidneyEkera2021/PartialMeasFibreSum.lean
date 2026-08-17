/-
  FormalRV.Audit.GidneyEkera2021.PartialMeasFibreSum
  ═══════════════════════════════════════════════════
  ★★★★★ **ONE GENERIC LEMMA, RELOCATED OUT OF THE MEASURED-UNARY COLUMN.**

  ## Why this file exists

  `partialMeasDensity_eq_fibre_sum` is a fact about `partialMeasDensity` and `partial_meas_index` and
  nothing else: its statement quantifies over `{fd} (m s : Nat) (hdvd : m ∣ fd) (hs : s < m)
  (ρ : Matrix (Fin fd) (Fin fd) ℂ)` and mentions no measured-unary object, no oracle, and no GE2021
  program.  It was nevertheless **defined inside** `Oracle/Measured/EHMeasuredUnarySemiClassical`.

  That placement had a measured structural cost.  `Recycled/Interleaved/RecycledHperReduction` and
  `Shor/ProgramAdapters/GE2021/Seam/ReadComposition` each `open` exactly ONE name from that module —
  this one — and through it the whole frozen-channel seam column imported the legacy measured-unary
  END-TO-END chain:

      Seam.FrozenChannelSeam → Seam.RouteBCapstone → RecycledHperReduction
        → Oracle.Measured.EHMeasuredUnarySemiClassical → EHMeasuredUnaryMultiRun
        → EHMeasuredUnaryEndToEnd → EHMeasuredUnarySuccess → EHMeasuredUnaryPipeline
        → EHMeasuredUnaryOracleChannel

  Eight import edges, all of them carried by a lemma about a matrix diagonal.  So "retire the legacy
  measured-unary column" and "keep the frozen-channel seam" were in conflict at import level for no
  mathematical reason.

  ⇒ Relocating it here severs that edge.  The measured-unary column keeps the lemma (it uses it
  internally) by importing this module; the seam column now depends on THIS file instead of on an
  end-to-end pipeline it never used.

  ## ⚠ SCOPE

  This is a MOVE, not a new result.  The statement and proof are unchanged from
  `EHMeasuredUnarySemiClassical:88-92`.  Nothing here is claimed to be new mathematics, and nothing
  about the legacy column's CORRECTNESS is asserted either way — this only removes an import edge
  that made the two columns inseparable.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` the deliverable.
-/
import FormalRV.Shor.MeasuredQPE
import FormalRV.Shor.MainAlgorithm.PostProcessingAndMeasurement.PartialMeasurementBasis
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.PartialMeasFibreSum

open FormalRV.SQIRPort (partial_meas_index)
open FormalRV.Shor.MeasuredQPE (partialMeasDensity)

set_option autoImplicit false

noncomputable section

/-- **`partialMeasDensity` IS the fibre-summed diagonal at `partial_meas_index`.**  The density
    partial-measurement Born probability `partialMeasDensity m s ρ` (when `m ∣ fd`, `s < m`) equals the
    literal `∑ y, (ρ (partial_meas_index …) (partial_meas_index …)).re` — the EXACT shape of the LHS of
    `SemiClassicalTwoRegIQFTBornMarginal_lifted`.  A `Finset.sum_congr` collapsing the `Fin.cast`.

⚠ RELOCATED 2026-08-12 from `Oracle/Measured/EHMeasuredUnarySemiClassical:88`.  Statement and proof
are byte-identical; only the module changed.  See this file's header for the import edge it severs. -/
theorem partialMeasDensity_eq_fibre_sum {fd : Nat} (m s : Nat)
    (hdvd : m ∣ fd) (hs : s < m) (ρ : Matrix (Fin fd) (Fin fd) ℂ) :
    partialMeasDensity m s ρ
      = ∑ y : Fin (fd / m),
          (ρ (partial_meas_index hdvd ⟨s, hs⟩ y) (partial_meas_index hdvd ⟨s, hs⟩ y)).re := by
  unfold partialMeasDensity
  rw [dif_pos ⟨hdvd, hs⟩]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  congr 2

#verify_clean
  FormalRV.Audit.GidneyEkera2021.PartialMeasFibreSum.partialMeasDensity_eq_fibre_sum

end

end FormalRV.Audit.GidneyEkera2021.PartialMeasFibreSum
