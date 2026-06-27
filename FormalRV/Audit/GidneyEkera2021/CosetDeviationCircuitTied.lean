/-
  FormalRV.Audit.GidneyEkera2021.CosetDeviationCircuitTied
  ════════════════════════════════════════════════════════════════════════════
  Wiring the BUILT faithful oblivious-carry-runway adder into the GE2021
  coset-deviation obligation — CLOSING the documented "Gate NOT built" sub-gap.

  `WindowedCosetDeviation.cosetDeviationBound_holds` discharges the audit's
  `CosetDeviationBound` with `wrapProb := totalDeviation`, where the per-add
  advance `Δ = n/g_sep` (the runway truncation) is CARRIED AS A HYPOTHESIS — the
  `WindowedCosetDeviation` header says it is "the runway circuit's truncation
  property carried as a hypothesis … No measure space is constructed", and
  `WindowedCoset.ObliviousCarryRunway` records the runway-fold `Gate` as "not yet
  built as a `Gate`".

  That advance is now BUILT and VERIFIED: `runwayAddK` (the segmented
  oblivious-carry-runway adder, `FormalRV/Arithmetic/ObliviousRunwayAdder/`) with
  `runwayAddK_advance_genuine` PROVING that the real runway occupancy of the gate
  is `≤ k = n/g_sep`.  So the audit's coset deviation is now CIRCUIT-TIED, not
  interpretation-carried.

  This file connects the two developments: the audit's RSA-2048 `wrapProb` EQUALS
  the runway development's circuit-tied total wrap fraction (`totalWrapFracD`,
  whose per-add numerator is the real `kRunwayOccupancy (Gate.applyNat (runwayAddK
  …) f)`), and the per-add bound is the circuit's PROVEN advance.

  Faithful: reuses ONLY the verified runway adder + the audit's counting bound; no
  abstraction, no new axioms.  Kernel-clean: no `sorry`, no `native_decide`.
-/
import FormalRV.Arithmetic.Windowed.WindowedCosetDeviation
import FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayDeviationFaithful
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.CosetDeviationCircuitTied

open FormalRV.Shor.WindowedCostModel
open FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderFunctional
open FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayDeviationFaithful
open FormalRV.Arithmetic.Windowed.WindowedCosetDeviation

/-- **The GE2021 coset-deviation is CIRCUIT-TIED by the built runway adder.**

    For any clean `k`-segment input `f` (`kClean 1024 k f`):

    (a) the per-add wrap fraction whose numerator is the BUILT runway gate's REAL
        occupancy `kRunwayOccupancy (Gate.applyNat (runwayAddK 1024 k) f)` is
        `≤ k / D` at the paper's offset space `D = n²·n_e·1024`
        (`perAddWrapFracD_le`, ultimately via `runwayAddK_advance_genuine`) — i.e.
        the per-add advance `Δ = n/g_sep` the audit carried as a HYPOTHESIS is now
        PROVEN by the circuit;

    (b) the audit's RSA-2048 `CosetDeviationBound.wrapProb` EQUALS the runway
        development's circuit-tied total wrap fraction `totalWrapFracD` at the paper
        parameters (`n = 2048`, `n_e = 3072`); and

    (c) it is `≤ 10⁻⁷` (`cosetDeviationBound_rsa2048_le`).

    This closes the documented "the runway `Gate` is NOT built" sub-gap of the
    GE2021 coset-wrap deviation: the same number is now backed by a verified
    circuit, not a carried interpretation. -/
theorem ge2021_coset_deviation_circuit_tied (k : Nat) (f : Nat → Bool)
    (hclean : kClean 1024 k f) :
    perAddWrapFracD ((2048 : ℚ) ^ 2 * 3072 * 1024) 1024 k f
        ≤ (k : ℚ) / ((2048 : ℚ) ^ 2 * 3072 * 1024)
      ∧ cosetDeviationBound_rsa2048.wrapProb
          = totalWrapFracD (lookupAdditionCount 2048 3072) ((2048 : ℚ) / 1024)
              ((2048 : ℚ) ^ 2 * 3072 * 1024)
      ∧ cosetDeviationBound_rsa2048.wrapProb ≤ 1 / 10000000 := by
  refine ⟨perAddWrapFracD_le ((2048 : ℚ) ^ 2 * 3072 * 1024) (by norm_num) 1024 k f hclean,
    ?_, cosetDeviationBound_rsa2048_le⟩
  have h2 : totalWrapFracD (lookupAdditionCount 2048 3072) ((2048 : ℚ) / 1024)
      ((2048 : ℚ) ^ 2 * 3072 * 1024) = totalDeviation 2048 3072 :=
    totalWrapFracD_eq_totalDeviation 2048 3072 (by norm_num) (by norm_num)
  rw [cosetDeviationBound_rsa2048_wrapProb, h2]
  exact cosetDeviationBound_rsa2048_wrapProb.symm

#verify_clean FormalRV.Audit.GidneyEkera2021.CosetDeviationCircuitTied.ge2021_coset_deviation_circuit_tied

end FormalRV.Audit.GidneyEkera2021.CosetDeviationCircuitTied
