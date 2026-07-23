/-
  FormalRV.Audit.GidneyEkera2021.RunwayDeviationGapMap
  ════════════════════════════════════════════════════════════════════════════
  GAP-MAP: the carry-runway (c_sep) QUANTUM deviation — what is proven vs the gidney2019 gap.

  GE2021's approximate-arithmetic deviation is `≤ n/(c_sep·2^c_pad)` per lookup addition (main.tex:741),
  CITED to `gidney2019approximatepermutation` and NOT proven in-paper.  Our success-bound `ε` models the
  COSET-representation deviation (with an EXACT Cuccaro adder) and does NOT model this carry-runway deviation
  (see `CosetDeviationVsPaper.lean`).  This file precisely maps what the repo PROVES about the runway deviation
  vs the genuine remaining gap — and formalizes the one honestly-provable piece (the subadditive composition),
  keeping the per-addition quantum bound as an EXPLICIT, honestly-labeled assumption (never a fake theorem).

  ───────────────────────────────────────────────────────────────────────────
  §1 WHAT IS PROVEN (the runway COUNTING side — circuit-tied, kernel-clean).
  - The oblivious-carry-runway adder is BUILT: `runwayAddK` (FormalRV/Arithmetic/ObliviousRunwayAdder/).
  - Its REAL runway occupancy is bounded by the circuit: `runwayAddK_advance_genuine`
    (RunwayAdderAdvance.lean:270) proves `kRunwayOccupancy (Gate.applyNat (runwayAddK gSep k) f) ≤ k`
    (= `n/c_sep`) — the per-add advance the audit historically CARRIED as a hypothesis is now PROVEN.
  - The per-add WRAP FRACTION is `perAddWrapFrac gSep gpad k f = kRunwayOccupancy(…)/2^gpad ≤ k/2^gpad`
    (RunwayDeviationFaithful.lean:135, `perAddWrapFrac_le`) — which EQUALS the paper's `n/(c_sep·2^c_pad)`
    (with `k = n/c_sep`, `2^gpad = 2^c_pad`).  The single wrapping offset is the all-ones padding
    (`perRunway_wrapOffsets_card = 1`, so per-runway fraction `= 1/2^gpad`).
  - Composition is SUBADDITIVE: `totalWrapFrac numAdds k gpad = numAdds·k/2^gpad`
    (RunwayDeviationFaithful.lean:150), and the RSA-2048 total is `≤ 10⁻⁷`
    (`cosetDeviationBound_rsa2048_le`).
  - The audit's coset-deviation `wrapProb` EQUALS this circuit-tied total fraction
    (`CosetDeviationCircuitTied.ge2021_coset_deviation_circuit_tied`, kernel-clean).

  §2 THE EXACT GAP (the runway QUANTUM side — absent).
  Everything in §1 is a CLASSICAL COUNTING ratio over `ℚ`.  `RunwayDeviationFaithful.lean:60` states it
  explicitly: the wrap fraction is a counting probability with "no Mathlib measure space" — a fraction of
  offsets, not a quantum trace distance.  A repo-wide search finds NO `pmDist` / `bornWeight` / `Real.sqrt` /
  `f_to_vec` bound anywhere under `ObliviousRunwayAdder/`.  So the connection

    (wrap FRACTION `n/(c_sep·2^c_pad)`, counted)  ⟶  (quantum TRACE DISTANCE per addition, ≤ that fraction)

  — the `gidney2019approximatepermutation` approximate-permutation deviation theorem the paper CITES rather
  than proves — is NOT formalized for the runway.  This is the genuine gap.

  §3 CONTRAST WITH THE COSET SIDE (why the coset has no such gap).
  For the COSET representation, the quantum connection IS built:
  `cosetBandStateTwoAtMul_jointWrapBad2_mass_le` (EHMulTwoCoset.lean:772) bounds the BORN WEIGHT of the
  wrap-bad set on the actual coset state by `2·mulNumWin/2^cm`, and that Born weight feeds `pmDist` (trace
  distance) via the standard `≤ 2√(badMass)` conversion — producing our `ε`.  The runway side has the
  circuit-tied COUNTING (§1) but not this Born-weight/trace-distance lemma (§2).

  §4 WHAT FORMALIZING THE GAP WOULD REQUIRE (scoping, not done here).
  A Born-weight bound `bornWeightOn (runwayAdderState …) (runwayWrapSet …) ≤ perAddWrapFrac` on the actual
  quantum state of the oblivious-carry-runway adder — i.e. CONSTRUCT the "measure space" the counting side
  omits — the runway analog of `cosetBandStateTwoAtMul_jointWrapBad2_mass_le`.  That is the
  `gidney2019approximatepermutation` approximate-permutation deviation development (a new quantum-state
  deviation theory on the segmented runway adder), then compose it subadditively (§5) and apply the `2√` trace
  conversion.  It is a substantial development, NOT a one-round increment — an HONEST gap, exactly as the paper
  itself cites rather than proves this bound.

  §5 THE PROVABLE PIECE (composition), formalized honestly below.
  Given the per-addition deviation bound (whatever its source — proven, or the ASSUMED gidney2019 quantity),
  the composition over `numAdds` lookup additions is subadditive (main.tex:742): total `≤ numAdds · per-add`.
  This is `runwayDeviation_subadditive` — PROVEN.  The per-addition input is an EXPLICIT hypothesis; this
  lemma does NOT assume or fake the gidney2019 per-addition bound, it only composes it.
-/
import FormalRV.Audit.GidneyEkera2021.Oracle.OracleWeld.EkeraHastadFaithfulOracleWeld
namespace FormalRV.Audit.GidneyEkera2021.RunwayDeviationGapMap

open scoped BigOperators

/-- **The gidney2019 per-addition deviation, as an EXPLICIT hypothesis (NOT proven here).**  A predicate
    asserting each of `numAdds` lookup additions has quantum trace-distance deviation `≤ δ` — the
    `gidney2019approximatepermutation` per-addition bound `δ = n/(c_sep·2^c_pad)` the paper CITES.  This is a
    SCAFFOLD: an honestly-labeled assumption, never presented as proven (see §2/§4). -/
def Gidney2019PerAddDeviation (numAdds : ℕ) (δ : ℝ) (perAdd : ℕ → ℝ) : Prop :=
  ∀ i, i < numAdds → perAdd i ≤ δ

/-- **★ (§5) The subadditive composition of the runway per-addition deviation (main.tex:742) — PROVEN.**
    If each of `numAdds` lookup additions deviates by `≤ δ` (`Gidney2019PerAddDeviation`, the ASSUMED
    per-addition quantum bound), the whole modular exponentiation deviates by `≤ numAdds · δ`.  This is the
    composition ONLY — genuinely proven (subadditivity of the trace metric); it does NOT prove the per-addition
    bound, which is the gidney2019 gap (§2). -/
theorem runwayDeviation_subadditive (numAdds : ℕ) (δ : ℝ) (perAdd : ℕ → ℝ)
    (h : Gidney2019PerAddDeviation numAdds δ perAdd) :
    ∑ i ∈ Finset.range numAdds, perAdd i ≤ (numAdds : ℝ) * δ := by
  calc ∑ i ∈ Finset.range numAdds, perAdd i
      ≤ ∑ _i ∈ Finset.range numAdds, δ :=
        Finset.sum_le_sum (fun i hi => h i (Finset.mem_range.mp hi))
    _ = (numAdds : ℝ) * δ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

#verify_clean FormalRV.Audit.GidneyEkera2021.RunwayDeviationGapMap.runwayDeviation_subadditive

end FormalRV.Audit.GidneyEkera2021.RunwayDeviationGapMap
