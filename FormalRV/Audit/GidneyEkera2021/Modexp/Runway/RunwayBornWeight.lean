/-
  FormalRV.Audit.GidneyEkera2021.RunwayBornWeight
  ════════════════════════════════════════════════════════════════════════════
  THE RUNWAY QUANTUM DEVIATION (gidney2019approximatepermutation) — ROUND 1:
  the runway quantum STATE + WRAP-BAD SET + the first genuinely-proven Born-weight
  increment, mirroring the COSET template.

  ───────────────────────────────────────────────────────────────────────────
  CONTEXT (from `RunwayDeviationGapMap.lean`).  GE2021's approximate-arithmetic
  deviation `≤ n/(c_sep·2^c_pad)` per lookup addition (main.tex:741) is CITED to
  `gidney2019approximatepermutation`, not proven in-paper.  The repo PROVES the
  CLASSICAL COUNTING side of the runway (`perAddWrapFrac_le`, `runwayAddK_advance_genuine`,
  `perRunwayWrapFrac_eq = 1/2^gpad`) — but had NO quantum Born-weight / trace-distance
  lemma: the wrap FRACTION was a counting ratio over ℚ, not a Born weight on a state.

  The COSET side DOES have the quantum connection: `cosetBandStateTwoAtMul_jointWrapBad2_mass_le`
  (EHMulTwoCoset.lean:772) bounds the BORN WEIGHT of the wrap-bad set on the actual coset
  state by `2·mulNumWin/2^cm`, which feeds `pmDist` via the standard `≤ 2√(badMass)`
  conversion (`CosetBornWeight`/`ApproxTransfer`).  Its single-register kernel is
  `cosetState_topWrap_bornWeight` (CosetState.lean:51): the coset state
  `= uniformSuperposition dim (cosetWindow …)` places Born weight EXACTLY `1/2^m` on the
  single wrapping (top) representative.

  ───────────────────────────────────────────────────────────────────────────
  WHAT THIS FILE DELIVERS (round 1 — the runway ANALOG of that single-register kernel).
  Using the SAME generic `uniformSuperposition` primitive the coset kernel uses:

    • `runwayOffsetState gpad` — the runway padding register's quantum state: a uniform
      superposition over ALL `2^gpad` offset values (the runway analog of `cosetState`;
      the coset window here is all offsets, since the coset padding is uniform random).
    • `runwayWrapBad gpad` — the wrap-bad set: the single all-ones offset `2^gpad − 1`
      (the analog of the coset `{topRep}`), whose `Fin.val` image is EXACTLY the
      circuit-tied classical `wrapOffsets gpad` (`perRunway_wrapOffsets_card = 1`).
    • `runwayOffsetState_wrapBad_bornWeight` — **★ THE FIRST PROVEN INCREMENT**: the Born
      weight on the wrap-bad set is EXACTLY `1/2^gpad`, the runway analog of
      `cosetState_topWrap_bornWeight = 1/2^m`, and EQUAL to the classical
      `perRunwayWrapFrac gpad` (`runwayOffsetState_wrapBad_bornWeight_eq_frac`).  This is
      the quantum Born-weight the gap-map §2 said was absent — now proven for the state.
    • `runwayOffsetState_wrap_bornWeight_le` — the `≤ t/2^gpad` form (mirrors
      `cosetState_wrap_bornWeight_le`), the piece a subadditive composition consumes.
    • `runwayOffsetState_normalized` — total Born mass `1` (a genuine normalized state).

  ───────────────────────────────────────────────────────────────────────────
  WHAT REMAINS (the multi-round goal — HONEST scaffold + roadmap, NO fake theorem).
  The proven increment is the Born weight of the ABSTRACT offset state.  Two pieces
  remain, isolated as EXPLICIT gaps (never asserted proven):

    (G1) STATE REALIZATION (the gidney2019 core).  That the ACTUAL `runwayAddK` circuit's
         padding-register output on a coset-offset superposition input IS (a tensor of)
         `runwayOffsetState gpad`, with the wrap-bad basis states exactly those a deposited
         carry overflows.  This needs the f_to_vec / uc_eval superposition semantics of the
         segmented runway adder — the `gidney2019approximatepermutation` approximate-permutation
         deviation development — NOT a one-round increment.  Scaffolded below by
         `RunwayCircuitRealizesOffset` (an explicit hypothesis) + `runway_circuit_wrapBad_bornWeight`
         (which discharges the abstract-state part FROM the proven increment, isolating the gap).
    (G2) TRACE CONVERSION.  Born weight → distance via the coset side's GENERIC, already-built
         chain: `normSqDist_le_of_agree_off` (CosetBornWeight.lean:134) gives `normSqDist ≤ 2·W`
         from agree-off-bad + both states' bad Born weights `≤ W`; then `coset_ideal_normSqDist_le`
         → `ge2021_coset_shor_succeeds_of_agreesOffWrap` / `ApproxTransfer` lift it to `pmDist`.
         This is dim-generic — REUSE it directly once (G1) supplies the real runway state and an
         agree-off-wrap witness (the runway offset state's per-offset weight `1/2^gpad` is exactly
         the `W` these consume; cf. `uniformBornWeight_le_countingBound`, already generic).

  ROADMAP (per lemma; tractable-now / needs-infra / gidney2019-core):
    1. runway state def                      — DONE (round 1, this file)
    2. runway wrap-bad set + card=1 + tie to wrapOffsets — DONE (round 1)
    3. per-runway Born weight = 1/2^gpad      — DONE (round 1) ★ the first increment
    4. normalization (mass 1)                 — DONE (round 1)
    5. (G1) circuit realizes the offset state — NEEDS INFRA: runwayAddK superposition
         semantics (f_to_vec on the segmented adder) — the gidney2019 CORE, scaffolded here.
    6. subadditive composition over numAdds   — DONE elsewhere (`runwayDeviation_subadditive`).
    7. (G2) 2√ trace-distance conversion       — REUSE the coset `CosetBornWeight` chain (generic).

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayDeviationFaithful
import FormalRV.Shor.GidneyInPlace.Primitives.Def.UniformState

namespace FormalRV.Audit.GidneyEkera2021.RunwayBornWeight

open FormalRV.SQIRPort
open FormalRV.Shor.CosetBornWeight (bornWeightOn)
open FormalRV.Shor.GidneyInPlace.UniformState
  (uniformSuperposition uniformSuperposition_bornWeightOn uniformSuperposition_total)
open FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayDeviationFaithful
  (wrapOffsets perRunway_wrapOffsets_card perRunwayWrapFrac perRunwayWrapFrac_eq)

/-! ## §1. The runway quantum state + wrap-bad set (the coset analog). -/

/-- **The runway padding register's quantum state.**  A `gpad`-bit offset, uniform over
    ALL `2^gpad` padding values — the runway analog of `cosetState dim N m r =
    uniformSuperposition dim (cosetWindow …)`.  Here the "window" is every offset
    (`Finset.univ` over `Fin (2^gpad)`) because the coset padding is uniform random. -/
noncomputable def runwayOffsetState (gpad : Nat) : QState (2 ^ gpad) :=
  uniformSuperposition (2 ^ gpad) Finset.univ

/-- The all-ones top offset `2^gpad − 1` as a `Fin (2^gpad)` — the single padding value
    a deposited carry overflows (wraps). -/
def topOffset (gpad : Nat) : Fin (2 ^ gpad) :=
  ⟨2 ^ gpad - 1, Nat.sub_lt (Nat.two_pow_pos gpad) Nat.one_pos⟩

/-- **The runway WRAP-BAD set** — the single all-ones offset.  The quantum analog of the
    coset `{topRep}` (CosetState.lean): the basis state on which a deposited carry wraps
    the runway.  Its `Fin.val` image is exactly the circuit-tied classical `wrapOffsets`. -/
def runwayWrapBad (gpad : Nat) : Finset (Fin (2 ^ gpad)) :=
  {topOffset gpad}

/-- `wrapOffsets gpad` is the singleton `{2^gpad − 1}` (the content of
    `perRunway_wrapOffsets_card`, exported as a set equality). -/
theorem wrapOffsets_eq_singleton (gpad : Nat) :
    wrapOffsets gpad = {2 ^ gpad - 1} := by
  unfold wrapOffsets
  ext v
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  have hpos : 0 < 2 ^ gpad := Nat.two_pow_pos gpad
  omega

/-- **The quantum wrap-bad set corresponds to the classical `wrapOffsets`.**  Its image
    under `Fin.val` is exactly `wrapOffsets gpad` — tying the quantum bad set to the
    circuit-tied classical count (`perRunway_wrapOffsets_card = 1`), not a renamed copy. -/
theorem runwayWrapBad_image_val (gpad : Nat) :
    (runwayWrapBad gpad).image Fin.val = wrapOffsets gpad := by
  rw [runwayWrapBad, wrapOffsets_eq_singleton, Finset.image_singleton]
  rfl

/-- **Per-runway wrap count = 1** (quantum bad set), matching `perRunway_wrapOffsets_card`. -/
theorem runwayWrapBad_card (gpad : Nat) : (runwayWrapBad gpad).card = 1 := by
  rw [runwayWrapBad, Finset.card_singleton]

/-! ## §2. The first PROVEN Born-weight increment — the runway analog of
    `cosetState_topWrap_bornWeight` (= 1/2^m). -/

/-- **★ ROUND-1 INCREMENT — the per-runway wrap Born weight is EXACTLY `1/2^gpad`.**
    The runway offset state places Born weight exactly `1/2^gpad` on the single wrapping
    (all-ones) offset — every offset carries equal mass `1/2^gpad` and exactly one wraps.
    This is the RUNWAY ANALOG of `cosetState_topWrap_bornWeight` (coset = `1/2^m`), and the
    quantum Born-weight the gap-map §2 flagged absent — now proven for the runway state. -/
theorem runwayOffsetState_wrapBad_bornWeight (gpad : Nat) :
    bornWeightOn (runwayOffsetState gpad) (runwayWrapBad gpad) = 1 / (2 ^ gpad : ℝ) := by
  unfold runwayOffsetState
  rw [uniformSuperposition_bornWeightOn, Finset.inter_univ, runwayWrapBad_card,
      Finset.card_univ, Fintype.card_fin]
  push_cast
  ring

/-- **The proven Born weight EQUALS the classical circuit-tied `perRunwayWrapFrac`.**  Ties
    the new quantum increment to the existing counting fraction (`perRunwayWrapFrac_eq =
    1/2^gpad`) — the quantum side now agrees with the classical wrap fraction. -/
theorem runwayOffsetState_wrapBad_bornWeight_eq_frac (gpad : Nat) :
    bornWeightOn (runwayOffsetState gpad) (runwayWrapBad gpad)
      = ((perRunwayWrapFrac gpad : ℚ) : ℝ) := by
  rw [runwayOffsetState_wrapBad_bornWeight, perRunwayWrapFrac_eq]
  push_cast
  ring

/-- **The `≤ t/2^gpad` form** (mirrors `cosetState_wrap_bornWeight_le`).  A wrap set of at
    most `t` offsets carries Born weight at most `t/2^gpad` — the per-runway piece a
    subadditive composition (`runwayDeviation_subadditive`) consumes. -/
theorem runwayOffsetState_wrap_bornWeight_le (gpad t : Nat) (B : Finset (Fin (2 ^ gpad)))
    (hB : B.card ≤ t) :
    bornWeightOn (runwayOffsetState gpad) B ≤ (t : ℝ) / 2 ^ gpad := by
  unfold runwayOffsetState
  rw [uniformSuperposition_bornWeightOn, Finset.card_univ, Fintype.card_fin]
  push_cast
  gcongr
  exact_mod_cast le_trans (Finset.card_le_card Finset.inter_subset_left) hB

/-- **The runway offset state is a genuine normalized state** — total Born mass `1`. -/
theorem runwayOffsetState_normalized (gpad : Nat) :
    bornWeightOn (runwayOffsetState gpad) Finset.univ = 1 := by
  unfold runwayOffsetState
  exact uniformSuperposition_total (2 ^ gpad) Finset.univ
    (by rw [Finset.card_univ, Fintype.card_fin]; exact Nat.two_pow_pos gpad)

/-! ## §3. The gidney2019 STATE-REALIZATION scaffold (G1) — an EXPLICIT hypothesis,
    NOT proven.  The proven increment (§2) discharges the abstract-state Born weight; the
    only remaining gap is that the real circuit realizes that state. -/

/-- **SCAFFOLD (gidney2019 approximate-permutation core — NOT proven).**  The assertion that
    a candidate padding-register output state `ψ` of the runway adder IS the abstract
    uniform offset state `runwayOffsetState gpad`.  This is the state-level realization the
    `gidney2019approximatepermutation` deviation development would establish (roadmap §5,
    (G1)); it needs the segmented runway adder's superposition (f_to_vec) semantics, absent
    here.  Carried as an explicit `Prop`, never asserted proven — mirroring
    `Gidney2019PerAddDeviation` (RunwayDeviationGapMap.lean). -/
def RunwayCircuitRealizesOffset (gpad : Nat) (ψ : QState (2 ^ gpad)) : Prop :=
  ψ = runwayOffsetState gpad

/-- **The proven increment discharges the circuit's wrap Born weight, GIVEN realization.**
    If the real circuit's padding state `ψ` realizes the offset state (the (G1) gidney2019
    hypothesis), its wrap-bad Born weight is `1/2^gpad`.  Honest split: the Born-weight
    computation is PROVEN (§2); the realization is ASSUMED (G1).  This isolates the gap to
    exactly `RunwayCircuitRealizesOffset` — no fake theorem. -/
theorem runway_circuit_wrapBad_bornWeight (gpad : Nat) (ψ : QState (2 ^ gpad))
    (hreal : RunwayCircuitRealizesOffset gpad ψ) :
    bornWeightOn ψ (runwayWrapBad gpad) = 1 / (2 ^ gpad : ℝ) := by
  rw [hreal]
  exact runwayOffsetState_wrapBad_bornWeight gpad

#verify_clean FormalRV.Audit.GidneyEkera2021.RunwayBornWeight.runwayWrapBad_image_val
#verify_clean FormalRV.Audit.GidneyEkera2021.RunwayBornWeight.runwayOffsetState_wrapBad_bornWeight
#verify_clean FormalRV.Audit.GidneyEkera2021.RunwayBornWeight.runwayOffsetState_wrapBad_bornWeight_eq_frac
#verify_clean FormalRV.Audit.GidneyEkera2021.RunwayBornWeight.runwayOffsetState_wrap_bornWeight_le
#verify_clean FormalRV.Audit.GidneyEkera2021.RunwayBornWeight.runwayOffsetState_normalized
#verify_clean FormalRV.Audit.GidneyEkera2021.RunwayBornWeight.runway_circuit_wrapBad_bornWeight

end FormalRV.Audit.GidneyEkera2021.RunwayBornWeight
