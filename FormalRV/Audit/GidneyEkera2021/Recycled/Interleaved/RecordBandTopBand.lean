/-
  FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecordBandTopBand
  ══════════════════════════════════════════════════════════════════════
  ⚠★★★★★★ **THE TUPLE AT WHICH THE RECORD BAND *IS* THE TOP `kctrl` BAND — plus TWO ERRATA.**

  The band repair reads the outcome out of the TOP `k` wires (`recordFibreIndex` fixes the LOW-order
  `k` index bits).  For that to be the EXPONENT-RECORD band and nothing else, the layout must satisfy
  a real side condition, because the recycled layout is

      interleavedDimFF wEmax wMmax cm rest nWin
        = eBase wEmax wMmax cm rest  +  wexpW wEmax  +  nWin * wEmax
                 └── work ──┘           └─ REUSED ─┘    └── records ──┘
                                          window reg

  and `recBaseFF = eBase + wexpW`.  The record band has width `nWin · wEmax`.  So the top-`kctrl`
  band coincides with it exactly when `nWin · wEmax = kctrl S wEmax` — otherwise the read band either
  misses records or, worse, **swallows the reused window register**, whose wire is reset between
  windows and carries no outcome.

  §1 names that as `RecordBandIsTopBand`; §2 exhibits a tuple satisfying it.

  ## ⚠⚠★★★★★★ ERRATUM 1 — `DimensionMatchedWitness`'s matched tuple does NOT satisfy it

  `DimensionMatchedWitness.matched_dimension` proves
  `interleavedDimFF 4 106 40 24 2 = kctrl witnessS 4 + eBase 4 106 40 24`, i.e. `426 = 12 + 414`.
  That equation is TRUE, and it is the WRONG equation: it omits `wexpW`, so it does not say the top
  `kctrl` wires are records.  At that tuple

  * the record band is `nWin · wEmax = 2 · 4 = 8` wires, but `kctrl witnessS 4 = 12`
    ⇒ the top-`kctrl` band also covers the `wexpW 4 = 4` reused-window wires (§3);
  * `interleavedDimFF 4 106 40 24 2 = 426` while `kctrl + recBaseFF = 12 + 418 = 430`;
  * `wEmax = 4` divides NEITHER `S.ℓ = 3` NOR `S.ℓ + S.m = 9`, so the windows cannot tile the
    exponent registers exactly;
  * and the tuple is INTERNALLY INCONSISTENT: `matched_windowError` (`DimensionMatchedWitness:118-122`)
    proves its bound with a **4**-window schedule — its own subgoal is
    `numWindows 3 4 + numWindows (3+6) 4 = 4` — while `matched_dimension` uses `nWin = 2` (§4).

  ⇒ `matched_tuple_meets_four_premises` conjoins four individually TRUE clauses that do not describe
  one coherent instance.  That is the hazard `separating-obligation-before-aggregate-config` records:
  true conjuncts can still fail to inhabit the configuration.

  §2's tuple `(wEmax, wMmax, cm, rest, nWin) = (3, 107, 40, 24, 4)` fixes all four at once —
  `eBase = 414 = witnessS.bits` still, `wexpW = 3`, `recBaseFF = 417`, `D = 429 = 12 + 417`, record
  band `= 4 · 3 = 12 = kctrl`, schedule `numWindows 9 3 + numWindows 3 3 = 3 + 1 = 4 = nWin`, and
  `3 ∣ 3`, `3 ∣ 9`.

  ## ⚠⚠★★★★★★ ERRATUM 2 — `repaired_hper_of_band_summed` is the IDENTITY FUNCTION

  `RecordBandObligationCollapse.repaired_hper_of_band_summed` (`:170-178`) is presented as
  "WHAT IS ACTUALLY LEFT, IN ONE LINE".  Its antecedent is
  `RecordFibreClosedForm a b t (c_eval c rho) v hk`, which by definition
  (`RecordBandReduction.lean:135-141`) UNFOLDS TO ITS OWN CONSEQUENT.  So the theorem is `P → P`;
  §5 proves that by `Iff.rfl`.

  It is not false and not unsound — it is content-free, and it would be provable if the band repair
  changed nothing.  The genuine remaining obligation is unchanged and lives elsewhere:
  `RecordFibreClosure.recordBandMass_eq_fibreMass_of_diag`'s premise `hdiag`, the physics.

  ## ⚠ SCOPE

  Everything here is `Nat` LAYOUT ARITHMETIC and one definitional unfolding.  No theorem in this file
  evaluates `c_eval`, mentions a Born mass of the real circuit, or discharges `hdiag`.  §2 does not
  make the recycled column correct; it makes the band repair STATABLE at a tuple where the read band
  is the record band.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.DimensionMatchedWitness
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecordBandObligationCollapse
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.RecordBandTopBand

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (numWindows)
open FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved
  (eBase wexpW recBaseFF recWireFF interleavedDimFF)
open FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedTier4 (kctrl)
open FormalRV.Audit.GidneyEkera2021.EHResourcePhysNonvacuous (witnessS)
open FormalRV.Audit.GidneyEkera2021.DimensionMatchedWitness
  (kctrl_eq_widths kctrl_witnessS_is_width_independent)
open FormalRV.Audit.GidneyEkera2021.RecordBandReduction
  (recordBandMassOf RecordFibreClosedForm)

set_option autoImplicit false

noncomputable section

/-! ## §1. THE SIDE CONDITION, NAMED -/

/-- **The record band IS the top `kctrl` band.**

Two clauses: the record band has exactly `kctrl` wires, and the layout splits as
`D = kctrl + recBaseFF`.  Together they say the wires `[recBaseFF, D)` that carry exponent records
are precisely the top `kctrl` wires that `recordFibreIndex` reads. -/
def RecordBandIsTopBand (S : EHWeldSetting) (wEmax wMmax cm rest nWin : Nat) : Prop :=
  nWin * wEmax = kctrl S wEmax
  ∧ interleavedDimFF wEmax wMmax cm rest nWin
      = kctrl S wEmax + recBaseFF wEmax wMmax cm rest

/-- **★★★★★ IT SUFFICES: the read band starts exactly at `recBaseFF`.**

`recordFibreIndex D k` reads the wires `[D - k, D)`.  Under `RecordBandIsTopBand` that interval is
`[recBaseFF, D)` — the record band — so the observable reads records and nothing else. -/
theorem record_band_is_the_top_kctrl_band (S : EHWeldSetting) (wEmax wMmax cm rest nWin : Nat)
    (h : RecordBandIsTopBand S wEmax wMmax cm rest nWin) :
    interleavedDimFF wEmax wMmax cm rest nWin - kctrl S wEmax
      = recBaseFF wEmax wMmax cm rest := by
  -- `RecordBandIsTopBand` is a `def`, so `omega` cannot see the conjunction until it is destructured.
  obtain ⟨_, h2⟩ := h
  omega

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecordBandTopBand.record_band_is_the_top_kctrl_band

/-- **And every wire of that band really is a record wire.**  For `w ∈ [recBaseFF, D)` there are a
    window `j < nWin` and a bit `i < wEmax` with `w = recWireFF … j i`.  A layout fact, so it holds
    without the side condition — stated so §1's first clause is about a band that is genuinely
    populated by records. -/
theorem top_band_wires_are_record_wires (wEmax wMmax cm rest nWin w : Nat) (hw : 0 < wEmax)
    (hlo : recBaseFF wEmax wMmax cm rest ≤ w)
    (hhi : w < interleavedDimFF wEmax wMmax cm rest nWin) :
    ∃ j i, j < nWin ∧ i < wEmax ∧ w = recWireFF wEmax wMmax cm rest j i := by
  -- state the layout split as an atom equation so `omega` can use it
  have hD : interleavedDimFF wEmax wMmax cm rest nWin
      = recBaseFF wEmax wMmax cm rest + nWin * wEmax := rfl
  have hlt : w - recBaseFF wEmax wMmax cm rest < nWin * wEmax := by omega
  refine ⟨(w - recBaseFF wEmax wMmax cm rest) / wEmax,
          (w - recBaseFF wEmax wMmax cm rest) % wEmax, ?_, Nat.mod_lt _ hw, ?_⟩
  · exact (Nat.div_lt_iff_lt_mul hw).mpr hlt
  · show w = recBaseFF wEmax wMmax cm rest
      + ((w - recBaseFF wEmax wMmax cm rest) / wEmax * wEmax
          + (w - recBaseFF wEmax wMmax cm rest) % wEmax)
    rw [Nat.div_add_mod' (w - recBaseFF wEmax wMmax cm rest) wEmax]
    omega

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecordBandTopBand.top_band_wires_are_record_wires

/-! ## §2. ★★★★★★ THE TUPLE THAT SATISFIES IT -/

/-- **`kctrl witnessS 3 = 12`** — same value as at `wEmax = 9` and `4`, by `kctrl_eq_widths`. -/
theorem kctrl_witnessS_at_three : kctrl witnessS 3 = 12 := by
  rw [kctrl_eq_widths witnessS 3 (by norm_num)]
  rfl

#verify_clean FormalRV.Audit.GidneyEkera2021.RecordBandTopBand.kctrl_witnessS_at_three

/-- **★★★★★★ THE COHERENT TUPLE: `(wEmax, wMmax, cm, rest, nWin) = (3, 107, 40, 24, 4)`.**

`eBase = 414` (still `witnessS.bits`, so `hbits` is untouched), `wexpW = 3`, `recBaseFF = 417`,
`D = 429`, record band `= 4 · 3 = 12 = kctrl`. -/
theorem recordBandIsTopBand_witness : RecordBandIsTopBand witnessS 3 107 40 24 4 := by
  have hk : kctrl witnessS 3 = 12 := kctrl_witnessS_at_three
  refine ⟨?_, ?_⟩ <;> rw [hk] <;> rfl

#verify_clean FormalRV.Audit.GidneyEkera2021.RecordBandTopBand.recordBandIsTopBand_witness

/-- **The window schedule agrees with `nWin = 4` at this tuple** — `numWindows 9 3 + numWindows 3 3
    = 3 + 1 = 4`.  This is the clause `DimensionMatchedWitness`'s tuple violates (§4). -/
theorem witness_schedule_matches_nWin :
    numWindows (witnessS.ℓ + witnessS.m) 3 + numWindows witnessS.ℓ 3 = 4 := by
  show numWindows (3 + 6) 3 + numWindows 3 3 = 4
  norm_num [numWindows]

#verify_clean FormalRV.Audit.GidneyEkera2021.RecordBandTopBand.witness_schedule_matches_nWin

/-! ## §3. ⚠★★★★★★ ERRATUM 1 — THE SHIPPED MATCHED TUPLE FAILS THE SIDE CONDITION -/

/-- ⚠★★★★★★ **`DimensionMatchedWitness`'s tuple is NOT a top-band tuple.**

At `(4, 106, 40, 24, 2)` the record band is `2 · 4 = 8` wires while `kctrl witnessS 4 = 12`, so the
top-`kctrl` band overlaps the reused window register by `4` wires.

⇒ `matched_dimension`'s `426 = 12 + 414` is a true equation about `eBase`, not about `recBaseFF`, and
does not license reading the outcome out of the top `kctrl` wires there. -/
theorem shipped_matched_tuple_is_not_top_band :
    ¬ RecordBandIsTopBand witnessS 4 106 40 24 2 := by
  intro h
  have h1 : (2 : Nat) * 4 = kctrl witnessS 4 := h.1
  rw [kctrl_witnessS_is_width_independent.2] at h1
  norm_num at h1

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecordBandTopBand.shipped_matched_tuple_is_not_top_band

/-- ⚠★★★★★ **AND THE GAP IS THE REUSED WINDOW REGISTER, EXACTLY.**

`kctrl witnessS 4 − 2 · 4 = 4 = wexpW 4`.  Stated so §3 is attributable: the shortfall is not an
off-by-one, it is precisely the window register the recycling resets. -/
theorem shipped_tuple_gap_is_the_window_register :
    kctrl witnessS 4 - 2 * 4 = wexpW 4 := by
  rw [kctrl_witnessS_is_width_independent.2]

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecordBandTopBand.shipped_tuple_gap_is_the_window_register

/-! ## §4. ⚠★★★★★ ERRATUM 1(b) — THAT TUPLE IS INTERNALLY INCONSISTENT -/

/-- ⚠★★★★★★ **THE SHIPPED TUPLE'S OWN ERROR BOUND USES A 4-WINDOW SCHEDULE, NOT `nWin = 2`.**

`DimensionMatchedWitness.matched_windowError` discharges its schedule subgoal as
`numWindows 3 4 + numWindows (3+6) 4 = 4`, while `matched_dimension` — conjoined with it in
`matched_tuple_meets_four_premises` — is stated at `nWin = 2`.

⇒ The four premises are individually true and jointly describe no single instance. -/
theorem shipped_matched_tuple_schedule_needs_four_windows :
    numWindows (witnessS.ℓ + witnessS.m) 4 + numWindows witnessS.ℓ 4 = 4 ∧ (4 : Nat) ≠ 2 := by
  refine ⟨?_, by norm_num⟩
  show numWindows (3 + 6) 4 + numWindows 3 4 = 4
  norm_num [numWindows]

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecordBandTopBand.shipped_matched_tuple_schedule_needs_four_windows

/-! ## §5. ⚠★★★★★★ ERRATUM 2 — `repaired_hper_of_band_summed` IS `P → P` -/

/-- ⚠★★★★★★ **THE "ONE REMAINING OBLIGATION" RESTATES ITSELF.**

`RecordFibreClosedForm a b t (c_eval c rho) v hk` unfolds, by definition, to exactly the conclusion
that `RecordBandObligationCollapse.repaired_hper_of_band_summed` derives from it.  `Iff.rfl`.

⇒ That theorem is the identity function.  It is not false; it carries no information, and it would be
provable if the band repair changed nothing.  The real obligation is
`RecordFibreClosure.recordBandMass_eq_fibreMass_of_diag`'s `hdiag`. -/
theorem repaired_hper_antecedent_is_its_own_consequent (a b t : Nat)
    (c : BaseCom ((a + b) + t)) (rho : DensityMat ((a + b) + t))
    (v : Fin (2 ^ t) → Matrix (Fin (2 ^ (a + b))) (Fin 1) ℂ)
    (hk : (a + b) ≤ (a + b) + t) :
    RecordFibreClosedForm a b t (c_eval c rho) v hk
      ↔ (∀ s : Fin (2 ^ (a + b)),
            recordBandMassOf ((a + b) + t) (a + b) hk (c_eval c rho) s
              = ∑ I : Fin (2 ^ t), Complex.normSq (v I s 0)) :=
  Iff.rfl

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecordBandTopBand.repaired_hper_antecedent_is_its_own_consequent

/-! ## §6. ⚠ CONTROLS AND SCOPE -/

/-- ⚠★★★★★ **THE SIDE CONDITION DISCRIMINATES.**

Satisfied by §2's tuple, refuted at `DimensionMatchedWitness`'s.  So `RecordBandIsTopBand` is a real
constraint on the layout, not a predicate every tuple meets. -/
theorem recordBandIsTopBand_is_discriminating :
    RecordBandIsTopBand witnessS 3 107 40 24 4
      ∧ ¬ RecordBandIsTopBand witnessS 4 106 40 24 2 :=
  ⟨recordBandIsTopBand_witness, shipped_matched_tuple_is_not_top_band⟩

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecordBandTopBand.recordBandIsTopBand_is_discriminating

/-- ⚠★★★★★ **THIS IS LAYOUT ARITHMETIC, NOT PHYSICS.**

No theorem above evaluates `c_eval`, and §2 does not say the recycled circuit puts the EH outcome
distribution on those wires — that is `hdiag`, still open.  What §2 buys is that the band repair is
STATABLE at a tuple where the read band is the record band; at
`DimensionMatchedWitness`'s tuple it is not. -/
theorem top_band_is_not_a_physics_claim :
    RecordBandIsTopBand witnessS 3 107 40 24 4
      ∧ interleavedDimFF 3 107 40 24 4 - kctrl witnessS 3 = recBaseFF 3 107 40 24 :=
  ⟨recordBandIsTopBand_witness,
   record_band_is_the_top_kctrl_band witnessS 3 107 40 24 4 recordBandIsTopBand_witness⟩

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecordBandTopBand.top_band_is_not_a_physics_claim

end

end FormalRV.Audit.GidneyEkera2021.RecordBandTopBand
