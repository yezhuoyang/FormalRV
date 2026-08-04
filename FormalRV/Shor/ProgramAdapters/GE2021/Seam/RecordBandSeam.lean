/-
  FormalRV.Shor.ProgramAdapters.GE2021.Seam.RecordBandSeam
  ═════════════════════════════════════════════════════════
  ★★★★★ **THE SEAM, REPAIRED — right band, satisfiable obligation, Route-B shape.**

  A 2026-08-01 survey found two defects in the seam the whole GE2021 program-side chain hangs on.
  Both are proved here as THEOREMS rather than asserted in prose (the lesson of this repo's rank-1
  episode: an obstruction argued in a docstring is not an obstruction the kernel knows about).

  ## DEFECT 1 — THE SEAM READS THE WRONG WIRES

  `CircProgramSeam.progOutcomeDist` (`:60-63`) is

      fun x => partialMeasDensity (2 ^ kctrl) x.val (c_eval … rho)

  and `partialMeasDensity m x` reads index `x·(full/m) + y`, i.e. the HIGH-order block — wires
  `[0, kctrl)`.  At the frozen program's shipped environment `fullEnvG` (`GE2021Paper.lean:1238`,
  `:1259`) that band is `pBase = 0`, the PRODUCT register.  The exponent OUTCOME RECORDS — the thing
  Ekerå–Håstad post-processing consumes — live at `recBase = 500`, width `nExp = 6`.
  §4 pins both numbers against the frozen env by `rfl`, so this is not an opinion.

  ⇒ The fix is not to move the program; it is to read the band the records are actually in.
  `BandMarginal.partialMeasDensityAt D lo k` already does that, and `progBandDist` (§1) is the seam's
  distribution restated on it.  `lo` is a parameter, and §4 supplies the frozen program's value.

  ## DEFECT 2 — THE OBLIGATION AS INSTANTIATED IS UNSATISFIABLE

  The seam demands POINTWISE equality with `P_meas_SC`, and `P_meas_SC` is `0` off `goodOutcomes`
  (`EHMeasuredUnarySemiClassical.lean:368-376`, a `dif`).  §2 proves the consequence: pointwise
  agreement forces the program's band distribution to vanish on every non-good outcome, and hence —
  for a trace-1 read — to put ALL its mass on the good set.  That is success with probability ONE.
  Shor's algorithm succeeds with probability ≈1/8; a real circuit can never satisfy it.

  ⇒ §3 replaces it with the GOOD-MASS obligation, which is what the floor actually needs:

      recMass ≤ ∑ x ∈ Good, progBandDist …

  This is strictly weaker (§3 proves pointwise ⟹ good-mass, and that the converse FAILS), it is
  satisfiable, and it is exactly the shape `RecycledDirectSuccess.interleavedRecycled_success_fromZero_direct`
  delivers — so it composes with the Route-B (no coherent-QFT) capstone the user's 2026-08-01
  directive selects.

  ⚠ SCOPE.  This repairs the seam's STATEMENT.  It does not discharge it: what the frozen program's
  record-band good mass actually equals is still open, and that is the real remaining work.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Shor.ProgramAdapters.BandMarginal
import FormalRV.Shor.ProgramAdapters.Semantics.Core.CircProgramSeam
import FormalRV.Shor.Program.GE2021Paper
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021RecordBandSeam

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Shor.ProgramAdapters.BandMarginal (partialMeasDensityAt)
open FormalRV.Shor.Program.GateLang (GExpr)

set_option autoImplicit false

noncomputable section

/-! ## §1. THE BAND-AWARE OUTCOME DISTRIBUTION -/

/-- **The program's outcome distribution, read off the band `[lo, lo+k)`.**

The `lo` that `progOutcomeDist` hard-codes to `0`.  Taking a lowered channel `c` rather than
`toBaseCom!` keeps the `.getD Com.cskip` trap out of the statement entirely. -/
def progBandDist {D : Nat} (c : BaseCom D) (lo k : Nat) (hfit : lo + k ≤ D)
    (rho : DensityMat D) : Fin (2 ^ k) → ℝ :=
  fun x => partialMeasDensityAt D lo k hfit x (c_eval c rho)

/-! ## §2. ★★★★★ DEFECT 2, PROVED — THE POINTWISE SEAM DEMANDS CERTAIN SUCCESS -/

/-- A reference distribution that vanishes off `Good` forces its pointwise partner to vanish there
    too.  `P_meas_SC` is exactly such a reference (`dif_neg` on `goodOutcomes`). -/
theorem pointwise_forces_zero_off_good {ι : Type*} (Q Pref : ι → ℝ) (Good : ι → Prop)
    (hPref : ∀ x, ¬ Good x → Pref x = 0) (h : ∀ x, Q x = Pref x) :
    ∀ x, ¬ Good x → Q x = 0 :=
  fun x hx => (h x).trans (hPref x hx)

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RecordBandSeam.pointwise_forces_zero_off_good

/-- …and a distribution that vanishes off `Good` puts ALL of its mass on `Good`. -/
theorem full_mass_on_good_of_zero_off {k : Nat} (Q : Fin (2 ^ k) → ℝ)
    (Good : Finset (Fin (2 ^ k))) (hzero : ∀ x, x ∉ Good → Q x = 0) :
    ∑ x ∈ Good, Q x = ∑ x : Fin (2 ^ k), Q x := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ Good) (fun x _ hx => hzero x hx)]

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RecordBandSeam.full_mass_on_good_of_zero_off

/-- **★★★★★ DEFECT 2, IN ONE STATEMENT.**

If the program's band distribution agrees POINTWISE with a reference that vanishes off `Good`, then
the program's good-outcome mass is its TOTAL mass — i.e. the seam asserts the algorithm succeeds
with certainty.

⇒ Instantiated at `Pref := P_meas_SC` (which is `0` off `goodOutcomes`) and any trace-1 read, the
obligation is unsatisfiable for a circuit whose true success probability is ≈1/8.  This is a defect
in the OBLIGATION, not in the program. -/
theorem pointwise_seam_demands_certain_success {k : Nat} (Q Pref : Fin (2 ^ k) → ℝ)
    (Good : Finset (Fin (2 ^ k)))
    (hPref : ∀ x, x ∉ Good → Pref x = 0) (h : ∀ x, Q x = Pref x) :
    ∑ x ∈ Good, Q x = ∑ x : Fin (2 ^ k), Q x :=
  full_mass_on_good_of_zero_off Q Good
    (pointwise_forces_zero_off_good Q Pref (fun x => x ∈ Good) hPref h)

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RecordBandSeam.pointwise_seam_demands_certain_success

/-- ⚠ **AND THAT IS GENUINELY IMPOSSIBLE FOR SHOR.**  If the read is a probability distribution
    (total mass `1`) then the pointwise seam forces good mass `= 1`, contradicting any strictly
    smaller success bound — in particular the paper's `1/8`. -/
theorem pointwise_seam_contradicts_a_sub_unit_bound {k : Nat} (Q Pref : Fin (2 ^ k) → ℝ)
    (Good : Finset (Fin (2 ^ k))) (hPref : ∀ x, x ∉ Good → Pref x = 0) (h : ∀ x, Q x = Pref x)
    (htot : ∑ x : Fin (2 ^ k), Q x = 1) (p : ℝ) (hp : p < 1)
    (hbound : ∑ x ∈ Good, Q x ≤ p) : False := by
  rw [pointwise_seam_demands_certain_success Q Pref Good hPref h, htot] at hbound
  linarith

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021RecordBandSeam.pointwise_seam_contradicts_a_sub_unit_bound

/-! ## §3. ★★★★★ THE REPAIRED OBLIGATION — GOOD MASS, NOT POINTWISE -/

/-- **The Route-B seam.**  The program's good-outcome mass on the RECORD band is at least `recMass`
    — the quantity `interleavedRecycled_success_fromZero_direct` bounds below by `1/8 − ε`. -/
def RecordBandGoodMass {D : Nat} (c : BaseCom D) (lo k : Nat) (hfit : lo + k ≤ D)
    (rho : DensityMat D) (Good : Finset (Fin (2 ^ k))) (recMass : ℝ) : Prop :=
  recMass ≤ ∑ x ∈ Good, progBandDist c lo k hfit rho x

/-- **★★★★★ THE TRANSPORT.**  Route-B floor + repaired seam ⟹ the FROZEN PROGRAM's own
    record-band success bound.  No coherent QFT anywhere in the statement. -/
theorem program_success_of_recordBandGoodMass {D : Nat} (c : BaseCom D) (lo k : Nat)
    (hfit : lo + k ≤ D) (rho : DensityMat D) (Good : Finset (Fin (2 ^ k)))
    (recMass floor : ℝ)
    (hseam : RecordBandGoodMass c lo k hfit rho Good recMass)
    (hfloor : floor ≤ recMass) :
    floor ≤ ∑ x ∈ Good, progBandDist c lo k hfit rho x :=
  le_trans hfloor hseam

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021RecordBandSeam.program_success_of_recordBandGoodMass

/-- The repaired obligation is genuinely WEAKER: pointwise agreement implies it. -/
theorem recordBandGoodMass_of_pointwise {D : Nat} (c : BaseCom D) (lo k : Nat)
    (hfit : lo + k ≤ D) (rho : DensityMat D) (Good : Finset (Fin (2 ^ k)))
    (Pref : Fin (2 ^ k) → ℝ) (h : ∀ x, progBandDist c lo k hfit rho x = Pref x) :
    RecordBandGoodMass c lo k hfit rho Good (∑ x ∈ Good, Pref x) := by
  show ∑ x ∈ Good, Pref x ≤ ∑ x ∈ Good, progBandDist c lo k hfit rho x
  exact le_of_eq (Finset.sum_congr rfl (fun x _ => (h x).symm))

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021RecordBandSeam.recordBandGoodMass_of_pointwise

/-- ★★★ **…and STRICTLY weaker — the converse FAILS.**  A distribution can meet the good-mass bound
    while putting mass OUTSIDE `Good`, which the pointwise seam forbids.  Witness: two outcomes,
    `Good = {0}`, mass split `1/2`–`1/2`, reference `Pref = 0` off `Good`.

    ⇒ The repair is not cosmetic: it admits exactly the circuits the pointwise version excluded. -/
theorem goodMass_does_not_imply_pointwise :
    ∃ (Q Pref : Fin 2 → ℝ) (Good : Finset (Fin 2)),
      (∀ x, x ∉ Good → Pref x = 0)
        ∧ (∑ x ∈ Good, Pref x ≤ ∑ x ∈ Good, Q x)
        ∧ ¬ (∀ x, Q x = Pref x) := by
  refine ⟨fun _ => (1 / 2 : ℝ), fun x => if x = 0 then (1 / 2 : ℝ) else 0, {0}, ?_, ?_, ?_⟩
  · intro x hx
    have : x ≠ 0 := by simpa using hx
    simp [this]
  · simp
  · intro h
    have h1 := h 1
    norm_num at h1

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021RecordBandSeam.goodMass_does_not_imply_pointwise

/-! ## §4. ★★★★★ THE BAND, PINNED AGAINST THE FROZEN ENVIRONMENT

`lo` is a parameter above.  §4 says what it must be for the frozen program, by `rfl` against
`GE2021Paper.fullEnvG` — so a future edit to the environment breaks the build rather than silently
re-aiming the seam. -/

/-- The frozen program's exponent-record band base, read off `fullEnvG`. -/
def ge2021RecordBandLo : Nat :=
  (GExpr.var "recBase").eval FormalRV.Shor.Program.GE2021Paper.fullEnvG []

/-- The frozen program's exponent-record band width, read off `fullEnvG`. -/
def ge2021RecordBandWidth : Nat :=
  (GExpr.var "nExp").eval FormalRV.Shor.Program.GE2021Paper.fullEnvG []

/-- **The record band is `[500, 506)`** — by `rfl` against the frozen environment. -/
theorem ge2021_record_band_values :
    ge2021RecordBandLo = 500 ∧ ge2021RecordBandWidth = 6 := ⟨rfl, rfl⟩

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RecordBandSeam.ge2021_record_band_values

/-- **★★★★★ DEFECT 1, IN ONE STATEMENT.**  The record band is NOT the band `progOutcomeDist` reads.

`progOutcomeDist` reads `[0, kctrl)`; the frozen program's records are at `recBase = 500`, and the
band at `0` is `pBase = 0`, the PRODUCT register.  So the two bands are disjoint in their base, and
any seam stated with `progOutcomeDist` is aimed at the wrong wires. -/
theorem ge2021_record_band_is_not_the_progOutcomeDist_band :
    ge2021RecordBandLo ≠ (GExpr.var "pBase").eval FormalRV.Shor.Program.GE2021Paper.fullEnvG [] := by
  show (500 : Nat) ≠ 0
  omega

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021RecordBandSeam.ge2021_record_band_is_not_the_progOutcomeDist_band

end

end FormalRV.Shor.ProgramAdapters.GE2021RecordBandSeam
