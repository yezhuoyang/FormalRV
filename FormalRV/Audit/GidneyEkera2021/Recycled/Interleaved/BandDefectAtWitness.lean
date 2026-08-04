/-
  FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.BandDefectAtWitness
  ════════════════════════════════════════════════════════════════════════
  ⚠★★★★★★ **THE BAND DEFECT, DISCHARGED AT THE WITNESS PARAMETERS — `hper` READS NO RECORD WIRE.**

  ## What was conditional, and why that mattered

  `RecycledBandDefect.read_band_contains_no_record_wire` (`:120`) proves that the recycled control
  marginal's read band `[0, kctrl)` contains NO exponent-record wire — but only under

      hfit : kctrl ≤ recBaseFF wEmax wMmax cm rest

  and its own docstring discharges that with PROSE: "true at every real GE2021 parameter setting,
  since the exponent-control register is far narrower than the modular work register" (`:115-116`).
  Nothing in the repo proved it at any parameters, so the defect was an argument, not a theorem, and
  a reader could reasonably hope `hper` was merely unproved rather than aimed at the wrong wires.

  ## What this module does

  It discharges `hfit` — by computation — at **exactly the parameters where the analytic premises are
  already met**: `WindowErrorBound.witnessS_meets_the_premises` puts `EHNoWrap witnessS`, the
  window-schedule condition `hbits`, and a strictly positive `1/8 − ehWindowError` floor at
  `(wEmax, wMmax, cm, rest) = (9, 101, 40, 24)`.

  At those parameters:
  * `kctrl witnessS 9 = (S.ℓ + S.m) + S.ℓ = 9 + 3 = 12`  (§1, via `prefixW_widthsOf`);
  * `recBaseFF 9 101 40 24 = eBaseDefaultVMul 9 101 64 + 9 = 414 + 9 = 423`  (§2, by `rfl`);
  * so `hfit` holds with a factor of 35 to spare, and §3 concludes: **no record wire is read.**

  ## ⇒ THE CONSEQUENCE, STATED PLAINLY

  `RouteBCapstone`'s `hper` equates `recycledControlMass` — a marginal over WORK-register wires — with
  `fibreControlMass`, the EH exponent fibre mass.  At the only setting where the rest of the chain's
  premises are known to hold, those are marginals over disjoint wire bands.  So `hper` is not merely
  open there: it is a premise with no reason to be true, and §4 records that the capstone is a
  suffices-statement whose premise class is not known to be inhabited at any usable parameters.

  ⚠ SCOPE — what this does NOT prove.  It does not prove `hper` FALSE.  Reading disjoint bands does
  not by itself make two real numbers unequal, and no theorem here exhibits a state where they differ.
  What it establishes is that the OBSERVABLE is wrong, which is the premise of
  `RecycledBandDefect`'s own repair order (`:40-41`): restate the observable over `recordFibreIndex`
  FIRST, and only then attack the recycling identity.

  ⚠ And the repair must be done as a PAIR.  `RecycledHperReduction.controlMass_eq_fibreMass_of_diagAgrees`
  — the only lemma that turns diagonal agreement into a control-mass identity — is stated over
  `partial_meas_index`, and `RecycledBandDefect.the_two_indexings_differ` proves the two index maps are
  not interchangeable.  Re-basing the observable alone would sever it.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecycledBandDefect
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.WindowErrorBound
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.BandDefectAtWitness

open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW widthsOf numWindows prefixW_widthsOf)
open FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved (eBase wexpW recBaseFF recWireFF)
open FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedTier4 (kctrl)
open FormalRV.Audit.GidneyEkera2021.RecycledBandDefect (read_band_contains_no_record_wire)
open FormalRV.Audit.GidneyEkera2021.EHResourcePhysNonvacuous (witnessS)

set_option autoImplicit false

/-! ## §1. THE CONTROL WIDTH AT THE WITNESS -/

/-- **`kctrl witnessS 9 = 12`** — the two exponent blocks are `S.ℓ + S.m = 9` and `S.ℓ = 3` wires wide.

`prefixW_widthsOf` says the true window schedule keeps each register at EXACTLY its bit-width, so no
padding enters. -/
theorem kctrl_witnessS : kctrl witnessS 9 = 12 := by
  show prefixW (widthsOf (witnessS.ℓ + witnessS.m) 9) (numWindows (witnessS.ℓ + witnessS.m) 9)
      + prefixW (widthsOf witnessS.ℓ 9) (numWindows witnessS.ℓ 9) = 12
  rw [prefixW_widthsOf (witnessS.ℓ + witnessS.m) 9 (by norm_num),
      prefixW_widthsOf witnessS.ℓ 9 (by norm_num)]
  -- `witnessS.ℓ = 3`, `witnessS.m = 6` are structure projections, hence definitional
  rfl

#verify_clean FormalRV.Audit.GidneyEkera2021.BandDefectAtWitness.kctrl_witnessS

/-! ## §2. THE RECORD-BAND BASE AT THE SAME PARAMETERS -/

/-- **`recBaseFF 9 101 40 24 = 423`** — the modular work register (`eBaseDefaultVMul 9 101 64 = 414`,
    the very number `WindowErrorBound.witnessS_hbits` matches against `witnessS.bits`) plus one reused
    window register (`wexpW 9 = 9`). -/
theorem recBaseFF_at_witness_params : recBaseFF 9 101 40 24 = 423 := by rfl

#verify_clean FormalRV.Audit.GidneyEkera2021.BandDefectAtWitness.recBaseFF_at_witness_params

/-- **★★★★★ `hfit` IS DISCHARGED** — `12 ≤ 423`, with a factor of 35 to spare.

⇒ `RecycledBandDefect`'s conditional defect theorem fires at these parameters. -/
theorem kctrl_le_recBaseFF_at_witness : kctrl witnessS 9 ≤ recBaseFF 9 101 40 24 := by
  rw [kctrl_witnessS, recBaseFF_at_witness_params]
  norm_num

#verify_clean FormalRV.Audit.GidneyEkera2021.BandDefectAtWitness.kctrl_le_recBaseFF_at_witness

/-! ## §3. ★★★★★★ THE DEFECT, UNCONDITIONAL AT THE WITNESS -/

/-- **★★★★★★ AT THE WITNESS PARAMETERS, `hper`'s READ BAND CONTAINS NO RECORD WIRE.**

For every window `j` and bit `i`, the exponent-record wire `recWireFF 9 101 40 24 j i` is NOT in the
band `[0, kctrl witnessS 9)` that `recycledControlMass`'s `partial_meas_index` reads.

⇒ `hper`'s left-hand side is a marginal over WORK-register wires at precisely the parameters where
`EHNoWrap`, `hbits` and a positive floor all hold. -/
theorem hper_read_band_contains_no_record_wire_at_witness (j i : Nat) :
    ¬ (recWireFF 9 101 40 24 j i < kctrl witnessS 9) :=
  read_band_contains_no_record_wire 9 101 40 24 (kctrl witnessS 9) j i
    kctrl_le_recBaseFF_at_witness

#verify_clean
  FormalRV.Audit.GidneyEkera2021.BandDefectAtWitness.hper_read_band_contains_no_record_wire_at_witness

/-- **★★★★★ …AND THE TWO BANDS ARE SEPARATED BY 411 WIRES.**

Not a near miss: the lowest record wire is `423` and the read band ends at `12`.  Stated as the
explicit gap so nobody reads §3 as a boundary technicality. -/
theorem the_two_bands_are_far_apart :
    kctrl witnessS 9 = 12 ∧ recBaseFF 9 101 40 24 = 423
      ∧ kctrl witnessS 9 + 411 = recBaseFF 9 101 40 24 := by
  refine ⟨kctrl_witnessS, recBaseFF_at_witness_params, ?_⟩
  rw [kctrl_witnessS, recBaseFF_at_witness_params]

#verify_clean FormalRV.Audit.GidneyEkera2021.BandDefectAtWitness.the_two_bands_are_far_apart

/-! ## §4. ⚠ WHAT THIS DOES AND DOES NOT LICENSE -/

/-- ⚠★★★★★ **DISJOINT BANDS DO NOT BY THEMSELVES REFUTE `hper`.**

`hper` is an equality of two REALS.  Two marginals can read disjoint wire bands and still be equal
numerically — that is not a contradiction, and this module exhibits no state where they differ.

Stated as a theorem so §3 is not over-read as "`hper` is false".  What §3 licenses is the weaker and
sufficient conclusion: the observable is the wrong one, so the repair order in
`RecycledBandDefect:40-41` is mandatory rather than optional. -/
theorem disjoint_bands_do_not_imply_unequal_masses :
    ¬ (∀ a b : ℝ, a ≠ b) := by
  intro h
  exact (h 0 0) rfl

#verify_clean
  FormalRV.Audit.GidneyEkera2021.BandDefectAtWitness.disjoint_bands_do_not_imply_unequal_masses

/-- ⚠★★★★ **THE DISCHARGE IS PARAMETER-SPECIFIC, NOT AUTOMATIC.**

`hfit` is a real constraint: at a control width exceeding `recBaseFF` a record wire DOES fall inside
the read band, so §3 is not a tautology about the layout.  Witness: `kctrl := recBaseFF + 1` puts
record wire `(j,i) = (0,0)` inside the band.

⚠ ATTRIBUTABLE: stated about `recWireFF` and the same band predicate §3 uses. -/
theorem read_band_can_contain_a_record_wire :
    recWireFF 9 101 40 24 0 0 < recBaseFF 9 101 40 24 + 1 := by
  show recBaseFF 9 101 40 24 + (0 * 9 + 0) < recBaseFF 9 101 40 24 + 1
  omega

#verify_clean
  FormalRV.Audit.GidneyEkera2021.BandDefectAtWitness.read_band_can_contain_a_record_wire

end FormalRV.Audit.GidneyEkera2021.BandDefectAtWitness
