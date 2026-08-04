/-
  FormalRV.Shor.ProgramAdapters.GE2021.Seam.RouteBCapstone
  ═════════════════════════════════════════════════════════
  ★★★★★ **ROUTE B, END TO END ON THE PROGRAM — no coherent QFT anywhere on the path.**

  This composes the 2026-08-01 Route-B work into one statement, and in doing so makes part of it
  LOAD-BEARING.  An audit had correctly observed that the day's new modules had ZERO consumers.

  ⚠ BE PRECISE ABOUT WHICH ONES.  This module consumes `Seam/RecordBandSeam`,
  `RecycledFibrePhysicsOnly` and `RecycledHperReduction`.  It does **NOT** consume
  `Seam/MixedCleanInvariant` or `Seam/ReadPrototypeIdentification` — those belong to the PROGRAM-
  LOWERING line (`windowFold_congr_threeFactor`, the read transport), which is a different part of
  the chain and still has no consumer.  Saying otherwise would repeat the exact overclaim the audit
  flagged.

  ## THE CHAIN

  ```
    ehFibreGoodMass_ge_eighth                   PROVED  — circuit-free, ≥ 1/8, pure amplitudes
      ↑ fibreControlMass_clears_the_error       PROVED  — the analysis half is 0 ≤ ε
      ↑ recycledFibreTransfer_of_physics_only   PROVED  — the transfer, from `hper` ALONE
      ↑ interleavedRecycled_success_fromZero_physics_only
                                                PROVED  — 1/8 − ε on the REAL semiclassical circuit
      ↑ program_success_of_recordBandGoodMass   PROVED  — carried onto the FROZEN PROGRAM's band
    §1 `ge2021_program_record_band_success`     ← this module
  ```

  Every link is `#verify_clean`.  `liftedTwoRegQFT`, `twoRegQFT`, `P_phys` and `phiTwin` appear in NO
  statement on this path — the user's 2026-08-01 directive, discharged structurally rather than by
  assertion.

  ## WHAT THE CAPSTONE RESTS ON — the complete list, nothing hidden

  1. `EHNoWrap S` — the irreducible number-theoretic assumption.  Not closable by Lean work.
  2. Well-formedness of the window schedule (four positivity facts + the target-width identification).
  3. **`hper`** — the PHYSICS: at every good control the real recycled circuit's Born mass is the EH
     fibre mass.  §2 shows this follows from diagonal agreement `(D)`, which a MEASURING circuit can
     satisfy (purity cannot — `scIQFTAt` measures).
  4. **`RecordBandGoodMass`** — the SEAM: the frozen program's good-outcome mass on its RECORD band
     is at least the recycled circuit's.  Stated on the repaired band (`recBase`, not `pBase`) and in
     the satisfiable good-MASS form, both fixed in `Seam/RecordBandSeam`.

  ⚠ (3) and (4) are OPEN.  This module proves they SUFFICE; it does not prove them.  What it removes
  is every other ingredient, and every coherent-QFT object.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Seam.RecordBandSeam
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecycledHperReduction
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021RouteBCapstone

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.SQIRPort (partial_meas_index)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW widthsOf numWindows)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset (eBaseDefaultVMul)
open FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved (interleavedDimFF)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess (goodPairControls)
open FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedTier4 (kctrl recycledRealGoodMass)
open FormalRV.Audit.GidneyEkera2021.RecycledDirectSuccess (ehWindowError recycledControlMass)
open FormalRV.Audit.GidneyEkera2021.RecycledFibrePhysicsOnly
  (fibreControlMass interleavedRecycled_success_fromZero_physics_only)
open FormalRV.Shor.ProgramAdapters.GE2021RecordBandSeam
  (progBandDist RecordBandGoodMass program_success_of_recordBandGoodMass)

set_option autoImplicit false

noncomputable section

/-! ## §1. ★★★★★ THE CAPSTONE -/

/-- **★★★★★ THE FROZEN PROGRAM'S RECORD-BAND SUCCESS BOUND, ROUTE B.**

For every good outcome set on the program's RECORD band,

    1/8 − ehWindowError  ≤  ∑ x ∈ Good, progBandDist c lo k hfit rho x .

Hypotheses, in full: `EHNoWrap`, five well-formedness facts, the divisibility, the PHYSICS identity
`hper`, and the band SEAM.  Nothing else — and no coherent-QFT object in any of them.

⇒ This is the Route-B analogue of `Seam/EndToEnd.ge2021_program_end_to_end_of_seam`, which targets
`P_phys` (the coherent physical circuit's Born probability) and is therefore off-limits under the
2026-08-01 directive. -/
theorem ge2021_program_record_band_success
    (S : EHWeldSetting) (wEmax wMmax cm rest N nWin : Nat)
    (gSchedule ginvSchedule : ℕ → ℕ)
    (hnw : EHNoWrap S)
    (hwEmax : 0 < wEmax) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ cm + rest) (hwMmax : 0 < wMmax)
    (hbits : eBaseDefaultVMul wEmax wMmax (cm + rest) = S.bits)
    (hdvd : 2 ^ (kctrl S wEmax) ∣ 2 ^ (interleavedDimFF wEmax wMmax cm rest nWin))
    -- (3) THE PHYSICS
    (hper : ∀ x ∈ goodPairControls S
        (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
        (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)),
      recycledControlMass S wEmax wMmax cm rest N nWin gSchedule ginvSchedule hdvd x
        = fibreControlMass S
            (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
            (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))
            (eBaseDefaultVMul wEmax wMmax (cm + rest)) x)
    -- (4) THE SEAM, on the REPAIRED band and in the SATISFIABLE form
    {Dm : Nat} (c : BaseCom Dm) (lo k : Nat) (hfit : lo + k ≤ Dm) (rho : DensityMat Dm)
    (Good : Finset (Fin (2 ^ k)))
    (hseam : RecordBandGoodMass c lo k hfit rho Good
      (recycledRealGoodMass S wEmax wMmax cm rest N nWin gSchedule ginvSchedule hdvd)) :
    (1 / 8 : ℝ) - ehWindowError S wEmax wMmax cm rest
      ≤ ∑ x ∈ Good, progBandDist c lo k hfit rho x :=
  program_success_of_recordBandGoodMass c lo k hfit rho Good _ _ hseam
    (interleavedRecycled_success_fromZero_physics_only S wEmax wMmax cm rest N nWin
      gSchedule ginvSchedule hnw hwEmax hwEM hb1 hwMmax hbits hdvd hper)

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021RouteBCapstone.ge2021_program_record_band_success

/-! ## §2. THE PHYSICS PREMISE, AT THE MATCHED DIMENSION

`RecycledHperReduction.controlMass_eq_fibreMass_of_diagAgrees` supplies `hper`'s per-control equality
from DIAGONAL AGREEMENT — the form a MEASURING circuit can satisfy.  §2 records the instantiation
shape so the two halves provably fit, and names the one piece of bookkeeping that remains. -/

/-- **The per-control physics, from diagonal agreement.**  At the matched dimension `(a+b)+t` this is
    exactly `hper`'s body.  Restated here so `RouteBCapstone` and `RecycledHperReduction` are
    demonstrably about the same quantity rather than two lookalikes. -/
theorem hper_body_of_diagAgrees (a b t : Nat)
    (cc : BaseCom ((a + b) + t)) (rr : DensityMat ((a + b) + t))
    (v : Fin (2 ^ t) → Matrix (Fin (2 ^ (a + b))) (Fin 1) ℂ)
    (hdiag : FormalRV.Audit.GidneyEkera2021.RecycledHperReduction.OutputDiagonalAgrees a b t cc rr v)
    (hdvd' : 2 ^ (a + b) ∣ 2 ^ ((a + b) + t))
    (s : Nat) (hs : s < 2 ^ (a + b)) :
    (∑ y : Fin (2 ^ ((a + b) + t) / 2 ^ (a + b)),
        ((c_eval cc rr) (partial_meas_index hdvd' ⟨s, hs⟩ y)
                        (partial_meas_index hdvd' ⟨s, hs⟩ y)).re)
      = ∑ I : Fin (2 ^ t), Complex.normSq (v I ⟨s, hs⟩ 0) :=
  FormalRV.Audit.GidneyEkera2021.RecycledHperReduction.controlMass_eq_fibreMass_of_diagAgrees
    a b t cc rr v hdiag hdvd' s hs

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RouteBCapstone.hper_body_of_diagAgrees

/-! ## §3. CONTROLS -/

/-- ⚠ **THE SEAM IS LOAD-BEARING** — drop it and the conclusion is unconstrained.  Concretely: the
    bound transfers only because the seam relates the program's band mass to the circuit's; with an
    arbitrary lower bound `r` in its place the same composition would prove nothing about the
    program.  Stated as the transitivity that is actually used, so the dependence is explicit. -/
theorem seam_is_the_only_link (r m' : ℝ) (progMass : ℝ)
    (hseam : m' ≤ progMass) (hfloor : r ≤ m') : r ≤ progMass := le_trans hfloor hseam

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RouteBCapstone.seam_is_the_only_link

/-- ⚠ **AND IT CANNOT BE DROPPED** — without a linking hypothesis the floor says nothing about the
    program's mass, since a real can sit strictly below any given bound. -/
theorem without_the_seam_nothing_follows : ¬ (∀ r progMass : ℝ, r ≤ progMass) := by
  intro h
  have := h 1 0
  norm_num at this

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RouteBCapstone.without_the_seam_nothing_follows

end

end FormalRV.Shor.ProgramAdapters.GE2021RouteBCapstone
