/-
  FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.DimensionMatchedWitness
  ═══════════════════════════════════════════════════════════════════════════
  ★★★★★ **THE CAPSTONE'S PREMISE CLASS IS DIMENSIONALLY COHERENT — at a concrete tuple.**

  ## The claim this refutes

  A survey concluded that `RecycledHperReduction.controlMass_eq_fibreMass_of_diagAgrees` — and hence
  `RouteBCapstone.hper_body_of_diagAgrees` — "can NEVER be instantiated to yield the capstone's
  `hper`", on the grounds that the flat reduction lives at `(a + b) + t` while the recycled object
  lives at `eBase + wEmax + nWin·wEmax`, leaving a residual gap of exactly `wEmax`.

  That is FALSE.  Matching `a + b = kctrl S wEmax` and `t = eBase` requires

      kctrl S wEmax  =  wEmax + nWin · wEmax  =  (nWin + 1) · wEmax

  and `nWin` is a FREE parameter of the capstone, so the equation is solvable whenever `wEmax`
  divides `kctrl`.  §1 shows why that is easy: **`kctrl` does not depend on `wEmax` at all** — the
  true window schedule keeps each exponent register at exactly its bit-width, so
  `kctrl S wEmax = (S.ℓ + S.m) + S.ℓ`.  At `witnessS` that is `12`, and `wEmax ∈ {2,3,4,6,12}` all
  divide it.

  ## §2 — ALL FOUR CONSTRAINTS AT ONE TUPLE

  At `(wEmax, wMmax, cm, rest, nWin) = (4, 106, 40, 24, 2)` and `S := witnessS`:

  | constraint | value | holds |
  |---|---|---|
  | `EHNoWrap S` | `hnw_witness` | ✓ |
  | `hbits : eBaseDefaultVMul wEmax wMmax (cm+rest) = S.bits` | `414 = 414` | ✓ |
  | DIMENSION `interleavedDimFF = kctrl + eBase` | `426 = 12 + 414` | ✓ |
  | `ehWindowError < 1/8` | `W = 4`, `M = 1`, `2048·16 < 2^40` | ✓ |

  ⇒ The four premises are JOINTLY satisfiable, at one `EHWeldSetting` and one parameter tuple.  That
  is strictly more than `WindowErrorBound.witnessS_meets_the_premises`, which met three of them at
  `wEmax = 9` — a width that does NOT divide `12` and therefore could not match the dimension.

  ## §3 — ⚠ AND IT DOES NOT RESCUE THE OBSERVABLE

  The band defect is INDEPENDENT of dimensional coherence and still fires at exactly this tuple:
  `kctrl = 12 ≤ 418 = recBaseFF`, so `hper`'s read band still contains no record wire.  Dimensional
  matching makes the reduction lemma TYPE-COMPATIBLE; it does not make it aimed at the right wires.
  Stated as a theorem so §2 is not over-read.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.BandDefectAtWitness
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.DimensionMatchedWitness

open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting EHNoWrap)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW widthsOf numWindows prefixW_widthsOf)
open FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved
  (eBase wexpW recBaseFF interleavedDimFF)
open FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedTier4 (kctrl)
open FormalRV.Audit.GidneyEkera2021.RecycledDirectSuccess (ehWindowError)
open FormalRV.Audit.GidneyEkera2021.EHResourcePhysNonvacuous (witnessS hnw_witness)
open FormalRV.Audit.GidneyEkera2021.WindowErrorBound (ehWindowError_lt_eighth)

set_option autoImplicit false

/-! ## §1. ★★★★★ `kctrl` DOES NOT DEPEND ON THE WINDOW WIDTH -/

/-- **★★★★★ `kctrl S wEmax = (S.ℓ + S.m) + S.ℓ`, at every positive `wEmax`.**

`prefixW_widthsOf` says the true window schedule keeps a register at EXACTLY its bit-width — no
padding, no dummy window — so the control width is the sum of the two exponent register widths and
the window width cancels out entirely.

⇒ This is what makes the dimension equation `kctrl = (nWin + 1)·wEmax` easy to solve: the left side
is a constant of `S`, and both `wEmax` and `nWin` are free. -/
theorem kctrl_eq_widths (S : EHWeldSetting) (wEmax : Nat) (hw : 0 < wEmax) :
    kctrl S wEmax = (S.ℓ + S.m) + S.ℓ := by
  show prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)
      + prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax) = (S.ℓ + S.m) + S.ℓ
  rw [prefixW_widthsOf (S.ℓ + S.m) wEmax hw, prefixW_widthsOf S.ℓ wEmax hw]

#verify_clean FormalRV.Audit.GidneyEkera2021.DimensionMatchedWitness.kctrl_eq_widths

/-- ⚠★★★★ **AND IT IS THE SAME AT TWO DIFFERENT WIDTHS** — `12` at both `wEmax = 9` and `wEmax = 4`.

    So the choice of `wEmax` is free to be made divide `kctrl`, which is exactly what §2 exploits.
    Attributable: it is a statement about `kctrl`, not about `prefixW` in the abstract. -/
theorem kctrl_witnessS_is_width_independent :
    kctrl witnessS 9 = 12 ∧ kctrl witnessS 4 = 12 := by
  refine ⟨FormalRV.Audit.GidneyEkera2021.BandDefectAtWitness.kctrl_witnessS, ?_⟩
  rw [kctrl_eq_widths witnessS 4 (by norm_num)]
  rfl

#verify_clean
  FormalRV.Audit.GidneyEkera2021.DimensionMatchedWitness.kctrl_witnessS_is_width_independent

/-! ## §2. ★★★★★★ THE MATCHED TUPLE -/

/-- **`hbits` at the matched tuple** — `eBaseDefaultVMul 4 106 64 = 414 = witnessS.bits`. -/
theorem matched_hbits :
    FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset.eBaseDefaultVMul 4 106 (40 + 24)
      = witnessS.bits := by rfl

#verify_clean FormalRV.Audit.GidneyEkera2021.DimensionMatchedWitness.matched_hbits

/-- **★★★★★★ THE DIMENSION MATCHES EXACTLY: `interleavedDimFF = kctrl + eBase`.**

`426 = 12 + 414`.  This is the equation the survey declared unsolvable; `nWin = 2` and `wEmax = 4`
solve it, because `(nWin + 1)·wEmax = 3·4 = 12 = kctrl`.

⇒ `RecycledHperReduction.controlMass_eq_fibreMass_of_diagAgrees`, which lives at `(a + b) + t`, is
TYPE-COMPATIBLE with the recycled object here at `a + b = kctrl`, `t = eBase`. -/
theorem matched_dimension :
    interleavedDimFF 4 106 40 24 2 = kctrl witnessS 4 + eBase 4 106 40 24 := by
  rw [kctrl_witnessS_is_width_independent.2]
  rfl

#verify_clean FormalRV.Audit.GidneyEkera2021.DimensionMatchedWitness.matched_dimension

/-- **The windowing error clears `1/8` at the matched tuple** — `W = 4`, `M = 1`, `2048·1·16 < 2^40`. -/
theorem matched_windowError : ehWindowError witnessS 4 106 40 24 < 1 / 8 := by
  refine ehWindowError_lt_eighth witnessS 4 106 40 24 4 1 ?_ ?_ (by norm_num) (by norm_num)
  · show numWindows 3 4 + numWindows (3 + 6) 4 = 4
    norm_num [numWindows]
  · norm_num [FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow.mulNumWin, numWindows]

#verify_clean FormalRV.Audit.GidneyEkera2021.DimensionMatchedWitness.matched_windowError

/-- **★★★★★★ ALL FOUR PREMISES, AT ONE SETTING AND ONE TUPLE.**

`EHNoWrap witnessS`, the window-schedule condition, the DIMENSION match, and a strictly positive
`1/8 − ehWindowError` floor — jointly.

⇒ The capstone's premise class is dimensionally coherent.  It is not blocked by a type mismatch. -/
theorem matched_tuple_meets_four_premises :
    EHNoWrap witnessS
    ∧ FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset.eBaseDefaultVMul 4 106 (40 + 24) = witnessS.bits
    ∧ interleavedDimFF 4 106 40 24 2 = kctrl witnessS 4 + eBase 4 106 40 24
    ∧ 0 < (1 / 8 : ℝ) - ehWindowError witnessS 4 106 40 24 := by
  refine ⟨hnw_witness, matched_hbits, matched_dimension, ?_⟩
  have := matched_windowError
  linarith

#verify_clean
  FormalRV.Audit.GidneyEkera2021.DimensionMatchedWitness.matched_tuple_meets_four_premises

/-! ## §3. ⚠ THE BAND DEFECT SURVIVES THE MATCH -/

/-- ⚠★★★★★★ **DIMENSIONAL COHERENCE DOES NOT FIX THE OBSERVABLE.**

At the very same tuple, `kctrl witnessS 4 = 12 ≤ 418 = recBaseFF 4 106 40 24`, so
`RecycledBandDefect.read_band_contains_no_record_wire` still fires: `hper`'s read band contains no
exponent-record wire.

⇒ §2 removes a TYPE obstruction, not the WIRE obstruction.  The band repair
(`RecordBandReduction`) remains mandatory. -/
theorem band_defect_survives_the_match (j i : Nat) :
    kctrl witnessS 4 ≤ recBaseFF 4 106 40 24
    ∧ ¬ (FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved.recWireFF 4 106 40 24 j i
        < kctrl witnessS 4) := by
  have hle : kctrl witnessS 4 ≤ recBaseFF 4 106 40 24 := by
    rw [kctrl_witnessS_is_width_independent.2]
    show (12 : Nat) ≤ 418
    norm_num
  exact ⟨hle, FormalRV.Audit.GidneyEkera2021.RecycledBandDefect.read_band_contains_no_record_wire
    4 106 40 24 (kctrl witnessS 4) j i hle⟩

#verify_clean
  FormalRV.Audit.GidneyEkera2021.DimensionMatchedWitness.band_defect_survives_the_match

/-- ⚠★★★ **AND THE MATCH IS NOT AUTOMATIC** — at `wEmax = 9` (the tuple
    `WindowErrorBound.witnessS_meets_the_premises` uses) no `nWin` solves `(nWin+1)·9 = 12`, so the
    dimension does NOT match there.

    ⇒ §2's tuple is specifically chosen; the coherence is a fact about that choice, not about the
    definitions. -/
theorem the_match_requires_the_right_width :
    ∀ nWin : Nat, (nWin + 1) * 9 ≠ kctrl witnessS 9 := by
  intro nWin
  rw [kctrl_witnessS_is_width_independent.1]
  omega

#verify_clean
  FormalRV.Audit.GidneyEkera2021.DimensionMatchedWitness.the_match_requires_the_right_width

end FormalRV.Audit.GidneyEkera2021.DimensionMatchedWitness
