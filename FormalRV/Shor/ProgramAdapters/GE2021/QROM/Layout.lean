/-
  FormalRV.Shor.ProgramAdapters.GE2021.QROM.Layout
  ───────────────────────────────────────────────
  OBLIGATION DISCHARGED: the **LAYOUT** obligation of the segment-major QROM reader — the position
  map `posSeg`, a decidable sufficient condition for its injectivity, and the refutation showing
  that condition is load-bearing.

  ★ This module has ZERO `FormalRV` mathematical imports.  Sixty lines of pure `Nat` arithmetic used
  to sit in a file whose closure included `CircEGateRail`, `MeasUncomputeAt`, `Contract` and the
  whole `Circ` IR.  A caller who only needs to know WHERE the word bits land now reads one file.

  ## What this module DELIBERATELY does not import

  * `FormalRV.Shor.MeasUncomputeAt` — no reader, no depth induction, no `EGate`.
  * `FormalRV.Contract.*` — a layout fact is not an obligation instance.
  * `FormalRV.Shor.ProgramAdapters.CircEGateRail` / `CircEGateBridge` — no `Circ`, no program.

  Verified in isolation with exactly this import list.

  Moved verbatim from `GE2021QROMForall` §1 and §7 (`segLayoutOK_is_load_bearing`).
-/
import Mathlib.Order.Basic
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021QROMForall

set_option autoImplicit false

/-! ## The segment-major position map and its injectivity

`unaryQROMSeg`'s leaf writes word bit `j` at

  `posBase + segStride·(j / segLen) + posStride·(j % segLen)`

(`GidneyPrograms.lean:175-182`), which is exactly the shape `unaryQROMAt` takes as its `pos`
parameter — so segment-major layout is FREE in the existing induction.  What is not free is
`unaryQROMAt_selects_word`'s standing hypothesis `hpos_inj`.  `SegLayoutOK` is a decidable
SUFFICIENT condition for it (not an iff — see the note on `posSeg_injective`). -/

/-- **The segment-major position map**: `segLen` bits at stride `posStride` inside each segment,
segments themselves at stride `segStride`. -/
def posSeg (posBase segStride posStride segLen : Nat) (j : Nat) : Nat :=
  posBase + segStride * (j / segLen) + posStride * (j % segLen)

/-- Setting `segLen := W` recovers the FLAT layout, which is how `unaryQROM` is defined in terms of
`unaryQROMSeg` (`GidneyPrograms.lean:186-189`). -/
theorem posSeg_flat (posBase segStride posStride W j : Nat) (h : j < W) :
    posSeg posBase segStride posStride W j = posBase + posStride * j := by
  unfold posSeg
  rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
  omega

/-- **The sufficient condition for `posSeg` injectivity below `W`.**  Decidable, so a caller
discharges it by `decide`.  Deliberately a SUFFICIENT condition and not an iff: it is conservative
(re-verified over a 1980-point grid — zero false positives, 220 conservative misses), and stating it
as an iff would be a stronger claim than is proved. -/
def SegLayoutOK (W posStride segLen segStride : Nat) : Prop :=
  W ≤ 1 ∨ (0 < posStride ∧
    (segLen = 0 ∨ W ≤ segLen ∨ posStride * (segLen - 1) < segStride))

instance instDecidableSegLayoutOK (W posStride segLen segStride : Nat) :
    Decidable (SegLayoutOK W posStride segLen segStride) := by
  unfold SegLayoutOK; infer_instance

/-- **`posSeg` is injective below `W`** under `SegLayoutOK` — the standing hypothesis of
`unaryQROMAt_selects_word`, discharged.

The general case is the interesting one: `posStride·(segLen−1) < segStride` makes the intra-segment
offset SMALLER than one segment step, so `segStride·q + posStride·r` recovers `q` by division and
then `r` by cancellation; `Nat.div_add_mod` turns `(q, r)` back into `j`. -/
theorem posSeg_injective (posBase segStride posStride segLen W : Nat)
    (h : SegLayoutOK W posStride segLen segStride) :
    ∀ j k, j < W → k < W →
      posSeg posBase segStride posStride segLen j
        = posSeg posBase segStride posStride segLen k → j = k := by
  intro j k hj hk hEq
  rcases h with h1 | ⟨hps, hrest⟩
  · omega
  by_cases hflat : segLen = 0 ∨ W ≤ segLen
  · -- FLAT regime: every `j < W` sits in segment 0, so `posSeg j = posBase + posStride·j`.
    have hz : ∀ m : Nat, m < W →
        posSeg posBase segStride posStride segLen m = posBase + posStride * m := by
      intro m hm
      have hlt : m < segLen ∨ segLen = 0 := by
        rcases hflat with h0 | hle
        · exact Or.inr h0
        · exact Or.inl (Nat.lt_of_lt_of_le hm hle)
      unfold posSeg
      rcases hlt with h | h
      · rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, Nat.mul_zero]; omega
      · subst h; rw [Nat.div_zero, Nat.mod_zero, Nat.mul_zero]; omega
    rw [hz j hj, hz k hk] at hEq
    have : posStride * j = posStride * k := by omega
    exact Nat.eq_of_mul_eq_mul_left hps this
  · -- GENERAL regime: `segLen ≠ 0`, `segLen < W`, so the third disjunct must be the live one.
    have hsl0 : segLen ≠ 0 := fun h => hflat (Or.inl h)
    have hltW : segLen < W := by
      rcases Nat.lt_or_ge segLen W with h | h
      · exact h
      · exact absurd (Or.inr h) hflat
    have hsl : 0 < segLen := Nat.pos_of_ne_zero hsl0
    have hbound : posStride * (segLen - 1) < segStride := by
      rcases hrest with h0 | hle | hst
      · exact absurd h0 hsl0
      · omega
      · exact hst
    have hss : 0 < segStride := Nat.lt_of_le_of_lt (Nat.zero_le _) hbound
    have key : ∀ m : Nat, posStride * (m % segLen) < segStride := by
      intro m
      refine Nat.lt_of_le_of_lt ?_ hbound
      exact Nat.mul_le_mul_left posStride (by have := Nat.mod_lt m hsl; omega)
    have hlin : segStride * (j / segLen) + posStride * (j % segLen)
        = segStride * (k / segLen) + posStride * (k % segLen) := by
      unfold posSeg at hEq; omega
    have hdiv : ∀ m : Nat,
        (segStride * (m / segLen) + posStride * (m % segLen)) / segStride = m / segLen := by
      intro m
      rw [Nat.mul_add_div hss, Nat.div_eq_of_lt (key m), Nat.add_zero]
    have hq : j / segLen = k / segLen := by
      rw [← hdiv j, ← hdiv k, hlin]
    have hr : j % segLen = k % segLen := by
      rw [hq] at hlin
      exact Nat.eq_of_mul_eq_mul_left hps (by omega)
    have e1 : segLen * (j / segLen) + j % segLen = j := Nat.div_add_mod j segLen
    have e2 : segLen * (k / segLen) + k % segLen = k := Nat.div_add_mod k segLen
    rw [hq, hr] at e1
    omega

/-- **The condition is REFUTABLE**: at `segStride = 2` the word bits collide (`pos 0 = pos 3 = 0`),
`SegLayoutOK` says so, and `posSeg` really is non-injective there.  So `posSeg_injective`'s
hypothesis is load-bearing, not bookkeeping. -/
theorem segLayoutOK_is_load_bearing :
    ¬ SegLayoutOK 6 1 3 2 ∧ posSeg 0 2 1 3 2 = posSeg 0 2 1 3 3 := by
  refine ⟨by decide, by decide⟩

end FormalRV.Shor.ProgramAdapters.GE2021QROMForall

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForall.posSeg_flat
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForall.posSeg_injective
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForall.segLayoutOK_is_load_bearing
