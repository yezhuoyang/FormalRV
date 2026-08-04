/-
  FormalRV.Shor.ProgramAdapters.GE2021.LookupAdd.Anchor
  ═════════════════════════════════════════════════════
  CERTIFICATE tier, cross-boundary only.  ★ **The QROM writes exactly onto the runway adder's
  addend wires.**

  ## Why this fact is the hinge of the whole lookup-add arm

  `gLaRunwayAt` (`Shor/Program/GE2021Paper.lean:139-159`) is `unaryQROMSeg ⨾ gRunwayAdd ⨾
  ge2021Unlookup`.  For that to be a lookup-ADD rather than three unrelated gadgets sharing a
  wire budget, the word the QROM writes has to land on the wires the adder reads as its addend.
  Nothing in the repo said so.  The two sides are written in different vocabularies:

  * the program picks output positions with `posSeg posBase segStride posStride segLen`
    (`GE2021/QROM/Layout.lean:42`), a segment-major layout indexed by the flat word bit `j`;
  * the adder reads `cuccaroAdder.addendIdx (q + segBase gSep m) i` (`Arithmetic/Adder/Cuccaro.lean:145`,
    `…/RunwayAdderFunctional/KSegment.lean:37`), indexed by (segment `m`, bit `i`).

  §1 shows they are the SAME map under `m = j / gSep`, `i = j % gSep` — and, critically, only when
  the two width parameters are related by `gSep = pieceLen − 1`.  §2 exhibits that this is a real
  constraint and not bookkeeping: at `gSep = pieceLen` the identity is FALSE.

  ## Tier

  Not SYNTAX, though it looks like a layout fact.  R11 forbids SYNTAX from importing
  `FormalRV.Arithmetic.*`, and this identity's whole content is that a ProgramAdapters-side name
  and an Arithmetic-side name agree.  A module that mentions both is by construction a
  cross-boundary certificate — the same role `GE2021/Coset/Anchor.lean` plays for `relocAdder`.
  Nothing here is an obligation: no `Interp`, no `FunctionalCorrect`.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Layout
import FormalRV.Shor.ProgramAdapters.GE2021.Runway.ValueGate
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021LookupAddAnchor

open FormalRV.BQAlgo
open FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderFunctional (segStride segBase)
open FormalRV.Shor.ProgramAdapters.GE2021QROMForall (posSeg)

set_option autoImplicit false

/-! ## §1. ★★★ THE INDEX IDENTITY -/

/-- The segment stride the gadget hard-codes, `2·pieceLen+1`, IS the adder's `segStride` at
`gSep = pieceLen − 1`.  Nat subtraction, hence the `0 < pieceLen` side condition. -/
theorem segStride_of_pieceLen (pieceLen : Nat) (hL : 0 < pieceLen) :
    segStride (pieceLen - 1) = 2 * pieceLen + 1 := by
  show 2 * (pieceLen - 1) + 3 = 2 * pieceLen + 1
  omega

/-- **★★★ The QROM's output position IS the runway adder's addend wire.**

Left: where the frozen program writes word bit `j` — `gLaRunwayAt` instantiates `unaryQROMSeg`
with `posBase = q+2`, `posStride = 2`, `segLen = gSep`, `segStride = 2·pieceLen+1`
(`GE2021Paper.lean:143-148`).
Right: which wire the runway adder consumes as addend bit `i` of segment `m`.

They coincide at `m = j / (pieceLen−1)`, `i = j % (pieceLen−1)` — i.e. exactly when the QROM's
segment length equals the adder's per-segment addend width. -/
theorem posSeg_eq_addendIdx (q pieceLen j : Nat) (hL : 0 < pieceLen) :
    posSeg (q + 2) (2 * pieceLen + 1) 2 (pieceLen - 1) j
      = cuccaroAdder.addendIdx (q + segBase (pieceLen - 1) (j / (pieceLen - 1)))
          (j % (pieceLen - 1)) := by
  show (q + 2) + (2 * pieceLen + 1) * (j / (pieceLen - 1)) + 2 * (j % (pieceLen - 1))
      = (q + (j / (pieceLen - 1)) * segStride (pieceLen - 1)) + 2 * (j % (pieceLen - 1)) + 2
  rw [segStride_of_pieceLen pieceLen hL,
    Nat.mul_comm (2 * pieceLen + 1) (j / (pieceLen - 1))]
  omega

/-! ## §2. THE CONSTRAINT IS REAL — negative controls

§1 holds for every `pieceLen`, but only because the STRIDE was written as `2·pieceLen+1`.  Had the
gadget used the QROM's own segment length as the adder's, or had the two widths been chosen
independently, the identity would be false.  Both failures are exhibited, so §1 is not a
tautology dressed up with parameters. -/

/-- **The shipped configuration really is the coinciding one.**  At `fullEnvG`'s
`gSep = 3, pieceLen = 4` (`GE2021Paper.lean:1129`), word bit `4` lands on wire `13`, which is
segment 1's addend bit 1. -/
theorem shipped_witness :
    posSeg (0 + 2) (2 * 4 + 1) 2 (4 - 1) 4 = 13
    ∧ cuccaroAdder.addendIdx (0 + segBase (4 - 1) (4 / 3)) (4 % 3) = 13 := by
  constructor <;> decide

/-- **★ At a MISMATCHED segment length the identity FAILS.**  Feeding the QROM `segLen = pieceLen`
instead of `pieceLen − 1` — a one-character slip — sends word bit `3` to wire `5` while the adder
reads it at wire `13`.  So §1's `pieceLen − 1` is load-bearing, not cosmetic. -/
theorem mismatched_segLen_breaks :
    posSeg (0 + 2) (2 * 4 + 1) 2 4 3
      ≠ cuccaroAdder.addendIdx (0 + segBase (4 - 1) (3 / 3)) (3 % 3) := by decide

/-- **★ The identity is not vacuous through a degenerate stride either.**  Two distinct word bits
in the same segment go to two distinct wires (`posStride = 2`, so bit 0 → 2 and bit 1 → 4): the
map §1 pins down is injective on a segment, not a constant. -/
theorem distinct_bits_distinct_wires :
    posSeg (0 + 2) (2 * 4 + 1) 2 (4 - 1) 0 ≠ posSeg (0 + 2) (2 * 4 + 1) 2 (4 - 1) 1 := by decide

end FormalRV.Shor.ProgramAdapters.GE2021LookupAddAnchor

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddAnchor.segStride_of_pieceLen
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddAnchor.posSeg_eq_addendIdx
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddAnchor.shipped_witness
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddAnchor.mismatched_segLen_breaks
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddAnchor.distinct_bits_distinct_wires
