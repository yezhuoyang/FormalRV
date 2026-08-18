/-
  FormalRV.Shor.ProgramAdapters.GE2021.LookupAdd.Anchor
  ═════════════════════════════════════════════════════
  CERTIFICATE tier, cross-boundary only.  ★ **The QROM writes exactly onto the runway adder's
  addend wires.**

  ## Why this fact is the hinge of the whole lookup-add arm

  `gLaRunwayAt` (`Shor/Program/GE2021Paper.lean:139-186`) is `unaryQROMSeg ⨾ gRunwayAdd ⨾
  ge2021Unlookup`.  For that to be a lookup-ADD rather than three unrelated gadgets sharing a
  wire budget, the word the QROM writes has to land on the wires the adder reads as its addend.
  The two sides are written in different vocabularies:

  * the program picks output positions with `posSeg posBase segStride posStride segLen`
    (`GE2021/QROM/Layout.lean:42`), a segment-major layout indexed by the flat word bit `j`;
  * the adder reads `rwAddBase pieceLen A m + i` (`Runway/ValueGate.lean`), indexed by
    (piece `m`, bit `i`), with `A = q + pieceCount·pieceLen`.

  §1 shows they are the SAME map under `m = j / gSep`, `i = j % gSep`.

  ## ⚠ WHAT THE CONTIGUOUS-ENCODING REPAIR CHANGED HERE

  Pre-repair the adder's addend wire was the INTERLEAVED
  `cuccaroAdder.addendIdx (q + segBase gSep m) i = q + m·(2·pieceLen+1) + 2i + 2`, the QROM was
  instantiated with `posBase = q+2, posStride = 2, segStride = 2·pieceLen+1`, and the identity held
  only under the truncated-subtraction relation `gSep = pieceLen − 1` (with `0 < pieceLen`).

  After the repair the addend wire is `q + pieceCount·pieceLen + m·(pieceLen+1) + i` and the QROM is
  instantiated with `posBase = q + pieceCount·pieceLen, posStride = 1, segStride = pieceLen+1`
  (`GE2021Paper.lean:169-186`), so **the index identity is now UNCONDITIONAL** — no `0 < pieceLen`,
  no `gSep = pieceLen − 1`.

  The width relation does not disappear; it SEPARATES, and §2 states the part that survives as a
  genuine constraint: `gSep + 1 ≤ pieceLen` is what keeps every written wire inside the addend
  PAYLOAD, off the pad and off the carry-in — which is exactly what makes `relocKCleanAt` /
  `relocIterReadyAt` survive a QROM write — and §2's last theorem says the write is always ABOVE
  the whole accumulator band.  Both are stronger and more useful than the old single conditional
  identity, and NEITHER was expressible in the interleaved layout, where the addend wires were
  interleaved with the register's two apart.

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
open FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate (rwAddBase rwAccBase)
open FormalRV.Shor.ProgramAdapters.GE2021QROMForall (posSeg)

set_option autoImplicit false

/-! ## §1. ★★★ THE INDEX IDENTITY -/

/-- **★★★ The QROM's output position IS the runway adder's addend wire.**

Left: where the frozen program writes word bit `j`.
Right: which wire the relocated runway adder consumes as addend bit `i` of piece `m`.

They coincide at `m = j / gSep`, `i = j % gSep`, at EVERY parameter — the repair removed both side
conditions the interleaved version carried. -/
theorem posSeg_eq_addendIdx (q pieceCount pieceLen gSep j : Nat) :
    posSeg (q + pieceCount * pieceLen) (pieceLen + 1) 1 gSep j
      = rwAddBase pieceLen (q + pieceCount * pieceLen) (j / gSep) + j % gSep := by
  show (q + pieceCount * pieceLen) + (pieceLen + 1) * (j / gSep) + 1 * (j % gSep)
      = ((q + pieceCount * pieceLen) + (j / gSep) * (pieceLen + 1)) + j % gSep
  rw [Nat.mul_comm (pieceLen + 1) (j / gSep)]
  omega

/-! ## §2. ★★ THE WIDTH CONSTRAINT, SEPARATED — the write never touches a pad, a carry or the
register

The index identity above is unconditional, so the constraint the pre-repair `gSep = pieceLen − 1`
was carrying has to be stated somewhere else, and stating it separately is what makes it useful:
it is not bookkeeping, it is the reason the workspace invariant survives a QROM write.

Piece `m`'s addend block is `[A + m·(pieceLen+1), A + m·(pieceLen+1) + pieceLen]`, of which
`[…, … + (pieceLen−1))` is the PAYLOAD, `… + (pieceLen−1)` is the PAD (the top bit `relocKCleanAt`
guards) and `… + pieceLen` is the CARRY-IN (the bit `relocIterReadyAt` guards).  With
`gSep + 1 ≤ pieceLen` every written offset `j % gSep` is `< pieceLen − 1`, so the QROM writes only
payload. -/

/-- **★★ EVERY WRITTEN WIRE IS AN ADDEND PAYLOAD WIRE of some piece.** -/
theorem posSeg_hits_payload (q pieceCount pieceLen gSep j : Nat)
    (hs : 0 < gSep) (hg : gSep + 1 ≤ pieceLen) :
    ∃ m i, i < pieceLen - 1
      ∧ posSeg (q + pieceCount * pieceLen) (pieceLen + 1) 1 gSep j
          = rwAddBase pieceLen (q + pieceCount * pieceLen) m + i := by
  refine ⟨j / gSep, j % gSep, ?_, posSeg_eq_addendIdx q pieceCount pieceLen gSep j⟩
  have := Nat.mod_lt j hs
  omega

/-- The block-separation fact both §2 misses-lemmas run on: distinct pieces' addend blocks are
`pieceLen+1` apart, so an offset `< pieceLen+1` cannot reach a neighbour's. -/
private theorem block_sep (pieceLen a b : Nat) (h : a < b) :
    a * (pieceLen + 1) + (pieceLen + 1) ≤ b * (pieceLen + 1) := by
  have h1 : (a + 1) * (pieceLen + 1) ≤ b * (pieceLen + 1) := Nat.mul_le_mul_right _ (by omega)
  have h2 : (a + 1) * (pieceLen + 1) = a * (pieceLen + 1) + (pieceLen + 1) := by ring
  omega

/-- …hence it is NEVER the pad bit `relocKCleanAt` guards, for ANY piece `m`. -/
theorem posSeg_misses_pad (q pieceCount pieceLen gSep j m : Nat)
    (hs : 0 < gSep) (hg : gSep + 1 ≤ pieceLen) :
    posSeg (q + pieceCount * pieceLen) (pieceLen + 1) 1 gSep j
      ≠ rwAddBase pieceLen (q + pieceCount * pieceLen) m + (pieceLen - 1) := by
  rw [posSeg_eq_addendIdx]
  unfold rwAddBase
  have hmod := Nat.mod_lt j hs
  rcases Nat.lt_trichotomy (j / gSep) m with h | h | h
  · have := block_sep pieceLen (j / gSep) m h; omega
  · subst h; omega
  · have := block_sep pieceLen m (j / gSep) h; omega

/-- …and NEVER the CARRY-IN slot `relocIterReadyAt` guards, for ANY piece `m`. -/
theorem posSeg_misses_carry (q pieceCount pieceLen gSep j m : Nat)
    (hs : 0 < gSep) (hg : gSep + 1 ≤ pieceLen) :
    posSeg (q + pieceCount * pieceLen) (pieceLen + 1) 1 gSep j
      ≠ rwAddBase pieceLen (q + pieceCount * pieceLen) m + pieceLen := by
  rw [posSeg_eq_addendIdx]
  unfold rwAddBase
  have hmod := Nat.mod_lt j hs
  rcases Nat.lt_trichotomy (j / gSep) m with h | h | h
  · have := block_sep pieceLen (j / gSep) m h; omega
  · subst h; omega
  · have := block_sep pieceLen m (j / gSep) h; omega

/-- **★ AND THE WRITE NEVER LANDS IN THE REGISTER.**  The accumulator band is `[q, q + PC·L)` and
every written wire is `≥ q + PC·L`, so the QROM cannot corrupt the number the adder is
accumulating.  This is the fact the pre-repair INTERLEAVED layout could not state at all. -/
theorem posSeg_above_register (q pieceCount pieceLen gSep j m : Nat) (hm : m < pieceCount) :
    rwAccBase pieceLen q m + pieceLen
      ≤ posSeg (q + pieceCount * pieceLen) (pieceLen + 1) 1 gSep j := by
  rw [posSeg_eq_addendIdx]
  unfold rwAccBase rwAddBase
  have h1 : (m + 1) * pieceLen ≤ pieceCount * pieceLen := Nat.mul_le_mul_right _ (by omega)
  have h2 : (m + 1) * pieceLen = m * pieceLen + pieceLen := by ring
  omega

/-! ## §3. NEGATIVE CONTROLS — the parameters are load-bearing

§1 holds for every parameter tuple, so the anti-vacuity burden moves onto §2 and onto the shipped
INSTANTIATION: had the gadget kept the old `posBase`/`posStride`/`segStride`, or fed the adder's
full width as the QROM's segment length, the write would land somewhere else.  Both failures are
exhibited. -/

/-- **The shipped configuration.**  At `fullEnvG`'s `gSep = 3, pieceLen = 4, q = 0` with
`pieceCount = 2` (so `A = 8`), word bit `4` is piece 1's addend bit 1 and lands on wire `14`. -/
theorem shipped_witness :
    posSeg (0 + 2 * 4) (4 + 1) 1 3 4 = 14
    ∧ rwAddBase 4 (0 + 2 * 4) (4 / 3) + 4 % 3 = 14 := by
  constructor <;> decide

/-- **★ THE PRE-REPAIR INSTANTIATION IS REFUTED, ATTRIBUTABLY.**  Leaving the QROM's arguments at
the interleaved `posBase = q+2, posStride = 2, segStride = 2·pieceLen+1` sends word bit `1` to wire
`4` — which under the contiguous layout is piece 1's ACCUMULATOR bit 0, i.e. INSIDE the register
the adder is accumulating.  So the read-argument hunks of the repair are mandatory, not cosmetic,
and the failure mode is corruption of the number rather than a missing add. -/
theorem stale_read_args_write_into_the_register :
    posSeg (0 + 2) (2 * 4 + 1) 2 3 1 = 4
      ∧ rwAccBase 4 0 1 = 4
      ∧ posSeg (0 + 2) (2 * 4 + 1) 2 3 1 ≠ posSeg (0 + 2 * 4) (4 + 1) 1 3 1 :=
  ⟨by decide, by decide, by decide⟩

/-- **★ At a MISMATCHED segment length the identity FAILS.**  Feeding the QROM `segLen = pieceLen`
instead of `gSep` — a one-character slip — sends word bit `3` to wire `11` while the adder reads it
at wire `13`. -/
theorem mismatched_segLen_breaks :
    posSeg (0 + 2 * 4) (4 + 1) 1 4 3
      ≠ rwAddBase 4 (0 + 2 * 4) (3 / 3) + 3 % 3 := by decide

/-- **★ The identity is not vacuous through a degenerate stride either.**  Two distinct word bits
in the same segment go to two distinct wires (`posStride = 1`, so bit 0 → 8 and bit 1 → 9): the
map §1 pins down is injective on a segment, not a constant. -/
theorem distinct_bits_distinct_wires :
    posSeg (0 + 2 * 4) (4 + 1) 1 3 0 ≠ posSeg (0 + 2 * 4) (4 + 1) 1 3 1 := by decide

end FormalRV.Shor.ProgramAdapters.GE2021LookupAddAnchor

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddAnchor.posSeg_eq_addendIdx
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddAnchor.posSeg_hits_payload
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddAnchor.posSeg_misses_pad
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddAnchor.posSeg_misses_carry
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddAnchor.posSeg_above_register
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddAnchor.shipped_witness
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddAnchor.stale_read_args_write_into_the_register
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddAnchor.mismatched_segLen_breaks
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddAnchor.distinct_bits_distinct_wires
