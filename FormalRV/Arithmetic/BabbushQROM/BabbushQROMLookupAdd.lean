import FormalRV.Arithmetic.BabbushQROM.BabbushQROMResource
import FormalRV.Arithmetic.Cuccaro.CuccaroFull
import FormalRV.Shor.GidneyInPlace.Gate.Def.GateReversible
import FormalRV.Verifier.ProofGate

/-!
# Babbush lookup-addition gadget and its Toffoli count

This module defines `babbushLookupAdd`, the lookup-addition that GE2021 charges per window: read
`T[address]` into a temporary register with `babbushQROMRead`, add it into the target with the Cuccaro
`addWidth`-bit adder, and uncompute the read with `Gate.reverse`; it is generic in the table, the widths
and all wire placements. It proves the T-count `tcount_babbushLookupAdd` and the headline
`babbushLookupAdd_toffoliCount`, `2·(2^nAddr - 1) + 2·addWidth`, through the shared `Gate.tcount` and
`toffoliCount` API; the reversible uncompute doubles the read term, where the paper's measurement-based
uncompute makes it negligible. `babbush_read_uncompute_le_perEntry` shows that the shared-tree read and
uncompute cost at most the `4·w·2^w` Toffoli of the per-entry reads in `WindowedCircuit`.

## Relation to GE2021

The count is matched term by term with GE2021's per-window cost (main.tex:706,
`2n + … + 2^(g_exp+g_pad)`): `2·addWidth = 2n` is the Cuccaro addition (main.tex:593) and agrees
exactly. GE2021 uncomputes the read by measurement (berry2019, appendix C, about `2·√(2^nAddr)` work and
no significant Toffoli count), so the paper's per-window leading term is `2^nAddr + 2n`; the reversible
uncompute used here costs at most a factor 2 more on the read term. Against the per-entry windowed
multiplier (`windowedMulCircuit_toffoli`, `numWin·(4·w·2^w + 2·bits)`), one window costs
`2·(2^nAddr - 1) + 2·addWidth` instead of `4·w·2^w + 2·bits`.

The counts are composed only from `tcount_babbushQROMRead`, `tcount_cuccaro_n_bit_adder_full` and
`tcount_reverse`, with no gadget-local counter and no `native_decide`.
-/

namespace FormalRV.Arithmetic.BabbushQROM

open FormalRV.Framework
open FormalRV.Framework.Gate
open FormalRV.Shor.WindowedCircuit (toffoliCount)
open FormalRV.Shor.GidneyInPlace.GateReversible (Gate.reverse)

/-! ## T-count is preserved under `Gate.reverse`

`Gate.reverse` only reverses `seq` order; every primitive is fixed, so the
T-count is unchanged.  (Local re-proof — the same one-liner appears in
`ModExpAtReductionDirect` / `CoherentDlogResidueClean`; kept local to avoid a
heavy Audit import in a generic Arithmetic gadget.) -/
theorem tcount_reverse (g : Gate) : Gate.tcount (Gate.reverse g) = Gate.tcount g :=
  FormalRV.Shor.GidneyInPlace.GateReversible.tcount_reverse g

/-! ## The lookup-addition gadget -/

/-- **PART B — Babbush lookup-ADDITION**: read `T[address]` into a temp register
via the shared selection tree, add the temp into the target with the repo's
Cuccaro `addWidth`-bit adder, then uncompute the read (reversible).

`addr`/`word`/`anc`/`root`/`T` are the read gadget's wires+table (`word` is the
temp register the read fills); `addWidth`/`q_start` place the Cuccaro adder that
adds `word` into the target.  GENERIC — no GE2021 specifics. -/
def babbushLookupAdd (nAddr nWord : Nat) (addr word anc : Nat → Nat) (root : Nat)
    (T : Nat → Nat) (addWidth q_start : Nat) : Gate :=
  let rd := babbushQROMRead nAddr nWord addr word anc root T
  Gate.seq rd (Gate.seq (cuccaro_n_bit_adder_full addWidth q_start) (Gate.reverse rd))

/-- Raw T-count: `14·(2^nAddr − 1) + 14·addWidth` — read `7·(2^nAddr−1)`, Cuccaro
`14·addWidth`, reversible uncompute `7·(2^nAddr−1)` again. -/
theorem tcount_babbushLookupAdd (nAddr nWord : Nat) (addr word anc : Nat → Nat)
    (root : Nat) (T : Nat → Nat) (addWidth q_start : Nat) :
    Gate.tcount (babbushLookupAdd nAddr nWord addr word anc root T addWidth q_start)
      = 14 * (2 ^ nAddr - 1) + 14 * addWidth := by
  show Gate.tcount (Gate.seq (babbushQROMRead nAddr nWord addr word anc root T)
        (Gate.seq (cuccaro_n_bit_adder_full addWidth q_start)
          (Gate.reverse (babbushQROMRead nAddr nWord addr word anc root T)))) = _
  show Gate.tcount (babbushQROMRead nAddr nWord addr word anc root T)
        + (Gate.tcount (cuccaro_n_bit_adder_full addWidth q_start)
          + Gate.tcount (Gate.reverse (babbushQROMRead nAddr nWord addr word anc root T))) = _
  rw [tcount_babbushQROMRead, tcount_cuccaro_n_bit_adder_full, tcount_reverse,
      tcount_babbushQROMRead]
  ring

/-- **PART B headline — the lookup-addition Toffoli count.**
`toffoliCount(babbushLookupAdd) = 2·(2^nAddr − 1) + 2·addWidth`.

Term-identified with GE2021's per-window cost (main.tex:706): `2·addWidth = 2n`
is the Cuccaro addition, `2·(2^nAddr − 1)` is the shared Babbush read + reversible
uncompute (paper's `2^nAddr` with measurement uncompute).  Bridges to `Gate.tcount`
via the shared `toffoliCount = tcount/7` API. -/
theorem babbushLookupAdd_toffoliCount (nAddr nWord : Nat) (addr word anc : Nat → Nat)
    (root : Nat) (T : Nat → Nat) (addWidth q_start : Nat) :
    toffoliCount (babbushLookupAdd nAddr nWord addr word anc root T addWidth q_start)
      = 2 * (2 ^ nAddr - 1) + 2 * addWidth := by
  show Gate.tcount (babbushLookupAdd nAddr nWord addr word anc root T addWidth q_start) / 7
        = 2 * (2 ^ nAddr - 1) + 2 * addWidth
  rw [tcount_babbushLookupAdd]
  -- (14·A + 14·B)/7 = 2·A + 2·B, since 14·A + 14·B = 7·(2·A + 2·B)
  rw [show 14 * (2 ^ nAddr - 1) + 14 * addWidth
        = 7 * (2 * (2 ^ nAddr - 1) + 2 * addWidth) by ring]
  exact Nat.mul_div_cancel_left _ (by norm_num)

/-- **PART B improvement — the Babbush per-window read+uncompute is `≤` the repo's
per-entry cost** (for `1 ≤ addWidth-independent` widths).  The repo's windowed
multiplier charges `4·w·2^w` Toffoli per window for its two per-entry table
reads (`WindowedCircuit.windowedMulCircuit_toffoli`); the Babbush shared-tree
read+uncompute is `2·(2^w − 1)`.  With `nAddr = w`, `2·(2^w − 1) ≤ 4·w·2^w`
whenever `1 ≤ w` (indeed strictly smaller by the factor `2·w`). -/
theorem babbush_read_uncompute_le_perEntry (w : Nat) (h : 0 < w) :
    2 * (2 ^ w - 1) ≤ 4 * w * 2 ^ w := by
  have h1 : 2 * (2 ^ w - 1) ≤ 2 * 2 ^ w := by
    have : 2 ^ w - 1 ≤ 2 ^ w := Nat.sub_le _ _
    omega
  have h2 : 2 * 2 ^ w ≤ 4 * w * 2 ^ w := by
    have : (2 : Nat) ≤ 4 * w := by omega
    exact Nat.mul_le_mul_right _ this
  exact le_trans h1 h2

#verify_clean FormalRV.Arithmetic.BabbushQROM.tcount_reverse
#verify_clean FormalRV.Arithmetic.BabbushQROM.tcount_babbushLookupAdd
#verify_clean FormalRV.Arithmetic.BabbushQROM.babbushLookupAdd_toffoliCount
#verify_clean FormalRV.Arithmetic.BabbushQROM.babbush_read_uncompute_le_perEntry

end FormalRV.Arithmetic.BabbushQROM
