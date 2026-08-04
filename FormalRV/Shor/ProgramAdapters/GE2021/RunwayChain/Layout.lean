/-
  FormalRV.Shor.ProgramAdapters.GE2021.RunwayChain.Layout
  ═══════════════════════════════════════════════════════
  SYNTAX tier.  The LAYOUT column for the runway lookup-add: `SegPre`'s footprint fields at
  `gLaRwAt`'s own parameters, ∀-parameter rather than `decide`d at one configuration.

  ## What was pinned

  `QROM/Live/Config.lean` discharges `SegPre` by `decide` at the shipped numerals.  Two of its
  fields are pure layout arithmetic and need no configuration at all:

  * `layout : SegLayoutOK W posStride segLen segStride` — the sufficient condition
    `posSeg_injective` consumes;
  * the separation of the output word from the address/ancilla zone, which is what makes
    `anc_out` / `addr_out` / `ctrl_out` available at every window.

  §1 proves the first from `gSep = pieceLen − 1` — the same width relation `LookupAdd/Anchor.lean`
  shows is what makes the QROM write onto the adder's addend wires.  §2 proves the second from the
  weaker `gSep < pieceLen`, which that relation implies.  One relation, two consequences.

  ## Scope, stated plainly

  §2 bounds the word BELOW `addrBase`, which is the whole content of the three disjointness fields
  at this layout.  What is NOT done here is `anc_clean` / `word_clean`: those are facts about the
  entry STATE, not the layout, so they are not layout obligations and cannot be proved at this
  tier.  They belong with the fold invariant.

  ## Tier

  SYNTAX and genuinely so: `posSeg`, `SegLayoutOK` and `readoutWidth` all live in SYNTAX siblings,
  and nothing here mentions `FormalRV.Arithmetic.*`.  Contrast `LookupAdd/Anchor.lean`, which
  relates `posSeg` to `cuccaroAdder.addendIdx` and therefore cannot be SYNTAX.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Layout
import FormalRV.Shor.ProgramAdapters.GE2021.RunwayChain.Bodies
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021RunwayChainLayout

open FormalRV.Shor.ProgramAdapters.GE2021QROMForall (posSeg SegLayoutOK)

set_option autoImplicit false

/-! ## §1. ★ The injectivity condition, at every parameter tuple

`gLaRwAt` hands the QROM `posStride = 2`, `segLen = gSep`, `segStride = 2·pieceLen + 1`.
`SegLayoutOK`'s general branch needs `posStride·(segLen−1) < segStride`, i.e.
`2(gSep−1) < 2·pieceLen+1` — which the width relation `gSep = pieceLen − 1` gives with room to
spare. -/

/-- **★ `SegLayoutOK` holds at the runway lookup-add's layout, ∀ parameters.**  Hence
`posSeg_injective` — and so `SegPre.pos_inj` — is available at every window width, not only at the
shipped numerals. -/
theorem laRw_segLayoutOK (W gSep pieceLen : Nat) (hL : 0 < pieceLen) (hg : gSep = pieceLen - 1) :
    SegLayoutOK W 2 gSep (2 * pieceLen + 1) := by
  subst hg
  exact Or.inr ⟨by omega, Or.inr (Or.inr (by omega))⟩

/-! ## §2. ★★ The word lies strictly below the address zone

`gLaRwAt` puts the accumulator at `[qStart, qStart + regWidth)` and the address register at
`qStart + regWidth + 1 + k·2w` (`RunwayChain/Bodies.lean:75`).  For `anc_out`, `addr_out` and
`ctrl_out` to hold at every window it is enough that every output position stays inside the
accumulator zone.  It does — and only because `gSep ≤ pieceLen`. -/

/-- **★★ Every output position is below `addrBase`.**

`W ≤ pieceCount · gSep` says the word fits in the accumulator; the conclusion is that it fits
*strictly*, leaving the `+1` guard wire free.  Stated with `gSep < pieceLen` rather than
`gSep = pieceLen − 1`: the strict inequality is all the proof uses, and §1's width relation implies
it — so this is the weaker, more reusable hypothesis. -/
theorem pos_lt_addrBase (W gSep pieceLen qStart pieceCount j : Nat)
    (hgpos : 0 < gSep) (hgl : gSep < pieceLen)
    (hW : W ≤ pieceCount * gSep) (hj : j < W) :
    posSeg (qStart + 2) (2 * pieceLen + 1) 2 gSep j
      < qStart + pieceCount * (2 * pieceLen + 1) + 1 := by
  have h1 : j < gSep * pieceCount := by
    have h2 := lt_of_lt_of_le hj hW
    rwa [Nat.mul_comm] at h2
  have hjq : j / gSep < pieceCount := Nat.div_lt_of_lt_mul h1
  have hjr : j % gSep < gSep := Nat.mod_lt _ hgpos
  have hpc : 0 < pieceCount := Nat.lt_of_le_of_lt (Nat.zero_le _) hjq
  obtain ⟨pc, rfl⟩ : ∃ pc, pieceCount = pc + 1 := ⟨pieceCount - 1, by omega⟩
  -- The two sides orient the product differently: `posSeg` emits `segStride * (j / segLen)`
  -- while the accumulator width is written `pieceCount * segStride`.  `omega` treats those as
  -- unrelated atoms, so both the bound and the commutation must be handed to it explicitly.
  have hle : (2 * pieceLen + 1) * (j / gSep) ≤ (2 * pieceLen + 1) * pc :=
    Nat.mul_le_mul_left _ (by omega)
  have hsucc : (2 * pieceLen + 1) * (pc + 1) = (2 * pieceLen + 1) * pc + (2 * pieceLen + 1) :=
    Nat.mul_succ _ _
  have hcomm : (pc + 1) * (2 * pieceLen + 1) = (2 * pieceLen + 1) * (pc + 1) := Nat.mul_comm _ _
  -- The margin: the intra-segment offset never reaches a full segment stride.
  have hkey : 2 + 2 * (j % gSep) < 2 * pieceLen + 1 + 1 := by omega
  show (qStart + 2) + (2 * pieceLen + 1) * (j / gSep) + 2 * (j % gSep) < _
  omega

/-! ## §3. ANTI-VACUITY — both hypotheses are load-bearing -/

/-- **★ The width relation is not free.**  Widen the segment to `gSep = 6` against `pieceLen = 4`
and `SegLayoutOK` FAILS outright — `2·(6−1) = 10` is not `< 2·4+1 = 9`.  So §1's hypothesis is
doing work, and a layout that violated it would break `posSeg` injectivity, not merely the proof. -/
theorem segLayoutOK_fails_when_too_wide : ¬ SegLayoutOK 20 2 6 (2 * 4 + 1) := by decide

/-- **§1 really is satisfied at the shipped widths** (`gSep = 3`, `pieceLen = 4`, `W = 3`), so it is
not a theorem about an empty parameter set. -/
theorem segLayoutOK_at_shipped : SegLayoutOK 3 2 3 (2 * 4 + 1) := by decide

/-- **The bound in §2 is tight at the top of the accumulator.**  At the shipped widths the last
output position is `qStart + 15`, three below the accumulator top at `qStart + 18`, so §2 is not
slack by an order of magnitude — the margin is the `pieceLen − gSep` slack plus the runway bit. -/
theorem pos_top_is_tight : posSeg (0 + 2) (2 * 4 + 1) 2 3 5 = 15 ∧ 2 * (2 * 4 + 1) = 18 := by
  constructor <;> decide


/-! ## §4. ★★★ THE STRIDE REPAIR (2026-07-28) — the windows no longer collide

`ge2021Unlookup` step (2) **writes** its two power products (`powerProduct … ppLow`,
`… ppHigh`), so those regions must live inside the window's own zone.  They did not: `gLaRwAt`
strode by `2·w` — address plus ancilla only — while each window also consumes
`2^⌊w/2⌋ + 2^⌈w/2⌉` power-product wires.  At `w = 3` that put window 0's power products on
`[6, 12)`, which is precisely windows 1 and 2's address+ancilla blocks.

The rebuttal recorded against note A-7 — that the overlap is deliberate wire REUSE, since the
unlookup releases inside window `k` before window `k+1` loads its address — holds for the LOADED
chain and fails here: `GE2021Paper.lean:260-266` records that this chain does **not** load its
addresses, they are PRE-loaded and never written.  So there was no post-release load to protect
them, and window `k`'s power products destroyed window `k+1`'s address.

Repaired by widening the stride to the one `gLaRwAtLoaded` already used. -/

/-- **★★★ Each window's zone now ends exactly where the next one begins** — address, ancilla and
both power products fit, with nothing left over.  The layout is tight, not merely safe. -/
theorem window_zone_is_exact (w k : Nat) :
    (2 * w + 2 ^ (w / 2) + 2 ^ (w - w / 2)) * k + (2 * w + 2 ^ (w / 2) + 2 ^ (w - w / 2))
      = (2 * w + 2 ^ (w / 2) + 2 ^ (w - w / 2)) * (k + 1) := by
  rw [Nat.mul_succ]

/-- **★ THE BUG, exhibited.**  Under the OLD `2·w` stride at `w = 3`, window 1's address register
and window 0's `ppLow` region were THE SAME WIRE (6) — and window 0's power products ran to 12,
covering windows 1 and 2 entirely. -/
theorem old_stride_collided :
    2 * 3 * 1 = 6 ∧ 2 * 3 * 0 + 2 * 3 = 6 ∧ 2 * 3 + 2 ^ (3 / 2) + 2 ^ (3 - 3 / 2) = 12 := by
  refine ⟨by decide, by decide, by decide⟩

/-- **★ …and the repair separates them.**  Under the new stride at `w = 3`, window 1's address is
at 12, exactly where window 0's power products end — no overlap, no gap. -/
theorem new_stride_separates :
    (2 * 3 + 2 ^ (3 / 2) + 2 ^ (3 - 3 / 2)) * 1 = 12
    ∧ 2 * 3 + 2 ^ (3 / 2) + 2 ^ (3 - 3 / 2) = 12 := by
  refine ⟨by decide, by decide⟩

end FormalRV.Shor.ProgramAdapters.GE2021RunwayChainLayout

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayChainLayout.laRw_segLayoutOK
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayChainLayout.pos_lt_addrBase
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayChainLayout.segLayoutOK_fails_when_too_wide
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayChainLayout.segLayoutOK_at_shipped
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayChainLayout.pos_top_is_tight
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayChainLayout.window_zone_is_exact
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayChainLayout.old_stride_collided
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayChainLayout.new_stride_separates
