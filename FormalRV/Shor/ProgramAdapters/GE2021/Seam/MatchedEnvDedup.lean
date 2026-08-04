/-
  FormalRV.Shor.ProgramAdapters.GE2021.Seam.MatchedEnvDedup
  ══════════════════════════════════════════════════════════
  ⚠★★★★★ **PAYING A REUSE DEBT — my width formulas were re-derivations of ∀-parameter lemmas that
  already existed.**

  `Seam/MatchedEnvArithmetic` and `Seam/MatchedEnvLayout` define

      cosetRegisterWidth bits gSep pieceLen := (bits / gSep + if bits % gSep = 0 then 0 else 1)
                                                 * (2 * pieceLen + 1)
      addrWindowStride  wExp wMul          := 2*(wExp+wMul) + 2^((wExp+wMul)/2)
                                                 + 2^((wExp+wMul) - (wExp+wMul)/2)

  Both were transcribed from the gadget bodies — correct, and validated against `fullEnvG`'s own
  numbers, but PARALLEL to machinery already in the build:

  * `GE2021RunwayCertificate.pieceCount bits gSep := (bits + gSep - 1) / gSep`
    (`GE2021/Runway/Base.lean:80`), which `rwHiE_eval` (`:95`) proves — by `rfl` — is the value of
    the piece-loop's own bound expression in `gRunwayAdd`.
  * `GE2021RunwayChainLayout.window_zone_is_exact` (`GE2021/RunwayChain/Layout.lean:133`), which uses
    the stride INLINE as `2*w + 2^(w/2) + 2^(w - w/2)` and proves the zones TILE EXACTLY.

  §2 and §4 bridge mine to those, so the matched environment's numbers now DERIVE from the program's
  own loop bound and the existing tightness theorem instead of standing beside them.

  ## What the bridge BUYS, beyond tidiness

  §5.  I only ever proved a total width (`addrZoneWidth = numWin · stride`).  `window_zone_is_exact`
  gives TIGHTNESS — window `k`'s zone ends exactly where window `k+1`'s begins — which I never
  proved and which is the property that rules out both overlap AND wasted space.

  ## ⚠ AND THE BRIDGE IS CONDITIONAL

  The two piece counts agree **iff `0 < gSep`**.  At `gSep = 0` mine gives `1` for any `bits > 0`
  while `pieceCount` gives `0`.  §3 exhibits that, so the hypothesis is recorded rather than assumed.
  (Checked numerically over `bits < 60`, `gSep < 13` before proving: all 59 mismatches have
  `gSep = 0`, none has `gSep > 0`.)

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Seam.MatchedEnvLayout
import FormalRV.Shor.ProgramAdapters.GE2021.Runway.Base
import FormalRV.Shor.ProgramAdapters.GE2021.RunwayChain.Layout
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvDedup

open FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvArithmetic (cosetRegisterWidth)
open FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvLayout (addrWindowStride addrZoneWidth)
open FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate (pieceCount)

set_option autoImplicit false

/-! ## §1. THE CEILING-DIVISION IDENTITY -/

/-- **`⌈bits/gSep⌉` two ways.**  The `div`-plus-indicator form I wrote and the `(bits+gSep-1)/gSep`
    form `pieceCount` uses agree whenever `gSep` is positive.

    Split `bits + gSep - 1` as `gSep·(bits/gSep) + (bits%gSep + gSep - 1)` and divide: the quotient
    of the remainder block is `0` when `bits % gSep = 0` and `1` otherwise. -/
theorem ceilDiv_split (bits gSep : Nat) (hg : 0 < gSep) :
    bits / gSep + (if bits % gSep = 0 then 0 else 1) = (bits + gSep - 1) / gSep := by
  have hmod : bits % gSep < gSep := Nat.mod_lt _ hg
  have hdm : gSep * (bits / gSep) + bits % gSep = bits := Nat.div_add_mod bits gSep
  have hre : bits + gSep - 1 = gSep * (bits / gSep) + (bits % gSep + gSep - 1) := by omega
  rw [hre, Nat.mul_add_div hg]
  congr 1
  rcases Nat.eq_zero_or_pos (bits % gSep) with h | h
  · rw [if_pos h, h]
    exact (Nat.div_eq_of_lt (by omega)).symm
  · rw [if_neg (by omega)]
    exact (Nat.div_eq_of_lt_le (by omega) (by omega)).symm

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvDedup.ceilDiv_split

/-! ## §2. ★★★★★ THE COSET-WIDTH BRIDGE -/

/-- **★★★★★ MY WIDTH IS `pieceCount` TIMES THE PIECE STRIDE.**

`cosetRegisterWidth bits gSep pieceLen = pieceCount bits gSep * (2·pieceLen + 1)` for every positive
`gSep`.

⇒ The matched environment's `189` is no longer an independent computation: it is the existing
`pieceCount` at `bits = 63`, `gSep = 3`, times the Cuccaro piece stride. -/
theorem cosetRegisterWidth_eq_pieceCount (bits gSep pieceLen : Nat) (hg : 0 < gSep) :
    cosetRegisterWidth bits gSep pieceLen = pieceCount bits gSep * (2 * pieceLen + 1) := by
  show (bits / gSep + (if bits % gSep = 0 then 0 else 1)) * (2 * pieceLen + 1)
      = ((bits + gSep - 1) / gSep) * (2 * pieceLen + 1)
  rw [ceilDiv_split bits gSep hg]

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvDedup.cosetRegisterWidth_eq_pieceCount

/-- **…at the matched parameters and at the shipped ones.**  `21 · 9 = 189` and `2 · 9 = 18`. -/
theorem cosetWidth_bridge_at_both_envs :
    cosetRegisterWidth 63 3 4 = pieceCount 63 3 * (2 * 4 + 1)
    ∧ cosetRegisterWidth 6 3 4 = pieceCount 6 3 * (2 * 4 + 1) := by
  refine ⟨cosetRegisterWidth_eq_pieceCount 63 3 4 (by norm_num),
    cosetRegisterWidth_eq_pieceCount 6 3 4 (by norm_num)⟩

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvDedup.cosetWidth_bridge_at_both_envs

/-! ## §3. ⚠ THE HYPOTHESIS IS LOAD-BEARING -/

/-- ⚠★★★★ **AT `gSep = 0` THE TWO COUNTS DIFFER.**

Mine gives `1` for any positive `bits` (the indicator fires because `bits % 0 = bits ≠ 0`), while
`pieceCount` gives `0` (`(bits + 0 - 1) / 0 = 0`).  So `0 < gSep` is a real side condition, not
decoration.

⚠ ATTRIBUTABLE: stated about the two piece counts themselves, not about `Nat` division in general. -/
theorem ceilDiv_split_needs_positive_gSep :
    (6 / 0 + (if 6 % 0 = 0 then 0 else 1)) ≠ pieceCount 6 0 := by
  show (0 + 1 : Nat) ≠ (6 + 0 - 1) / 0
  norm_num

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvDedup.ceilDiv_split_needs_positive_gSep

/-! ## §4. ★★★★★ THE STRIDE BRIDGE — and the TIGHTNESS I never proved -/

/-- **★★★★★ MY STRIDE IS THE ONE `window_zone_is_exact` USES**, at `w := wExp + wMul`.

`GE2021/RunwayChain/Layout.lean:133-135` writes the stride inline as
`2·w + 2^(w/2) + 2^(w − w/2)`; `addrWindowStride wExp wMul` is that expression at `w = wExp + wMul`.
Definitionally equal — no proof obligation, only an identification. -/
theorem addrWindowStride_is_the_chain_stride (wExp wMul : Nat) :
    addrWindowStride wExp wMul
      = 2 * (wExp + wMul) + 2 ^ ((wExp + wMul) / 2) + 2 ^ ((wExp + wMul) - (wExp + wMul) / 2) :=
  rfl

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvDedup.addrWindowStride_is_the_chain_stride

/-- **★★★★★★ THE ADDRESS ZONES TILE EXACTLY — reused, not re-proved.**

`GE2021RunwayChainLayout.window_zone_is_exact` instantiated at `w := wExp + wMul`: window `k`'s zone
ends exactly where window `k+1`'s begins.

⇒ This is strictly more than `MatchedEnvLayout` established.  I proved only the TOTAL width
`addrZoneWidth = numWin · stride`; tightness — no overlap AND no wasted wire — comes from the
existing theorem. -/
theorem addr_zones_tile_exactly (wExp wMul k : Nat) :
    addrWindowStride wExp wMul * k + addrWindowStride wExp wMul
      = addrWindowStride wExp wMul * (k + 1) :=
  FormalRV.Shor.ProgramAdapters.GE2021RunwayChainLayout.window_zone_is_exact (wExp + wMul) k

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvDedup.addr_zones_tile_exactly

/-! ## §5. THE CONSEQUENCE FOR THE MATCHED ENVIRONMENT -/

/-- **★★★★★ THE ADDRESS ZONE IS EXACTLY `numWin` TIGHT WINDOWS.**

By §4 the zone's end after `numWin` windows is `addrWindowStride · numWin`, which is
`addrZoneWidth numWin wExp wMul` by definition — so the width I computed is the tiling's exact
extent, with the tightness now supplied by the existing lemma rather than assumed. -/
theorem addrZoneWidth_is_the_exact_extent (numWin wExp wMul : Nat) :
    addrZoneWidth numWin wExp wMul = addrWindowStride wExp wMul * numWin := by
  show numWin * addrWindowStride wExp wMul = addrWindowStride wExp wMul * numWin
  exact Nat.mul_comm _ _

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvDedup.addrZoneWidth_is_the_exact_extent

/-- **★★★★★ AND `pieceCount` IS THE PROGRAM'S OWN LOOP BOUND.**

`GE2021RunwayCertificate.rwHiE_eval` proves — by `rfl` — that `gRunwayAdd`'s piece-loop bound
expression evaluates to `pieceCount bits gSep`.  Re-exported so the chain
"matched width → `pieceCount` → the program's loop" is visible in one place.

⇒ The matched environment's coset width is the number of Cuccaro pieces the FROZEN PROGRAM actually
emits, not a number chosen to fit. -/
theorem pieceCount_is_the_program_loop_bound (bits gSep pieceLen q : Nat) :
    (FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.rwHiE).eval
        (FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.rwEnvOf bits gSep pieceLen q)
      = pieceCount bits gSep :=
  FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.rwHiE_eval bits gSep pieceLen q

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvDedup.pieceCount_is_the_program_loop_bound

/-! ## §6. ⚠ CONTROLS -/

/-- ⚠★★★★ **THE BRIDGE IS NOT A TAUTOLOGY** — the two piece-count expressions are syntactically
    different functions, and §3 shows they genuinely disagree somewhere.

    Stated as the conjunction actually used, so §2 cannot be read as a renaming. -/
theorem the_two_counts_are_different_functions :
    pieceCount 6 3 = 2 ∧ (6 / 3 + (if 6 % 3 = 0 then 0 else 1)) = 2
    ∧ (6 / 0 + (if 6 % 0 = 0 then 0 else 1)) ≠ pieceCount 6 0 := by
  refine ⟨by norm_num [pieceCount], by norm_num, ceilDiv_split_needs_positive_gSep⟩

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvDedup.the_two_counts_are_different_functions

end FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvDedup
