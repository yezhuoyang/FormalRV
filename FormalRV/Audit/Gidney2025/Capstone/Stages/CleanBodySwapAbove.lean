/-
  FormalRV.Audit.Gidney2025.CleanBodySwapAbove
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- REBUILD-SHOR: the ABOVE-BAND discharge of the
  seed-clean per-prime body's `SwapOffQBand`, for the concrete-seed assembly layout
  where the accumulator / `Q_result` band sits at the BOTTOM.

  ## WHY (the exact conflict this fixes)

  The concrete-seed assembly forces the `Q_result` band to the BOTTOM:
  `accBase = 0`, band `= [0, accSpan)` = `[accBase, accBase + (n+1))`.  Leaf A's
  `CleanBodyWellTyped.perPrimeBodyFullRev_swapOffQBand_of_layout` discharges the 5
  non-loop4 stages via `swapOffQBand_of_below`, which needs each stage
  `Gate.WellTyped dimStage` with `dimStage <= accBase`.  With `accBase = 0` that would
  demand `dimStage <= 0` -- FALSE for every non-trivial stage.

  In THIS layout the accumulator / `Q_result` sits BELOW the modexp registers, so the
  5 non-loop4 stages (`rowLoop1ContigRev`, `rowLoop2Contig`, `rowLoop3Rev`,
  `unloop3Contig`, `unloop2Contig`) and the two `copyResidueUp` all act on wires ABOVE
  the band and AVOID `[accBase, accBase + (n+1))`.  So the correct route is ABOVE-band,
  not below.

  ## What THIS file delivers

    * [PART 1 -- the ABOVE-band engine] a small honest lower-bound predicate
      `WellTypedGE base g` = "every wire of `g` is `>= base`" (the exact dual of
      `Gate.WellTyped`, which bounds wires from ABOVE by `dim`), the structural
      below-avoidance `wellTypedGE_avoids_below` (`p < base -> WellTypedGE base g ->
      Avoids p g`, mirror of `FormalRV.CFS.wellTyped_avoids` for the LOW side), and the
      keystone helper `swapOffQBand_of_above` (from `WellTypedGE base g` +
      `accBase + (n+1) <= base` derive `SwapOffQBand accBase n g` via the existing
      `GeneralPUpperChain.swapOffQBand_of_avoids`).

    * [PART 2 -- the body-level ABOVE-band `SwapOffQBand`]
      `perPrimeBodyFullRev_swapOffQBand_above` -- the seed-clean per-prime body's
      `SwapOffQBand accBase n perPrimeBodyFullRev`, discharging the 5 non-loop4 stages
      ABOVE the band via `swapOffQBand_of_above` (each from a per-stage `WellTypedGE`
      footprint + the band inequality `accBase + (n+1) <= <stageBase>`), the two
      `copyResidueUp` via the EXISTING `CleanBodyWellTyped.copyResidueUp_swapOffQBand`
      (which already handles band-avoidance for the CX cascade in BOTH orientations), and
      carries the SAME single loop4 factor `hloop4 :=
      rowLoop4ContigFullRev_seedSwap_of_clean` (a PROVEN theorem) that
      `PerPrimeBodyFullRev.perPrimeBodyFullRev_swapOffQBand` already carries.  The six
      band-avoiding factors + `hloop4` are fed into the layout-AGNOSTIC keystone
      `PerPrimeBodyFullRev.perPrimeBodyFullRev_swapOffQBand` (which consumes the six
      factors as ABSTRACT `SwapOffQBand` hypotheses -- it does NOT require a below/above
      orientation).

  ## HONEST SCOPE

  `Gate.WellTyped dim g` only bounds each wire from ABOVE (`< dim`); it carries NO lower
  bound, so the LOW-side avoidance the ABOVE route needs is NOT derivable from a stage's
  existing (upper-only) WellTyped lemma.  `WellTypedGE base g` is the honest lower-bound
  witness a caller supplies -- exactly analogous to how the BELOW route supplies
  `WellTyped dimStage g` with `dimStage <= accBase`.  At the concrete Gidney25 layout each
  stage's `WellTypedGE <stageBase>` is `omega`-dischargeable from the explicit register
  offsets (every wire index is `<stageBase> + <offset>`), and the band inequalities
  `accBase + (n+1) <= <stageBase>` are `omega`-dischargeable from `accBase = 0` and the
  modexp bases `>= accBase + (n+1)`.

  The layout hypotheses are kept as explicit inequalities and the parameterization is
  GENERAL in `accBase` (NOT hard-coded to 0): any `accBase` with the band below every
  stage footprint (`accBase + (n+1) <= <stageBase>`) works.  This is the cleaner, reusable
  form.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter, no false weld.
  ASCII-only comments.  NOT wired into any aggregate root; does NOT edit any existing
  theorem/file.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.PerPrimeRev.PerPrimeBodyFullRev
import FormalRV.Audit.Gidney2025.Capstone.Stages.CleanBodyWellTyped

set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

namespace FormalRV.Audit.Gidney2025.CleanBodySwapAbove

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.CFS (Avoids)
open FormalRV.Audit.Gidney2025.GeneralPUpperChain (SwapOffQBand swapOffQBand_of_avoids)
open FormalRV.Audit.Gidney2025.PerPrimeBodyRev (rowLoop1ContigRev)
open FormalRV.Audit.Gidney2025.RealModexpLoop2Contig (rowLoop2Contig)
open FormalRV.Audit.Gidney2025.RealModexpUnloop3Contig (rowLoop3Rev unloop3Contig)
open FormalRV.Audit.Gidney2025.RealModexpUnloop2Contig (unloop2Contig)
open FormalRV.Audit.Gidney2025.RealModexpPerPrimeDisjoint (copyResidueUp)
open FormalRV.Audit.Gidney2025.Loop4FullRev (rowLoop4ContigFullRev)
open FormalRV.Audit.Gidney2025.PerPrimeBodyFullRev (perPrimeBodyFullRev)

/-============================================================================
  PART 1 -- THE ABOVE-BAND ENGINE.

  `Gate.WellTyped dim g` bounds every wire of `g` from ABOVE (`< dim`) and gives
  `FormalRV.CFS.wellTyped_avoids : dim <= q -> Avoids q g` (avoidance of wires AT/ABOVE
  the footprint).  For the ABOVE-band route the band lies BELOW the stage, so we need the
  DUAL: a lower-bound predicate and the avoidance of wires BELOW the footprint base.
============================================================================-/

/-- **`WellTypedGE base g` -- every wire of `g` is `>= base`.**  The honest lower-bound dual
    of `Gate.WellTyped` (which bounds wires from ABOVE by `dim`).  Structural, per
    constructor, exactly like `Gate.WellTyped`.  At a concrete layout it is
    `omega`-dischargeable from the explicit register offsets (each wire index is
    `base + <nonneg offset>`). -/
def WellTypedGE (base : Nat) : Gate → Prop
  | Gate.I            => True
  | Gate.X q          => base ≤ q
  | Gate.CX a b       => base ≤ a ∧ base ≤ b
  | Gate.CCX a b c    => base ≤ a ∧ base ≤ b ∧ base ≤ c
  | Gate.seq g₁ g₂    => WellTypedGE base g₁ ∧ WellTypedGE base g₂

/-- **A wire BELOW a `WellTypedGE base` gate's floor is avoided.**  `p < base` and every
    wire of `g` is `>= base`, so `p` is not any wire of `g`: `Avoids p g`.  This is the
    LOW-side mirror of `FormalRV.CFS.wellTyped_avoids` (which handles `dim <= q`), proved
    by the SAME `Gate`-structural induction. -/
theorem wellTypedGE_avoids_below (base p : Nat) (hp : p < base) :
    ∀ (g : Gate), WellTypedGE base g → Avoids p g
  | Gate.I, _ => trivial
  | Gate.X t, h => by simp only [WellTypedGE] at h; simp only [Avoids]; omega
  | Gate.CX a b, h => by obtain ⟨h1, h2⟩ := h; exact ⟨by omega, by omega⟩
  | Gate.CCX a b c, h => by obtain ⟨h1, h2, h3⟩ := h; exact ⟨by omega, by omega, by omega⟩
  | Gate.seq g₁ g₂, h =>
      ⟨wellTypedGE_avoids_below base p hp g₁ h.1, wellTypedGE_avoids_below base p hp g₂ h.2⟩

/-- **[ABOVE-band engine] -- a gate whose whole footprint sits ABOVE the `Q_result` band has
    `SwapOffQBand`.**  If every wire of `g` is `>= base` (`WellTypedGE base g`) and the band
    `[accBase, accBase + (n+1))` lies BELOW that floor (`accBase + (n+1) <= base`), then `g`
    AVOIDS every band wire, so it is seed-invariant off the band
    (`GeneralPUpperChain.swapOffQBand_of_avoids`).  The ABOVE-band analogue of
    `CleanBodyWellTyped.swapOffQBand_of_below`.  General `accBase`. -/
theorem swapOffQBand_of_above (accBase n base : Nat) (g : Gate)
    (habove : accBase + (n + 1) ≤ base)
    (hge : WellTypedGE base g) :
    SwapOffQBand accBase n g :=
  swapOffQBand_of_avoids accBase n g
    (fun p hp => wellTypedGE_avoids_below base p (by omega) g hge)

/-============================================================================
  PART 2 -- THE BODY-LEVEL ABOVE-BAND `SwapOffQBand`.

  The seed-clean per-prime body twin `perPrimeBodyFullRev` has `SwapOffQBand accBase n`
  in the ABOVE layout (band at the bottom).  We discharge the 5 non-loop4 stages ABOVE the
  band via `swapOffQBand_of_above` (per-stage `WellTypedGE` footprint + the band
  inequality), the two `copyResidueUp` via the EXISTING
  `CleanBodyWellTyped.copyResidueUp_swapOffQBand`, and CARRY the loop4 factor `hloop4`
  (the PROVEN `rowLoop4ContigFullRev_seedSwap_of_clean`, the SOLE `Q_result`-toucher) --
  the SAME single factor `PerPrimeBodyFullRev.perPrimeBodyFullRev_swapOffQBand` carries.
============================================================================-/

/-- **[PART 2 -- the ABOVE-BAND BODY SEED-SWAP] `perPrimeBodyFullRev_swapOffQBand_above`.**
    The seed-clean per-prime body twin has `SwapOffQBand accBase n` when the band
    `[accBase, accBase + (n+1))` lies BELOW every non-loop4 stage's footprint.  Discharges
    the SIX band-avoiding per-stage factors of
    `PerPrimeBodyFullRev.perPrimeBodyFullRev_swapOffQBand`:

      * `rowLoop1ContigRev` / `rowLoop2Contig` / `rowLoop3Rev` / `unloop3Contig` /
        `unloop2Contig` -- via `swapOffQBand_of_above` from a per-stage `WellTypedGE`
        footprint (`baseL1`/`baseL2`/`baseL3`) + the band inequality
        (`accBase + (n+1) <= <stageBase>`).  Note `unloop3` shares `baseL3` with
        `rowLoop3Rev` and `unloop2` shares `baseL2` with `rowLoop2Contig` (a stage and its
        reverse have the SAME footprint floor);
      * the two `copyResidueUp` -- via the EXISTING
        `CleanBodyWellTyped.copyResidueUp_swapOffQBand` (band `<= qResBase` and the
        source disjoint from the band -- both hold in the ABOVE layout, where the source
        `srcBase >= accBase + (n+1)` is the right disjunct of `hcp_src_lo`).

    The loop4 stage `rowLoop4ContigFullRev` is the SOLE `Q_result`-toucher; its
    `SwapOffQBand` is the ONE carried hypothesis `hloop4` -- for the CLEAN body a genuine
    THEOREM via `PerPrimeBodyFullRev.rowLoop4ContigFullRev_seedSwap_of_clean`, NOT
    band-avoiding.  Fed into the layout-AGNOSTIC
    `PerPrimeBodyFullRev.perPrimeBodyFullRev_swapOffQBand`.  General `w4` and general
    `accBase`. -/
theorem perPrimeBodyFullRev_swapOffQBand_above
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat)
    -- per-stage lower-bound footprints ABOVE the band (band inequality + WellTypedGE):
    (baseL1 baseL2 baseL3 : Nat)
    (hL1above : accBase + (n + 1) ≤ baseL1)
    (hL1ge : WellTypedGE baseL1 (rowLoop1ContigRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin))
    (hL2above : accBase + (n + 1) ≤ baseL2)
    (hL2ge : WellTypedGE baseL2 (rowLoop2Contig dlogBase addBase bits nlow p3))
    (hL3above : accBase + (n + 1) ≤ baseL3)
    (hL3ge : WellTypedGE baseL3 (rowLoop3Rev w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase))
    (hU3ge : WellTypedGE baseL3 (unloop3Contig w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase))
    (hU2ge : WellTypedGE baseL2 (unloop2Contig dlogBase addBase bits nlow p3))
    -- copyResidueUp band-avoidance layout (band below the copy target; source off band):
    (hcp_band_lo : accBase + (n + 1) ≤ qResBase)
    (hcp_src_lo : srcBase + numWin4 * w4 ≤ accBase ∨ accBase + (n + 1) ≤ srcBase)
    -- loop4 stage SwapOffQBand -- CARRIED (genuine theorem, NOT band-avoiding):
    (hloop4 : SwapOffQBand accBase n (rowLoop4ContigFullRev w4 n accBase addBase4 ancBase4 addrBase4 qResBase
        flagPos4 tPos cmpBase cadBase tancBase Tf trunc numWin4)) :
    SwapOffQBand accBase n
      (perPrimeBodyFullRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
        Tf trunc numWin4 w3) :=
  FormalRV.Audit.Gidney2025.PerPrimeBodyFullRev.perPrimeBodyFullRev_swapOffQBand
    w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
    w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
    Tf trunc numWin4 w3
    (swapOffQBand_of_above accBase n baseL1 _ hL1above hL1ge)
    (swapOffQBand_of_above accBase n baseL2 _ hL2above hL2ge)
    (swapOffQBand_of_above accBase n baseL3 _ hL3above hL3ge)
    (FormalRV.Audit.Gidney2025.CleanBodyWellTyped.copyResidueUp_swapOffQBand
      (numWin4 * w4) srcBase qResBase accBase n hcp_band_lo hcp_src_lo)
    hloop4
    (swapOffQBand_of_above accBase n baseL3 _ hL3above hU3ge)
    (swapOffQBand_of_above accBase n baseL2 _ hL2above hU2ge)

/-! ## Verification gates -- the ABOVE-band engine (`WellTypedGE`, the LOW-side
    avoidance, the `swapOffQBand_of_above` helper) and the body-level ABOVE-band
    `SwapOffQBand`, axiom-clean {propext, Classical.choice, Quot.sound}. -/

#verify_clean FormalRV.Audit.Gidney2025.CleanBodySwapAbove.wellTypedGE_avoids_below
#verify_clean FormalRV.Audit.Gidney2025.CleanBodySwapAbove.swapOffQBand_of_above
#verify_clean FormalRV.Audit.Gidney2025.CleanBodySwapAbove.perPrimeBodyFullRev_swapOffQBand_above

#print axioms FormalRV.Audit.Gidney2025.CleanBodySwapAbove.wellTypedGE_avoids_below
#print axioms FormalRV.Audit.Gidney2025.CleanBodySwapAbove.swapOffQBand_of_above
#print axioms FormalRV.Audit.Gidney2025.CleanBodySwapAbove.perPrimeBodyFullRev_swapOffQBand_above

end FormalRV.Audit.Gidney2025.CleanBodySwapAbove
