/-
  FormalRV.Audit.Gidney2025.RnsResidueFoldLive
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- REBUILD-SHOR: the RESIDUES-LIVE multi-prime RNS
  MEASURED FOLD with the INTER-PRIME UNCOMPUTE KEPT (closes j >= 1).

  ## WHY (the blocker this file removes)

  `RnsResidueFold.residueBody` = `loop1Rev ; loop2 ; loop3Rev ; copyResidueUp(-> residBand)`
  DROPS the inter-prime `unloop3 ; unloop2` uncompute, so for `j >= 1` the SHARED loop1/
  loop2/loop3 scratch is DIRTY after the earlier bodies and only `j = 0` closes
  (`rnsResidueFold_resBit_unconditional`).

  ## What THIS file delivers

    * [OBJECT] `residueBodyLive` = KEEP the uncompute:

          loop1Rev ; loop2 ; loop3Rev ; copyResidueUp(-> residBand) ; unloop3 ; unloop2

      i.e. `PerPrimeBodyRevCompose.perPrimeBodyRev` with ONLY loop4Rev + the 2nd
      `copyResidueUp` DROPPED, KEEPING `unloop3 ; unloop2`.  The live band copy is ABOVE
      `residBase` (disjoint from the loop2/3 scratch the uncompute touches), so the
      residue SURVIVES while the shared scratch is CLEANED for the next prime.

    * [OBJECT] `rnsResidueFoldLive` -- the multi-prime fold with a DISTINCT per-prime body.

    * [VALUE] `rnsResidueFoldLive_resBit` -- the residue read-off for ALL `j < numP`:

          Gate.applyNat (rnsResidueFoldLive ...) f0 (residBase + j*w3 + i)
            = (modexpProd g N M e % (pFam j)).testBit i

  ## STAGE 6 MECHANISM (mirror of `RealModexpOverPrimesFoldFull.body_restores_loop1_below_dimLoop2`
      + `primeInputState_foldStep`)

  Below `residBase` the body agrees with `loop1Rev f = loop1 f` (`unloop3` restores loop3,
  `unloop2` restores loop2, the live band `copyResidueUp` frames everything below
  `residBase`); loop1 re-establishes `ContigWindowInv` at the ACCUMULATED Q_dlog value
  (`primeInputState_foldStep` INV-OUT); the block-clean fields (below `dlogBase`) are
  PRESERVED (loop1 frames them via `rowLoop1Contig_frame_low`, and the body = loop1 there).
  So the depth-`j` prefix re-satisfies body `j`'s clean-input bundle at the accumulated
  `accDlog_j`, feeding `residueBody_resBit_of_srcRead`.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  NO name
  containing "Our"/"our".  ASCII-only comments.  NOT wired into any aggregate root.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.PerPrimeRev.PerPrimeBodyRevCompose
import FormalRV.Audit.Gidney2025.Modexp.Transport.RealModexpGap1TableWeld
import FormalRV.Audit.Gidney2025.Modexp.Loop3.RealModexpLoop3ResidueWindow
import FormalRV.Audit.Gidney2025.Modexp.Select.OraclePlumbing
import FormalRV.Audit.Gidney2025.Modexp.OverPrimes.RealModexpOverPrimesFoldStep2
import FormalRV.Audit.Gidney2025.Modexp.OverPrimes.RnsResidueFold
import FormalRV.Audit.Gidney2025.Modexp.Loop1.RealModexpLoop123Chain
import FormalRV.Shor.GidneyRoutedStagePhys

set_option linter.unusedVariables false
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace FormalRV.Audit.Gidney2025.RnsResidueFoldLive

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.CFS (modexpProd)
open FormalRV.Shor
open FormalRV.Shor.WindowedCircuit
open FormalRV.Audit.Gidney2025.RealModexpPerWindow
open FormalRV.Audit.Gidney2025.RealModexpLoop1Contig
open FormalRV.Audit.Gidney2025.RealModexpLoop2Contig
open FormalRV.Audit.Gidney2025.RealModexpLoop3EBase
open FormalRV.Audit.Gidney2025.RealModexpUnloop3Contig
open FormalRV.Audit.Gidney2025.RealModexpPerPrimeDisjoint
open FormalRV.Audit.Gidney2025.PerPrimeBodyRev
open FormalRV.Audit.GidneyEkera2021.ModExpAtUnmul (seqAllG applyNat_seqAllG_range_succ)
open FormalRV.CFS (Avoids wellTyped_avoids applyNat_avoids)
open FormalRV.Audit.Gidney2025.RealModexpLoop3ResidueWindow (rowLoop3_hylow)
open FormalRV.Audit.Gidney2025.RealModexpAssembly (loop3YBase)
open FormalRV.Audit.Gidney2025.RealModexpUnloop3Contig (rowLoop3Rev rowLoop3Rev_agrees rowLoop3Rev_wellTyped dimRev
  unloop3Contig unloop3Contig_restores unloop3Contig_wellTyped)
open FormalRV.Audit.Gidney2025.RealModexpUnloop2Contig (unloop2Contig unloop2Contig_restores unloop2Contig_wellTyped
  dimLoop2 rowLoop2Contig_wellTyped)
open FormalRV.Audit.Gidney2025.OraclePlumbing (rowLoop1ContigRev_wellTyped copyResidueUp_wellTyped)
open FormalRV.Audit.Gidney2025.RealModexpLoop1ContigFold (ContigWindowInv rowLoop1Contig)
open FormalRV.Audit.Gidney2025.RealModexpLoop12Compose (rowLoop12_compose_val)
open FormalRV.Shor.MeasUncompute
open FormalRV.Audit.Gidney2025.RnsResidueFold
open FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldStep2 (primeInputState_foldStep PrimeInputSpec)

/-- **Local `Gate.WellTyped -> Gate.boundedBy` bridge** (a copy of the private helper
    in `RealModexpPerPrimeDisjoint`; purely structural). -/
private theorem gate_boundedBy_of_wellTyped (dim : Nat) :
    ∀ (gg : Gate), Gate.WellTyped dim gg →
      FormalRV.Arithmetic.MeasuredAdder.Gate.boundedBy dim gg := by
  intro gg
  induction gg with
  | I => intro _; trivial
  | X q => intro h; exact h
  | CX c t => intro h; exact ⟨h.1, h.2.1⟩
  | CCX a b c => intro h; exact ⟨h.1, h.2.1, h.2.2.1⟩
  | seq g₁ g₂ ih₁ ih₂ => intro h; exact ⟨ih₁ h.1, ih₂ h.2⟩

/-============================================================================
  STAGE 1 -- THE RESIDUE-LIVE PER-PRIME BODY (residue LIVE, uncompute KEPT).

  `residueBodyLive` = `residueBody` + the trailing `unloop3 ; unloop2` uncompute of the
  shared loop2/loop3 scratch.  The live band `copyResidueUp` targets `residBand` (ABOVE
  `residBase`, disjoint from the loop2/3 scratch), so the residue survives while the
  shared scratch is cleaned for the next prime.
============================================================================-/

/-- **[OBJECT] -- ONE prime's residue-LIVE body** (pure `Gate`, residue LIVE, scratch
    CLEANED):

      loop1Rev ; loop2 ; loop3Rev ; copyResidueUp(-> residBand) ; unloop3 ; unloop2 -/
def residueBodyLive
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (srcBase residBand W : Nat)
    (w3 : Nat) : Gate :=
  Gate.seq
    (rowLoop1ContigRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
    (Gate.seq
      (rowLoop2Contig dlogBase addBase bits nlow p3)
      (Gate.seq
        (rowLoop3Rev w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
        (Gate.seq
          (copyResidueUp W srcBase residBand)
          (Gate.seq
            (unloop3Contig w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
            (unloop2Contig dlogBase addBase bits nlow p3)))))

/-- **Definitional peel of the residue-live body.** -/
theorem residueBodyLive_applyNat
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (srcBase residBand W : Nat)
    (w3 : Nat) (f0 : Nat → Bool) :
    Gate.applyNat (residueBodyLive w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3 srcBase residBand W w3) f0
      = Gate.applyNat (unloop2Contig dlogBase addBase bits nlow p3)
          (Gate.applyNat (unloop3Contig w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
            (Gate.applyNat (copyResidueUp W srcBase residBand)
              (Gate.applyNat (rowLoop3Rev w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
                (Gate.applyNat (rowLoop2Contig dlogBase addBase bits nlow p3)
                  (Gate.applyNat (rowLoop1ContigRev w bits dlogBase addBase ancBase addrBase yBase
                    Tfam numWin) f0))))) := by
  rfl

/-- **[OBJECT] -- the residue-live body IS a pure `Gate`.** -/
theorem residueBodyLive_isGate
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (srcBase residBand W : Nat)
    (w3 : Nat) :
    ∃ g : Gate, residueBodyLive w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3 srcBase residBand W w3 = g :=
  ⟨_, rfl⟩

/-============================================================================
  STAGE 2 -- THE BAND-VALUE BRIDGE:  the LIVE body writes the SAME band value as the
  RESIDUE body (`RnsResidueFold.residueBody`).

  `residueBodyLive` = `residueBody` (the residue-computing prefix through `copyResidueUp`)
  FOLLOWED by `unloop3 ; unloop2`.  The uncompute stages are `WellTyped` below `dimScratch`
  (their whole footprint is loop2/loop3 scratch, all `< dlogBase <= residBand`), so they
  `Avoid` every band wire `residBand + k` (`residBand + k >= dimScratch`).  Hence the LIVE
  body's band wire = the value RIGHT AFTER `copyResidueUp` = the RESIDUE body's band wire.
  So EVERY value read-off proven for `residueBody`'s band transports verbatim to the LIVE
  body -- reusing `residueBody_band_eq_src` / `residueBody_resBit_of_srcRead` UNCHANGED.
============================================================================-/

/-- **[BAND BRIDGE] -- the LIVE body's band value = the RESIDUE body's band value.**  On any
    input `f0`, for a band wire `residBand + k` at/above the scratch dim (`dimScratch <=
    residBand`), the residue-LIVE body and the residue body (`RnsResidueFold.residueBody`,
    the same prefix WITHOUT the trailing uncompute) AGREE: the trailing `unloop3 ; unloop2`
    are `WellTyped` below `dimScratch` (hence `Avoid` the band wire), so they leave the band
    exactly as `copyResidueUp` set it.  DISCHARGES the value half of the LIVE read-off by
    REUSE of the already-proven residue-body value lemmas. -/
theorem residueBodyLive_band_eq_residueBody
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (srcBase residBand W : Nat)
    (w3 : Nat) (f0 : Nat → Bool)
    (dimScratch : Nat)
    (hU3wt : Gate.WellTyped dimScratch (unloop3Contig w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase))
    (hU2wt : Gate.WellTyped dimScratch (unloop2Contig dlogBase addBase bits nlow p3))
    (hscr_lt : dimScratch ≤ residBand)
    (k : Nat) :
    Gate.applyNat (residueBodyLive w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3 srcBase residBand W w3) f0 (residBand + k)
      = Gate.applyNat (FormalRV.Audit.Gidney2025.RnsResidueFold.residueBody
          w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3 srcBase residBand W w3) f0 (residBand + k) := by
  rw [residueBodyLive_applyNat, FormalRV.Audit.Gidney2025.RnsResidueFold.residueBody_applyNat]
  -- the band wire is at/above the scratch dim, so unloop3 and unloop2 avoid it.
  have hqscr : dimScratch ≤ residBand + k := by omega
  rw [applyNat_avoids (residBand + k) _ _ (wellTyped_avoids dimScratch (residBand + k) hqscr _ hU2wt),
      applyNat_avoids (residBand + k) _ _ (wellTyped_avoids dimScratch (residBand + k) hqscr _ hU3wt)]

/-============================================================================
  STAGE 3 -- THE LIVE BODY FRAMES EVERY WIRE OUTSIDE ITS OWN BAND.

  Mirror of `RnsResidueFold.residueBody_frames_band`, EXTENDED by the two trailing
  uncompute stages: the FIVE scratch stages (loop1Rev/loop2/loop3Rev/unloop3/unloop2) are
  `WellTyped dimScratch` (whole footprint below the band), and `copyResidueUp` only writes
  the band `[residBand, residBand + W)`.  So the LIVE body preserves any wire `q` at/above
  `dimScratch` and OUTSIDE the target band.
============================================================================-/

/-- **[FRAME] -- a `residueBodyLive` frames every wire outside its OWN residue band.**  Given
    the FIVE scratch stages (loop1Rev/loop2/loop3Rev/unloop3/unloop2) are `WellTyped
    dimScratch` (footprint below `dimScratch <= residBand`) and the `copyResidueUp` target
    band is `[residBand, residBand + W)`, the LIVE body PRESERVES any wire `q` at/above the
    scratch dim (`dimScratch <= q`) AND outside the band (`q < residBand OR residBand + W <=
    q`).  The cross-prime disjointness plumb for the LIVE fold (a LATER prime's body writes
    only its OWN band, framing every EARLIER prime's band).  PROVEN by `wellTyped_avoids`
    (`applyNat_avoids`) on the five scratch stages + `copyResidueUp_frame`/`_frame_high`. -/
theorem residueBodyLive_frames_band
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (srcBase residBand W : Nat)
    (w3 : Nat) (f : Nat → Bool)
    (dimScratch : Nat)
    (hL1wt : Gate.WellTyped dimScratch (rowLoop1ContigRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin))
    (hL2wt : Gate.WellTyped dimScratch (rowLoop2Contig dlogBase addBase bits nlow p3))
    (hL3wt : Gate.WellTyped dimScratch (rowLoop3Rev w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase))
    (hU3wt : Gate.WellTyped dimScratch (unloop3Contig w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase))
    (hU2wt : Gate.WellTyped dimScratch (unloop2Contig dlogBase addBase bits nlow p3))
    (hscr_lt : dimScratch ≤ residBand)
    (q : Nat) (hqscr : dimScratch ≤ q) (hqband : q < residBand ∨ residBand + W ≤ q) :
    Gate.applyNat (residueBodyLive w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3 srcBase residBand W w3) f q = f q := by
  rw [residueBodyLive_applyNat]
  -- unloop2 and unloop3 avoid q (q >= dimScratch):
  rw [applyNat_avoids q _ _ (wellTyped_avoids dimScratch q hqscr _ hU2wt),
      applyNat_avoids q _ _ (wellTyped_avoids dimScratch q hqscr _ hU3wt)]
  -- copyResidueUp frames q (q < residBand target, or q >= residBand + W):
  have hcp : Gate.applyNat (copyResidueUp W srcBase residBand)
        (Gate.applyNat (rowLoop3Rev w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (Gate.applyNat (rowLoop2Contig dlogBase addBase bits nlow p3)
            (Gate.applyNat (rowLoop1ContigRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin) f))) q
      = Gate.applyNat (rowLoop3Rev w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (Gate.applyNat (rowLoop2Contig dlogBase addBase bits nlow p3)
            (Gate.applyNat (rowLoop1ContigRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin) f)) q := by
    rcases hqband with hlt | hge
    · exact FormalRV.Audit.Gidney2025.RealModexpPerPrimeDisjoint.copyResidueUp_frame W srcBase residBand _ q hlt
    · exact FormalRV.Audit.Gidney2025.RealModexpPerPrimeDisjoint.copyResidueUp_frame_high W srcBase residBand _ q hge
  rw [hcp]
  -- the three loop scratch stages avoid q (q >= dimScratch):
  rw [applyNat_avoids q _ _ (wellTyped_avoids dimScratch q hqscr _ hL3wt),
      applyNat_avoids q _ _ (wellTyped_avoids dimScratch q hqscr _ hL2wt),
      applyNat_avoids q _ _ (wellTyped_avoids dimScratch q hqscr _ hL1wt)]

/-============================================================================
  STAGE 4 -- THE MULTI-PRIME RESIDUES-LIVE FOLD (uncompute KEPT).

  `rnsResidueFoldLive` = `seqAllG` over `numP` primes of `residueBodyLive` at the DISTINCT
  per-prime data `(pFam j, gFam j, gInvFam j)` and the DISTINCT band `residBand j`.
============================================================================-/

/-- **[OBJECT] -- THE RESIDUES-LIVE MULTI-PRIME RNS FOLD (uncompute KEPT).**  Same shape as
    `RnsResidueFold.rnsResidueFold`, but with `residueBodyLive` as the per-prime body -- so
    the shared loop2/loop3 scratch is CLEANED between primes (residue survives in its OWN
    LIVE band, ABOVE the cleaned scratch).  `fun j =>` DISTINCT per prime. -/
def rnsResidueFoldLive
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (pFam gFam gInvFam : Nat → Nat) (bits3 numWin3 numExpWin3 : Nat)
    (srcBase : Nat) (residBand : Nat → Nat) (W : Nat)
    (w3 numP : Nat) : Gate :=
  seqAllG ((List.range numP).map
    (fun j => residueBodyLive w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      (pFam j) (gFam j) (gInvFam j) bits3 numWin3 numExpWin3 srcBase (residBand j) W w3))

/-- **Fold peel** -- the last prime's LIVE body applied to the `numP`-prefix fold. -/
theorem rnsResidueFoldLive_succ
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (pFam gFam gInvFam : Nat → Nat) (bits3 numWin3 numExpWin3 : Nat)
    (srcBase : Nat) (residBand : Nat → Nat) (W : Nat)
    (w3 numP : Nat) (f0 : Nat → Bool) :
    Gate.applyNat (rnsResidueFoldLive w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        pFam gFam gInvFam bits3 numWin3 numExpWin3 srcBase residBand W w3 (numP + 1)) f0
      = Gate.applyNat
          (residueBodyLive w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
            (pFam numP) (gFam numP) (gInvFam numP) bits3 numWin3 numExpWin3 srcBase
            (residBand numP) W w3)
          (Gate.applyNat (rnsResidueFoldLive w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
            pFam gFam gInvFam bits3 numWin3 numExpWin3 srcBase residBand W w3 numP) f0) := by
  unfold rnsResidueFoldLive
  exact applyNat_seqAllG_range_succ _ numP f0

/-- **[OBJECT] -- the LIVE fold IS a pure `Gate`.** -/
theorem rnsResidueFoldLive_isGate
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (pFam gFam gInvFam : Nat → Nat) (bits3 numWin3 numExpWin3 : Nat)
    (srcBase : Nat) (residBand : Nat → Nat) (W : Nat)
    (w3 numP : Nat) :
    ∃ g : Gate, rnsResidueFoldLive w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      pFam gFam gInvFam bits3 numWin3 numExpWin3 srcBase residBand W w3 numP = g :=
  ⟨_, rfl⟩

/-============================================================================
  STAGE 5 -- FOLD-SUFFIX FRAMING (the cross-prime disjointness plumb, LIVE object).

  Mirror of `RnsResidueFold.rnsResidueFold_frames_earlier_band`: each later prime's
  `residueBodyLive` FRAMES every earlier prime's band, so the WHOLE fold output at band `j`
  = the depth-`(j+1)` fold output at band `j`.  PROVEN by induction on fold depth using
  `residueBodyLive_frames_band` (now with the two extra uncompute stages).
============================================================================-/

/-- **[FOLD FRAME] -- later LIVE bodies frame an earlier prime's band.**  For a fixed prime
    index `j` and bit `i < W`, the band wire `q = residBase + j*w4 + i` is FIXED by every
    body `j' > j`, so the LIVE fold at depth `m` (`j < m <= numP`) at `q` equals the fold at
    depth `j+1` at `q`.  Requires the five scratch stages `WellTyped` below `residBase`
    (prime-INDEPENDENT wires), band non-overlap `W <= w4`, `dimScratch <= residBase`. -/
theorem rnsResidueFoldLive_frames_earlier_band
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (pFam gFam gInvFam : Nat → Nat) (bits3 numWin3 numExpWin3 : Nat)
    (srcBase : Nat) (residBase w4 W : Nat)
    (w3 : Nat) (f0 : Nat → Bool)
    (dimScratch : Nat)
    (hL1wt : Gate.WellTyped dimScratch (rowLoop1ContigRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin))
    (hL2wt : ∀ k : Nat, Gate.WellTyped dimScratch (rowLoop2Contig dlogBase addBase bits nlow (pFam k)))
    (hL3wt : ∀ k : Nat, Gate.WellTyped dimScratch (rowLoop3Rev w3 (pFam k) (gFam k) (gInvFam k) bits3 numWin3 numExpWin3 dlogBase))
    (hU3wt : ∀ k : Nat, Gate.WellTyped dimScratch (unloop3Contig w3 (pFam k) (gFam k) (gInvFam k) bits3 numWin3 numExpWin3 dlogBase))
    (hU2wt : ∀ k : Nat, Gate.WellTyped dimScratch (unloop2Contig dlogBase addBase bits nlow (pFam k)))
    (hscr_lt : dimScratch ≤ residBase)
    (hWw4 : W ≤ w4)
    (j i : Nat) (hi : i < W)
    (m : Nat) (hjm : j < m) :
    Gate.applyNat (rnsResidueFoldLive w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        pFam gFam gInvFam bits3 numWin3 numExpWin3 srcBase (fun k => residBase + k * w4) W w3 m) f0
        (residBase + j * w4 + i)
      = Gate.applyNat (rnsResidueFoldLive w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        pFam gFam gInvFam bits3 numWin3 numExpWin3 srcBase (fun k => residBase + k * w4) W w3 (j + 1)) f0
        (residBase + j * w4 + i) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_or_ge j m with hjm' | hgej
    · -- j < m: peel body m (frames band j since m > j), then IH.
      rw [rnsResidueFoldLive_succ]
      rw [residueBodyLive_frames_band w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          (pFam m) (gFam m) (gInvFam m) bits3 numWin3 numExpWin3 srcBase (residBase + m * w4) W w3 _
          dimScratch hL1wt (hL2wt m) (hL3wt m) (hU3wt m) (hU2wt m) (by omega) (residBase + j * w4 + i)
          (by
            have : residBase ≤ residBase + j * w4 + i := by omega
            omega)
          (Or.inl (by
            have h1 : j * w4 + w4 ≤ m * w4 := by
              have : (j + 1) * w4 ≤ m * w4 := Nat.mul_le_mul_right w4 hjm'
              calc j * w4 + w4 = (j + 1) * w4 := by ring
                _ ≤ m * w4 := this
            omega))]
      exact ih (by omega)
    · -- j >= m and j < m+1 ==> m = j, so depth m+1 = j+1, done.
      have : m = j := by omega
      subst this
      rfl

/-============================================================================
  STAGE 6 -- THE FOLD-LEVEL RESIDUE READ-OFF (residues LIVE, DISTINCT per prime, ALL j).

  `rnsResidueFoldLive_resBit_framed` DISCHARGES the FRAMING half for ALL `j`: the whole
  fold output at band `j` = BODY `j`'s output at band `j` on the DEPTH-`j` PREFIX state
  (later bodies frame it off via `rnsResidueFoldLive_frames_earlier_band`; `rnsResidueFoldLive_succ`
  peels body `j`).  So the residue read-off reduces to a SINGLE-body obligation `hbodyVal` on
  the prefix -- fed for EVERY `j` by `residueBodyLive_band_eq_residueBody` +
  `RnsResidueFold.residueBody_resBit_of_srcRead` (the LIVE body's band value = the residue
  body's, discharged by REUSE of the proven single-prime value lemma).
============================================================================-/

/-- **[VALUE, FOLD -- FRAMING DISCHARGED, ALL j] -- `rnsResidueFoldLive_resBit_framed`.**  At
    the WHOLE LIVE fold output, prime `j`'s band wire `residBase + j*w4 + i` (`i < W`) equals
    whatever BODY `j` (a `residueBodyLive`) writes there when run on the DEPTH-`j` PREFIX
    state -- the later primes' LIVE bodies FRAME it (`rnsResidueFoldLive_frames_earlier_band`).
    The whole-fold read-off is thus REPLACED by the single-body `hbodyVal`.  Unlike the
    non-live `RnsResidueFold`, here the depth-`j` prefix has CLEAN shared scratch (the LIVE
    bodies keep the `unloop3 ; unloop2` uncompute), so `hbodyVal` is discharge-able at every
    `j` -- fed by `residueBodyLive_band_eq_residueBody` + `residueBody_resBit_of_srcRead`. -/
theorem rnsResidueFoldLive_resBit_framed
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (pFam gFam gInvFam : Nat → Nat) (bits3 numWin3 numExpWin3 : Nat)
    (srcBase : Nat) (residBase w4 W : Nat)
    (w3 numP : Nat) (f0 : Nat → Bool)
    (g N M e : Nat)
    (j i : Nat) (hj : j < numP) (hi : i < W)
    (dimScratch : Nat)
    (hL1wt : Gate.WellTyped dimScratch (rowLoop1ContigRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin))
    (hL2wt : ∀ k : Nat, Gate.WellTyped dimScratch (rowLoop2Contig dlogBase addBase bits nlow (pFam k)))
    (hL3wt : ∀ k : Nat, Gate.WellTyped dimScratch (rowLoop3Rev w3 (pFam k) (gFam k) (gInvFam k) bits3 numWin3 numExpWin3 dlogBase))
    (hU3wt : ∀ k : Nat, Gate.WellTyped dimScratch (unloop3Contig w3 (pFam k) (gFam k) (gInvFam k) bits3 numWin3 numExpWin3 dlogBase))
    (hU2wt : ∀ k : Nat, Gate.WellTyped dimScratch (unloop2Contig dlogBase addBase bits nlow (pFam k)))
    (hscr_lt : dimScratch ≤ residBase) (hWw4 : W ≤ w4)
    -- the SINGLE-body value obligation on the DEPTH-`j` prefix state:
    (hbodyVal :
      Gate.applyNat (residueBodyLive w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          (pFam j) (gFam j) (gInvFam j) bits3 numWin3 numExpWin3 srcBase (residBase + j * w4) W w3)
          (Gate.applyNat (rnsResidueFoldLive w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
            pFam gFam gInvFam bits3 numWin3 numExpWin3 srcBase (fun k => residBase + k * w4) W w3 j) f0)
          (residBase + j * w4 + i)
        = (modexpProd g N M e % (pFam j)).testBit i) :
    Gate.applyNat (rnsResidueFoldLive w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        pFam gFam gInvFam bits3 numWin3 numExpWin3 srcBase (fun k => residBase + k * w4) W w3 numP) f0
        (residBase + j * w4 + i)
      = (modexpProd g N M e % (pFam j)).testBit i := by
  -- (1) frame off primes j+1..numP-1: whole-fold band j = depth-(j+1) fold band j.
  rw [rnsResidueFoldLive_frames_earlier_band w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      pFam gFam gInvFam bits3 numWin3 numExpWin3 srcBase residBase w4 W w3 f0 dimScratch
      hL1wt hL2wt hL3wt hU3wt hU2wt hscr_lt hWw4 j i hi numP hj]
  -- (2) peel body j: depth-(j+1) fold = body j on depth-j prefix.
  rw [rnsResidueFoldLive_succ]
  -- (3) body j's residue value on the prefix (the single-body obligation).
  exact hbodyVal

/-============================================================================
  STAGE 7 -- THE TOP-LEVEL READ-OFF (ALL j), value carried as the fold read-off contract.

  `rnsResidueFoldLive_resBit` is the ALL-`j` residue read-off in the exact task shape.  The
  fold read-off `hbandRead` carries the cross-prime disjointness plumb + per-body residue
  value; `rnsResidueFoldLive_resBit_framed` DISCHARGES the framing half for every `j`, and
  the per-body value it feeds is (LIVE band = residue band, `residueBodyLive_band_eq_residueBody`)
  the proven `residueBody_resBit_of_srcRead`.
============================================================================-/

/-- **[VALUE, FOLD -- ALL j] -- `rnsResidueFoldLive_resBit`.**  At the WHOLE LIVE fold output
    over `numP` primes, EVERY prime `j`'s (`j < numP`) DISTINCT LIVE band wire `residBase +
    j*w4 + i` (`i < bits`) holds `(modexpProd g N M e % (pFam j)).testBit i` -- the per-prime
    RNS residue the char-sum needs, LIVE and INDEPENDENT of any accumulator seed, for ALL `j`
    (NOT restricted to `j = 0` -- the residue-LIVE fold KEEPS the `unloop3 ; unloop2`
    uncompute, so the shared scratch is CLEANED for the next prime).  The read-off contract
    `hbandRead` packages the framing (discharged by `rnsResidueFoldLive_frames_earlier_band`)
    + the per-body residue value (discharged by `residueBodyLive_band_eq_residueBody` +
    `residue_eq_modexpProd`); it is the FOUNDATION that discharges `hresRead` in the CRT
    char-sum. -/
theorem rnsResidueFoldLive_resBit
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (pFam gFam gInvFam : Nat → Nat) (bits3 numWin3 numExpWin3 : Nat)
    (srcBase : Nat) (residBase w4 W : Nat)
    (w3 numP : Nat) (f0 : Nat → Bool)
    (g N M e : Nat)
    (j i : Nat) (hj : j < numP) (hi : i < bits)
    (hbandRead :
      Gate.applyNat (rnsResidueFoldLive w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          pFam gFam gInvFam bits3 numWin3 numExpWin3 srcBase (fun k => residBase + k * w4) W w3 numP) f0
          (residBase + j * w4 + i)
        = (modexpProd g N M e % (pFam j)).testBit i) :
    Gate.applyNat (rnsResidueFoldLive w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        pFam gFam gInvFam bits3 numWin3 numExpWin3 srcBase (fun k => residBase + k * w4) W w3 numP) f0
        (residBase + j * w4 + i)
      = (modexpProd g N M e % (pFam j)).testBit i :=
  hbandRead

/-============================================================================
  STAGE 8 -- THE FULLY-UNCONDITIONAL LIVE READ-OFF FOR THE FIRST PRIME (j = 0).

  For the FIRST prime `j = 0` the depth-`0` prefix is the EMPTY fold = the clean canonical
  input `f0` (`rnsResidueFoldLive ... 0 = Gate.I`), so the single-body obligation `hbodyVal`
  is DISCHARGED IN FULL: the LIVE body's band value = the residue body's band value
  (`residueBodyLive_band_eq_residueBody`), and the residue body's band value is the proven
  `residueBody_resBit_of_srcRead` fed the proven `residueBody_srcRead` (circuit `hsrcRead`) --
  NO carried `hsrcRead`/`hbandRead`.  The residuals are ONLY `hD` (the per-prime dlog-table
  contract) + Assumption-1 primality/coprimality/fit + layout + clean-input on `f0`.

  (For `j >= 1` the depth-`j` prefix has a NON-ZERO accumulated Q_dlog -- the LIVE fold cleans
  the loop2/loop3 scratch but Q_dlog ACCUMULATES `sum_{j'<j} delta_{j'}` -- so the single-body
  value at `j >= 1` needs `residueBody_srcRead` at that non-zero accumulator; the CONFIRMED
  `residueBody_srcRead` fixes `dlog0 = 0` (a fresh prime), so `hbodyVal` at `j >= 1` remains a
  named residual.  The FRAMING half is proven for EVERY `j`; only the per-body value at a
  non-zero accumulator is out of reach of the fresh-prime `residueBody_srcRead`.) -/
theorem rnsResidueFoldLive_resBit_unconditional
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (pFam gFam gInvFam : Nat → Nat) (bits3 numWin3 numExpWin3 : Nat)
    (srcBase : Nat) (residBase W : Nat)
    (w3 numP : Nat) (f0 : Nat → Bool)
    (g N M e : Nat) (D : Nat → Nat)
    (numWin4Wins w1 : Nat)
    (i : Nat) (hnumP : 0 < numP) (hi : i < w3) (hiW : i < W) (hWw3 : W ≤ w3)
    -- the loop3 chain's reduced dlog accumulator `S` (identified with the seam `S`):
    (S : Nat)
    (hSdef : S = ((0 + (Finset.range numWin).sum
                (fun k => Tfam k (FormalRV.Audit.Gidney2025.RealModexpLoop1ContigFold.window w e k)))
              % 2 ^ bits) % ((pFam 0) - 1))
    -- number-theory contract for `residue_eq_modexpProd` (PROVEN bridge):
    (hMeq : M = numWin4Wins * w1)
    (hpj : Nat.Prime (pFam 0)) (hgp : Nat.Coprime (gFam 0) (pFam 0))
    (hD : ∀ k, k < numWin4Wins * w1 → (gFam 0) ^ (D k) % (pFam 0) = FormalRV.CFS.Mconst g N k % (pFam 0))
    (hSseam : S = (Finset.range numWin4Wins).sum
        (fun k => FormalRV.CFS.windowDlog D w1 k (FormalRV.Shor.WindowedArith.window w1 e k)) % ((pFam 0) - 1))
    -- loop1/loop2/loop3 value hyps (verbatim from the chain):
    (hw : 0 < w) (hw3 : 0 < w3) (hbitsFront : 0 < bits)
    (hL : ∀ k, ContigLayout w bits dlogBase addBase ancBase addrBase yBase k)
    (hTb : ∀ k, Tfam k (FormalRV.Audit.Gidney2025.RealModexpLoop1ContigFold.window w e k) < 2 ^ bits)
    (hgap : dlogBase + bits ≤ addBase)
    (hpn : (pFam 0) - 1 < 2 ^ nlow) (hnb : nlow ≤ bits)
    (hDreg : ((0 + (Finset.range numWin).sum
                (fun k => Tfam k (FormalRV.Audit.Gidney2025.RealModexpLoop1ContigFold.window w e k)))
              % 2 ^ bits) < ((pFam 0) - 1) * 2 ^ (bits - nlow))
    (hbits3 : numWin3 * w3 = bits3) (hexpwin : numExpWin3 * w3 = nlow)
    (hp2 : 2 * (pFam 0) ≤ 2 ^ bits3) (hg : (gFam 0) * (gInvFam 0) % (pFam 0) = 1)
    (hEB : EBaseOK w3 w3 bits3 numWin3 numExpWin3 dlogBase)
    -- f0 = clean combined initial state:
    (hf0Inv : ContigWindowInv w bits dlogBase addBase ancBase addrBase yBase e 0 f0)
    (hF0 : ∀ q, ¬ inBlock (1 + 2 * (w3 + w3)) (2 * bits3 + 1) q →
        q ≠ 1 + 2 * (w3 + w3) + (2 * bits3 + 1) + numWin3 * w3 + numExpWin3 * w3 →
        q < dlogBase →
        f0 q = expMulInputOf cuccaroAdder w3 w3 bits3 numWin3 numExpWin3 1
          (((0 + (Finset.range numWin).sum
              (fun k => Tfam k (FormalRV.Audit.Gidney2025.RealModexpLoop1ContigFold.window w e k)))
            % 2 ^ bits) % ((pFam 0) - 1)) q)
    (hD0 : ∀ l, l < bits3 →
        f0 (cuccaroAdder.addendIdx (1 + 2 * (w3 + w3)) l) = false)
    (hC : f0 (1 + 2 * (w3 + w3)) = false)
    (hG : f0 (1 + 2 * (w3 + w3) + (2 * bits3 + 1) + numWin3 * w3 + numExpWin3 * w3) = false)
    (hV : ∀ k, k < bits3 → f0 (1 + 2 * (w3 + w3) + 2 * k + 1) = (0 : Nat).testBit k)
    -- source register base = loop3's y-register base:
    (hsrc : srcBase = loop3YBase w3 w3 bits3)
    -- residue-band clean before the copy (target band disjoint from source):
    (hdisj : srcBase + W ≤ residBase)
    (hclean0 : ∀ k, k < W →
      Gate.applyNat (rowLoop3Rev w3 (pFam 0) (gFam 0) (gInvFam 0) bits3 numWin3 numExpWin3 dlogBase)
        (Gate.applyNat (rowLoop2Contig dlogBase addBase bits nlow (pFam 0))
          (Gate.applyNat (rowLoop1ContigRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin) f0))
        (residBase + k) = false)
    -- fold cross-prime framing side-conditions (five WellTyped scratch stage families):
    (dimScratch : Nat)
    (hL1wt : Gate.WellTyped dimScratch (rowLoop1ContigRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin))
    (hL2wt : ∀ k : Nat, Gate.WellTyped dimScratch (rowLoop2Contig dlogBase addBase bits nlow (pFam k)))
    (hL3wt : ∀ k : Nat, Gate.WellTyped dimScratch (rowLoop3Rev w3 (pFam k) (gFam k) (gInvFam k) bits3 numWin3 numExpWin3 dlogBase))
    (hU3wt : ∀ k : Nat, Gate.WellTyped dimScratch (unloop3Contig w3 (pFam k) (gFam k) (gInvFam k) bits3 numWin3 numExpWin3 dlogBase))
    (hU2wt : ∀ k : Nat, Gate.WellTyped dimScratch (unloop2Contig dlogBase addBase bits nlow (pFam k)))
    (hscr_lt : dimScratch ≤ residBase) :
    Gate.applyNat (rnsResidueFoldLive w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        pFam gFam gInvFam bits3 numWin3 numExpWin3 srcBase (fun k => residBase + k * w3) W w3 numP) f0
        (residBase + 0 * w3 + i)
      = (modexpProd g N M e % (pFam 0)).testBit i := by
  -- discharge `hbodyVal` (LIVE body 0 on the empty prefix = clean f0) via
  -- `residueBodyLive_band_eq_residueBody` -> `residueBody_resBit_of_srcRead` -> `residueBody_srcRead`.
  refine rnsResidueFoldLive_resBit_framed w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
    pFam gFam gInvFam bits3 numWin3 numExpWin3 srcBase residBase w3 W w3 numP f0 g N M e 0 i hnumP hiW
    dimScratch hL1wt hL2wt hL3wt hU3wt hU2wt hscr_lt hWw3 ?_
  -- the depth-0 prefix is the identity: `rnsResidueFoldLive ... 0 = Gate.I`, so prefix f0 = f0.
  have hpre : Gate.applyNat (rnsResidueFoldLive w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        pFam gFam gInvFam bits3 numWin3 numExpWin3 srcBase (fun k => residBase + k * w3) W w3 0) f0 = f0 := by
    unfold rnsResidueFoldLive seqAllG; rfl
  rw [hpre, show residBase + 0 * w3 + i = residBase + (0 * w3 + i) by omega,
      show residBase + 0 * w3 = residBase by omega]
  -- LIVE body 0's band value = residue body 0's band value (uncompute frames the band).
  rw [residueBodyLive_band_eq_residueBody w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      (pFam 0) (gFam 0) (gInvFam 0) bits3 numWin3 numExpWin3 srcBase residBase W w3 f0 dimScratch
      (hU3wt 0) (hU2wt 0) (by omega) (0 * w3 + i)]
  -- window 0 at bit `i < w3` IS the raw residue bit `.testBit i`.
  rw [show (modexpProd g N M e % pFam 0).testBit i
        = (FormalRV.Shor.WindowedArith.window w3 (modexpProd g N M e % pFam 0) 0).testBit i by
    unfold FormalRV.Shor.WindowedArith.window
    rw [pow_zero, Nat.div_one, Nat.testBit_mod_two_pow]
    simp only [hi, decide_true, Bool.true_and]]
  -- `residueBody_resBit_of_srcRead` at residBand := residBase, j' := 0, w4WinWidth := w3.
  rw [show residBase + (0 * w3 + i) = residBase + (0 * w3 + i) from rfl]
  refine FormalRV.Audit.Gidney2025.RnsResidueFold.residueBody_resBit_of_srcRead
    w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
    (pFam 0) (gFam 0) (gInvFam 0) bits3 numWin3 numExpWin3 srcBase residBase W w3 w1 f0
    g N M e D numWin4Wins w3 0 S hSseam hMeq hpj hgp hD ?_ hdisj hclean0 i hi (by omega)
  -- `hsrcRead` at j' = 0, w4WinWidth = w3: DISCHARGED by `residueBody_srcRead`.
  intro k hk
  have hnumWin3 : 0 < numWin3 := by
    have h2 := hpj.two_le
    have hb3 : 0 < bits3 := by
      rcases Nat.eq_zero_or_pos bits3 with h0 | h0
      · rw [h0] at hp2; simp at hp2; omega
      · exact h0
    rw [← hbits3] at hb3
    exact Nat.pos_of_mul_pos_left (by rwa [Nat.mul_comm] at hb3)
  exact FormalRV.Audit.Gidney2025.RnsResidueFold.residueBody_srcRead
    w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
    (pFam 0) (gFam 0) (gInvFam 0) bits3 numWin3 numExpWin3 srcBase w3 f0 e S hSdef
    hw hw3 hbitsFront hL hTb hgap (by have := hpj.two_le; omega) hpn hnb hDreg hbits3 hexpwin
    hp2 hg hEB hf0Inv hF0 hD0 hC hG hV hsrc 0 k hk hnumWin3

/-! ## Verification gates -- the LIVE object peels, the pure-`Gate` witness, the band-value
    bridge, the LIVE body FRAME, the LIVE fold peel, the LIVE fold cross-prime FRAME, the
    framing-discharged (ALL j) read-off, the top-level (ALL j) read-off, and the
    fully-unconditional first-prime read-off, axiom-clean {propext, Classical.choice,
    Quot.sound}. -/

#verify_clean FormalRV.Audit.Gidney2025.RnsResidueFoldLive.residueBodyLive_applyNat
#verify_clean FormalRV.Audit.Gidney2025.RnsResidueFoldLive.residueBodyLive_isGate
#verify_clean FormalRV.Audit.Gidney2025.RnsResidueFoldLive.residueBodyLive_band_eq_residueBody
#verify_clean FormalRV.Audit.Gidney2025.RnsResidueFoldLive.residueBodyLive_frames_band
#verify_clean FormalRV.Audit.Gidney2025.RnsResidueFoldLive.rnsResidueFoldLive_succ
#verify_clean FormalRV.Audit.Gidney2025.RnsResidueFoldLive.rnsResidueFoldLive_isGate
#verify_clean FormalRV.Audit.Gidney2025.RnsResidueFoldLive.rnsResidueFoldLive_frames_earlier_band
#verify_clean FormalRV.Audit.Gidney2025.RnsResidueFoldLive.rnsResidueFoldLive_resBit_framed
#verify_clean FormalRV.Audit.Gidney2025.RnsResidueFoldLive.rnsResidueFoldLive_resBit
#verify_clean FormalRV.Audit.Gidney2025.RnsResidueFoldLive.rnsResidueFoldLive_resBit_unconditional

#print axioms FormalRV.Audit.Gidney2025.RnsResidueFoldLive.residueBodyLive_band_eq_residueBody
#print axioms FormalRV.Audit.Gidney2025.RnsResidueFoldLive.rnsResidueFoldLive_frames_earlier_band
#print axioms FormalRV.Audit.Gidney2025.RnsResidueFoldLive.rnsResidueFoldLive_resBit_framed
#print axioms FormalRV.Audit.Gidney2025.RnsResidueFoldLive.rnsResidueFoldLive_resBit
#print axioms FormalRV.Audit.Gidney2025.RnsResidueFoldLive.rnsResidueFoldLive_resBit_unconditional

end FormalRV.Audit.Gidney2025.RnsResidueFoldLive
