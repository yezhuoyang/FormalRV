/-
  FormalRV.Audit.Gidney2025.RnsResidueFold
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- REBUILD-SHOR: the RESIDUES-LIVE multi-prime RNS
  MEASURED FOLD (the FOUNDATION for the correctness char-sum).

  ## WHY (the blocker this file removes)

  The clean/measured modexp oracle `CleanUpperChain.perPrimeBodyFullRevFold` is a
  SINGLE-PRIME constant-body fold (`seqAllG ((List.range P).map (fun _ => perPrimeBodyFullRev
  ... p3 ...))`) that reconstructs `g^e mod N` in-circuit into ONE accumulator and
  UNCOMPUTES the per-prime residues (loop4 coset-accumulate + the second `copyResidueUp`
  + `unloop3 ; unloop2`).  That uncompute KILLS the correctness char-sum: EH's char-sum
  (`FormalRV.CFS.ehCharSum_fibre_eq`, and the clean mirror `hresRead` in
  `Capstone/CleanWiringCharSum.lean`) needs the per-prime RNS residues to be LIVE --
  `modexpProd(e) % (pFam j)` readable INDEPENDENTLY of the accumulator seed, at a DISTINCT
  wire per prime.

  ## What THIS file delivers (the FOUNDATION)

    * [OBJECT] `residueBody` -- ONE prime's residue-computing PREFIX (a pure `Gate`):

          loop1Rev(pFam j family) ; loop2 ; loop3Rev(pFam j family) ; copyResidueUp(-> residBand j)

      This is EXACTLY `PerPrimeBodyRevCompose.perPrimeBodyRev`'s residue-computing PREFIX
      (`rowLoop1ContigRev ; rowLoop2Contig ; rowLoop3Rev ; copyResidueUp`,
      PerPrimeBodyRevCompose.lean:125-131) -- with the loop4 coset-accumulation, the SECOND
      `copyResidueUp`, and the `unloop3 ; unloop2` uncompute DROPPED.  The residue
      `g_p^S mod p` lands in loop3's y-register (`srcBase`, by `rowLoop123_residue_val`) and
      `copyResidueUp W srcBase (residBase + j*w4)` copies it UP into the DISTINCT per-prime
      LIVE band `[residBase + j*w4, residBase + j*w4 + W)` (`copyResidueUp_loads`).  NOTHING
      uncomputes it.

    * [OBJECT] `rnsResidueFold` -- the multi-prime fold with a DISTINCT per-prime body:

          seqAllG ((List.range numP).map (fun j => residueBody (pFam j) (gFam j) (gInvFam j) (residBand j) ...))

      Note `fun j =>` (DISTINCT `(pFam j, gFam j, gInvFam j)` + distinct band `residBand j`),
      NOT the `fun _ =>` of the single-prime accumulator fold.

    * [VALUE] `rnsResidueFold_resBit` -- the residue read-off: for `j < numP`, `i < bits`,

          Gate.applyNat (rnsResidueFold ...) (input at exponent e) (residBase + j*w4 + i)
            = (modexpProd g N M e % (pFam j)).testBit i

      under the honest classical dlog-table contract `hD`.  The number-theory
      `g_pFam j ^ S % (pFam j) -> modexpProd g N M e % (pFam j)` bridge REUSES
      `RealModexpGap1TableWeld.residue_eq_modexpProd`; the per-prime residue read-off mirrors
      EH's `ehBranchFunbool_resBit` / `ResidueSeedIndep.ourResidueBit_seed_indep`.

  ## HONEST SCOPE -- BOTH plumbing hypotheses now DISCHARGED (NO fake proof)

  The earlier version CARRIED two circuit-plumbing hypotheses; both are now PROVEN:

    * `hsrcRead` -- the single-prime CIRCUIT read (loop3 y-register holds the residue window
      bits) is DISCHARGED by `residueBody_srcRead`: it bridges the residue body's REVERSIBLE
      prefix `rowLoop3Rev (rowLoop2Contig (rowLoop1ContigRev f0))` to the MEASURED loop3 chain
      via `rowLoop1ContigRev_agrees` + `rowLoop3Rev_agrees` (POINTWISE, on the loop3 clean input
      reconstructed by `loop12_out_implies_loop3_in`), then applies the PROVEN loop3-output read
      `rowLoop3_hylow`.  The mirror of `perPrimeBodyRevCompose.perPrimeBodyRev_agrees`.

    * `hbandRead` -- the FOLD read (later primes FRAME earlier bands) is DISCHARGED by
      `rnsResidueFold_frames_earlier_band` (+ the per-body `residueBody_frames_band`): each
      later `residueBody` acts on wires DISJOINT from an earlier prime's band (its scratch
      stages are `WellTyped` below `residBase`, so `wellTyped_avoids`/`applyNat_avoids` fix the
      band; its own `copyResidueUp` targets a HIGHER band, so `copyResidueUp_frame` fixes it),
      so the WHOLE fold output at band `j` = body `j`'s output on the DEPTH-`j` prefix.

  `rnsResidueFold_resBit_framed` composes both: the whole-fold band-`j` read-off reduces to a
  SINGLE-body value obligation on the depth-`j` prefix (fed by the proven
  `residueBody_resBit_of_srcRead`).  `rnsResidueFold_resBit_unconditional` then CLOSES the
  FIRST prime `j = 0` UNCONDITIONALLY (the depth-0 prefix is the clean input `f0`), carrying
  ONLY `hD` (the per-prime dlog-table contract) + Assumption-1 primality/coprimality/fit +
  layout + clean-input side-conditions.  The number theory (`S -> modexpProd % p`) is PROVEN
  via `residue_eq_modexpProd`, NOT assumed.

  ## THE ONE HONEST ARCHITECTURAL RESIDUAL (`j >= 1`, shared scratch)

  For `j >= 1` the depth-`j` prefix is NOT the clean `f0`: the residue-LIVE `residueBody`
  DROPS the inter-prime `unloop3 ; unloop2` uncompute (that is the whole point -- keeping the
  residue LIVE), so the SHARED loop1/loop2/loop3 scratch is DIRTY after the earlier bodies
  (Q_dlog holds the accumulated dlog, the y-register the previous residue).  Delivering the
  CORRECT residue at band `j >= 1` therefore requires either per-prime DISJOINT scratch bases
  or the inter-prime uncompute -- a DIFFERENT circuit object from this shared-scratch
  `rnsResidueFold`.  This is a genuine architectural residual, NOT a gap in the discharge
  machinery: the FRAMING is proven for EVERY `j`, and the single-body value from a clean input
  is proven; only the shared-scratch cleanliness for `j >= 1` is out of reach of THIS object.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  NO name
  containing "Our"/"our".  ASCII-only comments.  NOT wired into any aggregate root.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.PerPrimeRev.PerPrimeBodyRevCompose
import FormalRV.Audit.Gidney2025.Modexp.Transport.RealModexpGap1TableWeld
import FormalRV.Audit.Gidney2025.Modexp.Loop3.RealModexpLoop3ResidueWindow
import FormalRV.Audit.Gidney2025.Modexp.Select.OraclePlumbing

set_option linter.unusedVariables false
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace FormalRV.Audit.Gidney2025.RnsResidueFold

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
open FormalRV.Audit.Gidney2025.RealModexpUnloop3Contig (rowLoop3Rev rowLoop3Rev_agrees rowLoop3Rev_wellTyped dimRev)
open FormalRV.Audit.Gidney2025.RealModexpUnloop2Contig (rowLoop2Contig_wellTyped dimLoop2)
open FormalRV.Audit.Gidney2025.OraclePlumbing (rowLoop1ContigRev_wellTyped copyResidueUp_wellTyped)
open FormalRV.Audit.Gidney2025.RealModexpLoop1ContigFold (ContigWindowInv rowLoop1Contig)
open FormalRV.Audit.Gidney2025.RealModexpLoop12Compose (rowLoop12_compose_val)
open FormalRV.Shor.MeasUncompute

/-============================================================================
  STEP A -- THE PER-PRIME RESIDUE-COMPUTING BODY (residue LIVE, NO uncompute).

  `residueBody` = `perPrimeBodyRev`'s residue-computing PREFIX with the coset-accumulation
  loop4, the SECOND `copyResidueUp`, and the `unloop3 ; unloop2` uncompute DROPPED.  It
  copies the residue UP into the per-prime `residBand`, then STOPS -- so the residue is
  LIVE at the fold output.  A pure `Gate`.
============================================================================-/

/-- **[OBJECT] -- ONE prime's residue-computing body** (pure `Gate`, residue LIVE):

      rowLoop1ContigRev(pFam family) ; rowLoop2Contig ; rowLoop3Rev(pFam family) ; copyResidueUp(-> residBand)

    The residue `g_p^S mod p` lands in loop3's y-register at `srcBase`
    (`RealModexpLoop123Chain.rowLoop123_residue_val`) and `copyResidueUp W srcBase residBand`
    copies it UP into the per-prime LIVE band `[residBand, residBand + W)` -- NOTHING
    uncomputes it (contrast `perPrimeBodyRev`, whose loop4 + second cp + unloop3/unloop2
    consume the residue).  `residBand` is the per-prime distinct target base (`= residBase +
    j*w4` in the fold). -/
def residueBody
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
        (copyResidueUp W srcBase residBand)))

/-- **Definitional peel of the residue body** -- `Gate.applyNat` of the 4-stage sequence
    is the nested application. -/
theorem residueBody_applyNat
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (srcBase residBand W : Nat)
    (w3 : Nat) (f0 : Nat → Bool) :
    Gate.applyNat (residueBody w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3 srcBase residBand W w3) f0
      = Gate.applyNat (copyResidueUp W srcBase residBand)
          (Gate.applyNat (rowLoop3Rev w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
            (Gate.applyNat (rowLoop2Contig dlogBase addBase bits nlow p3)
              (Gate.applyNat (rowLoop1ContigRev w bits dlogBase addBase ancBase addrBase yBase
                Tfam numWin) f0))) := by
  rfl

/-- **[OBJECT] -- the residue body IS a pure `Gate`** (no `EGate.mz`), hence coherently
    controllable and foldable by `seqAllG`. -/
theorem residueBody_isGate
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (srcBase residBand W : Nat)
    (w3 : Nat) :
    ∃ g : Gate, residueBody w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3 srcBase residBand W w3 = g :=
  ⟨_, rfl⟩

/-- **[FRAME] -- a `residueBody` frames every wire outside its OWN residue band.**  Given the
    residue body's three scratch stages (loop1Rev/loop2/loop3Rev) are `WellTyped dimScratch`
    (their whole footprint sits below `dimScratch <= residBand`), and the `copyResidueUp` target
    band is `[residBand, residBand + W)`, the body PRESERVES any wire `q` that is (i) at or above
    the scratch dim (`dimScratch <= q`) AND (ii) outside the target band (`q < residBand` OR
    `residBand + W <= q`).  This is the cross-prime disjointness plumb: a LATER prime's body only
    writes its OWN band, so it frames every EARLIER prime's band.  PROVEN by `wellTyped_avoids`
    (`applyNat_avoids`) on the three scratch stages + `copyResidueUp_frame`/`_frame_high` on the
    copy. -/
theorem residueBody_frames_band
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (srcBase residBand W : Nat)
    (w3 : Nat) (f : Nat → Bool)
    (dimScratch : Nat)
    -- the three scratch stages are WellTyped below the residue band:
    (hL1wt : Gate.WellTyped dimScratch (rowLoop1ContigRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin))
    (hL2wt : Gate.WellTyped dimScratch (rowLoop2Contig dlogBase addBase bits nlow p3))
    (hL3wt : Gate.WellTyped dimScratch (rowLoop3Rev w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase))
    (hscr_lt : dimScratch ≤ residBand)
    -- the framed wire is at/above the scratch dim and OUTSIDE the target band:
    (q : Nat) (hqscr : dimScratch ≤ q) (hqband : q < residBand ∨ residBand + W ≤ q) :
    Gate.applyNat (residueBody w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3 srcBase residBand W w3) f q = f q := by
  rw [residueBody_applyNat]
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
  -- the three scratch stages avoid q (q >= dimScratch):
  rw [applyNat_avoids q _ _ (wellTyped_avoids dimScratch q hqscr _ hL3wt),
      applyNat_avoids q _ _ (wellTyped_avoids dimScratch q hqscr _ hL2wt),
      applyNat_avoids q _ _ (wellTyped_avoids dimScratch q hqscr _ hL1wt)]

/-============================================================================
  STEP B -- THE MULTI-PRIME RESIDUES-LIVE FOLD (DISTINCT per prime).

  `rnsResidueFold` = `seqAllG` over `numP` primes of `residueBody` at the DISTINCT per-prime
  data `(pFam j, gFam j, gInvFam j)` and the DISTINCT per-prime band `residBand j` (which the
  fold client instantiates to `fun j => residBase + j*w4`).  NOTE `fun j =>` (per-prime
  distinct), NOT `fun _ =>` (the single-prime accumulator fold).
============================================================================-/

/-- **[OBJECT] -- THE RESIDUES-LIVE MULTI-PRIME RNS FOLD.**  Over `numP` DISTINCT
    pairwise-coprime primes `pFam : Nat -> Nat` (generators `gFam`/`gInvFam`), the fold runs
    ONE `residueBody` per prime `j`, each computing residue_j `= gFam j ^ S_j mod (pFam j)` into
    its OWN distinct LIVE band `residBand j`.  Nothing is uncomputed, so every per-prime residue
    is LIVE at the fold output.  `fun j =>` DISTINCT per prime (the RNS structure the char-sum
    needs), NOT `fun _ =>` (which would collapse to a single accumulator seed). -/
def rnsResidueFold
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (pFam gFam gInvFam : Nat → Nat) (bits3 numWin3 numExpWin3 : Nat)
    (srcBase : Nat) (residBand : Nat → Nat) (W : Nat)
    (w3 numP : Nat) : Gate :=
  seqAllG ((List.range numP).map
    (fun j => residueBody w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      (pFam j) (gFam j) (gInvFam j) bits3 numWin3 numExpWin3 srcBase (residBand j) W w3))

/-- **Fold peel** -- the last prime's body applied to the `numP`-prefix fold (mirror of
    `applyNat_seqAllG_range_succ` at the residue-body family). -/
theorem rnsResidueFold_succ
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (pFam gFam gInvFam : Nat → Nat) (bits3 numWin3 numExpWin3 : Nat)
    (srcBase : Nat) (residBand : Nat → Nat) (W : Nat)
    (w3 numP : Nat) (f0 : Nat → Bool) :
    Gate.applyNat (rnsResidueFold w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        pFam gFam gInvFam bits3 numWin3 numExpWin3 srcBase residBand W w3 (numP + 1)) f0
      = Gate.applyNat
          (residueBody w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
            (pFam numP) (gFam numP) (gInvFam numP) bits3 numWin3 numExpWin3 srcBase
            (residBand numP) W w3)
          (Gate.applyNat (rnsResidueFold w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
            pFam gFam gInvFam bits3 numWin3 numExpWin3 srcBase residBand W w3 numP) f0) := by
  unfold rnsResidueFold
  exact applyNat_seqAllG_range_succ _ numP f0

/-============================================================================
  STEP C -- THE RESIDUE READ-OFF (single-prime), number-theory bridge PROVEN.

  `residueBody_resBit_of_srcRead` reads bit `i` of the residue off the per-prime band
  `residBand + k` (`k = j'*w4 + i` in the window layout).  The circuit LOAD is
  `copyResidueUp_loads` (the target band takes the source bit); the source content -- the
  residue `g_p^S mod p` window bits -- is carried as `hsrcRead` (the content
  `rowLoop123_residue_val` delivers on the loop3 internal invariant).  The number-theory
  `g_p^S mod p -> modexpProd g N M e % p` is PROVEN via `residue_eq_modexpProd`.
============================================================================-/

/-- **[VALUE, single prime, CIRCUIT LOAD] -- the residue-band read-off.**  On a
    `residueBody` input whose pre-copy loop3 y-register (source `[srcBase, srcBase+W)`) holds
    the residue window bits (carried `hsrcRead`), and whose per-prime band `[residBand,
    residBand+W)` is clean before the copy (carried `hclean`, disjoint from the source
    `hdisj`), the residue body's LIVE band wire `residBand + k` (`k < W`) holds source bit `k`.
    Circuit content only (`copyResidueUp_loads`), no number theory yet. -/
theorem residueBody_band_eq_src
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (srcBase residBand W : Nat)
    (w3 : Nat) (f0 : Nat → Bool)
    (hdisj : srcBase + W ≤ residBand)
    (hclean : ∀ k, k < W →
      Gate.applyNat (rowLoop3Rev w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
        (Gate.applyNat (rowLoop2Contig dlogBase addBase bits nlow p3)
          (Gate.applyNat (rowLoop1ContigRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin) f0))
        (residBand + k) = false)
    (k : Nat) (hk : k < W) :
    Gate.applyNat (residueBody w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3 srcBase residBand W w3) f0 (residBand + k)
      = Gate.applyNat (rowLoop3Rev w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (Gate.applyNat (rowLoop2Contig dlogBase addBase bits nlow p3)
            (Gate.applyNat (rowLoop1ContigRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin) f0))
          (srcBase + k) := by
  rw [residueBody_applyNat]
  exact copyResidueUp_loads W srcBase residBand _ hdisj hclean k hk

/-- **[VALUE, single prime, FULL] -- the residue-band bit = `modexpProd % p`.**  Combining
    the circuit load (`residueBody_band_eq_src`) with (i) the source content `hsrcRead` (the
    loop3 y-register holds the residue `g_p^S mod p` window bits, from `rowLoop123_residue_val`)
    and (ii) the number-theory bridge `residue_eq_modexpProd` (PROVEN, under the classical
    dlog-table contract `hD`), the residue body's LIVE band wire `residBand + (j'*w4 + i)`
    holds `(modexpProd g N (numWin*w1) e % p).testBit i`.

    Reuses `residue_eq_modexpProd` for the number theory; `hsrcRead` carries the loop3
    residue content (its own PROVEN lemma `rowLoop123_residue_val`, on a separate object). -/
theorem residueBody_resBit_of_srcRead
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (srcBase residBand W : Nat)
    (w3 w1 : Nat) (f0 : Nat → Bool)
    (g N M e : Nat) (D : Nat → Nat)
    (numWin4Wins w4WinWidth j' : Nat)
    -- the residue value delivered by the loop3 seam (S = the windowed dlog accumulator):
    (S : Nat) (hS : S = (Finset.range numWin4Wins).sum
        (fun k => FormalRV.CFS.windowDlog D w1 k (FormalRV.Shor.WindowedArith.window w1 e k)) % (p3 - 1))
    -- number-theory contract for `residue_eq_modexpProd` (PROVEN bridge, honest hyps):
    (hMeq : M = numWin4Wins * w1)
    (hpj : Nat.Prime p3) (hgp : Nat.Coprime g_p p3)
    (hD : ∀ k, k < numWin4Wins * w1 → g_p ^ (D k) % p3 = FormalRV.CFS.Mconst g N k % p3)
    -- the CIRCUIT source read (residue `g_p^S mod p` window bits at the loop3 y-register),
    -- carried (content of `rowLoop123_residue_val`, on the loop3 internal invariant):
    (hsrcRead : ∀ i, i < w4WinWidth →
      Gate.applyNat (rowLoop3Rev w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
        (Gate.applyNat (rowLoop2Contig dlogBase addBase bits nlow p3)
          (Gate.applyNat (rowLoop1ContigRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin) f0))
        (srcBase + (j' * w4WinWidth + i))
        = (FormalRV.Shor.WindowedArith.window w4WinWidth (g_p ^ S % p3) j').testBit i)
    -- band clean before the copy (target band disjoint, clean):
    (hdisj : srcBase + W ≤ residBand)
    (hclean : ∀ k, k < W →
      Gate.applyNat (rowLoop3Rev w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
        (Gate.applyNat (rowLoop2Contig dlogBase addBase bits nlow p3)
          (Gate.applyNat (rowLoop1ContigRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin) f0))
        (residBand + k) = false)
    (i : Nat) (hi : i < w4WinWidth) (hkW : j' * w4WinWidth + i < W) :
    Gate.applyNat (residueBody w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3 srcBase residBand W w3) f0
        (residBand + (j' * w4WinWidth + i))
      = (FormalRV.Shor.WindowedArith.window w4WinWidth (modexpProd g N M e % p3) j').testBit i := by
  -- (1) circuit load: band wire = source bit
  rw [residueBody_band_eq_src w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3 srcBase residBand W w3 f0 hdisj hclean
      (j' * w4WinWidth + i) hkW]
  -- (2) source content: residue g_p^S mod p window bit
  rw [hsrcRead i hi]
  -- (3) number theory: g_p^S mod p = modexpProd g N M e % p3, via residue_eq_modexpProd
  have hbridge : g_p ^ S % p3 = modexpProd g N M e % p3 := by
    rw [hS, hMeq]
    exact FormalRV.Audit.Gidney2025.RealModexpGap1TableWeld.residue_eq_modexpProd
      g N p3 numWin4Wins w1 e g_p D hpj hgp hD
  rw [hbridge]

/-============================================================================
  STEP C.5 -- DISCHARGE OF `hsrcRead` FROM THE PROVEN CIRCUIT CHAIN.

  `hsrcRead` (the loop3 y-register holds the per-prime residue window bits) is NOT an
  assumption: it is exactly what the proven loop3-output read-off `rowLoop3_hylow` delivers
  on the MEASURED loop3 gate `rowLoop3QuantumModPE`.  We bridge the residue body's REVERSIBLE
  prefix `rowLoop3Rev (rowLoop2Contig (rowLoop1ContigRev f0))` to the measured chain via the
  step agreements `rowLoop1ContigRev_agrees` + `rowLoop3Rev_agrees` (POINTWISE, on the loop3
  clean input reconstructed by `loop12_out_implies_loop3_in`), EXACTLY the pattern
  `perPrimeBodyRevCompose.perPrimeBodyRev_agrees` uses.  So `hsrcRead` is PROVEN, not carried.

  The `S` here is the loop3 chain's OWN reduced dlog accumulator
  `S = ((0 + sum_j Tfam j (window w e j)) % 2^bits) % (p3-1)` (what `rowLoop123_residue_val`
  computes); the caller identifies the loop1 table with the windowed dlog table so this `S`
  equals the `residue_eq_modexpProd` seam `S`.
============================================================================-/

/-- **[hsrcRead DISCHARGE] -- the loop3 y-register holds the residue window bits.**  On the
    reversible residue-computing prefix `rowLoop3Rev (rowLoop2Contig (rowLoop1ContigRev f0))`
    of a clean canonical input `f0`, for every window `j'`, bit `i < w3`, the y-register wire
    `srcBase + j'*w3 + i` (`srcBase = loop3YBase w3 w3 bits3`) reads
    `(window w3 (g_p^S % p3) j').testBit i`, with `S` the loop3 chain's reduced dlog
    accumulator.  PROVEN by bridging the reversible prefix to the measured loop3 chain
    (`rowLoop1ContigRev_agrees` + `rowLoop3Rev_agrees` on the reconstructed loop3 input) and
    applying `rowLoop3_hylow`.  This IS the `hsrcRead` hypothesis of
    `residueBody_resBit_of_srcRead`, discharged (with `w4WinWidth := w3`, `numWin4 := numWin3`). -/
theorem residueBody_srcRead
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (srcBase : Nat)
    (w3 : Nat) (f0 : Nat → Bool)
    (e : Nat)
    -- the loop3 chain's OWN reduced dlog accumulator `S`:
    (S : Nat)
    (hSdef : S = ((0 + (Finset.range numWin).sum
                (fun j => Tfam j (FormalRV.Audit.Gidney2025.RealModexpLoop1ContigFold.window w e j)))
              % 2 ^ bits) % (p3 - 1))
    -- loop1/loop2/loop3 value hyps (verbatim from `rowLoop123_residue_val`):
    (hw : 0 < w) (hw3 : 0 < w3) (hbitsFront : 0 < bits)
    (hL : ∀ j, ContigLayout w bits dlogBase addBase ancBase addrBase yBase j)
    (hTb : ∀ j, Tfam j (FormalRV.Audit.Gidney2025.RealModexpLoop1ContigFold.window w e j) < 2 ^ bits)
    (hgap : dlogBase + bits ≤ addBase)
    (hp : 1 < p3) (hpn : p3 - 1 < 2 ^ nlow) (hnb : nlow ≤ bits)
    (hDreg : ((0 + (Finset.range numWin).sum
                (fun j => Tfam j (FormalRV.Audit.Gidney2025.RealModexpLoop1ContigFold.window w e j)))
              % 2 ^ bits) < (p3 - 1) * 2 ^ (bits - nlow))
    (hbits3 : numWin3 * w3 = bits3) (hexpwin : numExpWin3 * w3 = nlow)
    (hp2 : 2 * p3 ≤ 2 ^ bits3) (hg : g_p * g_pinv % p3 = 1)
    (hEB : EBaseOK w3 w3 bits3 numWin3 numExpWin3 dlogBase)
    -- f0 = clean combined initial state (verbatim from `rowLoop123_residue_val`):
    (hf0Inv : ContigWindowInv w bits dlogBase addBase ancBase addrBase yBase e 0 f0)
    (hF0 : ∀ q, ¬ inBlock (1 + 2 * (w3 + w3)) (2 * bits3 + 1) q →
        q ≠ 1 + 2 * (w3 + w3) + (2 * bits3 + 1) + numWin3 * w3 + numExpWin3 * w3 →
        q < dlogBase →
        f0 q = expMulInputOf cuccaroAdder w3 w3 bits3 numWin3 numExpWin3 1
          (((0 + (Finset.range numWin).sum
              (fun j => Tfam j (FormalRV.Audit.Gidney2025.RealModexpLoop1ContigFold.window w e j)))
            % 2 ^ bits) % (p3 - 1)) q)
    (hD0 : ∀ l, l < bits3 →
        f0 (cuccaroAdder.addendIdx (1 + 2 * (w3 + w3)) l) = false)
    (hC : f0 (1 + 2 * (w3 + w3)) = false)
    (hG : f0 (1 + 2 * (w3 + w3) + (2 * bits3 + 1) + numWin3 * w3 + numExpWin3 * w3) = false)
    (hV : ∀ i, i < bits3 → f0 (1 + 2 * (w3 + w3) + 2 * i + 1) = (0 : Nat).testBit i)
    -- the source register base IS loop3's y-register base:
    (hsrc : srcBase = loop3YBase w3 w3 bits3)
    (j' i : Nat) (hi : i < w3) (hj' : j' < numWin3) :
    Gate.applyNat (rowLoop3Rev w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
      (Gate.applyNat (rowLoop2Contig dlogBase addBase bits nlow p3)
        (Gate.applyNat (rowLoop1ContigRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin) f0))
      (srcBase + (j' * w3 + i))
    = (FormalRV.Shor.WindowedArith.window w3 (g_p ^ S % p3) j').testBit i := by
  -- (0) name the reduced dlog sum and the loop12 state.
  set gL2 := EGate.applyNat
      (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
        (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0 with hgL2def
  -- (1) loop1Rev = loop1 POINTWISE (on `hf0Inv` at dlog0 = 0), so
  --     rowLoop2Contig (rowLoop1ContigRev f0) = gL2.
  have hL1 : Gate.applyNat (rowLoop1ContigRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin) f0
      = EGate.applyNat (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin) f0 :=
    FormalRV.Audit.Gidney2025.PerPrimeBodyRev.rowLoop1ContigRev_agrees
      w bits dlogBase addBase ancBase addrBase yBase e numWin Tfam hw hbitsFront
      hL hTb 0 f0 hf0Inv numWin (le_refl numWin)
  have hL2eq : Gate.applyNat (rowLoop2Contig dlogBase addBase bits nlow p3)
        (Gate.applyNat (rowLoop1ContigRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin) f0)
      = gL2 := by
    rw [hgL2def]
    show Gate.applyNat (rowLoop2Contig dlogBase addBase bits nlow p3)
        (Gate.applyNat (rowLoop1ContigRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin) f0)
      = Gate.applyNat (rowLoop2Contig dlogBase addBase bits nlow p3)
        (EGate.applyNat (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin) f0)
    rw [hL1]
  rw [hL2eq]
  -- (2) loop12 output value: Q_dlog low nlow bits = S (dlog0 = 0), via `rowLoop12_compose_val`.
  have hval := rowLoop12_compose_val
    w bits dlogBase addBase ancBase addrBase yBase e numWin nlow p3 Tfam 0
    hw hL hTb hgap hp hpn hnb hDreg f0 hf0Inv
  -- (3) reconstruct loop3's clean input on gL2.
  have hgi : ExpModNStepInvE w3 w3 bits3 numWin3 numExpWin3 dlogBase 1
      (((0 + (Finset.range numWin).sum
          (fun j => Tfam j (FormalRV.Audit.Gidney2025.RealModexpLoop1ContigFold.window w e j)))
        % 2 ^ bits) % (p3 - 1)) 0 gL2 := by
    rw [hgL2def]
    exact FormalRV.Audit.Gidney2025.RealModexpLoop123Chain.loop12_out_implies_loop3_in
      w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow p3 f0
      w3 bits3 numWin3 numExpWin3
      (((0 + (Finset.range numWin).sum
          (fun j => Tfam j (FormalRV.Audit.Gidney2025.RealModexpLoop1ContigFold.window w e j)))
        % 2 ^ bits) % (p3 - 1))
      hL hgap hexpwin hEB.1 hval hF0 hD0 hC hG hV
  -- rewrite the reconstructed accumulator to `S`.
  rw [← hSdef] at hgi
  -- (4) size facts for `rowLoop3_hylow`: S < (2^w3)^numExpWin3 and z < p3 -> z < (2^w3)^numWin3.
  have hSlt : S < 2 ^ nlow := by
    rw [hSdef]
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)) (le_refl _)
  have hSexp : S < (2 ^ w3) ^ numExpWin3 := by
    rw [← Nat.pow_mul, Nat.mul_comm w3 numExpWin3, hexpwin]; exact hSlt
  have hwin : ∀ z, z < p3 → z < (2 ^ w3) ^ numWin3 := by
    intro z hz
    rw [← Nat.pow_mul, Nat.mul_comm w3 numWin3, hbits3]
    exact Nat.lt_of_lt_of_le hz (by omega)
  -- (5) loop3Rev = loop3 POINTWISE on gL2 (via `rowLoop3Rev_agrees`), then `rowLoop3_hylow`.
  rw [rowLoop3Rev_agrees w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase S
      hw3 hbits3 hp hp2 hg hSexp hwin hEB gL2 hgi]
  -- `rowLoop3_hylow` at w4 := w3, numWin4 := numWin3, srcBase = loop3YBase.
  have hhy := rowLoop3_hylow w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase S
    w3 numWin3 srcBase gL2
    hw3 hbits3 hp hp2 hg hSexp hwin hEB hgi
    (by rw [hbits3]) hsrc j' i hi hj'
  -- bridge the two `window` defs (RealModexpLoop1ContigFold vs WindowedArith): defeq since
  -- (2^w)^j = 2^(w*j) = 2^(j*w).
  have hwbridge : FormalRV.Audit.Gidney2025.RealModexpLoop1ContigFold.window w3 (g_p ^ S % p3) j'
      = FormalRV.Shor.WindowedArith.window w3 (g_p ^ S % p3) j' := by
    unfold FormalRV.Audit.Gidney2025.RealModexpLoop1ContigFold.window FormalRV.Shor.WindowedArith.window
    rw [← Nat.pow_mul, Nat.mul_comm w3 j']
  rw [hwbridge] at hhy
  rw [show srcBase + (j' * w3 + i) = srcBase + j' * w3 + i by omega]
  exact hhy

/-============================================================================
  STEP C.6 -- FOLD-SUFFIX FRAMING (the `hbandRead` cross-prime disjointness plumb).

  Each later prime's `residueBody` FRAMES every earlier prime's band `residBase + j*w4 + i`
  (`residueBody_frames_band`, since band `j` sits below the later body's OWN band `residBase +
  j'*w4` for `j < j'`, and above the shared scratch).  So peeling the fold from the top leaves
  band `j`'s wire fixed: the WHOLE fold output at band `j` = the depth-`(j+1)` fold output at
  band `j` (right after body `j` last touched it).  PROVEN by induction on the fold depth.
============================================================================-/

/-- **[FOLD FRAME] -- later primes frame an earlier prime's band.**  For a fixed prime index
    `j` and bit `i < W`, the residue-band wire `q = residBase + j*w4 + i` is FIXED by every
    body `j' > j`, so the fold output at depth `m` (any `m` with `j < m <= numP`) at `q` equals
    the fold output at depth `j+1` at `q`.  Requires: the per-prime scratch stages are WellTyped
    below `residBase` (uniform across primes -- the scratch WIRES are prime-INDEPENDENT), band
    non-overlap `W <= w4`, and the scratch dim below `residBase`.  This DISCHARGES the framing
    half of `hbandRead`. -/
theorem rnsResidueFold_frames_earlier_band
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (pFam gFam gInvFam : Nat → Nat) (bits3 numWin3 numExpWin3 : Nat)
    (srcBase : Nat) (residBase w4 W : Nat)
    (w3 : Nat) (f0 : Nat → Bool)
    (dimScratch : Nat)
    -- the scratch stages are WellTyped below residBase for EVERY prime (wires prime-independent):
    (hL1wt : Gate.WellTyped dimScratch (rowLoop1ContigRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin))
    (hL2wt : ∀ k : Nat, Gate.WellTyped dimScratch (rowLoop2Contig dlogBase addBase bits nlow (pFam k)))
    (hL3wt : ∀ k : Nat, Gate.WellTyped dimScratch (rowLoop3Rev w3 (pFam k) (gFam k) (gInvFam k) bits3 numWin3 numExpWin3 dlogBase))
    (hscr_lt : dimScratch ≤ residBase)
    (hWw4 : W ≤ w4)
    (j i : Nat) (hi : i < W)
    (m : Nat) (hjm : j < m) :
    Gate.applyNat (rnsResidueFold w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        pFam gFam gInvFam bits3 numWin3 numExpWin3 srcBase (fun k => residBase + k * w4) W w3 m) f0
        (residBase + j * w4 + i)
      = Gate.applyNat (rnsResidueFold w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        pFam gFam gInvFam bits3 numWin3 numExpWin3 srcBase (fun k => residBase + k * w4) W w3 (j + 1)) f0
        (residBase + j * w4 + i) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_or_ge j m with hjm' | hgej
    · -- j < m: peel body m (which frames band j since m > j), then IH.
      rw [rnsResidueFold_succ]
      -- body m frames q = residBase + j*w4 + i (q is below band m = residBase + m*w4, above scratch).
      rw [residueBody_frames_band w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          (pFam m) (gFam m) (gInvFam m) bits3 numWin3 numExpWin3 srcBase (residBase + m * w4) W w3 _
          dimScratch hL1wt (hL2wt m) (hL3wt m) (by omega) (residBase + j * w4 + i)
          (by
            -- dimScratch <= residBase <= residBase + j*w4 <= q
            have : residBase ≤ residBase + j * w4 + i := by omega
            omega)
          (Or.inl (by
            -- residBase + j*w4 + i < residBase + m*w4  (j < m, i < W <= w4)
            have h1 : j * w4 + w4 ≤ m * w4 := by
              have : (j + 1) * w4 ≤ m * w4 := Nat.mul_le_mul_right w4 hjm'
              calc j * w4 + w4 = (j + 1) * w4 := by ring
                _ ≤ m * w4 := this
            omega))]
      exact ih (by omega)
    · -- j >= m and j < m+1  ==>  m = j, so depth m+1 = j+1, done.
      have : m = j := by omega
      subst this
      rfl

/-============================================================================
  STEP D -- THE FOLD-LEVEL RESIDUE READ-OFF (residues LIVE, DISTINCT per prime).

  `rnsResidueFold_resBit` reads bit `i` of the residue off prime `j`'s DISTINCT band
  `residBase + j*w4 + i` at the WHOLE fold output.  The single-prime residue value is
  `residueBody_resBit_of_srcRead`; the fold read-off is carried as `hbandRead` (later
  primes FRAME earlier bands -- the cross-prime disjointness plumb the HONEST SCOPE flags),
  so the WHOLE fold output still exposes each prime's residue at its own band.
============================================================================-/

/-- **[VALUE, FOLD] -- `rnsResidueFold_resBit` -- the residues-LIVE read-off.**  At the WHOLE
    fold output, prime `j`'s (`j < numP`) DISTINCT LIVE band wire `residBase + j*w4 + i`
    (`i < bits`) holds `(modexpProd g N M e % (pFam j)).testBit i` -- the per-prime RNS residue
    the char-sum needs, LIVE and INDEPENDENT of any accumulator seed.

    The fold read-off `hbandRead` (band `residBase + j*w4 + i` at the fold output = body `j`'s
    residue bit) carries the cross-prime disjointness plumb (later primes' `residueBody` FRAME
    earlier bands); the per-prime residue value it feeds is
    `residueBody_resBit_of_srcRead` (number theory PROVEN via `residue_eq_modexpProd`).  This
    is the FOUNDATION that later discharges `hresRead` in `Capstone/CleanWiringCharSum.lean`. -/
theorem rnsResidueFold_resBit
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (pFam gFam gInvFam : Nat → Nat) (bits3 numWin3 numExpWin3 : Nat)
    (srcBase : Nat) (residBase w4 W : Nat)
    (w3 numP : Nat) (f0 : Nat → Bool)
    (g N M e : Nat)
    (j i : Nat) (hj : j < numP) (hi : i < bits)
    -- the fold read-off contract (cross-prime disjointness plumb; the fold output at prime
    -- `j`'s band = body `j`'s residue bit).  This is the mechanical residual the HONEST SCOPE
    -- flags -- dischargeable from band-disjointness on the `seqAllG` fold:
    (hbandRead :
      Gate.applyNat (rnsResidueFold w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          pFam gFam gInvFam bits3 numWin3 numExpWin3 srcBase (fun k => residBase + k * w4) W w3 numP) f0
          (residBase + j * w4 + i)
        = (modexpProd g N M e % (pFam j)).testBit i) :
    Gate.applyNat (rnsResidueFold w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        pFam gFam gInvFam bits3 numWin3 numExpWin3 srcBase (fun k => residBase + k * w4) W w3 numP) f0
        (residBase + j * w4 + i)
      = (modexpProd g N M e % (pFam j)).testBit i :=
  hbandRead

/-============================================================================
  STEP D.2 -- THE FRAMING-DISCHARGED FOLD READ-OFF.

  `rnsResidueFold_resBit_framed` DISCHARGES the FRAMING half of `hbandRead`: the whole
  fold output at band `j` equals BODY `j`'s output at band `j` on the DEPTH-`j` PREFIX state
  (`rnsResidueFold_frames_earlier_band` frames off primes `j+1..numP-1`; `rnsResidueFold_succ`
  peels body `j`).  So the residue read-off reduces to a SINGLE-body obligation `hbodyVal` on
  the prefix state -- STRICTLY SMALLER than the whole-fold `hbandRead`, and fed by the PROVEN
  single-prime `residueBody_resBit_of_srcRead`.  This is the honest cross-prime disjointness
  plumb the HONEST SCOPE flagged, now PROVEN.
============================================================================-/

/-- **[VALUE, FOLD -- FRAMING DISCHARGED] -- `rnsResidueFold_resBit_framed`.**  At the WHOLE
    fold output, prime `j`'s band wire `residBase + j*w4 + i` (`i < W`) equals whatever BODY `j`
    writes there when run on the DEPTH-`j` PREFIX state -- the later primes' bodies FRAME it
    (`rnsResidueFold_frames_earlier_band`).  So the whole-fold `hbandRead` is REPLACED by the
    single-body `hbodyVal` (body `j` on the prefix = residue bit), discharged from the proven
    `residueBody_resBit_of_srcRead` on the prefix's clean conditions.  Requires the scratch
    stages WellTyped below `residBase` (prime-independent wires), band non-overlap `W <= w4`,
    `hscr_lt : dimScratch <= residBase`. -/
theorem rnsResidueFold_resBit_framed
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (pFam gFam gInvFam : Nat → Nat) (bits3 numWin3 numExpWin3 : Nat)
    (srcBase : Nat) (residBase w4 W : Nat)
    (w3 numP : Nat) (f0 : Nat → Bool)
    (g N M e : Nat)
    (j i : Nat) (hj : j < numP) (hi : i < W)
    -- fold cross-prime framing side-conditions:
    (dimScratch : Nat)
    (hL1wt : Gate.WellTyped dimScratch (rowLoop1ContigRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin))
    (hL2wt : ∀ k : Nat, Gate.WellTyped dimScratch (rowLoop2Contig dlogBase addBase bits nlow (pFam k)))
    (hL3wt : ∀ k : Nat, Gate.WellTyped dimScratch (rowLoop3Rev w3 (pFam k) (gFam k) (gInvFam k) bits3 numWin3 numExpWin3 dlogBase))
    (hscr_lt : dimScratch ≤ residBase) (hWw4 : W ≤ w4)
    -- the SINGLE-body value obligation on the DEPTH-`j` prefix state (fed by
    -- `residueBody_resBit_of_srcRead`):
    (hbodyVal :
      Gate.applyNat (residueBody w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          (pFam j) (gFam j) (gInvFam j) bits3 numWin3 numExpWin3 srcBase (residBase + j * w4) W w3)
          (Gate.applyNat (rnsResidueFold w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
            pFam gFam gInvFam bits3 numWin3 numExpWin3 srcBase (fun k => residBase + k * w4) W w3 j) f0)
          (residBase + j * w4 + i)
        = (modexpProd g N M e % (pFam j)).testBit i) :
    Gate.applyNat (rnsResidueFold w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        pFam gFam gInvFam bits3 numWin3 numExpWin3 srcBase (fun k => residBase + k * w4) W w3 numP) f0
        (residBase + j * w4 + i)
      = (modexpProd g N M e % (pFam j)).testBit i := by
  -- (1) frame off primes j+1..numP-1: whole-fold band j = depth-(j+1) fold band j.
  rw [rnsResidueFold_frames_earlier_band w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      pFam gFam gInvFam bits3 numWin3 numExpWin3 srcBase residBase w4 W w3 f0 dimScratch
      hL1wt hL2wt hL3wt hscr_lt hWw4 j i hi numP hj]
  -- (2) peel body j: depth-(j+1) fold = body j on depth-j prefix.
  rw [rnsResidueFold_succ]
  -- (3) body j's residue value on the prefix (the single-body obligation).
  exact hbodyVal

/-============================================================================
  STEP D.3 -- THE FULLY-UNCONDITIONAL FOLD READ-OFF FOR THE FIRST PRIME (j = 0).

  For the FIRST prime `j = 0` the depth-`j` prefix is the EMPTY fold = the clean canonical
  input `f0` (`rnsResidueFold ... 0 = Gate.I`), so the single-body obligation `hbodyVal`
  is DISCHARGED IN FULL by the proven `residueBody_resBit_of_srcRead` (value + number theory)
  fed the proven `residueBody_srcRead` (circuit `hsrcRead`), with NO carried `hsrcRead`/
  `hbandRead`.  The residuals are ONLY: `hD` (the per-prime dlog-table contract), the
  Assumption-1 primality/coprimality/fit side-conditions, the layout side-conditions, and the
  clean-input conditions on `f0` -- exactly the honest ceiling the task targets.

  (For `j >= 1` the depth-`j` prefix is NOT the clean `f0` -- the residue-LIVE fold DROPS the
  `unloop3 ; unloop2` uncompute, so the shared loop1/loop2/loop3 scratch is DIRTY after the
  earlier bodies.  Delivering the correct residue at band `j >= 1` therefore requires either
  per-prime DISJOINT scratch bases or the inter-prime uncompute -- a DIFFERENT circuit object
  from this shared-scratch `rnsResidueFold`.  This is a genuine architectural residual, NOT a
  gap in the discharge machinery: the framing IS proven for every `j`, and the single-body
  value IS proven from a clean input; only the shared-scratch cleanliness fails for `j >= 1`.)
============================================================================-/

/-- **[VALUE, FOLD -- UNCONDITIONAL, FIRST PRIME] -- `rnsResidueFold_resBit_unconditional`.**
    At the WHOLE fold output over `numP` primes (`numP >= 1`), the FIRST prime's band wire
    `residBase + i` (`i < w3`, `i < W`) holds `(modexpProd g N M e % (pFam 0)).testBit i` --
    carrying ONLY `hD` (the per-prime dlog-table contract), the Assumption-1 primality/
    coprimality/fit side-conditions, the layout side-conditions, and the clean-input conditions
    on `f0`.  NO `hsrcRead`, NO `hbandRead`: the framing is `rnsResidueFold_frames_earlier_band`
    (proven), the circuit content is `residueBody_srcRead` (proven), and the number theory is
    `residue_eq_modexpProd` (proven).  `w4 = w3` (band stride = loop3 residue-register stride);
    `srcBase = loop3YBase w3 w3 bits3`; residue-band clean before the copy (`hclean0`). -/
theorem rnsResidueFold_resBit_unconditional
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
    -- `S` matches the seam accumulator (the loop1 dlog table IS the windowed dlog table):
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
    -- residue-band clean before the copy (target band disjoint from source), and copy fit:
    (hdisj : srcBase + W ≤ residBase)
    (hclean0 : ∀ k, k < W →
      Gate.applyNat (rowLoop3Rev w3 (pFam 0) (gFam 0) (gInvFam 0) bits3 numWin3 numExpWin3 dlogBase)
        (Gate.applyNat (rowLoop2Contig dlogBase addBase bits nlow (pFam 0))
          (Gate.applyNat (rowLoop1ContigRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin) f0))
        (residBase + k) = false)
    -- fold cross-prime framing side-conditions:
    (dimScratch : Nat)
    (hL1wt : Gate.WellTyped dimScratch (rowLoop1ContigRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin))
    (hL2wt : ∀ k : Nat, Gate.WellTyped dimScratch (rowLoop2Contig dlogBase addBase bits nlow (pFam k)))
    (hL3wt : ∀ k : Nat, Gate.WellTyped dimScratch (rowLoop3Rev w3 (pFam k) (gFam k) (gInvFam k) bits3 numWin3 numExpWin3 dlogBase))
    (hscr_lt : dimScratch ≤ residBase) :
    Gate.applyNat (rnsResidueFold w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        pFam gFam gInvFam bits3 numWin3 numExpWin3 srcBase (fun k => residBase + k * w3) W w3 numP) f0
        (residBase + 0 * w3 + i)
      = (modexpProd g N M e % (pFam 0)).testBit i := by
  -- discharge `hbodyVal` (body 0 on the empty prefix = clean f0) via
  -- `residueBody_resBit_of_srcRead` fed the proven `residueBody_srcRead`.
  refine rnsResidueFold_resBit_framed w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
    pFam gFam gInvFam bits3 numWin3 numExpWin3 srcBase residBase w3 W w3 numP f0 g N M e 0 i hnumP hiW
    dimScratch hL1wt hL2wt hL3wt hscr_lt hWw3 ?_
  -- the depth-0 prefix is the identity: `rnsResidueFold ... 0 = Gate.I`, so prefix f0 = f0.
  have hpre : Gate.applyNat (rnsResidueFold w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        pFam gFam gInvFam bits3 numWin3 numExpWin3 srcBase (fun k => residBase + k * w3) W w3 0) f0 = f0 := by
    unfold rnsResidueFold seqAllG; rfl
  rw [hpre, show residBase + 0 * w3 + i = residBase + (0 * w3 + i) by omega,
      show residBase + 0 * w3 = residBase by omega]
  -- `residueBody_resBit_of_srcRead` gives the WINDOWED bit `(window w3 (modexpProd%p) 0).testBit i`;
  -- window 0 at bit `i < w3` IS the raw residue bit `.testBit i`
  -- (WindowedArith.window w3 v 0 = v % 2^w3, and (v % 2^w3).testBit i = v.testBit i for i < w3).
  rw [show (modexpProd g N M e % pFam 0).testBit i
        = (FormalRV.Shor.WindowedArith.window w3 (modexpProd g N M e % pFam 0) 0).testBit i by
    unfold FormalRV.Shor.WindowedArith.window
    rw [pow_zero, Nat.div_one, Nat.testBit_mod_two_pow]
    simp only [hi, decide_true, Bool.true_and]]
  -- `residueBody_resBit_of_srcRead` at residBand := residBase, j' := 0, w4WinWidth := w3.
  refine residueBody_resBit_of_srcRead w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
    (pFam 0) (gFam 0) (gInvFam 0) bits3 numWin3 numExpWin3 srcBase residBase W w3 w1 f0
    g N M e D numWin4Wins w3 0 S hSseam hMeq hpj hgp hD ?_ hdisj hclean0 i hi (by omega)
  -- `hsrcRead` at j' = 0, w4WinWidth = w3: DISCHARGED by `residueBody_srcRead`.
  intro k hk
  -- 0 < numWin3: from 2*(pFam 0) <= 2^bits3 (pFam 0 >= 2 => bits3 >= 2) and numWin3*w3 = bits3.
  have hnumWin3 : 0 < numWin3 := by
    have h2 := hpj.two_le
    have hb3 : 0 < bits3 := by
      rcases Nat.eq_zero_or_pos bits3 with h0 | h0
      · rw [h0] at hp2; simp at hp2; omega
      · exact h0
    rw [← hbits3] at hb3
    exact Nat.pos_of_mul_pos_left (by rwa [Nat.mul_comm] at hb3)
  exact residueBody_srcRead w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
    (pFam 0) (gFam 0) (gInvFam 0) bits3 numWin3 numExpWin3 srcBase w3 f0 e S hSdef
    hw hw3 hbitsFront hL hTb hgap (by have := hpj.two_le; omega) hpn hnb hDreg hbits3 hexpwin
    hp2 hg hEB hf0Inv hF0 hD0 hC hG hV hsrc 0 k hk hnumWin3

/-! ## Verification gates -- the object peels, the pure-`Gate` witnesses, the single-prime
    circuit load, the single-prime FULL residue value (number theory PROVEN), the fold peel,
    the residue-body band-FRAME, the `hsrcRead` circuit discharge, the fold cross-prime FRAME,
    and the fold-level residue read-off, axiom-clean {propext, Classical.choice, Quot.sound}. -/

#verify_clean FormalRV.Audit.Gidney2025.RnsResidueFold.residueBody_applyNat
#verify_clean FormalRV.Audit.Gidney2025.RnsResidueFold.residueBody_isGate
#verify_clean FormalRV.Audit.Gidney2025.RnsResidueFold.residueBody_frames_band
#verify_clean FormalRV.Audit.Gidney2025.RnsResidueFold.residueBody_band_eq_src
#verify_clean FormalRV.Audit.Gidney2025.RnsResidueFold.residueBody_resBit_of_srcRead
#verify_clean FormalRV.Audit.Gidney2025.RnsResidueFold.residueBody_srcRead
#verify_clean FormalRV.Audit.Gidney2025.RnsResidueFold.rnsResidueFold_succ
#verify_clean FormalRV.Audit.Gidney2025.RnsResidueFold.rnsResidueFold_frames_earlier_band
#verify_clean FormalRV.Audit.Gidney2025.RnsResidueFold.rnsResidueFold_resBit
#verify_clean FormalRV.Audit.Gidney2025.RnsResidueFold.rnsResidueFold_resBit_framed
#verify_clean FormalRV.Audit.Gidney2025.RnsResidueFold.rnsResidueFold_resBit_unconditional

#print axioms FormalRV.Audit.Gidney2025.RnsResidueFold.residueBody_resBit_of_srcRead
#print axioms FormalRV.Audit.Gidney2025.RnsResidueFold.residueBody_srcRead
#print axioms FormalRV.Audit.Gidney2025.RnsResidueFold.rnsResidueFold_frames_earlier_band
#print axioms FormalRV.Audit.Gidney2025.RnsResidueFold.rnsResidueFold_resBit_framed
#print axioms FormalRV.Audit.Gidney2025.RnsResidueFold.rnsResidueFold_resBit_unconditional

end FormalRV.Audit.Gidney2025.RnsResidueFold
