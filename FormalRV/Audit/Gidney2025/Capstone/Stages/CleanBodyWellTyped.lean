/-
  FormalRV.Audit.Gidney2025.CleanBodyWellTyped
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- REBUILD-SHOR: WellTyped + Avoids + per-stage
  SwapOffQBand inputs for the CLEAN (garbage-FREE) per-prime BODY
  `PerPrimeBodyFullRev.perPrimeBodyFullRev`.

  ## WHY

  `PerPrimeBodyFullRev.perPrimeBodyFullRev` is the 8-stage seed-clean reversible
  per-prime body

      loop1Rev ; loop2 ; loop3Rev ; cp ; loop4[FullRev] ; cp ; unloop3 ; unloop2

  whose loop4 stage is the GARBAGE-FREE `Loop4FullRev.rowLoop4ContigFullRev`.  Three
  downstream consumers (`CleanUpperChain.perPrimeBodyFullRevFold_wellTyped`,
  `..._avoids_exponent`, `..._avoids_scratch`; the select-pin's `hbwt`/`hbe`/`hbs`; the
  per-stage `SwapOffQBand` inputs of `PerPrimeBodyFullRev.perPrimeBodyFullRev_swapOffQBand`)
  all need the SAME missing lemma: the CLEAN body is `Gate.WellTyped dim`.

  The GARBAGE twin already has `OraclePlumbing.perPrimeBodyRev_wellTyped`, but its loop4
  stage is the Bennett-garbage `rowLoop4ContigRev` (via `rowLoop4ContigRev_wellTyped`).  The
  CLEAN loop4 stage `rowLoop4ContigFullRev` has NO WellTyped lemma anywhere, because its
  windows use extra internal scratch (`tPos`/`cmpBase`/`cadBase`/`tancBase`) and the
  fully-reversible reduce comparator sandwich.  So this file BUILDS that loop4 WellTyped
  chain bottom-up and composes the whole clean body.

  ## What THIS file delivers

    * [PART 1] the loop4-FullRev WellTyped chain (all NEW):
      `tRead_wellTyped`, `contigLookupSubStepAddRev_wellTyped`,
      `contigReduceGateFullRev_wellTyped`, `contigLookupSubStepFullRev_wellTyped`,
      `rowLoop4ContigFullRev_wellTyped` -- each composed from the EXISTING primitive
      WellTyped lemmas (`unaryQROMAtRev_wellTyped`, `contigWindowAddStepRev_wellTyped`,
      `prepMasked_wellTyped`, `relocated_wellTyped`, `borrowCompare_wellTyped`,
      `ContigReduceFullRev.reverse_wellTyped`, `seqAllG_wellTyped`).  MIRRORS the
      garbage twin's `contigLookupSubStepRev_wellTyped`/`rowLoop4ContigRev_wellTyped`.

    * [PART 2] `perPrimeBodyFullRev_wellTyped` -- the whole 8-stage clean body is
      `Gate.WellTyped dim`, composing the per-stage WellTyped (loop1Rev/loop4-FullRev folds;
      loop2/loop3Rev/unloop3/unloop2 at their native `dimLoop2`/`dimRev`, lifted via
      `Gate.wellTyped_le`; two `copyResidueUp` via `copyResidueUp_wellTyped`).  MIRROR of
      `OraclePlumbing.perPrimeBodyRev_wellTyped` for the CLEAN body.

    * [PART 3] the select-pin's fold `hbwt`/`hbe`/`hbs`, bundled by
      `ourCleanFold_wellTyped_and_avoids`: feed `perPrimeBodyFullRev_wellTyped` into
      `CleanUpperChain.perPrimeBodyFullRevFold_wellTyped` for `hbwt`, and into
      `..._avoids_exponent`/`..._avoids_scratch` for `hbe`/`hbs` (under the placement
      chain `dimBody <= eBase`, `eBase + ellm <= scratch`, `scratch + ellm <= dim`).

    * [PART 4] the per-stage `SwapOffQBand` inputs of
      `PerPrimeBodyFullRev.perPrimeBodyFullRev_swapOffQBand` -- the band-avoiding stages
      (loop1Rev/loop2/loop3Rev/unloop3/unloop2) are discharged from their stage WellTyped via
      `GeneralPUpperChain.swapOffQBand_of_avoids` (they act strictly BELOW `accBase`), and
      `copyResidueUp` from a direct band-avoidance (it only touches the `qResBase` block,
      disjoint from the `Q_result` band `[accBase, accBase+(n+1))`).  The loop4 stage's
      SwapOffQBand is the CALLER-supplied `hloop4` -- for the CLEAN body a genuine THEOREM
      via `PerPrimeBodyFullRev.rowLoop4ContigFullRev_seedSwap_of_clean`, so it is NOT
      discharged here (it is not band-avoiding; it touches `Q_result`).  We package the
      body's SwapOffQBand `perPrimeBodyFullRev_swapOffQBand_of_layout` under layout
      side-conditions + the loop4 hypothesis, and derive the 6 band-avoiding factors here.

  ## HONEST SCOPE

  All of PART 1/2/3 is pure layout plumbing -- WellTyped compose + `wellTyped_avoids`.  PART 4
  discharges the SIX band-avoiding per-stage SwapOffQBand factors of the body's compose; the
  loop4 factor is NOT band-avoiding (it is the SOLE Q_result-toucher) and is DISCHARGED
  ELSEWHERE by `rowLoop4ContigFullRev_seedSwap_of_clean` -- carried as one hypothesis
  `hloop4`, exactly as `perPrimeBodyFullRev_swapOffQBand` already carries it.  PARAMETERIZED
  general `w4` and general `P`.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter, no false weld.
  ASCII-only comments.  NOT wired into any aggregate root; does NOT edit any existing theorem.
-/
import FormalRV.Verifier.ProofGate
-- ★ The FIRST `FormalRV.Contract` import anywhere under `Audit/Gidney2025/` (0 of 111 modules used
-- the obligation layer before this).  Here it buys the generic LOOP rule; the rest of the
-- vocabulary migration is a separate, larger job.
import FormalRV.Contract.Transfer
import FormalRV.Audit.Gidney2025.Modexp.PerPrimeRev.PerPrimeBodyFullRev
import FormalRV.Audit.Gidney2025.Capstone.CleanUpperChain
import FormalRV.Audit.Gidney2025.Modexp.Loop4Coh.ContigReduceFullRev

set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

namespace FormalRV.Audit.Gidney2025.CleanBodyWellTyped

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.GidneyInPlace.GateReversible (Gate.reverse)
open FormalRV.CFS (Avoids wellTyped_avoids)
open FormalRV.Audit.Gidney2025.RealModexpLoop3EBase (EBaseOK)
open FormalRV.Audit.GidneyEkera2021.ModExpAtUnmul (seqAllG seqAllG_wellTyped unaryQROMAtRev_wellTyped QROMRevWT)
open FormalRV.Audit.Gidney2025.RealModexpLoop2Contig (prepMasked rowLoop2Contig)
open FormalRV.Audit.Gidney2025.RealModexpUnloop2Contig (dimLoop2 unloop2Contig unloop2Contig_wellTyped
  rowLoop2Contig_wellTyped prepMasked_wellTyped)
open FormalRV.Audit.Gidney2025.RealModexpUnloop3Contig (unloop3Contig unloop3Contig_wellTyped
  rowLoop3Rev rowLoop3Rev_wellTyped dimRev)
open FormalRV.Audit.Gidney2025.RealModexpPerPrimeDisjoint (copyResidueUp copyResidueUp_frame)
open FormalRV.Audit.Gidney2025.OraclePlumbing (copyResidueUp_wellTyped contigWindowAddStepRev_wellTyped
  rowLoop1ContigRev_wellTyped)
open FormalRV.Audit.Gidney2025.ContigReduceFullRev (borrowCompare borrowCompare_wellTyped
  contigReduceGateFullRev reverse_wellTyped)
open FormalRV.Audit.Gidney2025.Loop4FullRev (tRead contigLookupSubStepFullRev rowLoop4ContigFullRev)
open FormalRV.Audit.Gidney2025.PerPrimeBodyRev (rowLoop1ContigRev contigLookupSubStepAddRev
  contigWindowAddStepRev)
open FormalRV.Audit.Gidney2025.PerPrimeBodyFullRev (perPrimeBodyFullRev)
open FormalRV.Audit.Gidney2025.GeneralPUpperChain (SwapOffQBand swapOffQBand_of_avoids)

/-============================================================================
  PART 1 -- THE loop4-FullRev WellTyped CHAIN (all NEW; mirror of the garbage twin's
  `contigLookupSubStepRev_wellTyped`/`rowLoop4ContigRev_wellTyped`).
============================================================================-/

/-- **`tRead` is well-typed** at `dim`.  `tRead` is a `unaryQROMAtRev` whose word register
    is `tPos` (width `n+1`), address is the residue window `residBase + j*w4` (width `w4`),
    ancilla is `tancBase`, control `0`.  Discharged by `unaryQROMAtRev_wellTyped` under the
    `QROMRevWT` layout (all disjoint; the residue-address / t-word / tanc-ancilla ordering
    is exactly the `Loop4FullRevLayout` disjointness). -/
theorem tRead_wellTyped
    (w4 n tPos tancBase residBase : Nat) (T : Nat → Nat) (trunc j dim : Nat)
    (h0 : 0 < dim)
    (htanc_dim : tancBase + w4 ≤ dim)
    (hresid_dim : residBase + j * w4 + w4 ≤ dim)
    (htpos_dim : tPos + (n + 1) ≤ dim)
    (htanc_resid : tancBase + w4 ≤ residBase + j * w4 ∨ residBase + j * w4 + w4 ≤ tancBase)
    (htpos_resid : tPos + (n + 1) ≤ residBase + j * w4 ∨ residBase + j * w4 + w4 ≤ tPos)
    (htanc_tpos : tancBase + w4 ≤ tPos ∨ tPos + (n + 1) ≤ tancBase)
    (htpos_pos : 0 < tPos) (htanc_pos : 0 < tancBase) (hresid_pos : 0 < residBase + j * w4) :
    Gate.WellTyped dim (tRead w4 n tPos tancBase residBase T trunc j) := by
  -- `tRead` = `unaryQROMAtRev (fun i => tPos + i) (n+1) (reducedTable T trunc)
  --            (residBase + j*w4) tancBase w4 0 0`.
  have hQ : QROMRevWT (fun i => tPos + i) (n + 1) (residBase + j * w4) tancBase w4 0 dim := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · omega                                        -- ctrl(0) < dim
    · intro i hi; omega                            -- addr_lt : (residBase+j*w4)+i < dim
    · intro i hi; omega                            -- anc_lt  : tancBase + i < dim
    · intro k hk; omega                            -- word_lt : tPos + k < dim
    · intro i hi; omega                            -- ctrl_addr : 0 != addr + i
    · intro i hi; omega                            -- ctrl_anc  : 0 != tancBase + i
    · intro i i' hi hi'                            -- addr_anc : addr + i != tancBase + i'
      rcases htanc_resid with h | h <;> omega
    · intro i k hi hk                              -- addr_word : addr + i != tPos + k
      rcases htpos_resid with h | h <;> omega
    · intro i k hi hk                              -- anc_word : tancBase + i != tPos + k
      rcases htanc_tpos with h | h <;> omega
    · intro k hk; omega                            -- ctrl_word : 0 != tPos + k
  exact unaryQROMAtRev_wellTyped (fun i => tPos + i) (n + 1)
    (FormalRV.Audit.Gidney2025.Loop4FullRev.reducedTable T trunc)
    (residBase + j * w4) tancBase dim h0 w4 0 0 hQ

/-- **`contigLookupSubStepAddRev` is well-typed** at `dim` -- the CLEAN subtract half is the
    complement-table `contigWindowAddStepRev` at width `n+1` with residue source, IDENTICAL
    to the garbage twin's subtract half.  Direct instantiation of
    `contigWindowAddStepRev_wellTyped`. -/
theorem contigLookupSubStepAddRev_wellTyped
    (w4 n accBase addBase ancBase addrBase residBase : Nat)
    (T : Nat → Nat) (trunc : Nat) (j dim : Nat)
    (h0 : 0 < dim) (hw : 0 < w4)
    (hgap : accBase + (n + 1) ≤ addBase)
    (haddr_hi : addBase + (n + 1) < addrBase)
    (haddr_anc : addrBase + w4 ≤ ancBase)
    (hanc_dim : ancBase + w4 ≤ dim)
    (hcarry_dim : addBase + (n + 1) < dim)
    (hsrc_dim : ∀ i, i < w4 → residBase + j * w4 + i < dim)
    (hsrc_ne_addr : ∀ i k, i < w4 → k < w4 → residBase + j * w4 + i ≠ addrBase + k) :
    Gate.WellTyped dim (contigLookupSubStepAddRev w4 n accBase addBase ancBase addrBase residBase T trunc j) := by
  -- `contigLookupSubStepAddRev = contigWindowAddStepRev w4 (n+1) ... (complTable T n trunc) j`.
  unfold FormalRV.Audit.Gidney2025.PerPrimeBodyRev.contigLookupSubStepAddRev
  exact contigWindowAddStepRev_wellTyped w4 (n + 1) accBase addBase ancBase addrBase residBase
    (FormalRV.Audit.Gidney2025.RealModexpLoop4Contig.complTable T n trunc) j dim
    h0 hw hgap haddr_hi haddr_anc hanc_dim hcarry_dim hsrc_dim hsrc_ne_addr

/-- **`contigReduceGateFullRev` is well-typed** at `dim` -- the fully-reversible reduce:
    (CX borrow->flag ; prepMasked trunc ; relocatedAdder ; prepMasked) ; (borrowCompare ;
    CX cmp->flag ; reverse borrowCompare).  Composes the CX/`prepMasked_wellTyped`/
    `relocated_wellTyped`/`borrowCompare_wellTyped`/`reverse_wellTyped` primitives under the
    `FullRevLayout` linear ordering. -/
theorem contigReduceGateFullRev_wellTyped
    (accBase addBase flagPos tPos cmpBase cadBase n trunc dim : Nat)
    (h0 : 0 < dim)
    (hgap : accBase + (n + 1) ≤ addBase)
    (hcarry_dim : addBase + (n + 1) < dim)
    (hflag_lt : flagPos < dim)
    (hacc_flag : accBase + n < flagPos) (hflag_add : flagPos < addBase)
    (hflag_ne_add : ∀ i, i < n + 1 → flagPos ≠ addBase + i)
    (hcma : cmpBase + (n + 2) ≤ accBase)
    (hat : accBase + (n + 2) < tPos)
    (htc : tPos + (n + 2) < cadBase)
    (hcad_dim : cadBase + (n + 2) + 1 ≤ dim)
    (hcmp_flag : cmpBase + (n + 1) ≠ flagPos) :
    Gate.WellTyped dim (contigReduceGateFullRev accBase addBase flagPos tPos cmpBase cadBase n trunc) := by
  unfold contigReduceGateFullRev
  -- reduce part
  have hcx1 : Gate.WellTyped dim (Gate.CX (accBase + n) flagPos) :=
    ⟨by omega, by omega, by omega⟩
  have hprep : Gate.WellTyped dim (prepMasked flagPos addBase trunc (n + 1)) :=
    prepMasked_wellTyped flagPos addBase trunc (n + 1) dim h0 (by omega) (by omega)
      (fun i hi => hflag_ne_add i hi)
  have hadd : Gate.WellTyped dim (relocatedAdderCircuit accBase addBase (n + 1)) :=
    FormalRV.BQAlgo.relocated_wellTyped (n + 1) accBase addBase dim hgap (by omega)
  -- comparator sandwich
  have hbc : Gate.WellTyped dim (borrowCompare accBase tPos cmpBase cadBase n trunc) :=
    borrowCompare_wellTyped accBase tPos cmpBase cadBase n trunc dim hcma hat htc hcad_dim
  have hcx2 : Gate.WellTyped dim (Gate.CX (cmpBase + (n + 1)) flagPos) :=
    ⟨by omega, by omega, fun h => hcmp_flag h⟩
  have hbcRev : Gate.WellTyped dim (Gate.reverse (borrowCompare accBase tPos cmpBase cadBase n trunc)) :=
    reverse_wellTyped (borrowCompare accBase tPos cmpBase cadBase n trunc) dim hbc
  exact ⟨⟨hcx1, hprep, hadd, hprep⟩, ⟨hbc, hcx2, hbcRev⟩⟩

/-- **`contigLookupSubStepFullRev` is well-typed** at `dim` -- the CLEAN loop4 window:
    `tRead` (load t) ; `contigLookupSubStepAddRev` (complement subtract) ;
    `contigReduceGateFullRev` (reversible reduce) ; `tRead` (un-load t).  Composes the four
    stage WellTyped from PART 1. -/
theorem contigLookupSubStepFullRev_wellTyped
    (w4 n accBase addBase ancBase addrBase residBase flagPos tPos cmpBase cadBase tancBase : Nat)
    (T : Nat → Nat) (trunc j dim : Nat)
    (h0 : 0 < dim) (hw : 0 < w4)
    -- subtract-half layout:
    (hgap : accBase + (n + 1) ≤ addBase)
    (haddr_hi : addBase + (n + 1) < addrBase)
    (haddr_anc : addrBase + w4 ≤ ancBase)
    (hanc_dim : ancBase + w4 ≤ dim)
    (hcarry_dim : addBase + (n + 1) < dim)
    (hsrc_dim : ∀ i, i < w4 → residBase + j * w4 + i < dim)
    (hsrc_ne_addr : ∀ i k, i < w4 → k < w4 → residBase + j * w4 + i ≠ addrBase + k)
    -- reduce layout:
    (hflag_lt : flagPos < dim)
    (hacc_flag : accBase + n < flagPos) (hflag_add : flagPos < addBase)
    (hflag_ne_add : ∀ i, i < n + 1 → flagPos ≠ addBase + i)
    (hcma : cmpBase + (n + 2) ≤ accBase)
    (hat : accBase + (n + 2) < tPos)
    (htc : tPos + (n + 2) < cadBase)
    (hcad_dim : cadBase + (n + 2) + 1 ≤ dim)
    (hcmp_flag : cmpBase + (n + 1) ≠ flagPos)
    -- t-read layout:
    (htanc_dim : tancBase + w4 ≤ dim)
    (hresid_dim : residBase + j * w4 + w4 ≤ dim)
    (htpos_dim : tPos + (n + 1) ≤ dim)
    (htanc_resid : tancBase + w4 ≤ residBase + j * w4 ∨ residBase + j * w4 + w4 ≤ tancBase)
    (htpos_resid : tPos + (n + 1) ≤ residBase + j * w4 ∨ residBase + j * w4 + w4 ≤ tPos)
    (htanc_tpos : tancBase + w4 ≤ tPos ∨ tPos + (n + 1) ≤ tancBase)
    (htpos_pos : 0 < tPos) (htanc_pos : 0 < tancBase) (hresid_pos : 0 < residBase + j * w4) :
    Gate.WellTyped dim (contigLookupSubStepFullRev w4 n accBase addBase ancBase addrBase residBase
      flagPos tPos cmpBase cadBase tancBase T trunc j) := by
  unfold contigLookupSubStepFullRev
  have htr : Gate.WellTyped dim (tRead w4 n tPos tancBase residBase T trunc j) :=
    tRead_wellTyped w4 n tPos tancBase residBase T trunc j dim h0 htanc_dim hresid_dim htpos_dim
      htanc_resid htpos_resid htanc_tpos htpos_pos htanc_pos hresid_pos
  have hsub : Gate.WellTyped dim (contigLookupSubStepAddRev w4 n accBase addBase ancBase addrBase residBase T trunc j) :=
    contigLookupSubStepAddRev_wellTyped w4 n accBase addBase ancBase addrBase residBase T trunc j dim
      h0 hw hgap haddr_hi haddr_anc hanc_dim hcarry_dim hsrc_dim hsrc_ne_addr
  have hred : Gate.WellTyped dim (contigReduceGateFullRev accBase addBase flagPos tPos cmpBase cadBase n trunc) :=
    contigReduceGateFullRev_wellTyped accBase addBase flagPos tPos cmpBase cadBase n trunc dim
      h0 hgap hcarry_dim hflag_lt hacc_flag hflag_add hflag_ne_add hcma hat htc hcad_dim hcmp_flag
  exact ⟨htr, hsub, hred, htr⟩

/-- **`rowLoop4ContigFullRev` is well-typed** at `dim` -- the CLEAN loop4 fold, a `seqAllG` of
    `numWin4` `contigLookupSubStepFullRev` windows on the SAME shared `t`-registers.  Only the
    residue source `residBase + j*w4` (and the read word) varies per window, so the source-fit /
    source-distinctness are per-`j` hyps; every other block is window-independent.  Folded by
    `seqAllG_wellTyped`.  MIRROR of the garbage `rowLoop4ContigRev_wellTyped`.  General `w4`. -/
theorem rowLoop4ContigFullRev_wellTyped
    (w4 n accBase addBase ancBase addrBase residBase flagPos tPos cmpBase cadBase tancBase : Nat)
    (Tfam : Nat → Nat → Nat) (trunc numWin4 dim : Nat)
    (h0 : 0 < dim) (hw : 0 < w4)
    -- subtract-half layout (window-independent):
    (hgap : accBase + (n + 1) ≤ addBase)
    (haddr_hi : addBase + (n + 1) < addrBase)
    (haddr_anc : addrBase + w4 ≤ ancBase)
    (hanc_dim : ancBase + w4 ≤ dim)
    (hcarry_dim : addBase + (n + 1) < dim)
    -- reduce layout (window-independent):
    (hflag_lt : flagPos < dim)
    (hacc_flag : accBase + n < flagPos) (hflag_add : flagPos < addBase)
    (hflag_ne_add : ∀ i, i < n + 1 → flagPos ≠ addBase + i)
    (hcma : cmpBase + (n + 2) ≤ accBase)
    (hat : accBase + (n + 2) < tPos)
    (htc : tPos + (n + 2) < cadBase)
    (hcad_dim : cadBase + (n + 2) + 1 ≤ dim)
    (hcmp_flag : cmpBase + (n + 1) ≠ flagPos)
    -- t-read layout (window-independent, plus the per-window residue-address disjointness):
    (htanc_dim : tancBase + w4 ≤ dim)
    (htpos_dim : tPos + (n + 1) ≤ dim)
    (htanc_tpos : tancBase + w4 ≤ tPos ∨ tPos + (n + 1) ≤ tancBase)
    (htpos_pos : 0 < tPos) (htanc_pos : 0 < tancBase)
    -- per-window residue source facts:
    (hsrc_dim : ∀ j i, j < numWin4 → i < w4 → residBase + j * w4 + i < dim)
    (hsrc_ne_addr : ∀ j i k, j < numWin4 → i < w4 → k < w4 → residBase + j * w4 + i ≠ addrBase + k)
    (hresid_dim : ∀ j, j < numWin4 → residBase + j * w4 + w4 ≤ dim)
    (hresid_pos : ∀ j, j < numWin4 → 0 < residBase + j * w4)
    (htanc_resid : ∀ j, j < numWin4 → tancBase + w4 ≤ residBase + j * w4 ∨ residBase + j * w4 + w4 ≤ tancBase)
    (htpos_resid : ∀ j, j < numWin4 → tPos + (n + 1) ≤ residBase + j * w4 ∨ residBase + j * w4 + w4 ≤ tPos) :
    Gate.WellTyped dim (rowLoop4ContigFullRev w4 n accBase addBase ancBase addrBase residBase flagPos
      tPos cmpBase cadBase tancBase Tfam trunc numWin4) := by
  unfold rowLoop4ContigFullRev
  refine seqAllG_wellTyped dim h0 _ (fun g hg => ?_)
  simp only [List.mem_map, List.mem_range] at hg
  obtain ⟨j, hj, rfl⟩ := hg
  exact contigLookupSubStepFullRev_wellTyped w4 n accBase addBase ancBase addrBase residBase
    flagPos tPos cmpBase cadBase tancBase (Tfam j) trunc j dim h0 hw hgap haddr_hi haddr_anc
    hanc_dim hcarry_dim (fun i hi => hsrc_dim j i hj hi) (fun i k hi hk => hsrc_ne_addr j i k hj hi hk)
    hflag_lt hacc_flag hflag_add hflag_ne_add hcma hat htc hcad_dim hcmp_flag
    htanc_dim (hresid_dim j hj) htpos_dim (htanc_resid j hj) (htpos_resid j hj) htanc_tpos
    htpos_pos htanc_pos (hresid_pos j hj)

/-============================================================================
  PART 2 -- `perPrimeBodyFullRev_wellTyped` (THE LOAD-BEARING PIECE).

  MIRROR of `OraclePlumbing.perPrimeBodyRev_wellTyped` for the CLEAN body: the loop4
  stage is `rowLoop4ContigFullRev` (PART 1) instead of the garbage `rowLoop4ContigRev`.
============================================================================-/

/-- **[STEP A] -- `perPrimeBodyFullRev_wellTyped`.**  The 8-stage CLEAN per-prime body twin
    is `Gate.WellTyped dim`, composing the per-stage WellTyped (loop1Rev via
    `rowLoop1ContigRev_wellTyped`; loop4 via the NEW `rowLoop4ContigFullRev_wellTyped`;
    loop2/loop3/unloop3/unloop2 at their native `dimLoop2`/`dimRev` lifted to `dim` by
    `Gate.wellTyped_le`; the two `copyResidueUp` via `copyResidueUp_wellTyped`).  General
    `w4` (not fixed to 1). -/
theorem perPrimeBodyFullRev_wellTyped
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (dim : Nat)
    (h0 : 0 < dim) (hw : 0 < w) (hw4 : 0 < w4)
    -- loop2 / loop3 stage hyps (verbatim from the compose bundle):
    (hbitsFront : 0 < bits) (hgapFront : dlogBase + bits ≤ addBase)
    (hw3 : 0 < w3) (hb1 : 1 ≤ bits3) (hbits3 : numWin3 * w3 = bits3)
    (hEB : EBaseOK w3 w3 bits3 numWin3 numExpWin3 dlogBase)
    -- native-dim bounds into the common `dim`:
    (hdimLoop2_le : dimLoop2 addBase bits ≤ dim)
    (hdimRev_le : dimRev w3 w3 bits3 numWin3 numExpWin3 dlogBase ≤ dim)
    -- loop1 register layout (`rowLoop1ContigRev`):
    (hL1gap : dlogBase + bits ≤ addBase)
    (hL1addr_hi : addBase + bits < addrBase)
    (hL1addr_anc : addrBase + w ≤ ancBase)
    (hL1anc_dim : ancBase + w ≤ dim)
    (hL1carry_dim : addBase + bits < dim)
    (hL1src_dim : ∀ j i, j < numWin → i < w → yBase + j * w + i < dim)
    (hL1src_ne_addr : ∀ j i k, j < numWin → i < w → k < w → yBase + j * w + i ≠ addrBase + k)
    -- residue-copy fit (`copyResidueUp (numWin4*w4) srcBase qResBase`):
    (hcp_src : srcBase + numWin4 * w4 ≤ qResBase)
    (hcp_qfit : qResBase + numWin4 * w4 ≤ dim)
    -- loop4 register layout (`rowLoop4ContigFullRev`):
    (hL4gap : accBase + (n + 1) ≤ addBase4)
    (hL4addr_hi : addBase4 + (n + 1) < addrBase4)
    (hL4addr_anc : addrBase4 + w4 ≤ ancBase4)
    (hL4anc_dim : ancBase4 + w4 ≤ dim)
    (hL4carry_dim : addBase4 + (n + 1) < dim)
    (hL4flag_lt : flagPos4 < dim)
    (hL4acc_flag : accBase + n < flagPos4) (hL4flag_add : flagPos4 < addBase4)
    (hL4flag_ne_add : ∀ i, i < n + 1 → flagPos4 ≠ addBase4 + i)
    (hL4cma : cmpBase + (n + 2) ≤ accBase)
    (hL4at : accBase + (n + 2) < tPos)
    (hL4tc : tPos + (n + 2) < cadBase)
    (hL4cad_dim : cadBase + (n + 2) + 1 ≤ dim)
    (hL4cmp_flag : cmpBase + (n + 1) ≠ flagPos4)
    (hL4tanc_dim : tancBase + w4 ≤ dim)
    (hL4tpos_dim : tPos + (n + 1) ≤ dim)
    (hL4tanc_tpos : tancBase + w4 ≤ tPos ∨ tPos + (n + 1) ≤ tancBase)
    (hL4tpos_pos : 0 < tPos) (hL4tanc_pos : 0 < tancBase)
    (hL4src_dim : ∀ j i, j < numWin4 → i < w4 → qResBase + j * w4 + i < dim)
    (hL4src_ne_addr : ∀ j i k, j < numWin4 → i < w4 → k < w4 → qResBase + j * w4 + i ≠ addrBase4 + k)
    (hL4resid_dim : ∀ j, j < numWin4 → qResBase + j * w4 + w4 ≤ dim)
    (hL4resid_pos : ∀ j, j < numWin4 → 0 < qResBase + j * w4)
    (hL4tanc_resid : ∀ j, j < numWin4 → tancBase + w4 ≤ qResBase + j * w4 ∨ qResBase + j * w4 + w4 ≤ tancBase)
    (hL4tpos_resid : ∀ j, j < numWin4 → tPos + (n + 1) ≤ qResBase + j * w4 ∨ qResBase + j * w4 + w4 ≤ tPos) :
    Gate.WellTyped dim (perPrimeBodyFullRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
      Tf trunc numWin4 w3) := by
  -- loop1Rev
  have h1 : Gate.WellTyped dim (rowLoop1ContigRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin) :=
    rowLoop1ContigRev_wellTyped w bits dlogBase addBase ancBase addrBase yBase Tfam numWin dim
      h0 hw hL1gap hL1addr_hi hL1addr_anc hL1anc_dim hL1carry_dim hL1src_dim hL1src_ne_addr
  -- loop2 (native dimLoop2, lifted)
  have h2 : Gate.WellTyped dim (rowLoop2Contig dlogBase addBase bits nlow p3) :=
    Gate.wellTyped_le (rowLoop2Contig_wellTyped dlogBase addBase bits nlow p3 hbitsFront hgapFront)
      hdimLoop2_le
  -- loop3Rev (native dimRev, lifted)
  have h3 : Gate.WellTyped dim (rowLoop3Rev w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase) :=
    Gate.wellTyped_le
      (rowLoop3Rev_wellTyped w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase hw3 hb1 hbits3 hEB)
      hdimRev_le
  -- copyResidueUp (both occurrences identical)
  have hcp : Gate.WellTyped dim (copyResidueUp (numWin4 * w4) srcBase qResBase) :=
    copyResidueUp_wellTyped (numWin4 * w4) srcBase qResBase dim h0 hcp_src hcp_qfit
  -- loop4 (FullRev, PART 1)
  have h4 : Gate.WellTyped dim (rowLoop4ContigFullRev w4 n accBase addBase4 ancBase4 addrBase4 qResBase
      flagPos4 tPos cmpBase cadBase tancBase Tf trunc numWin4) :=
    rowLoop4ContigFullRev_wellTyped w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4
      tPos cmpBase cadBase tancBase Tf trunc numWin4 dim h0 hw4 hL4gap hL4addr_hi hL4addr_anc
      hL4anc_dim hL4carry_dim hL4flag_lt hL4acc_flag hL4flag_add hL4flag_ne_add hL4cma hL4at hL4tc
      hL4cad_dim hL4cmp_flag hL4tanc_dim hL4tpos_dim hL4tanc_tpos hL4tpos_pos hL4tanc_pos
      hL4src_dim hL4src_ne_addr hL4resid_dim hL4resid_pos hL4tanc_resid hL4tpos_resid
  -- unloop3 (native dimRev, lifted)
  have h7 : Gate.WellTyped dim (unloop3Contig w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase) :=
    Gate.wellTyped_le
      (unloop3Contig_wellTyped w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase hw3 hb1 hbits3 hEB)
      hdimRev_le
  -- unloop2 (native dimLoop2, lifted)
  have h8 : Gate.WellTyped dim (unloop2Contig dlogBase addBase bits nlow p3) :=
    Gate.wellTyped_le (unloop2Contig_wellTyped dlogBase addBase bits nlow p3 hbitsFront hgapFront)
      hdimLoop2_le
  unfold perPrimeBodyFullRev
  exact ⟨h1, h2, h3, hcp, h4, hcp, h7, h8⟩

/-============================================================================
  PART 3 -- THE SELECT-PIN FOLD `hbwt`/`hbe`/`hbs` BUNDLE.
============================================================================-/

/-- **[PART 3] -- `ourCleanFold_wellTyped_and_avoids`.**  Bundles the three select-pin
    fold facts from ONE body-footprint WellTyped `hbody` (from `perPrimeBodyFullRev_wellTyped`)
    + the placement chain `dimBody <= eBase`, `eBase + ellm <= scratch`, `scratch + ellm <= dim`:

      * `hbwt` -- the fold WellTyped at the SELECT dimension `dim` (fold WellTyped at `dimBody`
        via `perPrimeBodyFullRevFold_wellTyped`, lifted to `dim` by `Gate.wellTyped_le`);
      * `hbe`  -- the fold AVOIDS the exponent register (`perPrimeBodyFullRevFold_avoids_exponent`
        at `dimBody <= eBase`);
      * `hbs`  -- the fold AVOIDS the scratch register (`perPrimeBodyFullRevFold_avoids_scratch`
        at `dimBody <= scratch`).

    These are the exact `hbwt`/`hbe`/`hbs` the reduced-oracle package consumes.  General
    `w4`, general `P`. -/
theorem ourCleanFold_wellTyped_and_avoids
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (P : Nat) (dimBody eBase scratch ellm dim : Nat)
    (h0body : 0 < dimBody)
    (hbody : Gate.WellTyped dimBody (perPrimeBodyFullRev w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
        Tf trunc numWin4 w3))
    (hbe_place : dimBody ≤ eBase) (hdisj : eBase + ellm ≤ scratch) (hdim : scratch + ellm ≤ dim) :
    -- hbwt:
    Gate.WellTyped dim (FormalRV.Audit.Gidney2025.CleanUpperChain.perPrimeBodyFullRevFold
        w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
        Tf trunc numWin4 w3 P)
    -- hbe:
    ∧ (∀ k, Avoids (eBase + k) (FormalRV.Audit.Gidney2025.CleanUpperChain.perPrimeBodyFullRevFold
        w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
        Tf trunc numWin4 w3 P))
    -- hbs:
    ∧ (∀ k, Avoids (scratch + k) (FormalRV.Audit.Gidney2025.CleanUpperChain.perPrimeBodyFullRevFold
        w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
        Tf trunc numWin4 w3 P)) := by
  -- the fold WellTyped at the BODY footprint dimBody (from hbody).
  have hfoldBody := FormalRV.Audit.Gidney2025.CleanUpperChain.perPrimeBodyFullRevFold_wellTyped
    w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
    w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
    Tf trunc numWin4 w3 P dimBody h0body hbody
  refine ⟨Gate.wellTyped_le hfoldBody (by omega), ?_, ?_⟩
  · exact FormalRV.Audit.Gidney2025.CleanUpperChain.perPrimeBodyFullRevFold_avoids_exponent
      w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
      Tf trunc numWin4 w3 P dimBody eBase hfoldBody hbe_place
  · exact FormalRV.Audit.Gidney2025.CleanUpperChain.perPrimeBodyFullRevFold_avoids_scratch
      w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
      Tf trunc numWin4 w3 P dimBody scratch hfoldBody (by omega)

/-============================================================================
  PART 4 -- THE PER-STAGE `SwapOffQBand` INPUTS OF `perPrimeBodyFullRev_swapOffQBand`.

  The 6 band-AVOIDING stages (loop1Rev/loop2/loop3Rev/unloop3/unloop2, all strictly below
  `accBase`; copyResidueUp, disjoint from the band) are discharged HERE.  The loop4 stage is
  the SOLE Q_result-toucher: its SwapOffQBand is the caller-supplied `hloop4` (a genuine
  theorem via `rowLoop4ContigFullRev_seedSwap_of_clean`), NOT band-avoiding, so it stays a
  hypothesis.
============================================================================-/

/-- **[PART 4 helper] -- a gate WellTyped strictly BELOW the `Q_result` band has
    `SwapOffQBand`.**  Every band wire `p in [accBase, accBase+(n+1))` is `>= dimStage` (the
    stage footprint sits below `accBase`), so `wellTyped_avoids` gives `Avoids p`, and
    `swapOffQBand_of_avoids` lifts to `SwapOffQBand`.  This discharges loop1Rev/loop2/loop3Rev/
    unloop3/unloop2 (all below `accBase`). -/
theorem swapOffQBand_of_below (accBase n dimStage : Nat) (g : Gate)
    (hbelow : dimStage ≤ accBase)
    (hwt : Gate.WellTyped dimStage g) :
    SwapOffQBand accBase n g :=
  swapOffQBand_of_avoids accBase n g
    (fun p hp => wellTyped_avoids dimStage p (by omega) g hwt)

/-- **[PART 4 helper] -- `copyResidueUp` has `SwapOffQBand`** off the `Q_result` band, given the
    band `[accBase, accBase+(n+1))` sits BELOW the copy target `[qResBase, ..)` (`accBase + (n+1)
    <= qResBase`).  `copyResidueUp` only writes the `qResBase` block; its frame
    (`copyResidueUp_frame`, `p < qResBase`) fixes every band wire, so it cannot MOVE the
    seed off the band -- but more: it maps two off-band-agreeing inputs to off-band-agreeing
    outputs.  We hand `swapOffQBand_of_avoids` the band-wire avoidance directly:
    `copyResidueUp_frame` shows the OUTPUT at a band wire `p` equals the INPUT (frame), i.e. the
    gate is band-fixing; that is exactly `Avoids` at the level the frame engine consumes.  Since
    `Avoids` for the CX cascade is not directly exposed, we prove `SwapOffQBand` from first
    principles: off-band inputs agree, and the copy output at any off-band `q` is a function of
    off-band input wires only. -/
theorem copyResidueUp_swapOffQBand (W srcBase qResBase accBase n : Nat)
    (hband_lo : accBase + (n + 1) ≤ qResBase)
    (hsrc_lo : srcBase + W ≤ accBase ∨ accBase + (n + 1) ≤ srcBase) :
    SwapOffQBand accBase n (copyResidueUp W srcBase qResBase) := by
  -- Every band wire p in [accBase, accBase+(n+1)) is < qResBase, so copyResidueUp frames it;
  -- and the copy touches only qResBase+k targets (< nothing in the band).  Show Avoids of every
  -- band wire, then lift via swapOffQBand_of_avoids.
  refine swapOffQBand_of_avoids accBase n (copyResidueUp W srcBase qResBase) (fun p hp => ?_)
  -- copyResidueUp = copyWindowTo W srcBase 0 (fun k => qResBase + k), a foldl of
  -- CX (srcBase + k) (qResBase + k).  p is in the band, hence p < qResBase and (band disjoint
  -- from src) p is not any srcBase + k.  So p is avoided.
  unfold copyResidueUp FormalRV.Audit.Gidney2025.RealModexpPerWindow.copyWindowTo
  -- Avoids over the foldl.  ★ ONE CITATION of `Contract.Transfer` §4b's loop rule, not an
  -- induction: `invariant_foldRun_mem` is the generic "an invariant survives a fold, given the
  -- step only at the indices actually visited" rule.  Note it is instantiated at `S' := Gate` —
  -- the accumulated TERM — so the rule crosses a SYNTACTIC fold here, while GE2021 spends the same
  -- rule on state folds.  The `k ∈ L` guard is exactly why the generic form carries one.
  have key : ∀ (L : List Nat) (g0 : Gate),
      Avoids p g0 →
      (∀ k, k ∈ L → p ≠ srcBase + k ∧ p ≠ qResBase + k) →
      Avoids p (L.foldl (fun g k => Gate.seq g (Gate.CX (srcBase + 0 * W + k) (qResBase + k))) g0) := by
    intro L g0 hg0 hne
    refine FormalRV.Contract.invariant_foldRun_mem (S' := Gate)
      (step := fun k g => Gate.seq g (Gate.CX (srcBase + 0 * W + k) (qResBase + k)))
      (inv := Avoids p) L ?_ g0 hg0
    intro k hk g hg
    refine ⟨hg, ?_, ?_⟩
    · have := (hne k hk).1; simpa using this
    · exact (hne k hk).2
  have hp' : accBase ≤ p ∧ p < accBase + (n + 1) := hp
  refine key (List.range W) Gate.I trivial (fun k hk => ?_)
  have hkW : k < W := List.mem_range.mp hk
  refine ⟨?_, ?_⟩
  · rcases hsrc_lo with h | h <;> omega
  · omega

/-- **[PART 4] -- the CLEAN body's `SwapOffQBand` under LAYOUT side-conditions.**  Discharges the
    SIX band-avoiding per-stage `SwapOffQBand` inputs of
    `PerPrimeBodyFullRev.perPrimeBodyFullRev_swapOffQBand` (loop1Rev/loop2/loop3Rev/unloop3/
    unloop2 via `swapOffQBand_of_below` from their stage WellTyped -- all below `accBase`; the
    two `copyResidueUp` via `copyResidueUp_swapOffQBand`).  The loop4 stage's `SwapOffQBand` is
    the one CARRIED hypothesis `hloop4` (the genuine theorem
    `rowLoop4ContigFullRev_seedSwap_of_clean`, NOT band-avoiding).  This yields
    `hbodySwap := SwapOffQBand accBase n (perPrimeBodyFullRev ...)` as a citable lemma. -/
theorem perPrimeBodyFullRev_swapOffQBand_of_layout
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat)
    -- loop1Rev WellTyped (below accBase):
    (dimL1 : Nat) (hL1below : dimL1 ≤ accBase)
    (hL1wt : Gate.WellTyped dimL1 (rowLoop1ContigRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin))
    -- loop2 WellTyped (below accBase):
    (dimL2 : Nat) (hL2below : dimL2 ≤ accBase)
    (hL2wt : Gate.WellTyped dimL2 (rowLoop2Contig dlogBase addBase bits nlow p3))
    -- loop3Rev WellTyped (below accBase):
    (dimL3 : Nat) (hL3below : dimL3 ≤ accBase)
    (hL3wt : Gate.WellTyped dimL3 (rowLoop3Rev w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase))
    -- unloop3 WellTyped (below accBase):
    (hU3wt : Gate.WellTyped dimL3 (unloop3Contig w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase))
    -- unloop2 WellTyped (below accBase):
    (hU2wt : Gate.WellTyped dimL2 (unloop2Contig dlogBase addBase bits nlow p3))
    -- copyResidueUp band-avoidance layout:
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
    (swapOffQBand_of_below accBase n dimL1 _ hL1below hL1wt)
    (swapOffQBand_of_below accBase n dimL2 _ hL2below hL2wt)
    (swapOffQBand_of_below accBase n dimL3 _ hL3below hL3wt)
    (copyResidueUp_swapOffQBand (numWin4 * w4) srcBase qResBase accBase n hcp_band_lo hcp_src_lo)
    hloop4
    (swapOffQBand_of_below accBase n dimL3 _ hL3below hU3wt)
    (swapOffQBand_of_below accBase n dimL2 _ hL2below hU2wt)

/-! ## Verification gates -- the loop4-FullRev WellTyped chain, the whole-body WellTyped, the
    select-pin fold `hbwt`/`hbe`/`hbs` bundle, and the per-stage SwapOffQBand discharge,
    axiom-clean {propext, Classical.choice, Quot.sound}. -/

#verify_clean FormalRV.Audit.Gidney2025.CleanBodyWellTyped.tRead_wellTyped
#verify_clean FormalRV.Audit.Gidney2025.CleanBodyWellTyped.contigLookupSubStepAddRev_wellTyped
#verify_clean FormalRV.Audit.Gidney2025.CleanBodyWellTyped.contigReduceGateFullRev_wellTyped
#verify_clean FormalRV.Audit.Gidney2025.CleanBodyWellTyped.contigLookupSubStepFullRev_wellTyped
#verify_clean FormalRV.Audit.Gidney2025.CleanBodyWellTyped.rowLoop4ContigFullRev_wellTyped
#verify_clean FormalRV.Audit.Gidney2025.CleanBodyWellTyped.perPrimeBodyFullRev_wellTyped
#verify_clean FormalRV.Audit.Gidney2025.CleanBodyWellTyped.ourCleanFold_wellTyped_and_avoids
#verify_clean FormalRV.Audit.Gidney2025.CleanBodyWellTyped.swapOffQBand_of_below
#verify_clean FormalRV.Audit.Gidney2025.CleanBodyWellTyped.copyResidueUp_swapOffQBand
#verify_clean FormalRV.Audit.Gidney2025.CleanBodyWellTyped.perPrimeBodyFullRev_swapOffQBand_of_layout

#print axioms FormalRV.Audit.Gidney2025.CleanBodyWellTyped.perPrimeBodyFullRev_wellTyped
#print axioms FormalRV.Audit.Gidney2025.CleanBodyWellTyped.perPrimeBodyFullRev_swapOffQBand_of_layout

end FormalRV.Audit.Gidney2025.CleanBodyWellTyped
