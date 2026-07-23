/-
  FormalRV.Audit.Gidney2025.OraclePlumbing
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- REBUILD-SHOR STEP 1.5e: DISCHARGE the ORACLE
  PLUMBING hypotheses that `SelectEHModexpRev.ourSelectEHModexpRevOf_seed_readout_general`
  carries as EXPLICIT NAMED hyps -- the per-prime-body branch's `Gate.WellTyped`/`Avoids`
  facts (`hbwt`/`hbe`/`hbs`) and the layout side-conditions (`hdisj`/`hdim`) -- so the
  oracle theorem carries FEWER named hyps.

  ## What was carried (mechanical select-plumbing)

  `perPrimeBodyRev` is the 8-stage pure-`Gate` compose

      loop1Rev ; loop2 ; loop3Rev ; copyResidueUp ; loop4Rev ; copyResidueUp ; unloop3 ; unloop2

  whose per-stage `Gate.WellTyped` lemmas ALL EXIST but were never packaged into a single
  body-level `WellTyped`.  This file packages them.

  ## STEP A -- `perPrimeBodyRev_wellTyped` (the load-bearing piece)

  Compose the per-stage `Gate.WellTyped` at a common covering `dim`:
    * loop1Rev = `rowLoop1ContigRev` -- a `seqAllG` fold of `contigWindowAddStepRev`;
      NEW `contigWindowAddStepRev_wellTyped` (`copyWindowTo`/`unaryQROMAtRev`/
      `relocatedAdderCircuit` composed) folded by `seqAllG_wellTyped`.
    * loop2 = `rowLoop2Contig` -- `RealModexpUnloop2Contig.rowLoop2Contig_wellTyped`.
    * loop3Rev = `rowLoop3Rev` -- `RealModexpUnloop3Contig.rowLoop3Rev_wellTyped`.
    * copyResidueUp -- NEW `copyResidueUp_wellTyped` (`copyWindowTo` = CX cascade).
    * loop4Rev = `rowLoop4ContigRev` -- a `seqAllG` fold of `contigLookupSubStepRev`;
      NEW `contigLookupSubStepRev_wellTyped` (`contigWindowAddStepRev` at the complement
      table ; `contigReduceGateRev`) folded by `seqAllG_wellTyped`.
    * unloop3 = `unloop3Contig` -- `RealModexpUnloop3Contig.unloop3Contig_wellTyped`.
    * unloop2 = `unloop2Contig` -- `RealModexpUnloop2Contig.unloop2Contig_wellTyped`.
  Base leaves reused: `copyWindow`'s CX-cascade shape via `wellTyped_foldl_seq_range`,
  `unaryQROMAtRev_wellTyped`, `relocated_wellTyped`, `prepMasked_wellTyped`.

  `dim` is taken as a PARAMETER with explicit per-register fit side-conditions (mirroring
  `ProductAddWrapper.relocatedProductAddStep_wellTyped`'s `hyfit`/`htfit`) -- the body's
  wires are `Q_dlog`/addend/carry/address/ancilla (loop1) at their bases, plus the loop3
  block (`bodyDimRev`), plus the high copied-up residue region `[qResBase, qResBase +
  numWin4*w4)` and the loop4 blocks; the garbage `gFam` is BELOW `accBase`.

  ## STEP B -- `perPrimeBodyRev_avoids_exponent` / `_scratch`

  Once the body is `WellTyped dim`, ANY wire at or above `dim` is avoided
  (`wellTyped_avoids`).  So with the exponent register `[eBase, eBase+ellm)` and scratch
  `[scratch, scratch+ellm)` placed at or above `dim` (`dim <= eBase`, `dim <= scratch` --
  the exponent register is EXTERNAL, above the body's footprint, exactly as the witness
  `eBase = 30 > flag 20`), `hbe`/`hbs` fall out for free.

  ## STEP C -- `ourSelectEHModexpRevOf_seed_readout_general_pkg`

  The REDUCED oracle seed-readout: same conclusion as
  `ourSelectEHModexpRevOf_seed_readout_general`, with `hbwt`/`hbe`/`hbs` DISCHARGED from
  STEP A/B (fed the body-footprint side-conditions), and `hdisj`/`hdim`/`hdimpos` derived
  from the placement `dim <= eBase <= scratch`.  The `hL3*` loop3-output clean conditions
  remain (they are genuine input-state facts, not gate-layout facts), together with the
  genuine input spec + layout side-conds.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only
  comments.  NOT wired into any aggregate root; does NOT edit any existing theorem.

  Parameterized general `w4` (`w4 = 1` is NOT the sole case).
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.Select.SelectEHModexpRev

set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

namespace FormalRV.Audit.Gidney2025.OraclePlumbing

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.CFS (Avoids selectGate wellTyped_avoids)
open FormalRV.Shor
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.MeasUncompute
open FormalRV.Audit.Gidney2025.RealModexpPerWindow
open FormalRV.Audit.Gidney2025.RealModexpLoop1Contig
open FormalRV.Audit.Gidney2025.RealModexpLoop1ContigFold
open FormalRV.Audit.Gidney2025.RealModexpLoop2Contig
open FormalRV.Audit.Gidney2025.RealModexpLoop4Contig (complTable Loop4ContigLayout)
open FormalRV.Audit.Gidney2025.RealModexpLoop3EBase
open FormalRV.Audit.Gidney2025.RealModexpUnloop3Contig
open FormalRV.Audit.Gidney2025.RealModexpUnloop2Contig
open FormalRV.Audit.Gidney2025.RealModexpPerPrimeBody
open FormalRV.Audit.Gidney2025.RealModexpPerPrimeDisjoint
open FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldConcrete
open FormalRV.Audit.Gidney2025.PerPrimeBodyRev
open FormalRV.Audit.Gidney2025.PerPrimeBodyRev2
open FormalRV.Audit.Gidney2025.SelectEHModexp
open FormalRV.Audit.Gidney2025.PerPrimeBodyRevCompose
open FormalRV.Audit.GidneyEkera2021.ModExpAtUnmul (unaryQROMAtRev unaryQROMAtRev_wellTyped
  QROMRevWT seqAllG seqAllG_wellTyped)

/-============================================================================
  STEP A.0 -- `copyWindowTo` / `copyResidueUp` well-typedness (CX cascade).
============================================================================-/

/-- **`copyWindowTo` is well-typed** -- a CX cascade `range w` copying source
    `yBase + j*w + i` into target `addrIdx i`; each `Gate.CX` is well-typed when both
    wires are `< dim` and distinct (folded by `wellTyped_foldl_seq_range`). -/
theorem copyWindowTo_wellTyped (w yBase j : Nat) (addrIdx : Nat → Nat) (dim : Nat)
    (h0 : 0 < dim)
    (h : ∀ i, i < w → yBase + j * w + i < dim ∧ addrIdx i < dim ∧ yBase + j * w + i ≠ addrIdx i) :
    Gate.WellTyped dim (copyWindowTo w yBase j addrIdx) := by
  unfold copyWindowTo
  exact FormalRV.BQAlgo.WindowedModNShor.wellTyped_foldl_seq_range
    (fun i => Gate.CX (yBase + j * w + i) (addrIdx i)) w dim h0
    (fun i hi => h i hi)

/-- **`copyResidueUp` is well-typed** -- `copyWindowTo` at `j = 0` copying `srcBase + k`
    up to `qResBase + k`, given both regions fit and are disjoint. -/
theorem copyResidueUp_wellTyped (W srcBase qResBase dim : Nat) (h0 : 0 < dim)
    (hsrc : srcBase + W ≤ qResBase) (hqfit : qResBase + W ≤ dim) :
    Gate.WellTyped dim (copyResidueUp W srcBase qResBase) := by
  unfold copyResidueUp
  refine copyWindowTo_wellTyped W srcBase 0 (fun k => qResBase + k) dim h0 (fun i hi => ?_)
  refine ⟨by omega, by simp only; omega, by simp only; omega⟩

/-============================================================================
  STEP A.1 -- `contigWindowAddStepRev` well-typedness (loop1's per-window twin).

  `contigWindowAddStepRev` = copyWindowTo ; unaryQROMAtRev ; relocatedAdderCircuit ;
  unaryQROMAtRev ; copyWindowTo, over the registers `Q_dlog @ dlogBase` (width `bits`),
  addend `@ addBase` (width `bits` + carry `addBase+bits`), address `@ addrBase` (width
  `w`), ancilla `@ ancBase` (width `w`), exponent-window source `@ yBase + j*w` (width
  `w`).  The QROM word register is the addend `pos k = addBase + k`.  Placement hyps mirror
  the internal `ContigLayout` ordering (`dlog < addend < addr < anc`, all `< dim`, source
  above the address zone), enough to feed `unaryQROMAtRev_wellTyped`'s `QROMRevWT` and the
  relocated adder's `valid` (`dlogBase + bits <= addBase`).
============================================================================-/

/-- **`contigWindowAddStepRev` is well-typed** at `dim`, given the loop1-window register
    layout fits `dim` and is internally ordered (`Q_dlog < addend/carry < address < anc`,
    all below `dim`; the exponent-window source above the address zone; the relocated
    adder gap `dlogBase + bits <= addBase`).  Composes `copyWindowTo_wellTyped`,
    `unaryQROMAtRev_wellTyped` (word register = addend `addBase + k`), and
    `relocated_wellTyped`. -/
theorem contigWindowAddStepRev_wellTyped
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (T : Nat → Nat) (j : Nat) (dim : Nat)
    (h0 : 0 < dim) (hw : 0 < w)
    (hgap : dlogBase + bits ≤ addBase)
    (haddr_hi : addBase + bits < addrBase)
    (haddr_anc : addrBase + w ≤ ancBase)
    (hanc_dim : ancBase + w ≤ dim)
    (hcarry_dim : addBase + bits < dim)
    (hsrc_dim : ∀ i, i < w → yBase + j * w + i < dim)
    (hsrc_ne_addr : ∀ i k, i < w → k < w → yBase + j * w + i ≠ addrBase + k) :
    Gate.WellTyped dim (contigWindowAddStepRev w bits dlogBase addBase ancBase addrBase yBase T j) := by
  -- the QROM word register is the addend `pos k = addBase + k`, width `W = bits`, `d = w`,
  -- `ctrl = 0`, `base = 0`.
  have hQ : QROMRevWT
      (fun k => addBase + k) bits addrBase ancBase w 0 dim := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- ctrl = 0 < dim
      omega
    · -- addr_lt
      intro i hi; omega
    · -- anc_lt
      intro i hi; omega
    · -- word_lt : addBase + j < dim  (j < bits)
      intro k hk; omega
    · -- ctrl_addr : 0 != addrBase + i
      intro i hi; omega
    · -- ctrl_anc : 0 != ancBase + i
      intro i hi; omega
    · -- addr_anc
      intro i i' hi hi'; omega
    · -- addr_word : addrBase + i != addBase + j
      intro i k hi hk; omega
    · -- anc_word : ancBase + i != addBase + j
      intro i k hi hk; omega
    · -- ctrl_word : 0 != addBase + j
      intro k hk; omega
  have hQR : Gate.WellTyped dim (unaryQROMAtRev (fun k => addBase + k) bits T addrBase ancBase w 0 0) :=
    unaryQROMAtRev_wellTyped (fun k => addBase + k) bits T addrBase ancBase dim h0 w 0 0 hQ
  have hcp : Gate.WellTyped dim (copyWindowTo w yBase j (fun i => addrBase + i)) := by
    refine copyWindowTo_wellTyped w yBase j (fun i => addrBase + i) dim h0 (fun i hi => ?_)
    exact ⟨hsrc_dim i hi, by simp only; omega, by simpa using hsrc_ne_addr i i hi hi⟩
  have hadd : Gate.WellTyped dim (relocatedAdderCircuit dlogBase addBase bits) :=
    FormalRV.BQAlgo.relocated_wellTyped bits dlogBase addBase dim hgap (by omega)
  unfold contigWindowAddStepRev
  exact ⟨hcp, hQR, hadd, hQR, hcp⟩

/-- **`rowLoop1ContigRev` is well-typed** at `dim` -- a `seqAllG` fold of `numWin`
    `contigWindowAddStepRev` windows.  The internal registers (`Q_dlog`/addend/carry/
    address/anc) are window-INDEPENDENT; only the exponent-window source `yBase + j*w`
    varies, so the source-fit/distinctness are the per-`j` hyps `hsrc_dim`/`hsrc_ne_addr`.
    Folded by `seqAllG_wellTyped`. -/
theorem rowLoop1ContigRev_wellTyped
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin : Nat) (dim : Nat)
    (h0 : 0 < dim) (hw : 0 < w)
    (hgap : dlogBase + bits ≤ addBase)
    (haddr_hi : addBase + bits < addrBase)
    (haddr_anc : addrBase + w ≤ ancBase)
    (hanc_dim : ancBase + w ≤ dim)
    (hcarry_dim : addBase + bits < dim)
    (hsrc_dim : ∀ j i, j < numWin → i < w → yBase + j * w + i < dim)
    (hsrc_ne_addr : ∀ j i k, j < numWin → i < w → k < w → yBase + j * w + i ≠ addrBase + k) :
    Gate.WellTyped dim (rowLoop1ContigRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin) := by
  unfold rowLoop1ContigRev
  refine seqAllG_wellTyped dim h0 _ (fun g hg => ?_)
  simp only [List.mem_map, List.mem_range] at hg
  obtain ⟨j, hj, rfl⟩ := hg
  exact contigWindowAddStepRev_wellTyped w bits dlogBase addBase ancBase addrBase yBase (Tfam j) j dim
    h0 hw hgap haddr_hi haddr_anc hanc_dim hcarry_dim
    (fun i hi => hsrc_dim j i hj hi) (fun i k hi hk => hsrc_ne_addr j i k hj hi hk)

/-============================================================================
  STEP A.2 -- loop4 twin well-typedness (`contigReduceGateRev`, `contigLookupSubStepRev`,
  `rowLoop4ContigRev`).
============================================================================-/

/-- **`contigReduceGateRev` is well-typed** at `dim` -- CX(borrow -> garbage) ; prepMasked ;
    relocatedAdder ; prepMasked, over `Q_result @ accBase` (width `n+1`), addend `@ addBase`
    (width `n+1` + carry), garbage `gPos` (below `accBase`).  Uses `prepMasked_wellTyped`
    (control `gPos`, addend targets `addBase + i`) + `relocated_wellTyped` (gap
    `accBase + (n+1) <= addBase`). -/
theorem contigReduceGateRev_wellTyped (accBase addBase gPos n trunc dim : Nat)
    (h0 : 0 < dim)
    (hg_lo : gPos < accBase)
    (hgap : accBase + (n + 1) ≤ addBase)
    (hcarry_dim : addBase + (n + 1) < dim) :
    Gate.WellTyped dim (contigReduceGateRev accBase addBase gPos n trunc) := by
  have hprep : Gate.WellTyped dim (prepMasked gPos addBase trunc (n + 1)) :=
    prepMasked_wellTyped gPos addBase trunc (n + 1) dim h0 (by omega) (by omega)
      (fun i hi => by omega)
  have hadd : Gate.WellTyped dim (relocatedAdderCircuit accBase addBase (n + 1)) :=
    FormalRV.BQAlgo.relocated_wellTyped (n + 1) accBase addBase dim hgap (by omega)
  have hcx : Gate.WellTyped dim (Gate.CX (accBase + n) gPos) := by
    refine ⟨by omega, by omega, by omega⟩
  unfold contigReduceGateRev
  exact ⟨hcx, hprep, hadd, hprep⟩

/-- **`contigLookupSubStepRev` is well-typed** at `dim` -- the subtract-half twin
    (`contigWindowAddStepRev` at the complement table, width `n+1`, residue source) ;
    `contigReduceGateRev`.  Composes `contigWindowAddStepRev_wellTyped` and
    `contigReduceGateRev_wellTyped`. -/
theorem contigLookupSubStepRev_wellTyped
    (w4 n accBase addBase ancBase addrBase residBase gPos : Nat)
    (T : Nat → Nat) (trunc : Nat) (j : Nat) (dim : Nat)
    (h0 : 0 < dim) (hw : 0 < w4)
    (hg_lo : gPos < accBase)
    (hgap : accBase + (n + 1) ≤ addBase)
    (haddr_hi : addBase + (n + 1) < addrBase)
    (haddr_anc : addrBase + w4 ≤ ancBase)
    (hanc_dim : ancBase + w4 ≤ dim)
    (hcarry_dim : addBase + (n + 1) < dim)
    (hsrc_dim : ∀ i, i < w4 → residBase + j * w4 + i < dim)
    (hsrc_ne_addr : ∀ i k, i < w4 → k < w4 → residBase + j * w4 + i ≠ addrBase + k) :
    Gate.WellTyped dim (contigLookupSubStepRev w4 n accBase addBase ancBase addrBase residBase gPos T trunc j) := by
  unfold contigLookupSubStepRev contigLookupSubStepAddRev
  refine ⟨?_, ?_⟩
  · exact contigWindowAddStepRev_wellTyped w4 (n + 1) accBase addBase ancBase addrBase residBase
      (complTable T n trunc) j dim h0 hw hgap haddr_hi haddr_anc hanc_dim hcarry_dim
      hsrc_dim hsrc_ne_addr
  · exact contigReduceGateRev_wellTyped accBase addBase gPos n trunc dim h0 hg_lo hgap hcarry_dim

/-- **`rowLoop4ContigRev` is well-typed** at `dim` -- a `seqAllG` fold of `numWin4`
    `contigLookupSubStepRev` windows, each at its own garbage wire `gFam j`.  The internal
    registers are window-independent; the residue source `residBase + j*w4` and the garbage
    `gFam j` vary (per-`j` hyps).  Folded by `seqAllG_wellTyped`. -/
theorem rowLoop4ContigRev_wellTyped
    (w4 n accBase addBase ancBase addrBase residBase : Nat)
    (gFam : Nat → Nat) (Tfam : Nat → Nat → Nat) (trunc numWin4 : Nat) (dim : Nat)
    (h0 : 0 < dim) (hw : 0 < w4)
    (hg_lo : ∀ k, gFam k < accBase)
    (hgap : accBase + (n + 1) ≤ addBase)
    (haddr_hi : addBase + (n + 1) < addrBase)
    (haddr_anc : addrBase + w4 ≤ ancBase)
    (hanc_dim : ancBase + w4 ≤ dim)
    (hcarry_dim : addBase + (n + 1) < dim)
    (hsrc_dim : ∀ j i, j < numWin4 → i < w4 → residBase + j * w4 + i < dim)
    (hsrc_ne_addr : ∀ j i k, j < numWin4 → i < w4 → k < w4 → residBase + j * w4 + i ≠ addrBase + k) :
    Gate.WellTyped dim (rowLoop4ContigRev w4 n accBase addBase ancBase addrBase residBase gFam Tfam trunc numWin4) := by
  unfold rowLoop4ContigRev
  refine seqAllG_wellTyped dim h0 _ (fun g hg => ?_)
  simp only [List.mem_map, List.mem_range] at hg
  obtain ⟨j, hj, rfl⟩ := hg
  exact contigLookupSubStepRev_wellTyped w4 n accBase addBase ancBase addrBase residBase (gFam j)
    (Tfam j) trunc j dim h0 hw (hg_lo j) hgap haddr_hi haddr_anc hanc_dim hcarry_dim
    (fun i hi => hsrc_dim j i hj hi) (fun i k hi hk => hsrc_ne_addr j i k hj hi hk)

/-============================================================================
  STEP A -- `perPrimeBodyRev_wellTyped`  (THE LOAD-BEARING PIECE).

  Compose the eight per-stage `Gate.WellTyped` at a common covering `dim`:
    loop1Rev (`rowLoop1ContigRev_wellTyped`, loop1 layout)
    ; loop2   (`rowLoop2Contig_wellTyped` @ dimLoop2, lifted by `Gate.wellTyped_le`)
    ; loop3Rev(`rowLoop3Rev_wellTyped`   @ dimRev,   lifted)
    ; copyResidueUp (`copyResidueUp_wellTyped`)
    ; loop4Rev(`rowLoop4ContigRev_wellTyped`, loop4 layout)
    ; copyResidueUp (`copyResidueUp_wellTyped`)
    ; unloop3 (`unloop3Contig_wellTyped`  @ dimRev,   lifted)
    ; unloop2 (`unloop2Contig_wellTyped`  @ dimLoop2, lifted)

  The loop1/loop4 register-layout facts, the loop2/loop3 hyps (`hbitsFront`/`hgapFront`/
  `hw3`/`hb1`/`hbits3`/`hEB`), the residue-copy fit, and the two native-dim bounds
  (`dimLoop2 addBase bits <= dim`, `dimRev ... <= dim`) are the explicit inputs -- mirroring
  the `bodyFoldStep_canonical_uncond` layout the value proof already consumes.
============================================================================-/

/-- **[STEP A] -- `perPrimeBodyRev_wellTyped`.**  The 8-stage reversible per-prime body twin
    is `Gate.WellTyped dim`, composing the per-stage WellTyped (loop1/loop4 folds via the new
    `rowLoop1ContigRev_wellTyped`/`rowLoop4ContigRev_wellTyped`; loop2/loop3/unloop3/unloop2
    at their native `dimLoop2`/`dimRev` lifted to `dim` by `Gate.wellTyped_le`; the two
    `copyResidueUp` via `copyResidueUp_wellTyped`).  General `w4` (not fixed to 1). -/
theorem perPrimeBodyRev_wellTyped
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (gFam : Nat → Nat) (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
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
    -- loop4 register layout (`rowLoop4ContigRev`):
    (hL4g_lo : ∀ k, gFam k < accBase)
    (hL4gap : accBase + (n + 1) ≤ addBase4)
    (hL4addr_hi : addBase4 + (n + 1) < addrBase4)
    (hL4addr_anc : addrBase4 + w4 ≤ ancBase4)
    (hL4anc_dim : ancBase4 + w4 ≤ dim)
    (hL4carry_dim : addBase4 + (n + 1) < dim)
    (hL4src_dim : ∀ j i, j < numWin4 → i < w4 → qResBase + j * w4 + i < dim)
    (hL4src_ne_addr : ∀ j i k, j < numWin4 → i < w4 → k < w4 → qResBase + j * w4 + i ≠ addrBase4 + k) :
    Gate.WellTyped dim (perPrimeBodyRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3) := by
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
  -- loop4Rev
  have h4 : Gate.WellTyped dim (rowLoop4ContigRev w4 n accBase addBase4 ancBase4 addrBase4 qResBase
      gFam Tf trunc numWin4) :=
    rowLoop4ContigRev_wellTyped w4 n accBase addBase4 ancBase4 addrBase4 qResBase gFam Tf trunc numWin4
      dim h0 hw4 hL4g_lo hL4gap hL4addr_hi hL4addr_anc hL4anc_dim hL4carry_dim hL4src_dim hL4src_ne_addr
  -- unloop3 (native dimRev, lifted)
  have h7 : Gate.WellTyped dim (unloop3Contig w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase) :=
    Gate.wellTyped_le
      (unloop3Contig_wellTyped w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase hw3 hb1 hbits3 hEB)
      hdimRev_le
  -- unloop2 (native dimLoop2, lifted)
  have h8 : Gate.WellTyped dim (unloop2Contig dlogBase addBase bits nlow p3) :=
    Gate.wellTyped_le (unloop2Contig_wellTyped dlogBase addBase bits nlow p3 hbitsFront hgapFront)
      hdimLoop2_le
  unfold perPrimeBodyRev
  exact ⟨h1, h2, h3, hcp, h4, hcp, h7, h8⟩

/-============================================================================
  STEP B -- `perPrimeBodyRev` AVOIDS the EXTERNAL exponent / scratch registers.

  Once the body is `WellTyped dimBody`, ANY wire at or above `dimBody` is avoided
  (`FormalRV.CFS.wellTyped_avoids`).  So with the exponent register `[eBase, eBase+ellm)`
  and scratch `[scratch, scratch+ellm)` placed AT or ABOVE the body footprint
  (`dimBody <= eBase`, `dimBody <= scratch` -- the exponent register is EXTERNAL, above the
  body's internal wires, exactly as the witness places `eBase = 30` above flag `20`), the
  body avoids every exponent/scratch wire.  This is HOW the select multiplexer treats the
  exponent register as read-only.
============================================================================-/

/-- **[STEP B] -- the body avoids the exponent register** `[eBase, eBase+ellm)`, given the
    body is `WellTyped dimBody` and `dimBody <= eBase` (the exponent register sits at or
    above the body footprint).  Immediate from `wellTyped_avoids`. -/
theorem perPrimeBodyRev_avoids_exponent
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (gFam : Nat → Nat) (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (dimBody eBase : Nat)
    (hbody : Gate.WellTyped dimBody (perPrimeBodyRev w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3))
    (hplace : dimBody ≤ eBase) :
    ∀ k, Avoids (eBase + k) (perPrimeBodyRev w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3) :=
  fun k => wellTyped_avoids dimBody (eBase + k) (by omega) _ hbody

/-- **[STEP B] -- the body avoids the scratch register** `[scratch, scratch+ellm)`, given
    the body is `WellTyped dimBody` and `dimBody <= scratch`.  Immediate from
    `wellTyped_avoids`.  (Same shape as `_avoids_exponent`.) -/
theorem perPrimeBodyRev_avoids_scratch
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (gFam : Nat → Nat) (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (dimBody scratch : Nat)
    (hbody : Gate.WellTyped dimBody (perPrimeBodyRev w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3))
    (hplace : dimBody ≤ scratch) :
    ∀ k, Avoids (scratch + k) (perPrimeBodyRev w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3) :=
  fun k => wellTyped_avoids dimBody (scratch + k) (by omega) _ hbody

/-============================================================================
  STEP C -- `ourSelectEHModexpRevOf_seed_readout_general_pkg`  (the REDUCED oracle).

  Same conclusion as `SelectEHModexpRev.ourSelectEHModexpRevOf_seed_readout_general`, but
  the FIVE mechanical select-plumbing hyps `hbwt`/`hbe`/`hbs`/`hdisj`/`hdim` are DISCHARGED:
    * `hbwt`  -- `Gate.wellTyped_le` on `hbody` (body WellTyped at the small body footprint
      `dimBody`) up to the select dimension `dim` (`dimBody <= eBase < scratch < dim`);
    * `hbe`   -- `perPrimeBodyRev_avoids_exponent` (STEP B) at `dimBody <= eBase`;
    * `hbs`   -- `perPrimeBodyRev_avoids_scratch`  (STEP B) at `dimBody <= scratch` (derived);
    * `hdisj` -- kept as a placement inequality `eBase + ellm <= scratch`;
    * `hdim`  -- kept as a placement inequality `scratch + ellm <= dim`.

  The five body/select facts collapse to ONE clean body-footprint WellTyped `hbody`
  (dischargeable by STEP A `perPrimeBodyRev_wellTyped`) plus the placement chain
  `dimBody <= eBase`, `eBase + ellm <= scratch`, `scratch + ellm <= dim` -- the exponent
  register is EXTERNAL, above the body's internal wires (`eBase = 30 > flag 20` in the
  witness).  The `hL3*` loop3-output clean conditions and the genuine input/seed bundle
  are FORWARDED verbatim (they are input-state facts, not gate-layout plumbing).
============================================================================-/

/-- **[STEP C -- THE REDUCED COHERENT ORACLE] -- `ourSelectEHModexpRevOf_seed_readout_general_pkg`.**
    The general multi-branch `selectGate` seed -> readout with the FIVE select-plumbing hyps
    (`hbwt`/`hbe`/`hbs`/`hdisj`/`hdim`) DISCHARGED from ONE body-footprint WellTyped `hbody`
    (STEP A) + the placement chain `dimBody <= eBase`, `eBase + ellm <= scratch`,
    `scratch + ellm <= dim` (STEP B `wellTyped_avoids` + `Gate.wellTyped_le`).  Only the
    genuine input spec, the seed-window bundle, and the `hL3*` loop3-output clean conditions
    remain. -/
theorem ourSelectEHModexpRevOf_seed_readout_general_pkg
    (eBase scratch ellm dim : Nat)
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (gFam : Nat → Nat) (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (y S accResult : Nat) (f0 : Nat → Bool)
    (dimBody : Nat)
    (e accDlog : Nat)
    (yOf : Nat → Nat) (W : Nat)
    (e0 : Nat)
    -- ==== the DISCHARGED select-plumbing: ONE body WellTyped + placement chain ====
    (hbody : Gate.WellTyped dimBody (perPrimeBodyRev w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3))
    (hplace_e : dimBody ≤ eBase)
    (hdisj : eBase + ellm ≤ scratch) (hdim : scratch + ellm ≤ dim)
    (hscr : ∀ k, k < ellm → f0 (scratch + k) = false)
    (he0 : e0 < 2 ^ ellm)
    (hdec : FormalRV.CFS.decodeExp eBase ellm f0 = e0)
    -- ==== the seed-window hypotheses (from `ourReadoutRev_eq`) ====
    (hyOf : yOf e = y)
    (hsW : accResult < W)
    (hnw : ourReadout 1 w4 numWin4 trunc Tf yOf e + W ≤ trunc)
    (hgAll : ∀ k, gFam k < accBase) (hgInj : ∀ k k', gFam k = gFam k' → k = k')
    (hgFlag : ∀ k, flagPos4 ≠ gFam k)
    (hgClean : ∀ k, f0 (gFam k) = false)
    -- ==== STEP-A discharge inputs: the loop3-output clean conditions on g3 ====
    (hacc_lt3 : accBase + (n + 1) ≤ qResBase) (hadd_lt3 : addBase4 + (n + 1) < qResBase)
    (haddr_lt3 : addrBase4 + w4 ≤ qResBase) (hanc_lt3 : ancBase4 + w4 ≤ qResBase)
    (hflag_lt3 : flagPos4 < qResBase) (hsrc_lt3 : srcBase + numWin4 * w4 ≤ qResBase)
    (hL3ctrl :
        (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (EGate.applyNat
            (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
              (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0)) 0 = true)
    (hL3anc : ∀ i, i < w4 →
        (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (EGate.applyNat
            (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
              (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0)) (ancBase4 + i) = false)
    (hL3addend : ∀ i, i < n + 1 →
        (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (EGate.applyNat
            (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
              (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0)) (addBase4 + i) = false)
    (hL3carry :
        (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (EGate.applyNat
            (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
              (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0)) (addBase4 + (n + 1)) = false)
    (hL3addr : ∀ i, i < w4 →
        (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (EGate.applyNat
            (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
              (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0)) (addrBase4 + i) = false)
    (hL3flag :
        (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (EGate.applyNat
            (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
              (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0)) flagPos4 = false)
    (hL3x0dec : decodeReg (fun i => accBase + i) (n + 1)
        (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (EGate.applyNat
            (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
              (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0)) = accResult)
    (hL3qclean : ∀ k,
        (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (EGate.applyNat
            (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
              (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0)) (qResBase + k) = false)
    (hL3ylow : ∀ j i, i < w4 → j < numWin4 →
        (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (EGate.applyNat
            (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
              (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0)) (srcBase + j * w4 + i)
          = (window w4 y j).testBit i)
    (hL3gclean : ∀ k,
        (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (EGate.applyNat
            (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
              (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0)) (gFam k) = false)
    -- ==== the `ourReadoutRev_eq` compose bundle (reused verbatim) ====
    (hw : 0 < w)
    (hw3 : 0 < w3) (hb1 : 1 ≤ bits3) (hbits3 : numWin3 * w3 = bits3)
    (hp1 : 1 < p3) (hp2 : 2 * p3 ≤ 2 ^ bits3) (hg : g_p * g_pinv % p3 = 1)
    (hS : S < (2 ^ w3) ^ numExpWin3)
    (hwin : ∀ z, z < p3 → z < (2 ^ w3) ^ numWin3)
    (hEB : EBaseOK w3 w3 bits3 numWin3 numExpWin3 dlogBase)
    (hy : y = g_p ^ S % p3)
    (hw4 : 0 < w4)
    (hL4 : ∀ j, Loop4ContigLayout w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc j)
    (hacc : bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase ≤ accBase)
    (hDisjoint : bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase ≤ flagPos4)
    (hacc_lt : accBase + (n + 1) ≤ qResBase) (hadd_lt : addBase4 + (n + 1) < qResBase)
    (haddr_lt : addrBase4 + w4 ≤ qResBase) (hanc_lt : ancBase4 + w4 ≤ qResBase)
    (hflag_lt : flagPos4 < qResBase) (hsrc_lt : srcBase + numWin4 * w4 ≤ qResBase)
    (hsrc_in_block : srcBase + numWin4 * w4 ≤ bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase)
    (hx0lt : accResult < trunc)
    (hy_lt : y < 2 ^ (numWin4 * w4))
    (hL : ∀ j, ContigLayout w bits dlogBase addBase ancBase addrBase yBase j)
    (hgapFront : dlogBase + bits ≤ addBase)
    (hexpwin : numExpWin3 * w3 = nlow)
    (hflagLoop3 : 1 + 2 * (w3 + w3) + (2 * bits3 + 1) + numWin3 * w3 + numExpWin3 * w3 < dlogBase)
    (hval : decodeReg (fun i => dlogBase + i) nlow
        (EGate.applyNat
          (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
            (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0)
      = S)
    (hF0 : ∀ q, ¬ inBlock (1 + 2 * (w3 + w3)) (2 * bits3 + 1) q →
        q ≠ 1 + 2 * (w3 + w3) + (2 * bits3 + 1) + numWin3 * w3 + numExpWin3 * w3 →
        q < dlogBase →
        f0 q = expMulInputOf cuccaroAdder w3 w3 bits3 numWin3 numExpWin3 1 S q)
    (hD : ∀ l, l < bits3 →
        f0 (cuccaroAdder.addendIdx (1 + 2 * (w3 + w3)) l) = false)
    (hC : f0 (1 + 2 * (w3 + w3)) = false)
    (hG : f0 (1 + 2 * (w3 + w3) + (2 * bits3 + 1) + numWin3 * w3 + numExpWin3 * w3) = false)
    (hV : ∀ i, i < bits3 → f0 (1 + 2 * (w3 + w3) + 2 * i + 1) = (0 : Nat).testBit i)
    (hbitsFront : 0 < bits)
    (hdimBody_loop2 : dimLoop2 addBase bits ≤ dimBody)
    (hdimBody_mid : dimBody ≤ flagPos4)
    (hf0_anc : ∀ i, i < w4 → f0 (ancBase4 + i) = false)
    (hf0_addend : ∀ i, i < n + 1 → f0 (addBase4 + i) = false)
    (hf0_carry : f0 (addBase4 + (n + 1)) = false)
    (hf0_addr : ∀ i, i < w4 → f0 (addrBase4 + i) = false)
    (hf0_flag : f0 flagPos4 = false)
    (hf0_x0dec : decodeReg (fun i => accBase + i) (n + 1) f0 = accResult)
    (hf0_qclean : ∀ k, f0 (qResBase + k) = false)
    (hdimLoop2_le_dimRev : dimLoop2 addBase bits ≤ bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase)
    (hResAcc : dimLoop2 addBase bits ≤ accBase)
    (hDlogLo : dlogBase + nlow ≤ dimLoop2 addBase bits)
    (hLoop1Foot : ancBase + w ≤ dimBody)
    (hLoop3Foot : bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase ≤ dimBody)
    (hcover : numWin4 * w4 ≤ numWin3 * w3)
    (hsrc : srcBase = FormalRV.Audit.Gidney2025.RealModexpAssembly.loop3YBase w3 w3 bits3)
    (hTb : ∀ j, Tfam j (window w e j) < 2 ^ bits)
    (hInv : ContigWindowInv w bits dlogBase addBase ancBase addrBase yBase e accDlog f0)
    (hanc_lt_dimRev : ancBase + w ≤ bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase)
    (haddr_lt_dimRev : addrBase + w ≤ bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase)
    (hExpBand : ∀ j i, i < w →
        dimBody ≤ yBase + j * w + i ∧ yBase + j * w + i < flagPos4) :
    decodeReg (fun i => accBase + i) (n + 1)
        (Gate.applyNat (FormalRV.Audit.Gidney2025.SelectEHModexpRev.ourSelectEHModexpRevOf
          eBase scratch ellm
          w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3) f0)
      = accResult + ourReadout 1 w4 numWin4 trunc Tf yOf e := by
  -- discharge the FIVE select-plumbing hyps from STEP A `hbody` + placement:
  have hbwt : Gate.WellTyped dim (perPrimeBodyRev w bits dlogBase addBase ancBase addrBase yBase Tfam
      numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3) :=
    Gate.wellTyped_le hbody (by omega)
  have hbe := perPrimeBodyRev_avoids_exponent w bits dlogBase addBase ancBase addrBase yBase Tfam
    numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
    w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3
    dimBody eBase hbody hplace_e
  have hbs := perPrimeBodyRev_avoids_scratch w bits dlogBase addBase ancBase addrBase yBase Tfam
    numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
    w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3
    dimBody scratch hbody (by omega)
  -- forward to the full oracle theorem with the five hyps now supplied.
  exact FormalRV.Audit.Gidney2025.SelectEHModexpRev.ourSelectEHModexpRevOf_seed_readout_general
    eBase scratch ellm dim
    w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
    p3 g_p g_pinv bits3 numWin3 numExpWin3
    w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4
    w3 y S accResult f0 dimBody e accDlog yOf W e0
    hbwt hbe hbs hdisj hdim hscr he0 hdec
    hyOf hsW hnw hgAll hgInj hgFlag hgClean
    hacc_lt3 hadd_lt3 haddr_lt3 hanc_lt3 hflag_lt3 hsrc_lt3
    hL3ctrl hL3anc hL3addend hL3carry hL3addr hL3flag hL3x0dec hL3qclean hL3ylow hL3gclean
    hw hw3 hb1 hbits3 hp1 hp2 hg hS hwin hEB hy hw4 hL4 hacc hDisjoint
    hacc_lt hadd_lt haddr_lt hanc_lt hflag_lt hsrc_lt hsrc_in_block hx0lt hy_lt
    hL hgapFront hexpwin hflagLoop3 hval hF0 hD hC hG hV
    hbitsFront hdimBody_loop2 hdimBody_mid
    hf0_anc hf0_addend hf0_carry hf0_addr hf0_flag hf0_x0dec hf0_qclean
    hdimLoop2_le_dimRev hResAcc hDlogLo hLoop1Foot hLoop3Foot hcover hsrc hTb hInv
    hanc_lt_dimRev haddr_lt_dimRev hExpBand

/-! ## Verification gates -- the base CX-cascade WellTyped, the loop1/loop4 twin WellTyped,
    the STEP-A body WellTyped, the STEP-B exponent/scratch avoids, and the STEP-C reduced
    oracle, all axiom-clean {propext, Classical.choice, Quot.sound}. -/

#verify_clean FormalRV.Audit.Gidney2025.OraclePlumbing.copyWindowTo_wellTyped
#verify_clean FormalRV.Audit.Gidney2025.OraclePlumbing.copyResidueUp_wellTyped
#verify_clean FormalRV.Audit.Gidney2025.OraclePlumbing.contigWindowAddStepRev_wellTyped
#verify_clean FormalRV.Audit.Gidney2025.OraclePlumbing.rowLoop1ContigRev_wellTyped
#verify_clean FormalRV.Audit.Gidney2025.OraclePlumbing.contigReduceGateRev_wellTyped
#verify_clean FormalRV.Audit.Gidney2025.OraclePlumbing.contigLookupSubStepRev_wellTyped
#verify_clean FormalRV.Audit.Gidney2025.OraclePlumbing.rowLoop4ContigRev_wellTyped
#verify_clean FormalRV.Audit.Gidney2025.OraclePlumbing.perPrimeBodyRev_wellTyped
#verify_clean FormalRV.Audit.Gidney2025.OraclePlumbing.perPrimeBodyRev_avoids_exponent
#verify_clean FormalRV.Audit.Gidney2025.OraclePlumbing.perPrimeBodyRev_avoids_scratch
#verify_clean FormalRV.Audit.Gidney2025.OraclePlumbing.ourSelectEHModexpRevOf_seed_readout_general_pkg

end FormalRV.Audit.Gidney2025.OraclePlumbing
