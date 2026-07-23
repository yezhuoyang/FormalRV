/-
  FormalRV.Audit.Gidney2025.Loop4FullRev
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- THE SEED-CLEAN loop4 TWIN (no Bennett garbage).

  ## WHY (the payoff over PerPrimeBodyRev2's garbage twin)

  `PerPrimeBodyRev2.rowLoop4ContigRev` makes loop4 reversible by COPYING each
  window's borrow bit into a PERSISTENT garbage wire `gFam j` that is never cleaned
  inside the body.  That garbage CARRIES THE SEED off the `Q_result` band, so the
  double-seed QPE overlap does NOT factor cleanly on the loop4 stage
  (`ResidueSeedIndep` had to state STEP A/B/C on a garbage-augmented invariant, and
  the garbage wire is an obstacle -- `OurPsiSeedSwapOffQBand`).

  `ContigReduceFullRev.contigReduceGateFullRev` (a pure `Gate`, NO `mz`, NO garbage)
  RE-DERIVES the borrow by a reversible comparison of the corrected result against the
  live table value `t`, and `CX`-clears the flag.  It KEEPS the flag CLEAN
  (`contigReduceGateFullRev_flag_clean`) and its `Q_result` decode MATCHES the measured
  reduce (`contigReduceGateFullRev_agrees`).  The one STRUCTURAL requirement it flags:
  the reduce needs the reduced table value `t = T v % trunc` LIVE in a register `tPos`.

  ## THE t-LIVE PLUMBING (how this file resolves the flagged obstacle)

  The flagged risk was: `t` depends on the residue address, which the subtract-half
  UN-LOADS -- so how does a Bennett un-load of `tPos` find a live address?  RESOLUTION:
  we do NOT copy the residue into a scratch address for the `t`-read.  The residue
  window `[residBase + j*w4, +w4)` (loop3's output) is READ-ONLY and PERSISTS unchanged
  through the whole window step; we read `t` DIRECTLY from it (address = the residue
  window itself, a fresh ancilla `tancBase`, word target `tPos`).  So the `t`-load and
  the `t`-unload (a Bennett pair on `tPos`) BOTH read the SAME still-live residue
  window -- the address is never uncomputed, because it is the residue register, which
  the whole loop4 leaves alone.  NO seed-dependent-address obstacle.

  ## THE WINDOW TWIN (pure `Gate`, seed-clean)

    contigLookupSubStepFullRev :=
      unaryQROMAtRev(tPos <- reducedTable, addr = residue window j, anc = tancBase)  -- LOAD t LIVE
      ; contigLookupSubStepAddRev(...)              -- the measured-agreeing complement subtract (PerPrimeBodyRev)
      ; contigReduceGateFullRev(... tPos ...)        -- REVERSIBLE reduce fed the live t (flag re-derived + cleared)
      ; unaryQROMAtRev(tPos <- reducedTable, addr = residue window j, anc = tancBase)  -- BENNETT-UNLOAD t (addr STILL v)

  Every wire OFF the `Q_result` band comes back CLEAN: the subtract-half is
  measured-agreeing (its own address scratch restored), the reduce keeps the flag +
  comparator scratch clean, and the two `t`-reads are a Bennett pair that restores
  `tPos` + `tancBase`.  So -- UNLIKE the garbage twin -- there is NO wire that carries
  the borrow (hence the seed) off the `Q_result` band.

  ## What THIS file delivers

    * `contigLookupSubStepFullRev`     -- the seed-clean loop4 window twin (pure `Gate`).
    * `contigLookupSubStepFullRev_val` -- [STEP A VALUE] SAME `Q_result` coset subtract
      `cosetStepVal x0 (T v % trunc) trunc` as the measured `contigLookupSubStep_val`.
    * `contigLookupSubStepFullRev_returns_clean` -- ONE step re-establishes a CLEAN
      invariant (`Loop4WindowInv` + the two `t`-scratch registers clean): value advances,
      ALL scratch (incl. the flag and the `t`-registers) returns clean -- NO garbage.
    * `rowLoop4ContigFullRev` / `rowLoop4ContigFullRev_val` -- [STEP B] fold twin +
      the SAME `Q_result` COSET ACCUMULATION as the measured `rowLoop4Contig_coset_val`.
    * `rowLoop4ContigFullRev_seed_indep` / `..._output_seed_decomp` -- [STEP C] the loop4
      full-rev output OFF the `Q_result` band is SEED-INDEPENDENT: every non-`Q_result`
      wire (residue register + ALL scratch, incl. flag + `t`-registers) is a function of
      the residue `r` (= EXPONENT) only, NOT the seed -- so the ONLY seed-dependent
      register is `Q_result`.  NO garbage carries the seed.  Mirror of
      `ResidueSeedIndep.ourLoop4_output_seed_decomp`, but now GARBAGE-FREE.

  PARAMETERIZED general `w4` (never fixed to `1`).

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only
  comments.  NOT wired into any aggregate root; does NOT edit any existing theorem.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.Loop4Coh.ContigReduceFullRev
import FormalRV.Audit.Gidney2025.Modexp.PerPrimeRev.PerPrimeBodyRev2
import FormalRV.Audit.Gidney2025.Modexp.Loop1.RealModexpLoop123Chain

set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

namespace FormalRV.Audit.Gidney2025.Loop4FullRev

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.MeasUncomputeAt
open FormalRV.Shor.WindowedCircuit
open FormalRV.Audit.Gidney2025.RealModexpPerWindow
open FormalRV.Audit.Gidney2025.RealModexpLoop1Contig
open FormalRV.Audit.Gidney2025.RealModexpLoop1ContigFold
open FormalRV.Audit.Gidney2025.RealModexpLoop123Chain
open FormalRV.Audit.Gidney2025.RealModexpLoop2Contig
open FormalRV.Audit.Gidney2025.RealModexpLoop4Contig
open FormalRV.Audit.Gidney2025.RealModexpFold
open FormalRV.Audit.Gidney2025.ContigReduceFullRev
open FormalRV.Audit.Gidney2025.PerPrimeBodyRev
open FormalRV.Audit.Gidney2025.PerPrimeBodyRev2
open FormalRV.Audit.GidneyEkera2021.ModExpAtUnmul (unaryQROMAtRev unaryQROMAtRev_agrees)

/-============================================================================
  PART 1 -- THE REDUCED TABLE + THE t-READ (loads `t = T v % trunc` LIVE).

  The reduce needs the REDUCED entry `t = T v % trunc` live in a `tPos` register.  We
  read it with `unaryQROMAtRev` using the RESIDUE WINDOW ITSELF as the address (it holds
  `v` and is read-only), a fresh ancilla `tancBase`, and word target `tPos`.  We record
  the entry-fits bound so it lands in the `(n+1)`-bit `tPos` word.
============================================================================-/

/-- **The reduced table** `reducedTable T trunc v = T v % trunc` -- the value the reduce
    re-derivation needs live.  Each entry is `< trunc <= 2^n < 2^(n+1)`, so it fits the
    `(n+1)`-bit `tPos` word.  (Distinct from `complTable`, which the subtract half uses.) -/
def reducedTable (T : Nat → Nat) (trunc : Nat) : Nat → Nat := fun v => T v % trunc

/-- Every reduced-table entry is `< trunc` (for `0 < trunc`). -/
theorem reducedTable_lt (T : Nat → Nat) (trunc : Nat) (v : Nat) (htrunc : 0 < trunc) :
    reducedTable T trunc v < trunc := Nat.mod_lt _ htrunc

/-- Every reduced-table entry fits the `(n+1)`-bit word (for `0 < trunc`, `trunc <= 2^n`). -/
theorem reducedTable_fits (T : Nat → Nat) (trunc n : Nat) (v : Nat)
    (htrunc : 0 < trunc) (hband : trunc ≤ 2 ^ n) :
    reducedTable T trunc v < 2 ^ (n + 1) := by
  have h1 : reducedTable T trunc v < trunc := reducedTable_lt T trunc v htrunc
  have h2 : (2 : Nat) ^ n < 2 ^ (n + 1) := by
    have := Nat.pow_lt_pow_right (a := 2) (by omega) (Nat.lt_succ_self n); omega
  omega

/-- **The `t`-read** (loads `t = T v % trunc` into `tPos`).  A pure `Gate`: the reversible
    QROM read whose ADDRESS is the residue window `[residBase + j*w4, +w4)` itself
    (holding `v`, read-only), ANCILLA is a fresh `tancBase` block, WORD TARGET is `tPos`,
    and TABLE is `reducedTable T trunc`.  Reading the residue window directly (rather than a
    copied scratch address) is what keeps `t` re-derivable at UNLOAD time: the residue
    window is never uncomputed by loop4. -/
def tRead (w4 n tPos tancBase residBase : Nat) (T : Nat → Nat) (trunc j : Nat) : Gate :=
  unaryQROMAtRev (fun i => tPos + i) (n + 1) (reducedTable T trunc)
    (residBase + j * w4) tancBase w4 0 0

/-============================================================================
  PART 2 -- THE t-READ REGION LEMMAS (value, frame, ancilla-clean).

  The `t`-read is a `unaryQROMAtRev` with address = the residue window.  On a clean-anc
  input (`tancBase` clean) with the residue window pinning `v`, `tPos` clean, and wire `0`
  set, it: (value) lands `t = T v % trunc` in `tPos` (via `unaryQROMAtRev_agrees` +
  `unaryQROMAt_selects_word`); (frame) leaves every wire outside `[tPos, ..)` and
  `[tancBase, ..)` untouched; (anc) returns the `tancBase` block clean.  The address (residue) is read,
  not written, so it survives -- this is why the Bennett un-load works.

  The `tRead` layout side-conditions (all disjoint, `tPos`/`tancBase` above the residue
  region so they never collide with the shared loop4 registers below).
============================================================================-/

/-- **The `t`-read layout side-conditions.**  `tPos` and `tancBase` are `(n+1)`-wide and
    `w4`-wide fresh blocks, disjoint from each other and from the residue window (which is
    the read address) and from wire `0`.  We pin the residue window at `residBase + j*w4`. -/
structure TReadLayout (w4 n tPos tancBase residBase j : Nat) : Prop where
  tpos_pos     : 0 < tPos
  tanc_pos     : 0 < tancBase
  resid_pos    : 0 < residBase + j * w4
  tpos_tanc    : tPos + (n + 1) ≤ tancBase ∨ tancBase + w4 ≤ tPos
  tpos_resid   : tPos + (n + 1) ≤ residBase + j * w4 ∨ residBase + j * w4 + w4 ≤ tPos
  tanc_resid   : tancBase + w4 ≤ residBase + j * w4 ∨ residBase + j * w4 + w4 ≤ tancBase

/-- The `t`-read's `unaryQROMAtRev` = the measured `unaryQROMAt` on a clean-`tancBase`
    input (Bennett agreement), so its region facts follow from the measured tree's. -/
theorem tRead_agrees (w4 n tPos tancBase residBase : Nat) (T : Nat → Nat) (trunc j : Nat)
    (f : Nat → Bool)
    (hL : TReadLayout w4 n tPos tancBase residBase j)
    (hanc : ∀ i, i < w4 → f (tancBase + i) = false) :
    Gate.applyNat (tRead w4 n tPos tancBase residBase T trunc j) f
      = EGate.applyNat (unaryQROMAt (fun i => tPos + i) (n + 1) (reducedTable T trunc)
          (residBase + j * w4) tancBase w4 0 0) f := by
  obtain ⟨htpos, htanc, hresid, htpt, htpr, htnr⟩ := hL
  exact unaryQROMAtRev_agrees (fun i => tPos + i) (n + 1) (reducedTable T trunc)
    (residBase + j * w4) tancBase w4 0 0 f
    (fun i hi => by omega)                                        -- ctrl(0) != tancBase + i
    (fun i hi => by omega)                                        -- ctrl(0) != addr + i
    (fun i i' hi hi' => by rcases htnr with h | h <;> omega)      -- addr + i != tancBase + i'
    (fun jj hjj => by simp only; omega)                           -- ctrl(0) != tPos + jj
    (fun i jj hi hjj => by                                        -- addr + i != tPos + jj
      simp only; rcases htpr with h | h <;> omega)
    (fun i jj hi hjj => by                                        -- tancBase + i != tPos + jj
      simp only; rcases htpt with h | h <;> omega)
    hanc

/-- **The `t`-read frames every wire outside the `tPos` and `tancBase` blocks.**  In particular it leaves
    the residue window (the read address), `Q_result`, the subtract scratch, the flag, and
    the comparator scratch untouched -- so it slots cleanly BEFORE the subtract half.  Via
    the measured agreement + the measured tree's frame `unaryQROMAt_frame`. -/
theorem tRead_frame (w4 n tPos tancBase residBase : Nat) (T : Nat → Nat) (trunc j : Nat)
    (f : Nat → Bool)
    (hL : TReadLayout w4 n tPos tancBase residBase j)
    (hanc : ∀ i, i < w4 → f (tancBase + i) = false)
    (p : Nat)
    (hp_tpos : ∀ jj, jj < n + 1 → p ≠ tPos + jj)
    (hp_tanc : ∀ i, i < w4 → p ≠ tancBase + i) :
    Gate.applyNat (tRead w4 n tPos tancBase residBase T trunc j) f p = f p := by
  rw [tRead_agrees w4 n tPos tancBase residBase T trunc j f hL hanc]
  exact unaryQROMAt_frame (fun i => tPos + i) (n + 1) (reducedTable T trunc)
    (residBase + j * w4) tancBase w4 0 0 f p hp_tpos hp_tanc

/-- **The `t`-read returns the `tancBase` block clean** (the measured tree's `mz`s clear
    every AND-ancilla; the reversible read clears them identically). -/
theorem tRead_anc_clean (w4 n tPos tancBase residBase : Nat) (T : Nat → Nat) (trunc j : Nat)
    (f : Nat → Bool)
    (hL : TReadLayout w4 n tPos tancBase residBase j)
    (hanc : ∀ i, i < w4 → f (tancBase + i) = false)
    (i : Nat) (hi : i < w4) :
    Gate.applyNat (tRead w4 n tPos tancBase residBase T trunc j) f (tancBase + i) = false := by
  rw [tRead_agrees w4 n tPos tancBase residBase T trunc j f hL hanc]
  exact unaryQROMAt_anc_cleared (fun i => tPos + i) (n + 1) (reducedTable T trunc)
    (residBase + j * w4) tancBase w4 0 0 f i hi

/-- **The `t`-read VALUE** -- `tPos` decodes to `t = T v % trunc = reducedTable T trunc v`
    (written into the clean `tPos` word), given the residue window (the read address) holds
    `v` and `tancBase`/`tPos` clean and wire `0` set.  Via `unaryQROMAt_selects_word`. -/
theorem tRead_val (w4 n tPos tancBase residBase : Nat) (T : Nat → Nat) (trunc j v : Nat)
    (f : Nat → Bool)
    (hL : TReadLayout w4 n tPos tancBase residBase j)
    (htrunc : 0 < trunc) (hband : trunc ≤ 2 ^ n)
    (hctrl : f 0 = true)
    (hanc : ∀ i, i < w4 → f (tancBase + i) = false)
    (htclean : ∀ k, k < n + 1 → f (tPos + k) = false)
    (hwin : decodeReg (fun i => (residBase + j * w4) + i) w4 f = v) :
    decodeReg (fun i => tPos + i) (n + 1)
        (Gate.applyNat (tRead w4 n tPos tancBase residBase T trunc j) f)
      = T v % trunc := by
  obtain ⟨htpos, htanc, hresid, htpt, htpr, htnr⟩ := hL
  set g := Gate.applyNat (tRead w4 n tPos tancBase residBase T trunc j) f with hg
  -- injectivity of the tPos word map
  have hpos_inj : ∀ p q, p < n + 1 → q < n + 1 → tPos + p = tPos + q → p = q :=
    fun p q _ _ h => by omega
  -- the measured selects-word value at each tPos bit
  have hgbit : ∀ k, k < n + 1 → g (tPos + k) = (reducedTable T trunc v).testBit k := by
    intro k hk
    rw [hg, tRead_agrees w4 n tPos tancBase residBase T trunc j f
          ⟨htpos, htanc, hresid, htpt, htpr, htnr⟩ hanc]
    have hsel := unaryQROMAt_selects_word (fun i => tPos + i) (n + 1) (reducedTable T trunc)
      (residBase + j * w4) tancBase hpos_inj w4 0 0 f
      (fun i jj hi hjj => by simp only; rcases htpt with h | h <;> omega)  -- tanc + i != tPos + jj
      (fun i i' hi hi' => by rcases htnr with h | h <;> omega)             -- tanc + i != addr + i'
      (fun i jj hi hjj => by simp only; rcases htpr with h | h <;> omega)  -- addr + i != tPos + jj
      (fun jj hjj => by simp only; omega)                                  -- ctrl(0) != tPos + jj
      (fun i hi => by omega)                                               -- ctrl(0) != tanc + i
      hanc k hk
    rw [hsel, hctrl, htclean k hk, hwin, Nat.zero_add, Bool.false_xor, Bool.true_and]
  -- decode = reducedTable v % 2^(n+1) = T v % trunc  (fits the word)
  rw [decodeReg_eq_mod_of_testBit (fun i => tPos + i) (n + 1) (reducedTable T trunc v) g hgbit,
      Nat.mod_eq_of_lt (reducedTable_fits T trunc n v htrunc hband)]
  rfl

/-- **The measured subtract-half frames a wire in the reduce GAP** `accBase+(n+1) <= p <
    addBase` (`p` not a copy target, which are all `>= addrBase > addBase`).  Needed to carry
    the live `t`-register `tPos` (which sits in that gap) UNTOUCHED through the subtract half.
    Structural: outer copy frames it; `mzList` frames it (positions `>= addBase > p`); adder
    GAP-frames it (`relocated_gap_frame`); QROM frames it (root ctrl `0`, words/anc
    `>= addBase > p`); inner copy frames it. -/
theorem contigWindowAddStep_frame_gap
    (w bits accBase addBase ancBase addrBase residBase : Nat) (T : Nat → Nat) (j : Nat)
    (f : Nat → Bool)
    (hL : ContigLayout w bits accBase addBase ancBase addrBase residBase j)
    (p : Nat) (hp1 : accBase + bits ≤ p) (hp2 : p < addBase) :
    EGate.applyNat (contigWindowAddStep w bits accBase addBase ancBase addrBase residBase T j) f p
      = f p := by
  obtain ⟨hgap, haddr_hi, hanc_lo, hy_lo, hctrl_lo⟩ := hL
  set aIdx : Nat → Nat := fun i => addrBase + i with haIdx
  set cp := copyWindowTo w residBase j aIdx with hcp
  set qrom := unaryQROMAt (fun k => addBase + k) bits T addrBase ancBase w 0 0 with hqrom
  have hsplit : EGate.applyNat
        (contigWindowAddStep w bits accBase addBase ancBase addrBase residBase T j) f p
      = Gate.applyNat cp
          (EGate.applyNat (mzList ((List.range bits).map (fun k => addBase + k)))
            (Gate.applyNat (relocatedAdderCircuit accBase addBase bits)
              (EGate.applyNat qrom (Gate.applyNat cp f)))) p := rfl
  rw [hsplit,
      hcp, copyWindowTo_frame w residBase j aIdx _ p (fun i _ => by simp only [haIdx]; omega),
      applyNat_mzList_preserves _ _ (by
        simp only [List.mem_map, List.mem_range]; rintro ⟨k, _, hk⟩; omega),
      relocated_gap_frame bits accBase addBase _ p hgap hp1 hp2,
      hqrom, unaryQROMAt_frame (fun k => addBase + k) bits T addrBase ancBase w 0 0
        (Gate.applyNat cp f) p (fun k hk => by simp only; omega) (fun i hi => by omega),
      hcp, copyWindowTo_frame w residBase j aIdx f p (fun i _ => by simp only [haIdx]; omega)]

/-============================================================================
  PART 3 -- [STEP A] THE SEED-CLEAN loop4 WINDOW TWIN + ITS VALUE.

  `contigLookupSubStepFullRev` = `tRead` (load `t` LIVE into `tPos`) ; the measured-
  agreeing complement subtract (`contigLookupSubStepAddRev`, PerPrimeBodyRev) ;
  `contigReduceGateFullRev` (fed the live `t`, re-derives + clears the flag) ; `tRead`
  (Bennett-UN-load `t`, reading the still-live residue window).  A pure `Gate`, seed-clean.

  LAYOUT (all disjoint; the FullRev reduce's scratch `cmp`/`t`/`cad`/`flag` in the region
  BETWEEN `Q_result` and the addend; the subtract's addr/anc/residue ABOVE the addend; the
  `t`-read ancilla `tancBase` above the residue):
    cmp   [cmpBase, cmpBase+(n+2))    (clean)              -- lowest
    Q_result [accBase, accBase+(n+1))                       -- holds x0 -> x1 -> y
    t-reg [tPos, tPos+(n+1))          (LIVE t after tRead)
    cad   [cadBase, cadBase+(n+2))    (clean)
    flag  flagPos                     (reduce gap)
    addend[addBase, addBase+(n+1))    carry addBase+(n+1)  (subtract scratch)
    addr  [addrBase, addrBase+w4)                            (subtract scratch)
    anc   [ancBase, ancBase+w4)                              (subtract QROM ancilla)
    residue [residBase+j*w4, +w4)     (read-only, holds v; tRead address)
    tanc  [tancBase, tancBase+w4)     (tRead QROM ancilla; clean)
============================================================================-/

/-- **The seed-clean loop4 window layout** -- bundles the subtract half's `ContigLayout`
    (width `n+1`, residue source), the FullRev reduce's `FullRevLayout`, the `t`-read's
    `TReadLayout`, and the extra disjointness pinning `tancBase`/`residue` above the addend
    and the reduce band below the addend.  General `w4` (never `1`). -/
structure Loop4FullRevLayout
    (w4 n accBase addBase ancBase addrBase residBase flagPos tPos cmpBase cadBase tancBase trunc j : Nat)
    : Prop where
  base_layout : ContigLayout w4 (n + 1) accBase addBase ancBase addrBase residBase j
  rev_layout  : FullRevLayout accBase addBase flagPos tPos cmpBase cadBase n
  tread_layout : TReadLayout w4 n tPos tancBase residBase j
  trunc_pos   : 0 < trunc
  trunc_band  : trunc ≤ 2 ^ n
  -- the reduce band sits strictly BELOW the addend (so the subtract frames it):
  cad_lt_add  : cadBase + (n + 2) < addBase
  -- the residue window sits ABOVE the reduce-part footprint (so the reduce frames it):
  add_lt_resid : addBase + (n + 2) ≤ residBase + j * w4
  addr_lt_resid : addrBase + w4 ≤ residBase + j * w4
  anc_lt_resid : ancBase + w4 ≤ residBase + j * w4
  -- the t-read ancilla sits BELOW the comparator scratch `cmpBase` (the lowest reduce-scratch
  -- block), hence below `accBase`, so it is disjoint from `cmp`/`cad`/`Q_result`/the WHOLE
  -- residue register -- the subtract frames it (low) and the reduce frames it (below accBase):
  tanc_lt_cmp : tancBase + w4 ≤ cmpBase
  -- t-read word `tPos` sits below the addend (already in the reduce band):
  tpos_lt_add : tPos + (n + 1) ≤ addBase
  -- the residue window top wires (used to decode v at width w4) are ordered:
  add_lt_addr : addBase + (n + 1) < addrBase

/-- **[STEP A -- THE SEED-CLEAN loop4 WINDOW TWIN]** (pure `Gate`, NO garbage).
    `tRead` (load `t` LIVE) ; the measured-agreeing complement subtract
    (`contigLookupSubStepAddRev`, PerPrimeBodyRev) ; `contigReduceGateFullRev`
    (fed the live `t`, re-derives + clears the flag) ; `tRead` (Bennett un-load `t`). -/
def contigLookupSubStepFullRev
    (w4 n accBase addBase ancBase addrBase residBase flagPos tPos cmpBase cadBase tancBase : Nat)
    (T : Nat → Nat) (trunc : Nat) (j : Nat) : Gate :=
  Gate.seq (tRead w4 n tPos tancBase residBase T trunc j)
    (Gate.seq (contigLookupSubStepAddRev w4 n accBase addBase ancBase addrBase residBase T trunc j)
      (Gate.seq (contigReduceGateFullRev accBase addBase flagPos tPos cmpBase cadBase n trunc)
        (tRead w4 n tPos tancBase residBase T trunc j)))

/-- Structural peel of `contigLookupSubStepFullRev` (the four `Gate.applyNat` layers). -/
theorem contigLookupSubStepFullRev_peel
    (w4 n accBase addBase ancBase addrBase residBase flagPos tPos cmpBase cadBase tancBase : Nat)
    (T : Nat → Nat) (trunc : Nat) (j : Nat) (f : Nat → Bool) :
    Gate.applyNat (contigLookupSubStepFullRev w4 n accBase addBase ancBase addrBase residBase
        flagPos tPos cmpBase cadBase tancBase T trunc j) f
      = Gate.applyNat (tRead w4 n tPos tancBase residBase T trunc j)
          (Gate.applyNat (contigReduceGateFullRev accBase addBase flagPos tPos cmpBase cadBase n trunc)
            (Gate.applyNat (contigLookupSubStepAddRev w4 n accBase addBase ancBase addrBase residBase T trunc j)
              (Gate.applyNat (tRead w4 n tPos tancBase residBase T trunc j) f))) := rfl

/-- **[STEP A -- VALUE] `contigLookupSubStepFullRev_val`.**  On a clean loop4 window input
    (`Loop4FullRevLayout` + control set + all shared/subtract/reduce scratch clean +
    `Q_result = x0 < trunc` + residue window `j` holds `v` + `tPos`/`tancBase` clean), the
    SEED-CLEAN twin lands the SAME `Q_result` coset subtract
    `cosetStepVal x0 (T v % trunc) trunc` as the measured `contigLookupSubStep_val`.  The
    subtract half agrees POINTWISE with the measured add-step, then the FullRev reduce's
    `contigReduceGateFullRev_val` lands the measured reduce's `Q_result` value; the final
    `tRead` (un-load) FRAMES `Q_result`. -/
theorem contigLookupSubStepFullRev_val
    (w4 n accBase addBase ancBase addrBase residBase flagPos tPos cmpBase cadBase tancBase : Nat)
    (T : Nat → Nat) (trunc : Nat) (j : Nat) (x0 v : Nat) (f : Nat → Bool)
    (hL : Loop4FullRevLayout w4 n accBase addBase ancBase addrBase residBase flagPos tPos cmpBase cadBase tancBase trunc j)
    (hw : 0 < w4) (hv : v < 2 ^ w4) (hx0 : x0 < trunc)
    (hctrl : f 0 = true)
    (hanc : ∀ i, i < w4 → f (ancBase + i) = false)
    (haddend : ∀ i, i < n + 1 → f (addBase + i) = false)
    (hcarry : f (addBase + (n + 1)) = false)
    (haddr : ∀ i, i < w4 → f (addrBase + i) = false)
    (hflag : f flagPos = false)
    (htanc : ∀ i, i < w4 → f (tancBase + i) = false)
    (htpos : ∀ k, k < n + 1 → f (tPos + k) = false)
    (hx0dec : decodeReg (fun i => accBase + i) (n + 1) f = x0)
    (hwin : ∀ i, i < w4 → f (residBase + j * w4 + i) = v.testBit i) :
    decodeReg (fun i => accBase + i) (n + 1)
        (Gate.applyNat (contigLookupSubStepFullRev w4 n accBase addBase ancBase addrBase residBase
          flagPos tPos cmpBase cadBase tancBase T trunc j) f)
      = cosetStepVal x0 (T v % trunc) trunc := by
  obtain ⟨hBL, hRL, hTR, htrunc_pos, htrunc_band, hcadadd, haddresid, haddrresid, hancresid,
    hresidtanc, htposadd, haddaddr⟩ := hL
  obtain ⟨hgap, haddr_hi, hanc_lo, hy_lo, hctrl_lo⟩ := hBL
  obtain ⟨hcma, hat, htc, hflo, hfhi, hrg⟩ := hRL
  have hgap' : accBase + (n + 1) ≤ addBase := hgap
  have htrunc_lt : trunc < 2 ^ (n + 1) := by
    have : (2 : Nat) ^ n < 2 ^ (n + 1) := by
      have := Nat.pow_lt_pow_right (a := 2) (by omega) (Nat.lt_succ_self n); omega
    omega
  set t := T v % trunc with ht
  have ht_lt : t < trunc := Nat.mod_lt _ htrunc_pos
  have hBLrec : ContigLayout w4 (n + 1) accBase addBase ancBase addrBase residBase j :=
    ⟨hgap, haddr_hi, hanc_lo, hy_lo, hctrl_lo⟩
  have hTcv : complTable T n trunc v < 2 ^ (n + 1) := complTable_lt T n trunc v
  -- global ordering facts (from the layout): tancBase below accBase; tPos above accBase; residue high
  have htanc_pos : 0 < tancBase := hTR.tanc_pos
  have htanc_cmp : tancBase + w4 ≤ cmpBase := hresidtanc
  have htanc_acc : tancBase + w4 ≤ accBase := by omega
  have htpos_acc : accBase + (n + 2) < tPos := hat
  have hacc_resid : accBase < residBase + j * w4 := by omega
  -- ==== layer 0: tRead loads t; frames Q_result, subtract scratch, flag, residue ====
  set s0 := Gate.applyNat (tRead w4 n tPos tancBase residBase T trunc j) f with hs0
  -- the tRead only touches [tPos, ..) and [tancBase, ..); everything the subtract needs is framed.
  have hs0_frame : ∀ p, (∀ jj, jj < n + 1 → p ≠ tPos + jj) → (∀ i, i < w4 → p ≠ tancBase + i) →
      s0 p = f p := fun p hpt hpa => by
    rw [hs0]; exact tRead_frame w4 n tPos tancBase residBase T trunc j f hTR htanc p hpt hpa
  have hs0_ctrl : s0 0 = true := by rw [hs0_frame 0 (fun jj hjj => by omega) (fun i hi => by omega)]; exact hctrl
  have hs0_anc : ∀ i, i < w4 → s0 (ancBase + i) = false := fun i hi => by
    rw [hs0_frame _ (fun jj hjj => by rcases hTR.tpos_resid with h | h <;> omega)
          (fun k hk => by omega)]; exact hanc i hi
  have hs0_addend : ∀ i, i < n + 1 → s0 (addBase + i) = false := fun i hi => by
    rw [hs0_frame _ (fun jj hjj => by omega) (fun k hk => by omega)]; exact haddend i hi
  have hs0_carry : s0 (addBase + (n + 1)) = false := by
    rw [hs0_frame _ (fun jj hjj => by omega) (fun k hk => by omega)]; exact hcarry
  have hs0_addr : ∀ i, i < w4 → s0 (addrBase + i) = false := fun i hi => by
    rw [hs0_frame _ (fun jj hjj => by omega) (fun k hk => by omega)]; exact haddr i hi
  have hs0_x0dec : decodeReg (fun i => accBase + i) (n + 1) s0 = x0 := by
    rw [← hx0dec]; refine decodeReg_ext _ _ _ _ (fun i hi => ?_)
    exact hs0_frame _ (fun jj hjj => by omega) (fun k hk => by omega)
  have hs0_win : ∀ i, i < w4 → s0 (residBase + j * w4 + i) = v.testBit i := fun i hi => by
    rw [hs0_frame _ (fun jj hjj => by rcases hTR.tpos_resid with h | h <;> omega)
          (fun k hk => by omega)]; exact hwin i hi
  -- ==== layer 1: the subtract half (pointwise = measured contigWindowAddStep(complTable) on s0) ====
  set g1R := Gate.applyNat (contigLookupSubStepAddRev w4 n accBase addBase ancBase addrBase residBase
    T trunc j) s0 with hg1R
  have hsubAgree : g1R = EGate.applyNat (contigWindowAddStep w4 (n + 1) accBase addBase ancBase
      addrBase residBase (complTable T n trunc) j) s0 := by
    rw [hg1R]
    exact contigLookupSubStepAddRev_agrees w4 n accBase addBase ancBase addrBase residBase T trunc j
      x0 v s0 hBLrec hw hv (by omega) hTcv hs0_ctrl hs0_anc hs0_addend hs0_carry hs0_addr hs0_x0dec hs0_win
  set g1 := EGate.applyNat (contigWindowAddStep w4 (n + 1) accBase addBase ancBase addrBase residBase
    (complTable T n trunc) j) s0 with hg1
  set x1 := (x0 + (2 ^ (n + 1) - t)) % 2 ^ (n + 1) with hx1
  have hg1_dlog' : decodeReg (fun i => accBase + i) (n + 1) g1 = x1 := by
    have hx0_2 : x0 < 2 ^ (n + 1) := by omega
    rw [hg1, contigWindowAddStep_dlog_val_mod w4 (n + 1) accBase addBase ancBase addrBase residBase
          (complTable T n trunc) j x0 v s0 hBLrec hw hv hx0_2 hTcv hs0_ctrl hs0_anc hs0_addend
          hs0_carry hs0_addr hs0_x0dec hs0_win,
        complTable_val T n trunc v x0, hx1, ht]
  have hg1_addend : ∀ i, i < n + 1 → g1 (addBase + i) = false := fun i hi => by
    rw [hg1]; exact contigWindowAddStep_addend_clean w4 (n + 1) accBase addBase ancBase addrBase
      residBase (complTable T n trunc) j s0 hBLrec i hi
  have hg1_carry : g1 (addBase + (n + 1)) = false := by
    rw [hg1]; exact contigWindowAddStep_carry_clean w4 (n + 1) accBase addBase ancBase addrBase
      residBase (complTable T n trunc) j s0 hBLrec hw hs0_anc hs0_carry hs0_addr
  -- flag stays clean through the subtract (flagPos in the reduce gap, framed)
  have hg1_flag : g1 flagPos = false := by
    rw [hg1, contigWindowAddStep_frame_gap w4 (n + 1) accBase addBase ancBase addrBase residBase
          (complTable T n trunc) j s0 hBLrec flagPos (by omega) hfhi]
    rw [hs0_frame flagPos (fun jj hjj => by omega) (fun k hk => by omega)]; exact hflag
  -- ==== layer 2: the FullRev reduce lands the measured reduce's Q_result value ====
  have hstepeq : Gate.applyNat (contigLookupSubStepFullRev w4 n accBase addBase ancBase addrBase
        residBase flagPos tPos cmpBase cadBase tancBase T trunc j) f
      = Gate.applyNat (tRead w4 n tPos tancBase residBase T trunc j)
          (Gate.applyNat (contigReduceGateFullRev accBase addBase flagPos tPos cmpBase cadBase n trunc) g1) := by
    rw [contigLookupSubStepFullRev_peel, ← hs0, ← hg1R, hsubAgree]
  rw [hstepeq]
  set g2 := Gate.applyNat (contigReduceGateFullRev accBase addBase flagPos tPos cmpBase cadBase n trunc) g1
    with hg2
  have hg2_dlog : decodeReg (fun i => accBase + i) (n + 1) g2 = cosetStepVal x0 t trunc := by
    have hg1_bitn : g1 (accBase + n) = x1.testBit n := by
      rw [← decodeReg_testBit (fun i => accBase + i) (n + 1) g1 n (by omega), hg1_dlog']
    rw [hg2, contigReduceGateFullRev_val accBase addBase flagPos tPos cmpBase cadBase n trunc x1 g1
          ⟨hcma, hat, htc, hflo, hfhi, hrg⟩ hg1_flag htrunc_lt hg1_addend hg1_carry hg1_dlog',
        hg1_bitn]
    have := reduce_step_eq x0 t trunc n hx0 ht_lt htrunc_pos htrunc_band
    simpa [hx1] using this
  -- ==== layer 3: the final tRead (un-load) frames Q_result ====
  -- tancBase clean on g2 (first tRead restored it; subtract frames it (LOW, below accBase);
  -- the reduce frames it (below accBase, != flagPos))
  have hg2_tanc : ∀ i, i < w4 → g2 (tancBase + i) = false := fun i hi => by
    have hs0_tanc : s0 (tancBase + i) = false := by
      rw [hs0]; exact tRead_anc_clean w4 n tPos tancBase residBase T trunc j f hTR htanc i hi
    have hg1_tanc : g1 (tancBase + i) = false := by
      rw [hg1, contigWindowAddStep_frame_low w4 (n + 1) accBase addBase ancBase addrBase residBase
            (complTable T n trunc) j s0 hBLrec (tancBase + i) (by omega)]
      exact hs0_tanc
    rw [hg2, contigReduceGateFullRev_off_flag accBase addBase flagPos tPos cmpBase cadBase n trunc
          g1 ⟨hcma, hat, htc, hflo, hfhi, hrg⟩ (tancBase + i) (by omega)]
    -- the reduce part (CX ; prep ; adder ; prep) frames tancBase + i (< accBase, != flagPos)
    show Gate.applyNat (prepMasked flagPos addBase trunc (n + 1))
        (Gate.applyNat (relocatedAdderCircuit accBase addBase (n + 1))
          (Gate.applyNat (prepMasked flagPos addBase trunc (n + 1))
            (Gate.applyNat (Gate.CX (accBase + n) flagPos) g1))) (tancBase + i) = false
    rw [prepMasked_frame flagPos addBase trunc _ (n + 1) (tancBase + i) (fun k hk => by omega),
        relocated_frame (n + 1) accBase addBase _ (tancBase + i) hgap' (by unfold inBlock; omega),
        prepMasked_frame flagPos addBase trunc _ (n + 1) (tancBase + i) (fun k hk => by omega),
        Gate.applyNat_CX, update_neq _ _ _ _ (by omega)]
    exact hg1_tanc
  rw [← hg2_dlog]
  refine decodeReg_ext _ _ _ _ (fun i hi => ?_)
  exact tRead_frame w4 n tPos tancBase residBase T trunc j g2 hTR hg2_tanc
    (accBase + i)
    (fun jj hjj => by omega)
    (fun k hk => by omega)

/-============================================================================
  PART 4 -- [STEP A cont] THE SEED-CLEAN loop4 WINDOW RETURNS CLEAN (no garbage).

  The KEY payoff.  ONE `contigLookupSubStepFullRev` step re-establishes a FULLY CLEAN
  invariant: the value advances (`cosetStepVal`), and EVERY scratch wire -- including the
  FLAG and BOTH `t`-registers (`tPos`, `tancBase`) -- returns clean.  Unlike the
  Bennett-garbage twin (`PerPrimeBodyRev2`), NO wire carries the borrow (hence NO wire
  carries the seed) off the `Q_result` band.

  The flag clears via `contigReduceGateFullRev_flag_clean` (the load-bearing borrow
  re-derivation), which needs `tPos` LIVE at reduce time -- supplied by the first `tRead`
  (`tRead_val`) carried through the subtract's `frame_gap`.  The `t`-registers restore
  because the two `tRead`s are a Bennett pair (2nd read XORs the same word back to 0).
============================================================================-/

/-- **The seed-clean loop4 FullRev invariant** -- `Loop4WindowInv` (coset accumulator
    `s < trunc`, shared scratch + flag clean, control set, residue pinning `r`) PLUS the
    FullRev reduce scratch clean: `tPos` word clean, `tancBase` clean, comparator `cmp`/`cad`
    clean and their carries, and the `Q_result`/`t-reg` top wires clean (all the wires the
    FullRev reduce touches must start clean each window). -/
def Loop4WindowInvFullRev
    (w4 n accBase addBase ancBase addrBase residBase flagPos tPos cmpBase cadBase tancBase trunc r : Nat)
    (s : Nat) (f : Nat → Bool) : Prop :=
  Loop4WindowInv w4 n accBase addBase ancBase addrBase residBase flagPos trunc r s f
  ∧ (∀ k, k < n + 1 → f (tPos + k) = false)
  ∧ (∀ i, i < w4 → f (tancBase + i) = false)
  ∧ (∀ i, i < n + 2 → f (cmpBase + i) = false)
  ∧ (∀ i, i < n + 2 → f (cadBase + i) = false)
  ∧ f (cadBase + (n + 2)) = false
  ∧ f (accBase + (n + 1)) = false
  ∧ f (accBase + (n + 2)) = false
  ∧ f (tPos + (n + 1)) = false
  ∧ f (tPos + (n + 2)) = false

/-- **THE SEED-CLEAN loop4 STEP RETURNS CLEAN (no garbage).**  From `Loop4WindowInvFullRev`
    at accumulator `s < trunc`, ONE `contigLookupSubStepFullRev` step advances
    `s -> (s + contribution4 j) % trunc` (the SAME coset value as the measured step) AND
    re-establishes `Loop4WindowInvFullRev` -- every scratch wire, INCLUDING the flag and the
    two `t`-registers, returns clean.  NO garbage wire retains the borrow/seed.  This is
    exactly the invariant the measured `rowLoop4Contig_coset_val` uses, EXTENDED with the
    FullRev-reduce scratch, and it stays CLEAN (whereas the Bennett twin leaks a borrow
    into `gFam j`). -/
theorem contigLookupSubStepFullRev_returns_clean
    (w4 n accBase addBase ancBase addrBase residBase flagPos tPos cmpBase cadBase tancBase : Nat)
    (Tfam : Nat → Nat → Nat) (trunc r : Nat) (hw : 0 < w4)
    (hL : ∀ j, Loop4FullRevLayout w4 n accBase addBase ancBase addrBase residBase flagPos tPos cmpBase cadBase tancBase trunc j) :
    ∀ (j : Nat) (s : Nat) (f : Nat → Bool),
      Loop4WindowInvFullRev w4 n accBase addBase ancBase addrBase residBase flagPos tPos cmpBase cadBase tancBase trunc r s f →
      Loop4WindowInvFullRev w4 n accBase addBase ancBase addrBase residBase flagPos tPos cmpBase cadBase tancBase trunc r
          ((s + contribution4 Tfam w4 r trunc j) % trunc)
          (Gate.applyNat (contigLookupSubStepFullRev w4 n accBase addBase ancBase addrBase residBase
            flagPos tPos cmpBase cadBase tancBase (Tfam j) trunc j) f) := by
  rintro j s f ⟨⟨hctrl, hanc, haddend, hcarry, haddr, hflag, hdlog, hs, hres⟩,
    htpos, htanc, hcmp0, hcad0, hcadcarry, hacctop1, hacctop2, htregtop1, htregtop2⟩
  have hLj := hL j
  obtain ⟨hBL, hRL, hTR, htrunc_pos, htrunc_band, hcadadd, haddresid, haddrresid, hancresid,
    hresidtanc, htposadd, haddaddr⟩ := hLj
  obtain ⟨hgap, haddr_hi, hanc_lo, hy_lo, hctrl_lo⟩ := hBL
  obtain ⟨hcma, hat, htc, hflo, hfhi, hrg⟩ := hRL
  have hgap' : accBase + (n + 1) ≤ addBase := hgap
  have htanc_pos : 0 < tancBase := hTR.tanc_pos
  have htanc_cmp : tancBase + w4 ≤ cmpBase := hresidtanc
  have htanc_acc : tancBase + w4 ≤ accBase := by omega
  have htpos_acc : accBase + (n + 2) < tPos := hat
  have hy0 : ancBase + w4 ≤ residBase := by
    have := (hL 0).base_layout.anc_lt_y; simpa using this
  have hacc_resid : accBase < residBase := by omega
  have htrunc_lt : trunc < 2 ^ (n + 1) := by
    have : (2 : Nat) ^ n < 2 ^ (n + 1) := by
      have := Nat.pow_lt_pow_right (a := 2) (by omega) (Nat.lt_succ_self n); omega
    omega
  set v := window w4 r j with hvdef
  have hv : v < 2 ^ w4 := window_lt w4 r j hw
  have hwin : ∀ i, i < w4 → f (residBase + j * w4 + i) = v.testBit i := by
    intro i hi; rw [hvdef]; exact hres j i hi
  set t := Tfam j v % trunc with ht
  have ht_lt : t < trunc := Nat.mod_lt _ htrunc_pos
  have hBLrec : ContigLayout w4 (n + 1) accBase addBase ancBase addrBase residBase j :=
    ⟨hgap, haddr_hi, hanc_lo, hy_lo, hctrl_lo⟩
  have hTcv : complTable (Tfam j) n trunc v < 2 ^ (n + 1) := complTable_lt (Tfam j) n trunc v
  -- ==== s0 = tRead(f): loads t into tPos, tancBase clean, frames everything else ====
  set s0 := Gate.applyNat (tRead w4 n tPos tancBase residBase (Tfam j) trunc j) f with hs0
  have hs0_frame : ∀ p, (∀ jj, jj < n + 1 → p ≠ tPos + jj) → (∀ i, i < w4 → p ≠ tancBase + i) →
      s0 p = f p := fun p hpt hpa => by
    rw [hs0]; exact tRead_frame w4 n tPos tancBase residBase (Tfam j) trunc j f hTR htanc p hpt hpa
  have hs0_ctrl : s0 0 = true := by rw [hs0_frame 0 (fun jj hjj => by omega) (fun i hi => by omega)]; exact hctrl
  have hs0_anc : ∀ i, i < w4 → s0 (ancBase + i) = false := fun i hi => by
    rw [hs0_frame _ (fun jj hjj => by rcases hTR.tpos_resid with h | h <;> omega)
          (fun k hk => by omega)]; exact hanc i hi
  have hs0_addend : ∀ i, i < n + 1 → s0 (addBase + i) = false := fun i hi => by
    rw [hs0_frame _ (fun jj hjj => by omega) (fun k hk => by omega)]; exact haddend i hi
  have hs0_carry : s0 (addBase + (n + 1)) = false := by
    rw [hs0_frame _ (fun jj hjj => by omega) (fun k hk => by omega)]; exact hcarry
  have hs0_addr : ∀ i, i < w4 → s0 (addrBase + i) = false := fun i hi => by
    rw [hs0_frame _ (fun jj hjj => by omega) (fun k hk => by omega)]; exact haddr i hi
  have hs0_x0dec : decodeReg (fun i => accBase + i) (n + 1) s0 = s := by
    rw [← hdlog]; refine decodeReg_ext _ _ _ _ (fun i hi => ?_)
    exact hs0_frame _ (fun jj hjj => by omega) (fun k hk => by omega)
  have hs0_win : ∀ i, i < w4 → s0 (residBase + j * w4 + i) = v.testBit i := fun i hi => by
    rw [hs0_frame _ (fun jj hjj => by rcases hTR.tpos_resid with h | h <;> omega)
          (fun k hk => by omega)]; exact hwin i hi
  have hs0_tdec : decodeReg (fun i => tPos + i) (n + 1) s0 = t := by
    have hwindec : decodeReg (fun i => (residBase + j * w4) + i) w4 f = v := by
      rw [decodeReg_eq_mod_of_testBit (fun i => (residBase + j * w4) + i) w4 v f
            (fun i hi => hwin i hi), Nat.mod_eq_of_lt hv]
    rw [hs0]; exact tRead_val w4 n tPos tancBase residBase (Tfam j) trunc j v f hTR htrunc_pos
      htrunc_band hctrl htanc htpos hwindec
  have hs0_tanc : ∀ i, i < w4 → s0 (tancBase + i) = false := fun i hi => by
    rw [hs0]; exact tRead_anc_clean w4 n tPos tancBase residBase (Tfam j) trunc j f hTR htanc i hi
  have hs0_flag : s0 flagPos = false := by
    rw [hs0_frame flagPos (fun jj hjj => by omega) (fun k hk => by omega)]; exact hflag
  have hs0_cmp0 : ∀ i, i < n + 2 → s0 (cmpBase + i) = false := fun i hi => by
    rw [hs0_frame _ (fun jj hjj => by omega) (fun k hk => by omega)]; exact hcmp0 i hi
  have hs0_cad0 : ∀ i, i < n + 2 → s0 (cadBase + i) = false := fun i hi => by
    rw [hs0_frame _ (fun jj hjj => by omega) (fun k hk => by omega)]; exact hcad0 i hi
  have hs0_cadcarry : s0 (cadBase + (n + 2)) = false := by
    rw [hs0_frame _ (fun jj hjj => by omega) (fun k hk => by omega)]; exact hcadcarry
  have hs0_acctop1 : s0 (accBase + (n + 1)) = false := by
    rw [hs0_frame _ (fun jj hjj => by omega) (fun k hk => by omega)]; exact hacctop1
  have hs0_acctop2 : s0 (accBase + (n + 2)) = false := by
    rw [hs0_frame _ (fun jj hjj => by omega) (fun k hk => by omega)]; exact hacctop2
  have hs0_tregtop1 : s0 (tPos + (n + 1)) = false := by
    rw [hs0_frame _ (fun jj hjj => by omega) (fun k hk => by omega)]; exact htregtop1
  have hs0_tregtop2 : s0 (tPos + (n + 2)) = false := by
    rw [hs0_frame _ (fun jj hjj => by omega) (fun k hk => by omega)]; exact htregtop2
  -- ==== g1 = measured subtract(complTable)(s0), reached by the pointwise agreement ====
  set g1R := Gate.applyNat (contigLookupSubStepAddRev w4 n accBase addBase ancBase addrBase residBase
    (Tfam j) trunc j) s0 with hg1R
  have hsubAgree : g1R = EGate.applyNat (contigWindowAddStep w4 (n + 1) accBase addBase ancBase
      addrBase residBase (complTable (Tfam j) n trunc) j) s0 := by
    rw [hg1R]
    exact contigLookupSubStepAddRev_agrees w4 n accBase addBase ancBase addrBase residBase (Tfam j)
      trunc j s v s0 hBLrec hw hv (by omega) hTcv hs0_ctrl hs0_anc hs0_addend hs0_carry hs0_addr hs0_x0dec hs0_win
  set g1 := EGate.applyNat (contigWindowAddStep w4 (n + 1) accBase addBase ancBase addrBase residBase
    (complTable (Tfam j) n trunc) j) s0 with hg1
  set x1 := (s + (2 ^ (n + 1) - t)) % 2 ^ (n + 1) with hx1
  have hg1_dlog' : decodeReg (fun i => accBase + i) (n + 1) g1 = x1 := by
    have hs_2 : s < 2 ^ (n + 1) := by omega
    rw [hg1, contigWindowAddStep_dlog_val_mod w4 (n + 1) accBase addBase ancBase addrBase residBase
          (complTable (Tfam j) n trunc) j s v s0 hBLrec hw hv hs_2 hTcv hs0_ctrl hs0_anc hs0_addend
          hs0_carry hs0_addr hs0_x0dec hs0_win,
        complTable_val (Tfam j) n trunc v s, hx1, ht]
  have hg1_addend : ∀ i, i < n + 1 → g1 (addBase + i) = false := fun i hi => by
    rw [hg1]; exact contigWindowAddStep_addend_clean w4 (n + 1) accBase addBase ancBase addrBase
      residBase (complTable (Tfam j) n trunc) j s0 hBLrec i hi
  have hg1_carry : g1 (addBase + (n + 1)) = false := by
    rw [hg1]; exact contigWindowAddStep_carry_clean w4 (n + 1) accBase addBase ancBase addrBase
      residBase (complTable (Tfam j) n trunc) j s0 hBLrec hw hs0_anc hs0_carry hs0_addr
  -- reusable frame for the subtract at a wire below accBase (cmp region)
  have hg1_lowframe : ∀ p, p < accBase → g1 p = s0 p := fun p hp => by
    rw [hg1]
    exact contigWindowAddStep_frame_low w4 (n + 1) accBase addBase ancBase addrBase residBase
      (complTable (Tfam j) n trunc) j s0 hBLrec p hp
  -- reusable frame for the subtract at a wire in the reduce gap [accBase+(n+1), addBase)
  have hg1_gapframe : ∀ p, accBase + (n + 1) ≤ p → p < addBase → g1 p = s0 p := fun p hp1 hp2 => by
    rw [hg1]
    exact contigWindowAddStep_frame_gap w4 (n + 1) accBase addBase ancBase addrBase residBase
      (complTable (Tfam j) n trunc) j s0 hBLrec p hp1 hp2
  -- reusable frame for the subtract at a wire above ancBase+w4 (residue/tanc region)
  have hg1_highframe : ∀ p, ancBase + w4 ≤ p → g1 p = s0 p := fun p hp => by
    rw [hg1]
    exact contigWindowAddStep_frame_high w4 (n + 1) accBase addBase ancBase addrBase residBase
      (complTable (Tfam j) n trunc) j s0 hBLrec p hp
  -- the reduce-input facts on g1
  have hg1_flag : g1 flagPos = false := by rw [hg1_gapframe flagPos (by omega) hfhi]; exact hs0_flag
  have hg1_cmp0 : ∀ i, i < n + 2 → g1 (cmpBase + i) = false := fun i hi => by
    rw [hg1_lowframe _ (by omega)]; exact hs0_cmp0 i hi
  have hg1_cad0 : ∀ i, i < n + 2 → g1 (cadBase + i) = false := fun i hi => by
    rw [hg1_gapframe _ (by omega) (by omega)]; exact hs0_cad0 i hi
  have hg1_cadcarry : g1 (cadBase + (n + 2)) = false := by
    rw [hg1_gapframe _ (by omega) (by omega)]; exact hs0_cadcarry
  have hg1_acctop1 : g1 (accBase + (n + 1)) = false := by
    rw [hg1_gapframe _ (le_refl _) (by omega)]; exact hs0_acctop1
  have hg1_acctop2 : g1 (accBase + (n + 2)) = false := by
    rw [hg1_gapframe _ (by omega) (by omega)]; exact hs0_acctop2
  have hg1_tregtop1 : g1 (tPos + (n + 1)) = false := by
    rw [hg1_gapframe _ (by omega) (by omega)]; exact hs0_tregtop1
  have hg1_tregtop2 : g1 (tPos + (n + 2)) = false := by
    rw [hg1_gapframe _ (by omega) (by omega)]; exact hs0_tregtop2
  have hg1_tdec : decodeReg (fun i => tPos + i) (n + 1) g1 = t := by
    rw [← hs0_tdec]; refine decodeReg_ext _ _ _ _ (fun i hi => ?_)
    exact hg1_gapframe (tPos + i) (by omega) (by omega)
  -- ==== g2 = FullRev reduce(g1): Q_result = y, ALL scratch (incl flag) clean ====
  have hstepeq : Gate.applyNat (contigLookupSubStepFullRev w4 n accBase addBase ancBase addrBase
        residBase flagPos tPos cmpBase cadBase tancBase (Tfam j) trunc j) f
      = Gate.applyNat (tRead w4 n tPos tancBase residBase (Tfam j) trunc j)
          (Gate.applyNat (contigReduceGateFullRev accBase addBase flagPos tPos cmpBase cadBase n trunc) g1) := by
    rw [contigLookupSubStepFullRev_peel, ← hs0, ← hg1R, hsubAgree]
  set g2 := Gate.applyNat (contigReduceGateFullRev accBase addBase flagPos tPos cmpBase cadBase n trunc) g1
    with hg2
  -- the reduce agreement gives Q_result value + scratch clean + flag clean + t-reg restored + cmp/cad restored.
  -- We pass the measured gate's native below-accBase flag `mflagPos := cmpBase` (clean via hg1_cmp0);
  -- we only USE conjuncts 2-7 (all scratch clean), which do not depend on that flag.
  have hcmp_lo : cmpBase < accBase := by omega
  have hg1_cmp0_flag : g1 cmpBase = false := by
    have := hg1_cmp0 0 (by omega); simpa using this
  have hred := contigReduceGateFullRev_agrees accBase addBase flagPos cmpBase tPos cmpBase cadBase n trunc
    s t g1 ⟨hcma, hat, htc, hflo, hfhi, hrg⟩ hs (by rw [ht]; exact Nat.mod_lt _ htrunc_pos) htrunc_pos
    htrunc_band hg1_flag hg1_addend hg1_carry hg1_cmp0 hg1_cad0 hg1_cadcarry hg1_acctop1 hg1_acctop2
    hg1_tregtop1 hg1_tregtop2 (by rw [hg1_dlog', hx1]) hg1_tdec hcmp_lo hg1_cmp0_flag
  obtain ⟨hg2_valeq, hg2_addend, hg2_carry, hg2_flag, hg2_treg, hg2_cmp, hg2_cad⟩ := hred
  -- Q_result decode of g2 = cosetStepVal s t trunc = (s + contribution4 j) % trunc
  have hg2_dlog : decodeReg (fun i => accBase + i) (n + 1) g2 = (s + contribution4 Tfam w4 r trunc j) % trunc := by
    have hg1_bitn : g1 (accBase + n) = x1.testBit n := by
      rw [← decodeReg_testBit (fun i => accBase + i) (n + 1) g1 n (by omega), hg1_dlog']
    -- g2 value = measured contigReduceGate value = (x1 + [x1.testBit n]*trunc) % 2^(n+1) = cosetStepVal
    rw [hg2, hg2_valeq, contigReduceGate_val accBase addBase cmpBase n trunc x1 g1 hgap' hcmp_lo
          hg1_cmp0_flag htrunc_lt hg1_addend hg1_carry hg1_dlog', hg1_bitn]
    have := reduce_step_eq s t trunc n hs ht_lt htrunc_pos htrunc_band
    rw [show (x1 + (if x1.testBit n then trunc else 0)) % 2 ^ (n + 1) = cosetStepVal s t trunc from by
          simpa [hx1] using this]
    simp only [cosetStepVal, contribution4, ht, hvdef]
  -- g2 frames wires strictly above the reduce-part footprint (residue, tanc) to = g1
  have hg2_highframe : ∀ p, addBase + (n + 2) ≤ p → g2 p = g1 p := fun p hp => by
    rw [hg2, contigReduceGateFullRev_high_eq_reduce accBase addBase flagPos tPos cmpBase cadBase n trunc
          g1 ⟨hcma, hat, htc, hflo, hfhi, hrg⟩ p (by omega)]
    show Gate.applyNat (prepMasked flagPos addBase trunc (n + 1))
        (Gate.applyNat (relocatedAdderCircuit accBase addBase (n + 1))
          (Gate.applyNat (prepMasked flagPos addBase trunc (n + 1))
            (Gate.applyNat (Gate.CX (accBase + n) flagPos) g1))) p = g1 p
    rw [prepMasked_frame flagPos addBase trunc _ (n + 1) p (fun k hk => by omega),
        relocated_frame (n + 1) accBase addBase _ p hgap' (by unfold inBlock; omega),
        prepMasked_frame flagPos addBase trunc _ (n + 1) p (fun k hk => by omega),
        Gate.applyNat_CX, update_neq _ _ _ _ (by omega)]
  -- reusable LOW frame for the reduce (wires below accBase, != flagPos) -> = reduce part = g1
  have hg2_lowframe : ∀ p, p < accBase → g2 p = g1 p := fun p hp => by
    rw [hg2, contigReduceGateFullRev_off_flag accBase addBase flagPos tPos cmpBase cadBase n trunc
          g1 ⟨hcma, hat, htc, hflo, hfhi, hrg⟩ p (by omega)]
    show Gate.applyNat (prepMasked flagPos addBase trunc (n + 1))
        (Gate.applyNat (relocatedAdderCircuit accBase addBase (n + 1))
          (Gate.applyNat (prepMasked flagPos addBase trunc (n + 1))
            (Gate.applyNat (Gate.CX (accBase + n) flagPos) g1))) p = g1 p
    rw [prepMasked_frame flagPos addBase trunc _ (n + 1) p (fun k hk => by omega),
        relocated_frame (n + 1) accBase addBase _ p hgap' (by unfold inBlock; omega),
        prepMasked_frame flagPos addBase trunc _ (n + 1) p (fun k hk => by omega),
        Gate.applyNat_CX, update_neq _ _ _ _ (by omega)]
  -- reusable GAP frame for the reduce (wires in [accBase+(n+1), addBase), != flagPos) -> = g1.
  -- Covers the acc/t-reg top wires and cad, which the reduce's comparator reads (width n+2) but
  -- RESTORES (borrowCompare + reverse cancel), so net = the reduce part = g1 (adder GAP-frames it).
  have hg2_gapframe : ∀ p, accBase + (n + 1) ≤ p → p < addBase → p ≠ flagPos → g2 p = g1 p := fun p hp1 hp2 hpf => by
    rw [hg2, contigReduceGateFullRev_off_flag accBase addBase flagPos tPos cmpBase cadBase n trunc
          g1 ⟨hcma, hat, htc, hflo, hfhi, hrg⟩ p hpf]
    show Gate.applyNat (prepMasked flagPos addBase trunc (n + 1))
        (Gate.applyNat (relocatedAdderCircuit accBase addBase (n + 1))
          (Gate.applyNat (prepMasked flagPos addBase trunc (n + 1))
            (Gate.applyNat (Gate.CX (accBase + n) flagPos) g1))) p = g1 p
    rw [prepMasked_frame flagPos addBase trunc _ (n + 1) p (fun k hk => by omega),
        relocated_gap_frame (n + 1) accBase addBase _ p hgap' hp1 hp2,
        prepMasked_frame flagPos addBase trunc _ (n + 1) p (fun k hk => by omega),
        Gate.applyNat_CX, update_neq _ _ _ _ (by omega)]
  -- ==== s3 = tRead(g2): Bennett un-loads tPos (restore clean), tancBase clean, frames Q_result/residue ====
  -- (g2's tancBase clean: subtract frames it (LOW, below accBase), reduce frames it (LOW))
  have hg2_tanc : ∀ i, i < w4 → g2 (tancBase + i) = false := fun i hi => by
    rw [hg2_lowframe (tancBase + i) (by omega), hg1_lowframe (tancBase + i) (by omega)]
    exact hs0_tanc i hi
  -- (g2's tPos decodes to t still: reduce RESTORES the t-register)
  have hg2_tdec : decodeReg (fun i => tPos + i) (n + 1) g2 = t := by
    rw [← hg1_tdec]; refine decodeReg_ext _ _ _ _ (fun i hi => ?_)
    rw [hg2]; exact hg2_treg i hi
  -- (g2's residue window pinned to v still: subtract frames it (high), reduce frames it (high))
  have hg2_win : ∀ j' i, i < w4 → g2 (residBase + j' * w4 + i) = (window w4 r j').testBit i := fun j' i hi => by
    have hpos : addBase + (n + 2) ≤ residBase + j' * w4 + i := by omega
    rw [hg2_highframe _ hpos, hg1_highframe _ (by omega)]
    -- tancBase + w4 <= accBase < residBase <= residBase + j'*w4 + i, and tPos above accBase too
    rw [hs0_frame _ (fun jj hjj => by rcases hTR.tpos_resid with h | h <;> omega)
          (fun k hk => by omega)]
    exact hres j' i hi
  -- ==== ASSEMBLE the whole step = tRead(g2) and read off the output invariant ====
  set g3 := Gate.applyNat (tRead w4 n tPos tancBase residBase (Tfam j) trunc j) g2 with hg3
  have hg3eq : Gate.applyNat (contigLookupSubStepFullRev w4 n accBase addBase ancBase addrBase
        residBase flagPos tPos cmpBase cadBase tancBase (Tfam j) trunc j) f = g3 :=
    hstepeq
  -- the final tRead frames every wire off [tPos, ..) u [tanc, ..); un-loads tPos (Bennett)
  have hg3_frame : ∀ p, (∀ jj, jj < n + 1 → p ≠ tPos + jj) → (∀ i, i < w4 → p ≠ tancBase + i) →
      g3 p = g2 p := fun p hpt hpa => by
    rw [hg3]; exact tRead_frame w4 n tPos tancBase residBase (Tfam j) trunc j g2 hTR hg2_tanc p hpt hpa
  -- === g2 -> g3 facts on all NON-t registers (framed by the un-load tRead) ===
  have hg3_ctrl : g3 0 = true := by
    rw [hg3_frame 0 (fun jj hjj => by omega) (fun i hi => by omega)]
    rw [hg2_lowframe 0 (by omega), hg1_lowframe 0 (by omega)]
    exact hs0_ctrl
  -- the subtract half CLEARS the shared QROM ancilla (frame_anc)
  have hg1_anc : ∀ i, i < w4 → g1 (ancBase + i) = false := fun i hi => by
    rw [hg1]; exact contigWindowAddStep_frame_anc w4 (n + 1) accBase addBase ancBase addrBase residBase
      (complTable (Tfam j) n trunc) j s0 hBLrec i hi
  have hg3_anc : ∀ i, i < w4 → g3 (ancBase + i) = false := fun i hi => by
    rw [hg3_frame _ (fun jj hjj => by omega) (fun k hk => by omega),
        hg2_highframe _ (by omega)]
    exact hg1_anc i hi
  have hg3_addend : ∀ i, i < n + 1 → g3 (addBase + i) = false := fun i hi => by
    rw [hg3_frame _ (fun jj hjj => by omega) (fun k hk => by omega), hg2]; exact hg2_addend i hi
  have hg3_carry : g3 (addBase + (n + 1)) = false := by
    rw [hg3_frame _ (fun jj hjj => by omega) (fun k hk => by omega), hg2]; exact hg2_carry
  -- the subtract half RESTORES the address register clean (copy ; ... ; uncopy)
  have hg1_addr : ∀ i, i < w4 → g1 (addrBase + i) = false := fun i hi => by
    rw [hg1]; exact contigWindowAddStep_addr_clean w4 (n + 1) accBase addBase ancBase addrBase residBase
      (complTable (Tfam j) n trunc) j s0 hBLrec hs0_addr i hi
  have hg3_addr : ∀ i, i < w4 → g3 (addrBase + i) = false := fun i hi => by
    rw [hg3_frame _ (fun jj hjj => by omega) (fun k hk => by omega),
        hg2_highframe _ (by omega)]
    exact hg1_addr i hi
  have hg3_flag : g3 flagPos = false := by
    rw [hg3_frame flagPos (fun jj hjj => by omega) (fun k hk => by omega), hg2]; exact hg2_flag
  -- Q_result decode of g3 = g2's (framed) = coset value
  have hg3_dlog : decodeReg (fun i => accBase + i) (n + 1) g3
      = (s + contribution4 Tfam w4 r trunc j) % trunc := by
    rw [← hg2_dlog]; refine decodeReg_ext _ _ _ _ (fun i hi => ?_)
    rw [hg3_frame (accBase + i) (fun jj hjj => by omega) (fun k hk => by omega)]
  -- residue register still pinned to r (framed by the un-load tRead + g2_win)
  have hg3_res : ∀ j' i, i < w4 → g3 (residBase + j' * w4 + i) = (window w4 r j').testBit i := fun j' i hi => by
    rw [hg3_frame _ (fun jj hjj => by rcases hTR.tpos_resid with h | h <;> omega) (fun k hk => by omega)]
    exact hg2_win j' i hi
  -- tPos restored clean (Bennett un-load: 2nd read XORs the same word back to 0)
  have hg3_tpos : ∀ k, k < n + 1 → g3 (tPos + k) = false := fun k hk => by
    -- g3 = tRead(g2); g2's tPos decodes to t, g2's tancBase clean.  The 2nd tRead's word-select on
    -- the still-live residue window (= v) XORs `reducedTable v = t`'s bit k back onto tPos, clearing it.
    rw [hg3, tRead_agrees w4 n tPos tancBase residBase (Tfam j) trunc j g2 hTR hg2_tanc]
    -- measured selects-word at tPos + k = xor (g2 (tPos+k)) (g2 0 && (reducedTable v).testBit k)
    have hg2_ctrl : g2 0 = true := by
      rw [hg2_lowframe 0 (by omega), hg1_lowframe 0 (by omega)]; exact hs0_ctrl
    have hg2_tancclean : ∀ i, i < w4 → g2 (tancBase + i) = false := hg2_tanc
    have hg2_win0 : decodeReg (fun i => (residBase + j * w4) + i) w4 g2 = v := by
      rw [decodeReg_eq_mod_of_testBit (fun i => (residBase + j * w4) + i) w4 v g2
            (fun i hi => hg2_win j i hi), Nat.mod_eq_of_lt hv]
    have hpos_inj : ∀ p q, p < n + 1 → q < n + 1 → tPos + p = tPos + q → p = q :=
      fun p q _ _ h => by omega
    have hsel := unaryQROMAt_selects_word (fun i => tPos + i) (n + 1) (reducedTable (Tfam j) trunc)
      (residBase + j * w4) tancBase hpos_inj w4 0 0 g2
      (fun i jj hi hjj => by simp only; rcases hTR.tpos_tanc with h | h <;> omega)
      (fun i i' hi hi' => by rcases hTR.tanc_resid with h | h <;> omega)
      (fun i jj hi hjj => by simp only; rcases hTR.tpos_resid with h | h <;> omega)
      (fun jj hjj => by simp only; omega)
      (fun i hi => by omega)
      hg2_tancclean k hk
    -- g2 (tPos + k) = (reducedTable v).testBit k  (the load value from the first tRead, restored by the reduce)
    have hg2_tposbit : g2 (tPos + k) = (reducedTable (Tfam j) trunc v).testBit k := by
      have hb := decodeReg_testBit (fun i => tPos + i) (n + 1) g2 k hk
      rw [hg2_tdec] at hb
      rw [← hb, ht]; rfl
    rw [hsel, hg2_win0, Nat.zero_add, hg2_ctrl, hg2_tposbit, Bool.true_and, Bool.xor_self]
  -- tancBase clean on g3 (the 2nd tRead returns its ancilla clean)
  have hg3_tanc : ∀ i, i < w4 → g3 (tancBase + i) = false := fun i hi => by
    rw [hg3]; exact tRead_anc_clean w4 n tPos tancBase residBase (Tfam j) trunc j g2 hTR hg2_tanc i hi
  -- cmp / cad / acc-top / tPos-top clean on g3 (reduce restores them; tRead frames them)
  have hg3_cmp0 : ∀ i, i < n + 2 → g3 (cmpBase + i) = false := fun i hi => by
    rw [hg3_frame _ (fun jj hjj => by omega) (fun k hk => by omega), hg2]; exact hg2_cmp i hi
  have hg3_cad0 : ∀ i, i < n + 2 → g3 (cadBase + i) = false := fun i hi => by
    rw [hg3_frame _ (fun jj hjj => by omega) (fun k hk => by omega), hg2]; exact hg2_cad i hi
  have hg3_cadcarry : g3 (cadBase + (n + 2)) = false := by
    rw [hg3_frame _ (fun jj hjj => by omega) (fun k hk => by omega),
        hg2_gapframe _ (by omega) (by omega) (by omega), hg1_gapframe _ (by omega) (by omega)]
    exact hs0_cadcarry
  have hg3_acctop1 : g3 (accBase + (n + 1)) = false := by
    rw [hg3_frame _ (fun jj hjj => by omega) (fun k hk => by omega),
        hg2_gapframe _ (le_refl _) (by omega) (by omega), hg1_gapframe _ (le_refl _) (by omega)]
    exact hs0_acctop1
  have hg3_acctop2 : g3 (accBase + (n + 2)) = false := by
    rw [hg3_frame _ (fun jj hjj => by omega) (fun k hk => by omega),
        hg2_gapframe _ (by omega) (by omega) (by omega), hg1_gapframe _ (by omega) (by omega)]
    exact hs0_acctop2
  have hg3_tregtop1 : g3 (tPos + (n + 1)) = false := by
    rw [hg3_frame _ (fun jj hjj => by omega) (fun k hk => by omega),
        hg2_gapframe _ (by omega) (by omega) (by omega), hg1_gapframe _ (by omega) (by omega)]
    exact hs0_tregtop1
  have hg3_tregtop2 : g3 (tPos + (n + 2)) = false := by
    rw [hg3_frame _ (fun jj hjj => by omega) (fun k hk => by omega),
        hg2_gapframe _ (by omega) (by omega) (by omega), hg1_gapframe _ (by omega) (by omega)]
    exact hs0_tregtop2
  -- === ASSEMBLE the output invariant ===
  rw [hg3eq]
  exact ⟨⟨hg3_ctrl, hg3_anc, hg3_addend, hg3_carry, hg3_addr, hg3_flag, hg3_dlog,
      Nat.mod_lt _ htrunc_pos, hg3_res⟩,
    hg3_tpos, hg3_tanc, hg3_cmp0, hg3_cad0, hg3_cadcarry, hg3_acctop1, hg3_acctop2,
    hg3_tregtop1, hg3_tregtop2⟩

/-============================================================================
  PART 5 -- [STEP B] THE FULL SEED-CLEAN loop4 TWIN FOLD + ITS COSET-ACCUMULATION VALUE.

  `rowLoop4ContigFullRev` folds `contigLookupSubStepFullRev` over the windows (a pure
  `Gate`, `seqAllG`).  UNLIKE the Bennett twin, there is NO per-window garbage wire: every
  window reuses the SAME `t`-registers (`tPos`, `tancBase`), which return clean each step.
  The fold's `Q_result` decode is the SAME COSET ACCUMULATION as the measured
  `rowLoop4Contig_coset_val`, via `accumulating_fold_bridge`-style induction on the CLEAN
  invariant `Loop4WindowInvFullRev` and the returns-clean lemma from PART 4.
============================================================================-/

/-- **[STEP B -- THE FULL SEED-CLEAN loop4 TWIN FOLD]** -- `numWin4` reversible per-window
    (t-read ; subtract ; FullRev-reduce ; t-unread) steps on the SAME shared `t`-registers.
    A pure `Gate` (`seqAllG`).  NO Bennett garbage. -/
def rowLoop4ContigFullRev
    (w4 n accBase addBase ancBase addrBase residBase flagPos tPos cmpBase cadBase tancBase : Nat)
    (Tfam : Nat → Nat → Nat) (trunc numWin4 : Nat) : Gate :=
  FormalRV.Audit.GidneyEkera2021.ModExpAtUnmul.seqAllG
    ((List.range numWin4).map
      (fun j => contigLookupSubStepFullRev w4 n accBase addBase ancBase addrBase residBase
        flagPos tPos cmpBase cadBase tancBase (Tfam j) trunc j))

/-- Peel the last window of the seed-clean loop4 fold over `range (N+1)`. -/
theorem rowLoop4ContigFullRev_succ
    (w4 n accBase addBase ancBase addrBase residBase flagPos tPos cmpBase cadBase tancBase : Nat)
    (Tfam : Nat → Nat → Nat) (trunc N : Nat) (g0 : Nat → Bool) :
    Gate.applyNat (rowLoop4ContigFullRev w4 n accBase addBase ancBase addrBase residBase flagPos
        tPos cmpBase cadBase tancBase Tfam trunc (N + 1)) g0
      = Gate.applyNat (contigLookupSubStepFullRev w4 n accBase addBase ancBase addrBase residBase
          flagPos tPos cmpBase cadBase tancBase (Tfam N) trunc N)
          (Gate.applyNat (rowLoop4ContigFullRev w4 n accBase addBase ancBase addrBase residBase
            flagPos tPos cmpBase cadBase tancBase Tfam trunc N) g0) := by
  unfold rowLoop4ContigFullRev
  exact FormalRV.Audit.GidneyEkera2021.ModExpAtUnmul.applyNat_seqAllG_range_succ
    (fun j => contigLookupSubStepFullRev w4 n accBase addBase ancBase addrBase residBase flagPos
      tPos cmpBase cadBase tancBase (Tfam j) trunc j) N g0

/-- **[STEP B -- THE FOLD OUTPUT INVARIANT]** -- from a clean `Loop4WindowInvFullRev` input at
    seed accumulator `x0`, the loop4 FullRev fold twin output satisfies `Loop4WindowInvFullRev`
    at the coset-accumulated `x_out`.  EVERY non-`Q_result` field (residue pinning + ALL
    scratch incl flag + the two `t`-registers) is pinned to a SEED-FREE value.  Proved by the
    SAME per-step returns-clean lemma (PART 4). -/
theorem rowLoop4ContigFullRev_output_inv
    (w4 n accBase addBase ancBase addrBase residBase flagPos tPos cmpBase cadBase tancBase : Nat)
    (Tfam : Nat → Nat → Nat) (trunc r numWin4 : Nat) (hw : 0 < w4)
    (hL : ∀ j, Loop4FullRevLayout w4 n accBase addBase ancBase addrBase residBase flagPos tPos cmpBase cadBase tancBase trunc j)
    (x0 : Nat) (f : Nat → Bool)
    (hf : Loop4WindowInvFullRev w4 n accBase addBase ancBase addrBase residBase flagPos tPos cmpBase cadBase tancBase trunc r x0 f) :
    Loop4WindowInvFullRev w4 n accBase addBase ancBase addrBase residBase flagPos tPos cmpBase cadBase tancBase trunc r
        ((x0 + (Finset.range numWin4).sum (fun j => trunc - Tfam j (window w4 r j) % trunc)) % trunc)
        (Gate.applyNat (rowLoop4ContigFullRev w4 n accBase addBase ancBase addrBase residBase flagPos
          tPos cmpBase cadBase tancBase Tfam trunc numWin4) f) := by
  induction numWin4 with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.add_zero]
    have hx0lt : x0 < trunc := hf.1.2.2.2.2.2.2.2.1
    have hid : Gate.applyNat (rowLoop4ContigFullRev w4 n accBase addBase ancBase addrBase residBase
        flagPos tPos cmpBase cadBase tancBase Tfam trunc 0) f = f := by
      unfold rowLoop4ContigFullRev
      simp [FormalRV.Audit.GidneyEkera2021.ModExpAtUnmul.seqAllG, Gate.applyNat_I]
    rw [Nat.mod_eq_of_lt hx0lt, hid]; exact hf
  | succ N ih =>
    rw [rowLoop4ContigFullRev_succ, Finset.sum_range_succ]
    have hstep := contigLookupSubStepFullRev_returns_clean w4 n accBase addBase ancBase addrBase
      residBase flagPos tPos cmpBase cadBase tancBase Tfam trunc r hw hL N
      ((x0 + (Finset.range N).sum (fun j => trunc - Tfam j (window w4 r j) % trunc)) % trunc)
      (Gate.applyNat (rowLoop4ContigFullRev w4 n accBase addBase ancBase addrBase residBase flagPos
        tPos cmpBase cadBase tancBase Tfam trunc N) f)
      ih
    have hcontrib : contribution4 Tfam w4 r trunc N = trunc - Tfam N (window w4 r N) % trunc := rfl
    have hmod : (((x0 + (Finset.range N).sum (fun j => trunc - Tfam j (window w4 r j) % trunc)) % trunc)
                  + contribution4 Tfam w4 r trunc N) % trunc
              = (x0 + ((Finset.range N).sum (fun j => trunc - Tfam j (window w4 r j) % trunc)
                  + (trunc - Tfam N (window w4 r N) % trunc))) % trunc := by
      rw [hcontrib, Nat.mod_add_mod, Nat.add_assoc]
    rw [hmod] at hstep
    exact hstep

/-- **[STEP B HEADLINE] -- `rowLoop4ContigFullRev_val`.**  The SEED-CLEAN loop4 fold twin lands
    the SAME `Q_result` COSET ACCUMULATION `(x0 + Sum_{j<numWin4} (trunc - Tfam j [window j] %
    trunc)) % trunc` as the MEASURED `rowLoop4Contig_coset_val`, on every clean
    `Loop4WindowInvFullRev` input.  A pure `Gate`, coherently controllable, with NO Bennett
    garbage.  Read off the `Q_result` decode from the fold output invariant. -/
theorem rowLoop4ContigFullRev_val
    (w4 n accBase addBase ancBase addrBase residBase flagPos tPos cmpBase cadBase tancBase : Nat)
    (Tfam : Nat → Nat → Nat) (trunc r numWin4 : Nat) (hw : 0 < w4)
    (hL : ∀ j, Loop4FullRevLayout w4 n accBase addBase ancBase addrBase residBase flagPos tPos cmpBase cadBase tancBase trunc j)
    (x0 : Nat) (f : Nat → Bool)
    (hf : Loop4WindowInvFullRev w4 n accBase addBase ancBase addrBase residBase flagPos tPos cmpBase cadBase tancBase trunc r x0 f) :
    decodeReg (fun i => accBase + i) (n + 1)
        (Gate.applyNat (rowLoop4ContigFullRev w4 n accBase addBase ancBase addrBase residBase flagPos
          tPos cmpBase cadBase tancBase Tfam trunc numWin4) f)
      = (x0 + (Finset.range numWin4).sum (fun j => trunc - Tfam j (window w4 r j) % trunc)) % trunc :=
  (rowLoop4ContigFullRev_output_inv w4 n accBase addBase ancBase addrBase residBase flagPos tPos
    cmpBase cadBase tancBase Tfam trunc r numWin4 hw hL x0 f hf).1.2.2.2.2.2.2.1

/-- **The seed-clean loop4 fold twin IS a pure `Gate`** (no `EGate.mz`, no garbage) -- the
    whole point: coherently controllable, value-identical `Q_result` to the measured loop4. -/
theorem rowLoop4ContigFullRev_isGate
    (w4 n accBase addBase ancBase addrBase residBase flagPos tPos cmpBase cadBase tancBase : Nat)
    (Tfam : Nat → Nat → Nat) (trunc numWin4 : Nat) :
    ∃ g : Gate, rowLoop4ContigFullRev w4 n accBase addBase ancBase addrBase residBase flagPos
        tPos cmpBase cadBase tancBase Tfam trunc numWin4 = g :=
  ⟨_, rfl⟩

/-============================================================================
  PART 6 -- [STEP C] SEED-INDEPENDENCE (the payoff): NO wire off `Q_result` carries the seed.

  This is the whole reason for the seed-clean reduce.  For the garbage twin
  (`ResidueSeedIndep`), the flag was cleared per-window but the borrow LEAKED into a
  persistent `gFam j` garbage wire that carried the seed off the `Q_result` band -- the
  `OurPsiSeedSwapOffQBand` obstacle.  Here EVERY wire off `Q_result` -- the residue register,
  ALL shared scratch (anc/addend/carry/addr), the FLAG, and BOTH `t`-registers (`tPos`,
  `tancBase`) -- returns to a SEED-FREE value (residue-pinned or clean), by
  `rowLoop4ContigFullRev_output_inv`.  So the ONLY seed-dependent register is `Q_result`.
  This removes the loop4-level garbage obstacle entirely.
============================================================================-/

/-- **[STEP C] -- the loop4 FullRev output's residue wire is SEED-INDEPENDENT.**  Wire
    `residBase + j*w4 + i` holds `(window w4 r j).testBit i` on ANY clean input at ANY seed
    `x0` -- a function of the residue `r` (= EXPONENT), not the seed. -/
theorem ourLoop4FullRev_residueBit_seed_indep
    (w4 n accBase addBase ancBase addrBase residBase flagPos tPos cmpBase cadBase tancBase : Nat)
    (Tfam : Nat → Nat → Nat) (trunc r numWin4 : Nat) (hw : 0 < w4)
    (hL : ∀ j, Loop4FullRevLayout w4 n accBase addBase ancBase addrBase residBase flagPos tPos cmpBase cadBase tancBase trunc j)
    (x0 : Nat) (f : Nat → Bool)
    (hf : Loop4WindowInvFullRev w4 n accBase addBase ancBase addrBase residBase flagPos tPos cmpBase cadBase tancBase trunc r x0 f)
    (j i : Nat) (hi : i < w4) :
    Gate.applyNat (rowLoop4ContigFullRev w4 n accBase addBase ancBase addrBase residBase flagPos
        tPos cmpBase cadBase tancBase Tfam trunc numWin4) f (residBase + j * w4 + i)
      = (window w4 r j).testBit i :=
  (rowLoop4ContigFullRev_output_inv w4 n accBase addBase ancBase addrBase residBase flagPos tPos
    cmpBase cadBase tancBase Tfam trunc r numWin4 hw hL x0 f hf).1.2.2.2.2.2.2.2.2 j i hi

/-- **[STEP C] -- the loop4 FullRev output's scratch wires are ALL SEED-INDEPENDENT (clean),
    INCLUDING the flag AND the two `t`-registers.**  NO garbage wire retains the borrow/seed:
    control `0` -> `true`; ancilla / addend / carry / address / FLAG / `tPos` word / `tancBase`
    -> `false`; all seed-free.  This is the garbage-free contrast to the Bennett twin. -/
theorem ourLoop4FullRev_scratchWire_seed_indep
    (w4 n accBase addBase ancBase addrBase residBase flagPos tPos cmpBase cadBase tancBase : Nat)
    (Tfam : Nat → Nat → Nat) (trunc r numWin4 : Nat) (hw : 0 < w4)
    (hL : ∀ j, Loop4FullRevLayout w4 n accBase addBase ancBase addrBase residBase flagPos tPos cmpBase cadBase tancBase trunc j)
    (x0 : Nat) (f : Nat → Bool)
    (hf : Loop4WindowInvFullRev w4 n accBase addBase ancBase addrBase residBase flagPos tPos cmpBase cadBase tancBase trunc r x0 f) :
    Gate.applyNat (rowLoop4ContigFullRev w4 n accBase addBase ancBase addrBase residBase flagPos
        tPos cmpBase cadBase tancBase Tfam trunc numWin4) f 0 = true
    ∧ (∀ i, i < w4 → Gate.applyNat (rowLoop4ContigFullRev w4 n accBase addBase ancBase addrBase residBase flagPos
        tPos cmpBase cadBase tancBase Tfam trunc numWin4) f (ancBase + i) = false)
    ∧ (∀ i, i < n + 1 → Gate.applyNat (rowLoop4ContigFullRev w4 n accBase addBase ancBase addrBase residBase flagPos
        tPos cmpBase cadBase tancBase Tfam trunc numWin4) f (addBase + i) = false)
    ∧ Gate.applyNat (rowLoop4ContigFullRev w4 n accBase addBase ancBase addrBase residBase flagPos
        tPos cmpBase cadBase tancBase Tfam trunc numWin4) f (addBase + (n + 1)) = false
    ∧ (∀ i, i < w4 → Gate.applyNat (rowLoop4ContigFullRev w4 n accBase addBase ancBase addrBase residBase flagPos
        tPos cmpBase cadBase tancBase Tfam trunc numWin4) f (addrBase + i) = false)
    ∧ Gate.applyNat (rowLoop4ContigFullRev w4 n accBase addBase ancBase addrBase residBase flagPos
        tPos cmpBase cadBase tancBase Tfam trunc numWin4) f flagPos = false
    -- the two t-registers -- the WOULD-BE garbage in the Bennett twin -- return CLEAN:
    ∧ (∀ k, k < n + 1 → Gate.applyNat (rowLoop4ContigFullRev w4 n accBase addBase ancBase addrBase residBase flagPos
        tPos cmpBase cadBase tancBase Tfam trunc numWin4) f (tPos + k) = false)
    ∧ (∀ i, i < w4 → Gate.applyNat (rowLoop4ContigFullRev w4 n accBase addBase ancBase addrBase residBase flagPos
        tPos cmpBase cadBase tancBase Tfam trunc numWin4) f (tancBase + i) = false) := by
  have hinv := rowLoop4ContigFullRev_output_inv w4 n accBase addBase ancBase addrBase residBase flagPos
    tPos cmpBase cadBase tancBase Tfam trunc r numWin4 hw hL x0 f hf
  obtain ⟨⟨hctrl, hanc, haddend, hcarry, haddr, hflag, _, _, _⟩, htpos, htanc, _⟩ := hinv
  exact ⟨hctrl, hanc, haddend, hcarry, haddr, hflag, htpos, htanc⟩

/-- **[STEP C -- THE CRUX] -- the loop4 FullRev output SEED-DECOMPOSITION (GARBAGE-FREE).**  For
    two seed accumulators `x0`, `x0'`, both clean at the SAME residue `r`, the loop4 FullRev
    fold twin outputs AGREE on EVERY constrained non-`Q_result` wire: the residue register (both
    residue-pinned) AND ALL scratch, INCLUDING the flag and BOTH `t`-registers (all clean).  So
    the ONLY register whose output can depend on the seed is `Q_result` `[accBase, accBase+(n+1))`.
    UNLIKE `ResidueSeedIndep.ourLoop4_output_seed_decomp`, there is NO garbage wire left --
    the seed-clean reduce removes the loop4-level garbage obstacle entirely. -/
theorem ourLoop4FullRev_output_seed_decomp
    (w4 n accBase addBase ancBase addrBase residBase flagPos tPos cmpBase cadBase tancBase : Nat)
    (Tfam : Nat → Nat → Nat) (trunc r numWin4 : Nat) (hw : 0 < w4)
    (hL : ∀ j, Loop4FullRevLayout w4 n accBase addBase ancBase addrBase residBase flagPos tPos cmpBase cadBase tancBase trunc j)
    (x0 x0' : Nat) (f f' : Nat → Bool)
    (hf : Loop4WindowInvFullRev w4 n accBase addBase ancBase addrBase residBase flagPos tPos cmpBase cadBase tancBase trunc r x0 f)
    (hf' : Loop4WindowInvFullRev w4 n accBase addBase ancBase addrBase residBase flagPos tPos cmpBase cadBase tancBase trunc r x0' f') :
    let G := fun g => Gate.applyNat (rowLoop4ContigFullRev w4 n accBase addBase ancBase addrBase residBase flagPos
      tPos cmpBase cadBase tancBase Tfam trunc numWin4) g
    -- residue register agrees (both pinned to r, a function of the EXPONENT):
    (∀ j i, i < w4 → G f (residBase + j * w4 + i) = G f' (residBase + j * w4 + i))
    -- all shared scratch agrees (both clean):
    ∧ (∀ i, i < w4 → G f (ancBase + i) = G f' (ancBase + i))
    ∧ (∀ i, i < n + 1 → G f (addBase + i) = G f' (addBase + i))
    ∧ G f (addBase + (n + 1)) = G f' (addBase + (n + 1))
    ∧ (∀ i, i < w4 → G f (addrBase + i) = G f' (addrBase + i))
    ∧ G f flagPos = G f' flagPos
    ∧ G f 0 = G f' 0
    -- the two t-registers agree (both clean) -- the WOULD-BE garbage carries NO seed:
    ∧ (∀ k, k < n + 1 → G f (tPos + k) = G f' (tPos + k))
    ∧ (∀ i, i < w4 → G f (tancBase + i) = G f' (tancBase + i)) := by
  intro G
  simp only [G]
  have hres := ourLoop4FullRev_residueBit_seed_indep w4 n accBase addBase ancBase addrBase residBase flagPos
    tPos cmpBase cadBase tancBase Tfam trunc r numWin4 hw hL x0 f hf
  have hres' := ourLoop4FullRev_residueBit_seed_indep w4 n accBase addBase ancBase addrBase residBase flagPos
    tPos cmpBase cadBase tancBase Tfam trunc r numWin4 hw hL x0' f' hf'
  obtain ⟨hctrl, hanc, haddend, hcarry, haddr, hflag, htpos, htanc⟩ :=
    ourLoop4FullRev_scratchWire_seed_indep w4 n accBase addBase ancBase addrBase residBase flagPos
      tPos cmpBase cadBase tancBase Tfam trunc r numWin4 hw hL x0 f hf
  obtain ⟨hctrl', hanc', haddend', hcarry', haddr', hflag', htpos', htanc'⟩ :=
    ourLoop4FullRev_scratchWire_seed_indep w4 n accBase addBase ancBase addrBase residBase flagPos
      tPos cmpBase cadBase tancBase Tfam trunc r numWin4 hw hL x0' f' hf'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j i hi; rw [hres j i hi, hres' j i hi]
  · intro i hi; rw [hanc i hi, hanc' i hi]
  · intro i hi; rw [haddend i hi, haddend' i hi]
  · rw [hcarry, hcarry']
  · intro i hi; rw [haddr i hi, haddr' i hi]
  · rw [hflag, hflag']
  · rw [hctrl, hctrl']
  · intro k hk; rw [htpos k hk, htpos' k hk]
  · intro i hi; rw [htanc i hi, htanc' i hi]

/-- **[STEP C -- HEADLINE] `rowLoop4ContigFullRev_seed_indep`.**  The loop4 FullRev fold twin's
    output OFF the `Q_result` band is SEED-INDEPENDENT: for two seeds at the SAME residue `r`,
    EVERY non-`Q_result` wire agrees -- residue register (pinned to `r`), all shared scratch,
    the FLAG, and BOTH `t`-registers.  There is NO garbage wire carrying the seed (contrast the
    Bennett twin's `gFam j`).  So in the double-seed Born overlap the residue/scratch factor is
    `1`, leaving ONLY the `Q_result` seed difference -- the loop4-level garbage obstacle is gone. -/
theorem rowLoop4ContigFullRev_seed_indep
    (w4 n accBase addBase ancBase addrBase residBase flagPos tPos cmpBase cadBase tancBase : Nat)
    (Tfam : Nat → Nat → Nat) (trunc r numWin4 : Nat) (hw : 0 < w4)
    (hL : ∀ j, Loop4FullRevLayout w4 n accBase addBase ancBase addrBase residBase flagPos tPos cmpBase cadBase tancBase trunc j)
    (x0 x0' : Nat) (f f' : Nat → Bool)
    (hf : Loop4WindowInvFullRev w4 n accBase addBase ancBase addrBase residBase flagPos tPos cmpBase cadBase tancBase trunc r x0 f)
    (hf' : Loop4WindowInvFullRev w4 n accBase addBase ancBase addrBase residBase flagPos tPos cmpBase cadBase tancBase trunc r x0' f')
    (p : Nat)
    -- p is any wire OFF the Q_result band that the invariant constrains
    (hp : (∃ j i, i < w4 ∧ p = residBase + j * w4 + i)
        ∨ (∃ i, i < w4 ∧ p = ancBase + i)
        ∨ (∃ i, i < n + 1 ∧ p = addBase + i) ∨ p = addBase + (n + 1)
        ∨ (∃ i, i < w4 ∧ p = addrBase + i) ∨ p = flagPos ∨ p = 0
        ∨ (∃ k, k < n + 1 ∧ p = tPos + k) ∨ (∃ i, i < w4 ∧ p = tancBase + i)) :
    Gate.applyNat (rowLoop4ContigFullRev w4 n accBase addBase ancBase addrBase residBase flagPos
        tPos cmpBase cadBase tancBase Tfam trunc numWin4) f p
      = Gate.applyNat (rowLoop4ContigFullRev w4 n accBase addBase ancBase addrBase residBase flagPos
        tPos cmpBase cadBase tancBase Tfam trunc numWin4) f' p := by
  obtain ⟨hd_res, hd_anc, hd_add, hd_carry, hd_addr, hd_flag, hd_ctrl, hd_tpos, hd_tanc⟩ :=
    ourLoop4FullRev_output_seed_decomp w4 n accBase addBase ancBase addrBase residBase flagPos
      tPos cmpBase cadBase tancBase Tfam trunc r numWin4 hw hL x0 x0' f f' hf hf'
  rcases hp with ⟨j, i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | rfl | ⟨i, hi, rfl⟩ | rfl | rfl
    | ⟨k, hk, rfl⟩ | ⟨i, hi, rfl⟩
  · exact hd_res j i hi
  · exact hd_anc i hi
  · exact hd_add i hi
  · exact hd_carry
  · exact hd_addr i hi
  · exact hd_flag
  · exact hd_ctrl
  · exact hd_tpos k hk
  · exact hd_tanc i hi

/-============================================================================
  PART 7 -- NON-VACUITY: a concrete layout satisfying `Loop4FullRevLayout` for every window.

  Turns "the layout is satisfiable" into a THEOREM: a concrete stacked offset assignment
  (general `w4 = 2`, NOT `w4 = 1`) discharges every gap of `Loop4FullRevLayout` at every window
  index `j`, so the STEP A/B/C hypotheses are jointly satisfiable.  (The reduce's flag-clean
  itself is separately witnessed by `ContigReduceFullRev.fullRev_flag_clean_witness`.)
============================================================================-/

/-- **NON-VACUITY (layout).**  With `w4 = 2`, `n = 2`, and the stacked offsets
    `tanc=3, cmp=5, acc=9, tPos=14, cad=19, flag=24, add=25, addr=29, anc=31, resid=33`,
    `trunc=3`, the `Loop4FullRevLayout` holds for EVERY window `j` -- every gap by `omega`.
    General `w4` (here `2`, never `1`). -/
theorem loop4FullRevLayout_witness :
    ∀ j, Loop4FullRevLayout 2 2 9 25 31 29 33 24 14 5 19 3 3 j := by
  intro j
  exact
    { base_layout :=
        { dlog_lt_add := by omega
          add_lt_addr := by omega
          addr_lt_anc := by omega
          anc_lt_y := by omega
          ctrl_lt_dlog := by omega }
      rev_layout :=
        { gap_cmp_acc := by omega, gap_acc_t := by omega, gap_t_cad := by omega,
          flag_lo := by omega, flag_gap_hi := by omega, reduce_gap := by omega }
      tread_layout :=
        { tpos_pos := by omega, tanc_pos := by omega, resid_pos := by omega,
          tpos_tanc := by omega, tpos_resid := Or.inl (by omega), tanc_resid := Or.inl (by omega) }
      trunc_pos := by omega
      trunc_band := by norm_num
      cad_lt_add := by omega
      add_lt_resid := by omega
      addr_lt_resid := by omega
      anc_lt_resid := by omega
      tanc_lt_cmp := by omega
      tpos_lt_add := by omega
      add_lt_addr := by omega }

/-! ## Verification gates -- the seed-clean loop4 twin (t-live subtract + FullRev reduce),
    its value, returns-clean, fold value, and seed-independence, axiom-clean
    {propext, Classical.choice, Quot.sound}. -/

#verify_clean FormalRV.Audit.Gidney2025.Loop4FullRev.tRead_val
#verify_clean FormalRV.Audit.Gidney2025.Loop4FullRev.contigLookupSubStepFullRev_val
#verify_clean FormalRV.Audit.Gidney2025.Loop4FullRev.contigLookupSubStepFullRev_returns_clean
#verify_clean FormalRV.Audit.Gidney2025.Loop4FullRev.rowLoop4ContigFullRev_succ
#verify_clean FormalRV.Audit.Gidney2025.Loop4FullRev.rowLoop4ContigFullRev_output_inv
#verify_clean FormalRV.Audit.Gidney2025.Loop4FullRev.rowLoop4ContigFullRev_val
#verify_clean FormalRV.Audit.Gidney2025.Loop4FullRev.ourLoop4FullRev_residueBit_seed_indep
#verify_clean FormalRV.Audit.Gidney2025.Loop4FullRev.ourLoop4FullRev_scratchWire_seed_indep
#verify_clean FormalRV.Audit.Gidney2025.Loop4FullRev.ourLoop4FullRev_output_seed_decomp
#verify_clean FormalRV.Audit.Gidney2025.Loop4FullRev.rowLoop4ContigFullRev_seed_indep
#verify_clean FormalRV.Audit.Gidney2025.Loop4FullRev.loop4FullRevLayout_witness

end FormalRV.Audit.Gidney2025.Loop4FullRev
