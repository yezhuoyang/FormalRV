/-
  FormalRV.Audit.Gidney2025.PerPrimeBodyRev
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- REBUILD-SHOR STEP 1.5:  the REVERSIBLE TWIN of
  our per-prime body, so our modexp can be used as a COHERENTLY-CONTROLLED QPE
  oracle (a QPE `selectGate` is Gate-only: you cannot coherently control a
  measurement).

  ## WHY (the STEP-1 finding)

  Our `perPrimeBodyEGate` (RealModexpPerPrimeBody.rowPerPrimeBody /
  RealModexpOverPrimesFoldValue) is a MEASURED `EGate`: the Toffoli-saving loop1 /
  loop3 / loop4 adders each use `EGate.mz` (measure-uncompute of the addend / QROM
  ancilla).  A coherently-controlled oracle must be a pure `Gate`.  The FIX is the
  standard M2-value/resource separation: the measured version is a resource
  optimisation FOR THE COUNT; the REVERSIBLE TWIN (measured `mz` -> reversible
  re-read, Bennett uncompute) is the coherent-correctness object.  It computes the
  SAME data transform on clean inputs, so `ourReadout` transfers, and it IS
  controllable (a pure `Gate`).

  ## STEP 0 -- the per-prime body stage classification (measured vs already-Gate)

  The per-prime body is  loop1 ; loop2 ; loop3 ; loop4 ; unloop3 ; unloop2  on the
  shared reordered layout (RealModexpPerPrimeBody.rowPerPrimeBody):

    loop2, unloop2      : already pure reversible `Gate` (RealModexpLoop2Contig)
    unloop3             : already pure reversible `Gate` (= reverse of loop3's twin)
    loop3               : MEASURED -- but its reversible twin `rowLoop3Rev` +
                          `rowLoop3Rev_agrees` ALREADY EXIST (RealModexpUnloop3Contig).
    loop1  (rowLoop1Contig): MEASURED via `unaryQROMAt` (internal `mz`) + `mzList`
                          (addend clear).  THIS FILE builds `rowLoop1ContigRev`.
    loop4  (rowLoop4Contig): MEASURED via loop1's measured add-step (same `unaryQROMAt`
                          + `mzList`) AND the reduce's `EGate.mz flagPos` (borrow clear).
                          The add half's twin is built here; the borrow-flag reversible
                          clear is FLAGGED as the honest remaining obstacle (see bottom).

  ## What THIS file delivers

    * `contigWindowAddStepRev` -- the pure-`Gate` reversible twin of loop1's
      per-window body `contigWindowAddStep`: replace the measured QROM read
      `unaryQROMAt` by `unaryQROMAtRev` (reused from `ModExpAtUnmul`) and the
      measured addend clear `mzList` by a SECOND reversible read `unaryQROMAtRev`
      (Bennett uncompute -- after the relocated adder the addend STILL holds `T v`
      by `relocated_addendRestored`, so the second read XORs `T v` back to 0).
    * `contigWindowAddStepRev_agrees` -- the STEP-level agreement: the twin's
      `Gate.applyNat` = the measured step's `EGate.applyNat` on a clean input
      (the loop1 `ContigLayout` + the clean-scratch predicate loop1 consumes).
    * `rowLoop1ContigRev` -- fold the twin over `numWin` windows.
    * `rowLoop1ContigRev_agrees` -- MILESTONE: the fold twin agrees with the
      measured `rowLoop1Contig` on every `ContigWindowInv` clean input, by
      threading the per-step agreement through the fold via the measured fold's
      own carried invariant `contigWindowAddStep_returns_clean`.
    * loop3 twin: REUSED verbatim (`rowLoop3Rev` / `rowLoop3Rev_agrees`).

  REUSE (per the standing reuse/modularity directive):
    * `unaryQROMAtRev` / `unaryQROMAtRev_agrees` (ModExpAtUnmul) -- the reversible
      QROM read + its measured-agreement (the Bennett QROM twin, PROVEN).
    * `relocated_addendRestored` / `relocated_sumCorrect` / `relocated_frame`
      (RelocatedTransport) -- the addend is restored to `T v` after the adder.
    * loop1's OWN frames (`copyWindowTo_*`, `contigWindowAddStep_*`) and its
      clean-fold invariant `ContigWindowInv` + `contigWindowAddStep_returns_clean`.
    * `rowLoop3Rev` / `rowLoop3Rev_agrees` (RealModexpUnloop3Contig) -- loop3 twin.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only
  comments.  NOT wired into any aggregate root; does NOT edit any existing theorem.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.Loop1.RealModexpLoop1ContigFold
import FormalRV.Audit.Gidney2025.Modexp.Loop4.RealModexpLoop4Contig
import FormalRV.Audit.Gidney2025.Modexp.Unloop.RealModexpUnloop3Contig
import FormalRV.Audit.GidneyEkera2021.Modexp.AtMul.ModExpAtUnmul
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.Gidney2025.PerPrimeBodyRev

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.MeasUncomputeAt
open FormalRV.Shor.WindowedCircuit
open FormalRV.Audit.Gidney2025.RealModexpPerWindow
open FormalRV.Audit.Gidney2025.RealModexpLoop1Contig
open FormalRV.Audit.Gidney2025.RealModexpLoop1ContigFold
open FormalRV.Audit.Gidney2025.RealModexpLoop4Contig
open FormalRV.Audit.GidneyEkera2021.ModExpAtUnmul (unaryQROMAtRev unaryQROMAtRev_agrees)

/-============================================================================
  PART 1 -- THE REVERSIBLE TWIN OF loop1's PER-WINDOW BODY.

  loop1's measured body (RealModexpLoop1Contig.contigWindowAddStep) is

      copyWindowTo ; unaryQROMAt ; relocatedAdderCircuit ; mzList(addend) ; copyWindowTo

  measured ONLY via the internal `mz`s of `unaryQROMAt` (its AND-ancilla clears) and
  the explicit `mzList` clearing the addend block.  The reversible twin replaces:
    * `unaryQROMAt (fun k => addBase + k) ...`  ->  `unaryQROMAtRev (fun k => addBase + k) ...`
    * `mzList ((List.range bits).map (fun k => addBase + k))`  ->  a SECOND
      `unaryQROMAtRev (fun k => addBase + k) ...`  (Bennett uncompute)

  exactly mirroring `ModExpAtUnmul.babbushLookupAddAtRev` (which does the same for the
  Cuccaro `babbushLookupAddAt`).  The two `copyWindowTo` were already pure `Gate`s.
============================================================================-/

/-- **The reversible twin of loop1's per-window add step** -- a pure `Gate`.
    Copy the exponent window into the address register; read `T v` into the addend
    with the REVERSIBLE QROM `unaryQROMAtRev`; add it into `Q_dlog` with the
    plain-contiguous relocated adder; Bennett-uncompute the addend with a SECOND
    reversible read (XORing `T v` back to 0, since the adder restores the addend);
    uncopy the address register. -/
def contigWindowAddStepRev (w bits dlogBase addBase ancBase addrBase yBase : Nat)
    (T : Nat → Nat) (j : Nat) : Gate :=
  Gate.seq (copyWindowTo w yBase j (fun i => addrBase + i))
    (Gate.seq (unaryQROMAtRev (fun k => addBase + k) bits T addrBase ancBase w 0 0)
      (Gate.seq (relocatedAdderCircuit dlogBase addBase bits)
        (Gate.seq (unaryQROMAtRev (fun k => addBase + k) bits T addrBase ancBase w 0 0)
          (copyWindowTo w yBase j (fun i => addrBase + i)))))

/-============================================================================
  PART 2 -- THE STEP-LEVEL AGREEMENT.

  On the same clean input loop1's value lemma consumes (`ContigLayout` + clean
  scratch + `Q_dlog = dlog0` + exponent window `j` holds `v`), the twin's
  `Gate.applyNat` equals the measured step's `EGate.applyNat`.  The first read
  agrees (`unaryQROMAtRev_agrees`); the shared adder is identical; the second read
  vs the `mzList` both clear the addend (the addend still holds `T v` by
  `relocated_addendRestored`, so the reversible read XORs it back to 0), framing
  everything else -- exactly `babbushLookupAddAtRev_agrees`'s final argument, on the
  contiguous relocated-adder layout.
============================================================================-/

/-- **THE STEP AGREEMENT.**  The reversible twin `contigWindowAddStepRev` has the
    SAME `Gate.applyNat` action as the measured `contigWindowAddStep`'s
    `EGate.applyNat`, on any clean loop1 per-window input (`ContigLayout` + clean
    QROM ancillas / addend / carry / address, ctrl set, `Q_dlog = dlog0`, exponent
    window `j` holds `v < 2^w`, `T v < 2^bits`). -/
theorem contigWindowAddStepRev_agrees
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (T : Nat → Nat) (j : Nat)
    (dlog0 v : Nat) (f : Nat → Bool)
    (hL : ContigLayout w bits dlogBase addBase ancBase addrBase yBase j)
    (hw : 0 < w) (hv : v < 2 ^ w) (hbits : 0 < bits)
    (hdlog0 : dlog0 < 2 ^ bits) (hTv : T v < 2 ^ bits)
    (hctrl : f 0 = true)
    (hanc : ∀ i, i < w → f (ancBase + i) = false)
    (haddend : ∀ i, i < bits → f (addBase + i) = false)
    (hcarry : f (addBase + bits) = false)
    (haddr : ∀ i, i < w → f (addrBase + i) = false)
    (hdlog : decodeReg (fun i => dlogBase + i) bits f = dlog0)
    (hwin : ∀ i, i < w → f (yBase + j * w + i) = v.testBit i) :
    Gate.applyNat (contigWindowAddStepRev w bits dlogBase addBase ancBase addrBase yBase T j) f
      = EGate.applyNat (contigWindowAddStep w bits dlogBase addBase ancBase addrBase yBase T j) f := by
  obtain ⟨hgap, haddr_hi, hanc_lo, hy_lo, hctrl_lo⟩ := hL
  set aIdx : Nat → Nat := fun i => addrBase + i with haIdx
  set pos : Nat → Nat := fun k => addBase + k with hpos
  set cp := copyWindowTo w yBase j aIdx with hcp
  -- injectivity + disjointness facts for the QROM agreement / selection
  have hpos_inj : ∀ p q, p < bits → q < bits → pos p = pos q → p = q := by
    intro p q _ _ h; simp only [hpos] at h; omega
  have hAaddr : ∀ i k, i < w → k < w → i ≠ k → aIdx i ≠ aIdx k := by
    intro i k _ _ hne; simp only [haIdx]; omega
  have hActrl : ∀ i k, i < w → k < w → yBase + j * w + i ≠ aIdx k := by
    intro i k hi hk; simp only [haIdx]; omega
  -- QROM-agreement disjointness (ctrl = 0, addr = addrBase, anc = ancBase, word = pos)
  have h0_anc : ∀ i, i < w → (0 : Nat) ≠ ancBase + i := fun i hi => by omega
  have h0_addr : ∀ i, i < w → (0 : Nat) ≠ addrBase + i := fun i hi => by omega
  have haddr_anc : ∀ i i', i < w → i' < w → addrBase + i ≠ ancBase + i' := fun i i' hi hi' => by omega
  have hanc_addr : ∀ i i', i < w → i' < w → ancBase + i ≠ addrBase + i' := fun i i' hi hi' => by omega
  have h0_word : ∀ k, k < bits → (0 : Nat) ≠ pos k := fun k hk => by simp only [hpos]; omega
  have haddr_word : ∀ i k, i < w → k < bits → addrBase + i ≠ pos k := fun i k hi hk => by
    simp only [hpos]; omega
  have hanc_word : ∀ i k, i < w → k < bits → ancBase + i ≠ pos k := fun i k hi hk => by
    simp only [hpos]; omega
  -- ================= g1 = copy (loads the window value v into the address reg) =================
  set g1 := Gate.applyNat cp f with hg1
  have hframe1 : ∀ p, (∀ i, i < w → p ≠ aIdx i) → g1 p = f p := by
    intro p hp; rw [hg1, hcp]; exact copyWindowTo_frame w yBase j aIdx f p hp
  have hg1_addr : ∀ i, i < w → g1 (aIdx i) = v.testBit i := by
    intro i hi
    rw [hg1, hcp, copyWindowTo_loads w yBase j aIdx f hAaddr hActrl haddr i hi]
    exact hwin i hi
  have hg1_addr_dec : decodeReg (fun i => addrBase + i) w g1 = v := by
    rw [decodeReg_eq_mod_of_testBit (fun i => addrBase + i) w v g1
          (fun i hi => hg1_addr i hi), Nat.mod_eq_of_lt hv]
  have hg1_ctrl : g1 0 = true := by
    rw [hframe1 0 (fun i _ => by simp only [haIdx]; omega)]; exact hctrl
  have hg1_anc : ∀ i, i < w → g1 (ancBase + i) = false := by
    intro i hi; rw [hframe1 (ancBase + i) (fun k _ => by simp only [haIdx]; omega)]; exact hanc i hi
  have hg1_addend : ∀ i, i < bits → g1 (pos i) = false := by
    intro i hi; rw [hframe1 (pos i) (fun k _ => by simp only [haIdx, hpos]; omega)]
    simp only [hpos]; exact haddend i hi
  have hg1_carry : g1 (addBase + bits) = false := by
    rw [hframe1 (addBase + bits) (fun k _ => by simp only [haIdx]; omega)]; exact hcarry
  -- ============ FIRST READ agrees:  reversible QROM = measured QROM on g1 ============
  have agree1 : Gate.applyNat (unaryQROMAtRev pos bits T addrBase ancBase w 0 0) g1
      = EGate.applyNat (unaryQROMAt pos bits T addrBase ancBase w 0 0) g1 :=
    unaryQROMAtRev_agrees pos bits T addrBase ancBase w 0 0 g1 h0_anc h0_addr haddr_anc
      h0_word haddr_word hanc_word hg1_anc
  set u := EGate.applyNat (unaryQROMAt pos bits T addrBase ancBase w 0 0) g1 with hu
  -- read frames the address register / ctrl / carry; writes T v onto the addend; clears anc
  have hu_addr : decodeReg (fun i => addrBase + i) w u = v := by
    rw [← hg1_addr_dec]
    refine decodeReg_ext _ _ _ _ (fun i hi => ?_)
    rw [hu, unaryQROMAt_frame pos bits T addrBase ancBase w 0 0 g1 (addrBase + i)
          (fun k hk => haddr_word i k hi hk) (fun i' hi' => haddr_anc i i' hi hi')]
  have hu_ctrl : u 0 = true := by
    rw [hu, unaryQROMAt_frame pos bits T addrBase ancBase w 0 0 g1 0 h0_word h0_anc, hg1_ctrl]
  have hu_addend : ∀ k, k < bits → u (pos k) = (T v).testBit k := by
    intro k hk
    have hsel := unaryQROMAt_selects_word pos bits T addrBase ancBase hpos_inj w 0 0 g1
      hanc_word hanc_addr haddr_word h0_word h0_anc hg1_anc k hk
    rw [hu, hsel, hg1_ctrl, hg1_addend k hk, hg1_addr_dec, Nat.zero_add,
        Bool.false_xor, Bool.true_and]
  have hu_anc : ∀ i, i < w → u (ancBase + i) = false :=
    fun i hi => by rw [hu]; exact unaryQROMAt_anc_cleared pos bits T addrBase ancBase w 0 0 g1 i hi
  have hu_carry : u (addBase + bits) = false := by
    rw [hu, unaryQROMAt_frame pos bits T addrBase ancBase w 0 0 g1 (addBase + bits)
          (fun k hk => by simp only [hpos]; omega) (fun i hi => by omega), hg1_carry]
  have hu_dlog : decodeReg (fun i => dlogBase + i) bits u = decodeReg (fun i => dlogBase + i) bits g1 := by
    refine decodeReg_ext _ _ _ _ (fun i hi => ?_)
    rw [hu, unaryQROMAt_frame pos bits T addrBase ancBase w 0 0 g1 (dlogBase + i)
          (fun k hk => by simp only [hpos]; omega) (fun i' hi' => by omega)]
  have hu_addend_dec : decodeReg (fun i => addBase + i) bits u = T v := by
    rw [decodeReg_eq_mod_of_testBit (fun i => addBase + i) bits (T v) u
          (fun k hk => by simpa only [hpos] using hu_addend k hk), Nat.mod_eq_of_lt hTv]
  -- ============ the shared relocated adder:  Q_dlog += addend ============
  set adder := relocatedAdderCircuit dlogBase addBase bits with hadder
  set p2 := Gate.applyNat adder u with hp2
  -- addend restored to T v by the adder
  have hp2_addend : ∀ k, k < bits → p2 (pos k) = (T v).testBit k := by
    intro k hk
    rw [hp2, hadder, relocated_addendRestored bits dlogBase addBase u hgap k hk]
    simpa only [hpos] using hu_addend k hk
  have hp2_anc : ∀ i, i < w → p2 (ancBase + i) = false := by
    intro i hi
    rw [hp2, hadder, relocated_frame bits dlogBase addBase u (ancBase + i) hgap
          (by unfold inBlock; omega)]
    exact hu_anc i hi
  have hp2_ctrl : p2 0 = true := by
    rw [hp2, hadder, relocated_frame bits dlogBase addBase u 0 hgap (by unfold inBlock; omega), hu_ctrl]
  have hp2_addr : decodeReg (fun i => addrBase + i) w p2 = v := by
    rw [← hu_addr]
    refine decodeReg_ext _ _ _ _ (fun i hi => ?_)
    rw [hp2, hadder, relocated_frame bits dlogBase addBase u (addrBase + i) hgap
          (by unfold inBlock; omega)]
  -- ============ SECOND READ agrees on the post-adder state p2 (anc clean) ============
  have agree2 : Gate.applyNat (unaryQROMAtRev pos bits T addrBase ancBase w 0 0) p2
      = EGate.applyNat (unaryQROMAt pos bits T addrBase ancBase w 0 0) p2 :=
    unaryQROMAtRev_agrees pos bits T addrBase ancBase w 0 0 p2 h0_anc h0_addr haddr_anc
      h0_word haddr_word hanc_word hp2_anc
  -- ============ assemble: both sides = cp ( SECOND-CLEAR ( adder ( READ ( cp f ) ) ) ) ============
  -- reversible twin peel
  have hrevpeel : Gate.applyNat (contigWindowAddStepRev w bits dlogBase addBase ancBase addrBase yBase T j) f
      = Gate.applyNat cp
          (Gate.applyNat (unaryQROMAtRev pos bits T addrBase ancBase w 0 0) p2) := by
    show Gate.applyNat cp
        (Gate.applyNat (unaryQROMAtRev pos bits T addrBase ancBase w 0 0)
          (Gate.applyNat adder
            (Gate.applyNat (unaryQROMAtRev pos bits T addrBase ancBase w 0 0)
              (Gate.applyNat cp f)))) = _
    rw [← hg1, agree1, ← hp2]
  -- measured step peel
  have hmeaspeel : EGate.applyNat (contigWindowAddStep w bits dlogBase addBase ancBase addrBase yBase T j) f
      = Gate.applyNat cp
          (EGate.applyNat (mzList ((List.range bits).map (fun k => addBase + k)))
            (Gate.applyNat adder u)) := by
    show Gate.applyNat cp
        (EGate.applyNat (mzList ((List.range bits).map (fun k => addBase + k)))
          (Gate.applyNat (relocatedAdderCircuit dlogBase addBase bits)
            (EGate.applyNat (unaryQROMAt pos bits T addrBase ancBase w 0 0)
              (Gate.applyNat cp f)))) = _
    rw [← hg1, ← hu, hadder]
  rw [hrevpeel, hmeaspeel, agree2, ← hp2]
  -- now the inner states match modulo the addend-clear:  reversible READ p2  vs  mzList p2
  -- (both applied then wrapped by `cp`); show them equal as functions.
  congr 1
  funext p
  by_cases hpword : ∃ k, k < bits ∧ p = pos k
  · -- addend wire:  measured mzList -> false ;  reversible read XORs T v back -> false
    obtain ⟨k, hk, rfl⟩ := hpword
    rw [applyNat_mzList_clears _ _ (by
          simp only [List.mem_map, List.mem_range]; exact ⟨k, hk, rfl⟩)]
    have hsel := unaryQROMAt_selects_word pos bits T addrBase ancBase hpos_inj w 0 0 p2
      hanc_word hanc_addr haddr_word h0_word h0_anc hp2_anc k hk
    rw [hsel, hp2_ctrl, hp2_addr, hp2_addend k hk, Nat.zero_add, Bool.true_and, Bool.xor_self]
  · push Not at hpword
    by_cases hpanc : ∃ i, i < w ∧ p = ancBase + i
    · -- AND-ancilla:  measured mzList preserves (= p2 anc = false) ;  read clears to false
      obtain ⟨i, hi, rfl⟩ := hpanc
      rw [applyNat_mzList_preserves _ _ (by
            simp only [List.mem_map, List.mem_range]; rintro ⟨k, hk, hkeq⟩
            exact hanc_word i k hi hk hkeq.symm),
          unaryQROMAt_anc_cleared pos bits T addrBase ancBase w 0 0 p2 i hi, hp2_anc i hi]
    · push Not at hpanc
      -- elsewhere:  both frame to p2 p
      rw [applyNat_mzList_preserves _ _ (by
            simp only [List.mem_map, List.mem_range]; rintro ⟨k, hk, hkeq⟩
            exact hpword k hk hkeq.symm),
          unaryQROMAt_frame pos bits T addrBase ancBase w 0 0 p2 p
            (fun k hk => hpword k hk) (fun i hi => hpanc i hi)]

/-============================================================================
  PART 3 -- THE FOLD TWIN + FOLD AGREEMENT.

  Fold the twin step over `numWin` windows, exactly as `rowLoop1Contig` folds the
  measured step.  The measured fold's OWN clean invariant `ContigWindowInv` +
  `contigWindowAddStep_returns_clean` supply, at each depth, the clean-scratch input
  the per-step agreement needs; the IH gives the reversible/measured running states
  coincide; so the next window's twin step matches its measured step.
============================================================================-/

/-- **THE FOLD TWIN** -- `numWin` reversible per-window add steps (mirror of
    `rowLoop1Contig`).  A pure `Gate` (each `contigWindowAddStepRev` is). -/
def rowLoop1ContigRev (w bits dlogBase addBase ancBase addrBase yBase : Nat)
    (Tfam : Nat → Nat → Nat) (numWin : Nat) : Gate :=
  FormalRV.Audit.GidneyEkera2021.ModExpAtUnmul.seqAllG
    ((List.range numWin).map
      (fun j => contigWindowAddStepRev w bits dlogBase addBase ancBase addrBase yBase (Tfam j) j))

/-- Peel the last window of the reversible fold over `range (n+1)`. -/
theorem rowLoop1ContigRev_succ
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (n : Nat) (g0 : Nat → Bool) :
    Gate.applyNat (rowLoop1ContigRev w bits dlogBase addBase ancBase addrBase yBase Tfam (n + 1)) g0
      = Gate.applyNat (contigWindowAddStepRev w bits dlogBase addBase ancBase addrBase yBase (Tfam n) n)
          (Gate.applyNat (rowLoop1ContigRev w bits dlogBase addBase ancBase addrBase yBase Tfam n) g0) := by
  unfold rowLoop1ContigRev
  exact FormalRV.Audit.GidneyEkera2021.ModExpAtUnmul.applyNat_seqAllG_range_succ
    (fun j => contigWindowAddStepRev w bits dlogBase addBase ancBase addrBase yBase (Tfam j) j) n g0

/-- Peel the last window of the MEASURED fold `rowLoop1Contig` over `range (n+1)`. -/
theorem rowLoop1Contig_succ
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (n : Nat) (g0 : Nat → Bool) :
    EGate.applyNat (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam (n + 1)) g0
      = EGate.applyNat (contigWindowAddStep w bits dlogBase addBase ancBase addrBase yBase (Tfam n) n)
          (EGate.applyNat (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam n) g0) := by
  unfold rowLoop1Contig
  exact FormalRV.Shor.WindowedComposedAt.applyNat_seqAll_range_succ
    (fun j => contigWindowAddStep w bits dlogBase addBase ancBase addrBase yBase (Tfam j) j) n g0

/-- **MILESTONE -- `rowLoop1ContigRev_agrees`.**  The reversible fold twin
    `rowLoop1ContigRev` has the SAME `Gate.applyNat` action as the MEASURED
    `rowLoop1Contig`'s `EGate.applyNat`, on every `ContigWindowInv` clean input, for
    every prefix of `n <= numWin` windows.  PROVED by folding the per-window
    agreement `contigWindowAddStepRev_agrees` (built on the reversible-QROM agreement
    `unaryQROMAtRev_agrees` + Bennett addend clear), threading the measured fold's
    clean invariant `ContigWindowInv` from `contigWindowAddStep_returns_clean`. -/
theorem rowLoop1ContigRev_agrees
    (w bits dlogBase addBase ancBase addrBase yBase e numWin : Nat) (Tfam : Nat → Nat → Nat)
    (hw : 0 < w) (hbits : 0 < bits)
    (hL : ∀ j, ContigLayout w bits dlogBase addBase ancBase addrBase yBase j)
    (hTb : ∀ j, Tfam j (window w e j) < 2 ^ bits)
    (dlog0 : Nat) (f : Nat → Bool)
    (hf : ContigWindowInv w bits dlogBase addBase ancBase addrBase yBase e dlog0 f) :
    ∀ n, n ≤ numWin →
      Gate.applyNat (rowLoop1ContigRev w bits dlogBase addBase ancBase addrBase yBase Tfam n) f
        = EGate.applyNat (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam n) f := by
  intro n
  induction n with
  | zero =>
    intro _
    -- both empty folds are the identity
    show Gate.applyNat (FormalRV.Audit.GidneyEkera2021.ModExpAtUnmul.seqAllG []) f
      = EGate.applyNat (FormalRV.Shor.WindowedComposed.seqAll []) f
    simp only [FormalRV.Audit.GidneyEkera2021.ModExpAtUnmul.seqAllG,
      FormalRV.Shor.WindowedComposed.seqAll, List.foldl_nil, EGate.applyNat, Gate.applyNat_I]
  | succ n ih =>
    intro hn
    have hn' : n ≤ numWin := by omega
    -- the measured fold's depth-`n` clean invariant (running acc s_n), for the just-about-to-run window n
    have hInvN := FormalRV.Audit.Gidney2025.RealModexpFold.accumulating_fold_bridge
      (fun s' f' => ContigWindowInv w bits dlogBase addBase ancBase addrBase yBase e s' f')
      (fun j => contigWindowAddStep w bits dlogBase addBase ancBase addrBase yBase (Tfam j) j)
      (fun j => Tfam j (window w e j)) (2 ^ bits)
      (fun s' f' h => h.2.2.2.2.2.2.1)
      (contigWindowAddStep_returns_clean w bits dlogBase addBase ancBase addrBase yBase e
        Tfam hw hL hTb)
      n dlog0 f hf
    -- the measured depth-`n` state
    set gm := EGate.applyNat (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam n) f
      with hgm
    have hInvGm : ContigWindowInv w bits dlogBase addBase ancBase addrBase yBase e
        ((dlog0 + (Finset.range n).sum (fun j => Tfam j (window w e j))) % 2 ^ bits) gm := by
      rw [hgm]; unfold rowLoop1Contig; exact hInvN
    obtain ⟨hctrl, hanc, haddend, hcarry, haddr, hdlog, hsdec, hexp⟩ := hInvGm
    -- peel both folds' last window
    rw [rowLoop1ContigRev_succ, rowLoop1Contig_succ, ih hn', ← hgm]
    -- window n's twin step agrees with its measured step on the common state gm
    set v := window w e n with hvdef
    have hv : v < 2 ^ w := window_lt w e n hw
    have hwinN : ∀ i, i < w → gm (yBase + n * w + i) = v.testBit i := by
      intro i hi; rw [hvdef]; exact hexp n i hi
    exact contigWindowAddStepRev_agrees w bits dlogBase addBase ancBase addrBase yBase (Tfam n) n
      _ v gm (hL n) hw hv hbits hsdec (by rw [hvdef]; exact hTb n)
      hctrl hanc haddend hcarry haddr hdlog hwinN

/-============================================================================
  PART 4 -- WELL-TYPEDNESS is deferred to the composition; the twin step is
  syntactically a pure `Gate` (no `EGate`), so it IS controllable.
============================================================================-/

/-- **The twin fold IS a pure `Gate`** (no `EGate.mz`), hence a legal `selectGate`
    body for a coherently-controlled QPE oracle.  This is the whole point: a
    `Gate.applyNat`-only object we can coherently control, value-identical to the
    measured loop1 on clean inputs (`rowLoop1ContigRev_agrees`). -/
theorem rowLoop1ContigRev_isGate
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat) (numWin : Nat) :
    ∃ g : Gate, rowLoop1ContigRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin = g :=
  ⟨_, rfl⟩

/-============================================================================
  PART 5 -- loop4's LOOKUP-SUBTRACT HALF twin (REUSE the loop1 twin at `complTable`).

  loop4's per-window step is `contigLookupSubStep = contigWindowAddStep(complTable)
  ; contigReduceGate` (RealModexpLoop4Contig).  The FIRST half -- the complement
  lookup-add -- is LITERALLY loop1's `contigWindowAddStep` at `T := complTable T n
  trunc`, width `n+1`, with the residue register as the source.  So its reversible
  twin IS `contigWindowAddStepRev` at that table, and its agreement is an IMMEDIATE
  instantiation of `contigWindowAddStepRev_agrees` -- demonstrating that the harder
  QROM-Bennett gadget built for loop1 is REUSED verbatim by loop4's subtract.

  The SECOND half (`contigReduceGate`, the mod-`trunc` reduce) ends with `EGate.mz
  flagPos` clearing the BORROW flag; that `mz` is the one genuine remaining obstacle
  (see the ASSESSMENT) -- it is NOT a simple Bennett re-read.
============================================================================-/

/-- **The reversible twin of loop4's LOOKUP-SUBTRACT half** -- loop1's twin at the
    complement table.  A pure `Gate`. -/
def contigLookupSubStepAddRev (w4 n accBase addBase ancBase addrBase residBase : Nat)
    (T : Nat → Nat) (trunc : Nat) (j : Nat) : Gate :=
  contigWindowAddStepRev w4 (n + 1) accBase addBase ancBase addrBase residBase
    (complTable T n trunc) j

/-- **loop4 SUBTRACT-half agreement (REUSE).**  The twin of loop4's complement
    lookup-add agrees with the MEASURED `contigWindowAddStep (complTable ...)` on the
    clean loop4 window input, by DIRECT instantiation of `contigWindowAddStepRev_agrees`
    (`T := complTable T n trunc`, width `n+1`, source = residue register).  This is
    the FIRST (and only measured-QROM) half of `contigLookupSubStep`; the reduce's
    borrow-flag `mz` is the flagged remaining obstacle. -/
theorem contigLookupSubStepAddRev_agrees
    (w4 n accBase addBase ancBase addrBase residBase : Nat)
    (T : Nat → Nat) (trunc : Nat) (j : Nat) (x0 v : Nat) (f : Nat → Bool)
    (hL : ContigLayout w4 (n + 1) accBase addBase ancBase addrBase residBase j)
    (hw : 0 < w4) (hv : v < 2 ^ w4)
    (hx0 : x0 < 2 ^ (n + 1)) (hTcv : complTable T n trunc v < 2 ^ (n + 1))
    (hctrl : f 0 = true)
    (hanc : ∀ i, i < w4 → f (ancBase + i) = false)
    (haddend : ∀ i, i < n + 1 → f (addBase + i) = false)
    (hcarry : f (addBase + (n + 1)) = false)
    (haddr : ∀ i, i < w4 → f (addrBase + i) = false)
    (hx0dec : decodeReg (fun i => accBase + i) (n + 1) f = x0)
    (hwin : ∀ i, i < w4 → f (residBase + j * w4 + i) = v.testBit i) :
    Gate.applyNat (contigLookupSubStepAddRev w4 n accBase addBase ancBase addrBase residBase T trunc j) f
      = EGate.applyNat (contigWindowAddStep w4 (n + 1) accBase addBase ancBase addrBase residBase
          (complTable T n trunc) j) f :=
  contigWindowAddStepRev_agrees w4 (n + 1) accBase addBase ancBase addrBase residBase
    (complTable T n trunc) j x0 v f hL hw hv (by omega) hx0 hTcv
    hctrl hanc haddend hcarry haddr hx0dec hwin

/-! ## Verification gates -- the step + fold agreement axiom-clean
    {propext, Classical.choice, Quot.sound}. -/

#verify_clean FormalRV.Audit.Gidney2025.PerPrimeBodyRev.contigWindowAddStepRev_agrees
#verify_clean FormalRV.Audit.Gidney2025.PerPrimeBodyRev.rowLoop1ContigRev_succ
#verify_clean FormalRV.Audit.Gidney2025.PerPrimeBodyRev.rowLoop1Contig_succ
#verify_clean FormalRV.Audit.Gidney2025.PerPrimeBodyRev.rowLoop1ContigRev_agrees
#verify_clean FormalRV.Audit.Gidney2025.PerPrimeBodyRev.contigLookupSubStepAddRev_agrees

/-============================================================================
  ASSESSMENT -- what is CLOSED and the precise REMAINING obstacle.

  CLOSED this round:
    * STEP 0 classification (see the header): loop2 / unloop2 / unloop3 = already
      pure `Gate`; loop3 MEASURED but twin `rowLoop3Rev` / `rowLoop3Rev_agrees`
      ALREADY EXIST; loop1 / loop4 MEASURED (QROM `mz` + `mzList`; loop4 also the
      reduce's borrow-flag `mz`).
    * loop1 TWIN -- `contigWindowAddStepRev` (pure `Gate`) + `contigWindowAddStepRev_agrees`
      (step value-identical to the measured loop1 body on clean input), and the FOLD
      `rowLoop1ContigRev` + `rowLoop1ContigRev_agrees` (fold value-identical to the
      measured `rowLoop1Contig` on every `ContigWindowInv` input).  Built by reusing
      `unaryQROMAtRev` / `unaryQROMAtRev_agrees` (the Bennett QROM twin from
      `ModExpAtUnmul`) + `relocated_addendRestored` (the adder restores the addend to
      `T v`, so a SECOND reversible read clears it -- the `mzList` replacement).
    * loop3 TWIN -- REUSED verbatim: `RealModexpUnloop3Contig.rowLoop3Rev` +
      `rowLoop3Rev_agrees` (already PROVEN there).

  ANCILLA-REVERSIBILITY: NO obstacle found for loop1.  The measured `mz`s clear the
  QROM AND-ancillas and the addend block, both of which a reversible re-read clears
  IDENTICALLY (the addend still holds `T v` after the adder -- `relocated_addendRestored`;
  the QROM ancillas are cleared by the read itself -- `unaryQROMAt_anc_cleared`).  So
  loop1's measured adder IS cleanly ancilla-reversible, and the twin composes.

  REMAINING (honest-stop, precisely scoped):
    (R-loop4-add)  loop4's LOOKUP-SUBTRACT half is loop1's `contigWindowAddStep` at
        `T := complTable T n trunc`, so its twin is `contigWindowAddStepRev` at that
        table -- IMMEDIATE from `contigWindowAddStepRev_agrees` (no new work but the
        placement wrapper).  This is buildable but was deferred to keep the round
        focused; it is NOT an obstacle.
    (R-loop4-reduce)  loop4's REDUCE `contigReduceGate` ends with `EGate.mz flagPos`
        clearing the BORROW flag.  This `mz` is NOT a simple Bennett re-read: at the
        `mz` the flag = `x1.testBit n` (the pre-add-back borrow), but the add-back
        CLEARS bit `n` of `Q_result` (the result is `< trunc`), so the borrow is
        DESTROYED -- there is no live wire holding it to re-derive the flag by a
        symmetric CX.  A reversible reduce must RE-DERIVE the borrow after the
        add-back (a genuine extra arithmetic gadget: recompute `x1.testBit n` from
        `(x1 + flag*trunc) mod 2^(n+1)` and `trunc`, e.g. a comparison), OR carry the
        flag as a persistent per-window ancilla (Bennett garbage, changing the
        ancilla ledger).  This is FLAGGED as the real remaining obstacle to a fully
        ancilla-clean loop4 twin -- it does NOT affect loop1 or loop3.
    (R-body)  `perPrimeBodyRev := loop1Rev ; loop2 ; loop3Rev ; cp ; loop4Rev ; cp ;
        unloop3 ; unloop2` + the full-body `perPrimeBodyRev_agrees` awaits the loop4
        twin (R-loop4-*) and the shared-layout frame threading (same frames the
        measured `rowPerPrimeBody_val` needs).

  So this round closes the HARDER QROM-Bennett half (loop1 twin, the same gadget
  loop4's subtract reuses) + the free loop3 reuse, and pins the loop4 borrow-flag
  reversible-reduce as the one genuine remaining obstacle.
============================================================================-/

end FormalRV.Audit.Gidney2025.PerPrimeBodyRev
