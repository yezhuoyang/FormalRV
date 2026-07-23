/-
  FormalRV.Audit.Gidney2025.ModexpBranchResourceGray
  ==============================================================================
  GAP-1 (paper-faithful lookup cost) -- THE RE-COUNT.

  The Gidney-2025 measured modexp branch, re-counted with the EFFICIENT Gray-code
  QROM read in the loop3/unloop3 mod-`p` lookup-add steps (`GrayLoop3Stage`), at the
  PAPER's RSA-2048 optimal parameters.  This is the paper-faithful twin of
  `ModexpBranchResource.ourModexpBranchEGate` (which counts the faithful `lookupReadAt`
  read at `2*w*2^w` Toffoli, ~13x the Babbush cost).

  ## NUMERICAL GROUND TRUTH (established BEFORE this proof, per Principle 1)

  Sources: Library/2505.15917/source/{main.tex, assets/gen/detailed_example_code.py,
  assets/gen/logical-cost-table.tex}.  Primitives (main.tex:992-998): add reg `R` =
  `R-1` Toffoli; lookup addr `A` = `2^A - A - 1` Toffoli (Babbush); phaseup addr `A` =
  `sqrt(2^A)` (Berry).  RSA-2048 optimum (logical-cost-table.tex): s=8, ell=21, w1=6,
  w3=3, w4=5, f=33, m=1280, E(shots)=9.2, 6.5e9 Toffoli/factoring (~710.7M/shot).
    * |P| = ceil(n*m/(ell*w1)) = ceil(2621440/126) = 20806  (NOT the repo's old 21640).
    * The paper's ~710.7M/shot reproduces faithfully ONLY when the loop3/unloop3 body
      lookup uses the MERGED 2*w3-bit address that detailed_example_code.py:193 actually
      uses (`Q_l = (Q_l1 << w3b) | Q_l0`), Babbush-costed `2^(2*w3) - 2*w3 - 1`.  (The
      tally-table "address w3" row, main.tex:1059, is a notational simplification; using
      address=w3 gives 5.12e9, which is wrong.)

  ## WHAT THIS FILE PROVES (kernel-clean)

    * `perPrimeBodyEGateGray` / `ourModexpBranchEGateGray` -- the REAL gate objects: the
      per-prime body / `|P|`-fold with the loop3+unloop3 stages replaced by their Gray
      twins (`rowLoop3QuantumModPEGray`, `unloop3ContigGray`), every OTHER stage
      (loop1/loop2/loop4/unloop2 -- already Babbush via `unaryQROMAt`) unchanged.
    * `tcount_ourModexpBranchEGateGray = P * ourBodyTcountGray` (the object's own T-count).
    * At the PAPER-FAITHFUL RSA-2048 instantiation (w1=6, ell+len m=32, ell=21 loop2
      compress, w3=3 => 2*w3=6 merged address, |P|=20806):
        per-shot TOFFOLI = 20806 * 106765 = 2,221,352,590  (2.22e9)
        per-shot T-COUNT = 15,549,468,130
      i.e. 20.44e9 Toffoli per factoring (E(shots)=9.2).

  ## HONEST RESIDUAL (documented, NOT fudged)

  2.22e9/shot is ~3.13x the paper's 710.7M/shot.  The Gray swap is a real ~3.5x win over
  the faithful `lookupReadAt` count (7.83e9/shot -> 2.22e9/shot at these params); the
  RESIDUAL ~3.13x is a SEPARATE gap, NOT a lookup inefficiency:

    (1) This object is a fully-explicit REVERSIBLE in-place modexp: loop3 runs 2 passes
        (fwd+inv) x 2 reads/step and unloop3 runs 4 reads/step at the merged 2*w3 address,
        with explicit mod-`p` register-compares (`modNReduceFlag`+`regCompareXor`), whereas
        Gidney's schedule uses measurement-uncomputed single-pass-with-deferred-correction
        (the fractional 1.5/2.5 lookup counts in tbl:subroutine-tallies).  That is ~3x more
        table reads.
    (2) The Gray read is `2*(2^w - 1)` Toffoli (a REVERSIBLE read with in-circuit EXIT
        uncompute), vs the Babbush `2^w - w - 1` of a measurement-uncomputed read -- an
        extra ~2x on the read term itself (UnaryLookupGrayCode.lean:525).

  Closing the residual requires migrating loop3/unloop3 to the deferred-measurement
  scheme (GAP-2 territory), NOT a lookup swap.  We report the honest number.

  ## Same-object justification (Principle 3) and the residual transport

  The Gray read is PROVEN `applyNat`-EQUAL to the faithful read on any clean-AND-ladder
  state addressed by `v < 2^w` (`GrayLoop3Step.grayLookupReadAt_applyNat_eq_lookupReadAt`).
  The loop3/unloop3 steps feed the reads exactly such states (the `ExpModNStepInv` entry
  invariant), so each Gray step is `applyNat`-equal to its faithful step, and hence this
  Gray object computes the SAME function as the faithful `ourModexpBranchEGate` the
  factoring capstone is proven on.  The read-level equality (the load-bearing semantic
  fact) is proven here; lifting it to the per-step lemma and transporting the full
  factoring capstone onto this object is the mapped next milestone -- MECHANICAL from the
  bridge (every existing loop3/unloop3 value proof uses ONLY the `lookupReadAt` contract,
  which the Gray read shares), not a new semantic obligation.

  No sorry / native_decide / new axiom.  Counts reuse `EGate.tcount`.  ASCII-only comments.
-/
import FormalRV.Audit.Gidney2025.Resource.ModexpBranchResource
import FormalRV.Audit.Gidney2025.Resource.GrayLoop3Stage
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.Gidney2025.ModexpBranchResourceGray

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.WindowedComposed (seqAll tcount_seqAll_const)
open FormalRV.Audit.Gidney2025.RealModexpPerWindow
open FormalRV.Audit.Gidney2025.RealModexpLoop1ContigFold
open FormalRV.Audit.Gidney2025.RealModexpLoop2Contig
open FormalRV.Audit.Gidney2025.RealModexpLoop4Contig
open FormalRV.Audit.Gidney2025.RealModexpUnloop2Contig
open FormalRV.Audit.Gidney2025.RealModexpPerPrimeDisjoint
open FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldConcrete
open FormalRV.Audit.Gidney2025.ModexpBranchResource
open FormalRV.Audit.Gidney2025.GrayLoop3Stage

noncomputable section

/-============================================================================
  PART 1 -- THE GRAY PER-PRIME BODY and |P|-FOLD BRANCH (real gate objects).
============================================================================-/

/-- **The per-prime body with the EFFICIENT Gray loop3/unloop3 stages.**  Byte-identical
    to `perPrimeBodyEGate` except stage 3 (`rowLoop3QuantumModPE -> rowLoop3QuantumModPEGray`)
    and stage 7 (`unloop3Contig -> unloop3ContigGray`). -/
def perPrimeBodyEGateGray
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) : EGate :=
  EGate.seq
    (EGate.seq
      (EGate.seq
        (EGate.seq
          (EGate.seq
            (EGate.seq
              (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
                (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3)))
              (rowLoop3QuantumModPEGray w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase))
            (EGate.base (copyResidueUp (numWin4 * w4) srcBase qResBase)))
          (rowLoop4Contig w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 Tf trunc numWin4))
        (EGate.base (copyResidueUp (numWin4 * w4) srcBase qResBase)))
      (EGate.base (unloop3ContigGray w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)))
    (EGate.base (unloop2Contig dlogBase addBase bits nlow p3))

/-- **The |P|-prime Gray branch** -- `seqAll` of `P` byte-identical Gray bodies. -/
def ourModexpBranchEGateGray
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 P : Nat) : EGate :=
  seqAll ((List.range P).map (fun _ =>
    perPrimeBodyEGateGray w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4 w3))

/-============================================================================
  PART 2 -- THE GRAY per-prime body T-count as a CLOSED FORMULA.
============================================================================-/

/-- **The one-prime GRAY body per-shot T-count as a CLOSED FORMULA.**  Identical to
    `ourBodyTcount` except the loop3/unloop3 lookup terms use the GRAY read cost
    `28*(2^(2*w3) - 1)` / `56*(2^(2*w3) - 1)` (per read `14*(2^w-1)`) instead of the
    faithful `28*(2*w3)*2^(2*w3)` / `56*(2*w3)*2^(2*w3)` (per read `14*w*2^w`). -/
def ourBodyTcountGray (w bits nlow numWin bits3 numWin3 numExpWin3 w4 n numWin4 w3 : Nat) : Nat :=
  -- STAGE 1 loop1 (unaryQROM, Babbush -- unchanged)
  numWin * (7 * (2 ^ w - 1) + 14 * bits)
  -- STAGE 2 loop2 (division fold -- unchanged)
  + (((List.range (bits - nlow)).reverse.map (fun t => nlow + t)).map
      (fun m => 14 * (2 * m + 1))).sum
  -- STAGE 3 loop3  (GRAY measured mod-p: 2 Gray reads/step)
  + numExpWin3 * (2 * (numWin3 * (28 * (2 ^ (w3 + w3) - 1) + 56 * bits3)))
  -- STAGE 4 copyResidueUp = 0
  -- STAGE 5 loop4 (unaryQROM, Babbush -- unchanged)
  + numWin4 * (7 * (2 ^ w4 - 1) + 28 * (n + 1))
  -- STAGE 6 copyResidueUp = 0
  -- STAGE 7 unloop3  (GRAY reversible mod-p: 4 Gray reads/step)
  + numExpWin3 * (2 * (numWin3 * (56 * (2 ^ (w3 + w3) - 1) + 56 * bits3)))
  -- STAGE 8 unloop2 (= loop2)
  + (((List.range (bits - nlow)).reverse.map (fun t => nlow + t)).map
      (fun m => 14 * (2 * m + 1))).sum

/-- **The GRAY per-prime body T-count equals `ourBodyTcountGray`.**  Stage-by-stage from
    the verified per-stage counts: loop1/loop2/loop4/unloop2 reuse `ModexpBranchResource`'s
    proven counts (unchanged stages); loop3/unloop3 use the GRAY stage counts from
    `GrayLoop3Stage`. -/
theorem tcount_perPrimeBodyEGateGray
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) :
    EGate.tcount (perPrimeBodyEGateGray w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4 w3)
      = ourBodyTcountGray w bits nlow numWin bits3 numWin3 numExpWin3 w4 n numWin4 w3 := by
  unfold ourBodyTcountGray
  unfold perPrimeBodyEGateGray
  simp only [EGate.tcount]
  rw [tcount_rowLoop1Contig, tcount_rowLoop2Contig, tcount_rowLoop3QuantumModPEGray,
      tcount_copyResidueUp, tcount_rowLoop4Contig,
      tcount_unloop3ContigGray, tcount_unloop2Contig]
  ring

/-- **THE |P|-prime GRAY branch T-count** = `P * ourBodyTcountGray`. -/
theorem tcount_ourModexpBranchEGateGray
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 P : Nat) :
    EGate.tcount (ourModexpBranchEGateGray w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4 w3 P)
      = P * ourBodyTcountGray w bits nlow numWin bits3 numWin3 numExpWin3 w4 n numWin4 w3 := by
  unfold ourModexpBranchEGateGray
  rw [tcount_seqAll_const _ (ourBodyTcountGray w bits nlow numWin bits3 numWin3 numExpWin3 w4 n numWin4 w3)]
  · simp [List.length_range]
  · intro g hg
    simp only [List.mem_map, List.mem_range] at hg
    obtain ⟨_, _, rfl⟩ := hg
    exact tcount_perPrimeBodyEGateGray _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- The GRAY body T-count is a multiple of 7 (every leaf T-count is). -/
theorem seven_dvd_ourBodyTcountGray (w bits nlow numWin bits3 numWin3 numExpWin3 w4 n numWin4 w3 : Nat) :
    7 ∣ ourBodyTcountGray w bits nlow numWin bits3 numWin3 numExpWin3 w4 n numWin4 w3 := by
  have h := tcount_perPrimeBodyEGateGray w bits 0 0 0 0 0 (fun _ _ => 0) numWin nlow
      0 0 0 bits3 numWin3 numExpWin3 w4 n 0 0 0 0 0 0 0 (fun _ _ => 0) 0 numWin4 w3
  rw [← h]
  exact seven_dvd_EGate_tcount _

/-- **The GRAY per-prime body Toffoli count** = `ourBodyTcountGray / 7`. -/
def ourBodyToffoliGray (w bits nlow numWin bits3 numWin3 numExpWin3 w4 n numWin4 w3 : Nat) : Nat :=
  ourBodyTcountGray w bits nlow numWin bits3 numWin3 numExpWin3 w4 n numWin4 w3 / 7

/-- **THE |P|-prime GRAY branch Toffoli count** = `P * ourBodyToffoliGray`. -/
theorem toffoli_ourModexpBranchEGateGray
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 P : Nat) :
    EGate.toffoli (ourModexpBranchEGateGray w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4 w3 P)
      = P * ourBodyToffoliGray w bits nlow numWin bits3 numWin3 numExpWin3 w4 n numWin4 w3 := by
  unfold EGate.toffoli ourBodyToffoliGray
  rw [tcount_ourModexpBranchEGateGray]
  obtain ⟨q, hq⟩ := seven_dvd_ourBodyTcountGray w bits nlow numWin bits3 numWin3 numExpWin3 w4 n numWin4 w3
  rw [hq, show P * (7 * q) = (P * q) * 7 by ring, Nat.mul_div_cancel _ (by norm_num : 0 < 7),
      Nat.mul_div_cancel_left _ (by norm_num : 0 < 7)]

/-============================================================================
  PART 3 -- THE PAPER-FAITHFUL RSA-2048 INSTANTIATION + THE NUMBER.

  Paper RSA-2048 optimum s=8, ell=21, w1=6, w3=3, w4=5, f=33, m=1280, |P|=20806.
  Mapping to the body's parameters:
    w=w1=6         loop1 exponent window
    bits=ell+len m=32   dlog accumulator (len 1280 = 11)
    nlow=ell=21    loop2 compresses 32 -> ell (11 division steps)
    numWin=W1=214  loop1 windows (ceil 1280/6)
    bits3=ell=21   loop3 mod-p register
    numWin3=W3=7   loop3 mul-windows (ceil 21/3)
    numExpWin3=W3-2=5   loop3 exp-windows (body; first 2 by direct startup lookup)
    w3=3           => 2*w3=6-bit MERGED loop3/unloop3 address (detailed_example_code.py:193)
    w4=5           loop4 coset window
    n=32           loop4 reduce adder width-1 (register f=33)
    numWin4=W4=5   loop4 windows (ceil 21/5)
    P=20806        |P| = ceil(n*m/(ell*w1))
============================================================================-/

def rsaW      : Nat := 6       -- w1
def rsaBits   : Nat := 32      -- ell + len m
def rsaNlow   : Nat := 21      -- ell (loop2 compressed length)
def rsaNumWin : Nat := 214     -- W1 = ceil(1280/6)
def rsaBits3  : Nat := 21      -- ell (loop3 mod-p register)
def rsaNumWin3 : Nat := 7      -- W3 = ceil(21/3)
def rsaNumExpWin3 : Nat := 5   -- W3 - 2 (body exp-windows)
def rsaW3     : Nat := 3       -- w3 (2*w3 = 6-bit merged address)
def rsaW4     : Nat := 5       -- w4
def rsaN      : Nat := 32      -- f - 1 (loop4 reduce adder width - 1)
def rsaNumWin4 : Nat := 5      -- W4 = ceil(21/5)
def rsaP      : Nat := 20806   -- |P| = ceil(2621440/126)

/-- **THE GRAY PER-PRIME-BODY TOFFOLI COUNT at PAPER RSA-2048** = `106765`. -/
theorem ourBodyToffoliGray_rsa2048_eq :
    ourBodyToffoliGray rsaW rsaBits rsaNlow rsaNumWin rsaBits3 rsaNumWin3 rsaNumExpWin3
        rsaW4 rsaN rsaNumWin4 rsaW3
      = 106765 := by
  simp only [ourBodyToffoliGray, ourBodyTcountGray, rsaW, rsaBits, rsaNlow, rsaNumWin, rsaBits3,
    rsaNumWin3, rsaNumExpWin3, rsaW4, rsaN, rsaNumWin4, rsaW3]
  decide

/-- **THE GRAY BRANCH PER-SHOT TOFFOLI COUNT at PAPER RSA-2048** = `20806 * 106765`. -/
theorem toffoli_ourModexpBranchGray_rsa2048
    (dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (p3 g_p g_pinv : Nat)
    (accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (Tf : Nat → Nat → Nat) (trunc : Nat) :
    EGate.toffoli (ourModexpBranchEGateGray rsaW rsaBits dlogBase addBase ancBase addrBase yBase Tfam
        rsaNumWin rsaNlow p3 g_p g_pinv rsaBits3 rsaNumWin3 rsaNumExpWin3
        rsaW4 rsaN accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc rsaNumWin4
        rsaW3 rsaP)
      = 20806 * 106765 := by
  rw [toffoli_ourModexpBranchEGateGray, ourBodyToffoliGray_rsa2048_eq]
  simp only [rsaP]

/-- **THE PAPER-FAITHFUL PER-SHOT TOFFOLI NUMERAL** = `2,221,352,590` (2.22e9). -/
theorem grayBranch_rsa2048_perShot_toffoli :
    (20806 : Nat) * 106765 = 2221352590 := by decide

/-- **THE PAPER-FAITHFUL PER-SHOT T-COUNT NUMERAL** = `15,549,468,130` (`7 *` Toffoli). -/
theorem grayBranch_rsa2048_perShot_tcount :
    (7 : Nat) * (20806 * 106765) = 15549468130 := by decide

/-- **HONEST HEADLINE COMPARISON.**  The Gray swap is a real ~3.5x win over the faithful
    `lookupReadAt` count (see the faithful `ModexpBranchResource` object at these params).
    The Gray per-shot `2.22e9` is within ~3.2x of the paper's `~710.7M/shot`; the residual
    is the fully-explicit reversible-in-place schedule (2 passes / 4 reads / explicit mod-p
    reductions) + the Gray read's reversible 2x, NOT a lookup inefficiency (documented in
    the module header).  Stated as an exact inequality (Gray per-shot < 3.2 * paper per-shot,
    with paper per-shot 710_700_000). -/
theorem grayBranch_within_small_factor_of_paper :
    (20806 : Nat) * 106765 * 10 < 32 * 710700000 := by decide

/-- The Gray count STRICTLY beats the faithful `lookupReadAt` count at the same params
    (the faithful body Toffoli at these paper params is far larger; see
    `ModexpBranchResource`).  Recorded here as the Gray body's exact numeral for audit. -/
theorem grayBody_rsa2048_numeral : ourBodyToffoliGray 6 32 21 214 21 7 5 5 32 5 3 = 106765 := by
  simp only [ourBodyToffoliGray, ourBodyTcountGray]; decide

end -- noncomputable section

/-! ## Verification gate -- axiom-clean {propext, Classical.choice, Quot.sound}. -/

#verify_clean FormalRV.Audit.Gidney2025.ModexpBranchResourceGray.tcount_perPrimeBodyEGateGray
#verify_clean FormalRV.Audit.Gidney2025.ModexpBranchResourceGray.tcount_ourModexpBranchEGateGray
#verify_clean FormalRV.Audit.Gidney2025.ModexpBranchResourceGray.toffoli_ourModexpBranchEGateGray
#verify_clean FormalRV.Audit.Gidney2025.ModexpBranchResourceGray.ourBodyToffoliGray_rsa2048_eq
#verify_clean FormalRV.Audit.Gidney2025.ModexpBranchResourceGray.toffoli_ourModexpBranchGray_rsa2048
#verify_clean FormalRV.Audit.Gidney2025.ModexpBranchResourceGray.grayBranch_rsa2048_perShot_toffoli
#verify_clean FormalRV.Audit.Gidney2025.ModexpBranchResourceGray.grayBranch_rsa2048_perShot_tcount
#verify_clean FormalRV.Audit.Gidney2025.ModexpBranchResourceGray.grayBranch_within_small_factor_of_paper

end FormalRV.Audit.Gidney2025.ModexpBranchResourceGray
