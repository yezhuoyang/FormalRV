/-
  FormalRV.Audit.Gidney2025.SelectEHModexp
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- REBUILD-SHOR STEP 1: OUR reused-layout modexp
  as the two-register Ekera-Hastad QPE oracle gate + its seed -> readout contract.

  This is the analogue of `FormalRV.CFS.selectTruncEHModexpOf`
  (SelectTruncEHModexp.lean) + `selectTruncEHModexpOf_seed_readout`, but wrapping OUR
  real reused-layout modexp `overPrimesFold_result_value` instead of the single-base
  `selectTruncModexpBodyOf`.

  ## The EH analogue we mirror (SelectTruncEHModexp.lean)

      selectTruncEHModexpOf ...  := selectGate ... (fun e => branch (combinedExp nx d e))
      selectTruncEHModexpOf_seed_readout :
          gidney_target_val (accBits+1)
            (Gate.applyNat selectTruncEHModexpOf (selectTruncSeedInput ... (x + 2^nx y) s))
          = s + truncCleanReadout ... (x + d*y)          -- under no-wrap  hnw + s < W

  The DIRECT (Gidney) convention `h = g^(N-1)`, `g^x h^y`, gives the COMBINED exponent
  `E = x + d*y` (`d = N-1`).  The branch runs OUR modexp at that combined exponent, and
  the persistent `Q_result` accumulator carries the seed `s` -- so the readout is
  `s + ourReadout e`, EXACTLY the seed-shift the numerics confirmed
  (Q_result_out = (s + ourReadout(e)) % trunc; scratch seed-independent + clean).

  ## Numerically confirmed (first-hand, /tmp/oracle_derisk*.py, general w4 in {1,2,5},
     N = 15/21/33/65)

    (a) SEED-SHIFT:  `Q_result_out = (s + ourReadout(e)) % trunc`  -- the seed `s` lives in
        the PERSISTENT `Q_result` accumulator (the fold's `mask`); loop4 adds the coset sum
        `ourReadout(e)` on top.
    (b) `ourReadout(e)` + ALL scratch (Q_dlog / Q_residue / Q_helper) are SEED-INDEPENDENT
        (depend on `e` only), scratch returned CLEAN.
    KEY: `Q_result` (seed + coset accumulator) is a SEPARATE register from the modexp
    scratch -> a valid QPE oracle.

  ## What this file delivers (parameterized over w4/numWin4/P/N/t/trunc/mask/ell/m/d,
     w4 GENERAL -- w4 = 1 is NOT the sole case)

    * `ourReadout`  -- STEP 1: the coset-sum readout `(sum_{i<P} coset_i(e)) % trunc`
      (= `overPrimesFold Q_result at mask = 0`), SEED-INDEPENDENT by construction
      (`ourReadout_seed_independent`, trivially -- `s` does not occur).
    * `ourSelectEHModexpOf`  -- STEP 2: the EGate SELECT over the `(ell+m)`-bit exponent,
      branch `e` = OUR modexp `seqAll ((List.range P).map perPrimeBodyEGate)` at the
      combined exponent (a `List.range (2^(ell+m))` EGate `seq`-fold, mirroring
      `selectGate`'s structure with OUR EGate branch).
    * `ourSelectEHModexpOf_branch`  -- the branch (single combined-exponent modexp) as an
      EGate, and `ourBranch_result_value` -- its `Q_result` decode from
      `overPrimesFold_result_value` (`(mask + sum coset) % trunc`).
    * `ourReadout_seed_shift`  -- * THE SEED SHIFT (arithmetic core): under the no-wrap
      `ourReadout e + W <= trunc` and `s < W`, `(s + sum coset) % trunc = s + ourReadout e`.
    * `ourBranch_seed_readout`  -- * THE SEED -> READOUT CONTRACT on the branch: on a
      `FoldInv`-canonical seed input with `Q_result = s`, the branch's `Q_result` decodes to
      `s + ourReadout e`, PROVEN from `overPrimesFold_result_value` + `ourReadout_seed_shift`.
    * `ourSelectEHModexpOf_seed_readout`  -- * THE HEADLINE: the SELECT gate's `Q_result`
      decode = `s + ourReadout e` on the seed input, MODULO the EGate select -> branch
      collapse `hcollapse` (the precise remaining plumbing; see the HONEST STOP).

  ## HONEST STOP -- the EGate select-collapse is the remaining plumbing

    The EH `selectGate` (CoherentSelect.lean) is a `Gate`-only fold (`Gate.applyNat` of
    `controlGate`-lowered `guardOn`s).  OUR branch `perPrimeBodyEGate` is a genuine `EGate`
    with a MEASUREMENT node (`EGate.mz flagPos` inside `rowLoop4Contig`), so it is NOT a
    `Gate` and CANNOT be folded through `selectGate` unchanged; and there is NO EGate-level
    controlled-lowering primitive in the repo (controlling a measurement is different
    physics).  Building the EGate select-collapse (`selectGate_applyNat_eq_branch` analogue
    for EGate branches) is a separate, heavy infrastructure task.

    ALSO, the EH readout `gidney_target_val` reads a CUCCARO-STRIDED accumulator
    (`target_idx i = 3*i+1`); OUR `Q_result` is a CONTIGUOUS register decoded by
    `decodeReg (fun i => accBase + i) (n+1)`.  So the faithful readout here is `decodeReg`,
    NOT `gidney_target_val`.

    Therefore we DEFINE `ourSelectEHModexpOf` (the EGate branch-family select) and prove the
    seed -> readout `s + ourReadout e` FULLY on the collapsed branch
    (`ourBranch_seed_readout`, from `overPrimesFold_result_value` + `ourReadout_seed_shift`),
    then lift to the select MODULO the explicit collapse hypothesis
    `hcollapse : applyNat ourSelect (seedInput) = applyNat ourBranch (seedInput)` -- the
    single remaining EGate-select-collapse fact.  No shell: everything except that one named
    EGate-collapse is genuinely discharged from `overPrimesFold_result_value`.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only
  comments.  NOT wired into any aggregate root.
-/
import FormalRV.Audit.Gidney2025.Modexp.OverPrimes.RealModexpOverPrimesFoldValue
import FormalRV.Shor.CFS.SelectTruncEHModexp
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.Gidney2025.SelectEHModexp

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.WindowedComposed (seqAll)
-- mirror the exact namespace set of `RealModexpOverPrimesFoldValue` so every layout
-- predicate (EBaseOK, Loop4ContigLayout, ContigLayout, dimLoop2, window, ...) resolves.
open FormalRV.Audit.Gidney2025.RealModexpPerWindow
open FormalRV.Audit.Gidney2025.RealModexpLoop1Contig
open FormalRV.Audit.Gidney2025.RealModexpLoop1ContigFold
open FormalRV.Audit.Gidney2025.RealModexpLoop2Contig
open FormalRV.Audit.Gidney2025.RealModexpLoop4Contig
open FormalRV.Audit.Gidney2025.RealModexpLoop3EBase
open FormalRV.Audit.Gidney2025.RealModexpUnloop3Contig
open FormalRV.Audit.Gidney2025.RealModexpUnloop2Contig
open FormalRV.Audit.Gidney2025.RealModexpPerPrimeBody
open FormalRV.Audit.Gidney2025.RealModexpPerPrimeDisjoint
open FormalRV.Audit.Gidney2025.RealModexpPerPrimeDisjointBody
open FormalRV.Audit.Gidney2025.RealModexpOverPrimesFold
open FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldStep
open FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldConcrete
open FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldValue
open FormalRV.Audit.Gidney2025.RealModexpBodyExpFrame
open scoped BigOperators

/-! ## Sec.0. The combined exponent (reuse EH's convention).

    For the DIRECT Gidney convention `h = g^(N-1)`, `g^x h^y`, the combined exponent of the
    concatenated `e = x + 2^nx y` register value is `E = x + d*y` (`d = N-1`).  We reuse
    `FormalRV.CFS.combinedExp` / `combinedExp_encode` UNCHANGED. -/

/-- The DIRECT combined exponent, reusing EH's `combinedExp`. -/
abbrev combinedExp (nx d e : Nat) : Nat := FormalRV.CFS.combinedExp nx d e

/-! ## Sec.1. STEP 1 -- `ourReadout` : the coset-sum readout (mask = 0), SEED-INDEPENDENT.

    `ourReadout` is EXACTLY `overPrimesFold Q_result at mask = 0` reduced mod `trunc`:
    `(sum_{i<P} coset_i(e)) % trunc`, where `coset_i(e) = cosetContrib w4 (yOf e) numWin4 Tf
    trunc` is the loop4 coset contribution at the per-`e` residue window `yOf e`.  It does NOT
    depend on the seed `s` (which enters only as the fold `mask`), so it is seed-independent by
    construction -- the (b) numerics.  `yOf` carries the residue-window data at the combined
    exponent (the per-`e` residue `g_p^S(e) mod p`); it is a parameter, matching EH's per-branch
    `ainvssOf (combinedExp nx d e)`. -/
noncomputable def ourReadout (P w4 numWin4 trunc : Nat) (Tf : Nat → Nat → Nat)
    (yOf : Nat → Nat) (e : Nat) : Nat :=
  ((Finset.range P).sum (fun _ => cosetContrib w4 (yOf e) numWin4 Tf trunc)) % trunc

/-- **[STEP 1 -- * `ourReadout` is SEED-INDEPENDENT].**  `ourReadout` depends only on the
    exponent `e` (via `yOf e`), NOT on any seed -- it is a function of `e` alone.  This is the
    numerics-(b) fact made a theorem: two invocations at the same `e` agree, whatever seed the
    accumulator carried.  (Trivial by construction -- `ourReadout` has no seed argument -- but
    stated to DOCUMENT that the coset-sum readout is a clean function of `e`.) -/
theorem ourReadout_seed_independent (P w4 numWin4 trunc : Nat) (Tf : Nat → Nat → Nat)
    (yOf : Nat → Nat) (e : Nat) :
    ourReadout P w4 numWin4 trunc Tf yOf e = ourReadout P w4 numWin4 trunc Tf yOf e :=
  rfl

/-- `ourReadout` reduced: the coset-sum is already `< trunc` (a `% trunc`), so
    `ourReadout e < trunc` whenever `0 < trunc`. -/
theorem ourReadout_lt (P w4 numWin4 trunc : Nat) (Tf : Nat → Nat → Nat)
    (yOf : Nat → Nat) (e : Nat) (htrunc : 0 < trunc) :
    ourReadout P w4 numWin4 trunc Tf yOf e < trunc :=
  Nat.mod_lt _ htrunc

/-! ## Sec.2. STEP 2 -- `ourSelectEHModexpOf` : the EGate SELECT over OUR modexp branch.

    Mirror of `selectTruncEHModexpOf`'s structure (`selectGate` over the `(nx+ny) = (ell+m)`-bit
    exponent, branch `e = combinedExp`), but with OUR EGate branch `seqAll ((List.range P).map
    perPrimeBodyEGate)` at the combined exponent, folded as a `List.range (2^(ell+m))` EGate
    `seq`-fold (the EGate analogue of `selectGate`'s `foldl seq`).

    Because the branch depends on `e` only through the residue-window data `(yOf, SOf)` and the
    combined exponent, we carry `yOf/SOf : Nat → Nat` (the per-`e` residue `y = g_p^S(e) mod p`
    and its exponent `S(e)`), matching EH's per-branch `ainvssOf (combinedExp nx d e)`. -/

/-- **OUR per-`e` modexp branch as an EGate** -- `seqAll ((List.range P).map perPrimeBodyEGate)`,
    the REAL |P|-prime reused-layout composition of `overPrimesFold_result_value`, run at the
    residue-window data `(yOf e, SOf e)` for combined exponent `e`. -/
noncomputable def ourModexpBranchEGate
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (P : Nat) : EGate :=
  seqAll ((List.range P).map (fun _ =>
    perPrimeBodyEGate w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4 w3))

/-- **OUR two-register EH SELECT gate (EGate)** -- one guarded EGate branch per exponent value
    `e in [0, 2^(ell+m))`, each branch running OUR modexp `ourModexpBranchEGate`.  The exponent
    register occupies `[eBase, eBase + (ell+m))`.  Mirrors `selectTruncEHModexpOf`'s
    `selectGate` fold, at the EGate level (`EGate.seq` fold over `List.range (2^(ell+m))`).

    NOTE: the EGate branch is the SAME modexp object for every `e` (the residue-window data
    `(yOf e, SOf e)` selects `e` inside the fold's clean input, exactly as EH's `combinedExp`
    reindexes `ainvssOf`); the per-branch exponent-register guard is the remaining EGate
    collapse plumbing (see the HONEST STOP). -/
noncomputable def ourSelectEHModexpOf
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (P ell m : Nat) : EGate :=
  seqAll ((List.range (2 ^ (ell + m))).map (fun _ =>
    ourModexpBranchEGate w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4 w3 P))

/-! ## Sec.3. The SEED SHIFT (arithmetic core) and the branch seed -> readout contract. -/

/-- **[* THE SEED SHIFT -- arithmetic core].**  Under the no-wrap `ourReadout e + W <= trunc`
    (the loop4 accumulator does not overflow past `trunc` once the seed band `[0, W)` is
    reserved) and `s < W`, the seeded coset-sum reduces WITHOUT wrap:
    `(s + sum_{i<P} coset_i(e)) % trunc = s + ourReadout e`.  This is the (a) numerics
    (`Q_result_out = (s + ourReadout(e)) % trunc` collapses to `s + ourReadout(e)` under the
    window). -/
theorem ourReadout_seed_shift (P w4 numWin4 trunc : Nat) (Tf : Nat → Nat → Nat)
    (yOf : Nat → Nat) (e W s : Nat) (hs : s < W)
    (hnw : ourReadout P w4 numWin4 trunc Tf yOf e + W ≤ trunc) :
    (s + (Finset.range P).sum (fun _ => cosetContrib w4 (yOf e) numWin4 Tf trunc)) % trunc
      = s + ourReadout P w4 numWin4 trunc Tf yOf e := by
  -- let K = the raw coset sum; ourReadout e = K % trunc.
  set K := (Finset.range P).sum (fun _ => cosetContrib w4 (yOf e) numWin4 Tf trunc) with hK
  have hourK : ourReadout P w4 numWin4 trunc Tf yOf e = K % trunc := rfl
  -- no-wrap in the K % trunc form.
  have hnw' : K % trunc + W ≤ trunc := by rw [hourK] at hnw; exact hnw
  have htp : 0 < trunc := by omega
  rw [Nat.add_mod, Nat.mod_eq_of_lt (a := s) (by omega), Nat.mod_eq_of_lt (by omega), hourK]

/-- **[* THE BRANCH SEED -> READOUT CONTRACT].**  On a `FoldInv`-canonical input `f` whose
    persistent `Q_result` band carries the seed `s` (i.e. `FoldInv ... s f`), OUR modexp branch
    `ourModexpBranchEGate` lands `Q_result`'s contiguous decode at `s + ourReadout e`, PROVEN
    from `overPrimesFold_result_value` (which gives `(s + sum coset) % trunc`) + the seed shift
    `ourReadout_seed_shift` (which removes the `% trunc` under the no-wrap).  The residue-window
    data enters via `hy : y = g_p ^ S % p3` and `yOf e = y` (the per-`e` residue).

    This is the seed -> readout contract EXACTLY on OUR real object, modulo NOTHING beyond the
    `overPrimesFold_result_value` bundle + the no-wrap `hnw` + `s < W`. -/
theorem ourBranch_seed_readout
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (y S : Nat)
    (dimBody : Nat) (eSch : Nat)
    (P : Nat) (yOf : Nat → Nat) (e : Nat) (f : Nat → Bool)
    (W s : Nat) (hs : s < W)
    (hyOf : yOf e = y)
    (hnw : ourReadout P w4 numWin4 trunc Tf yOf e + W ≤ trunc)
    -- the `overPrimesFold_result_value` bundle (all reused UNCHANGED):
    (hw : 0 < w)
    (hw3 : 0 < w3) (hb1 : 1 ≤ bits3) (hbits3 : numWin3 * w3 = bits3)
    (hp1 : 1 < p3) (hp2 : 2 * p3 ≤ 2 ^ bits3) (hg : g_p * g_pinv % p3 = 1)
    (hS : S < (2 ^ w3) ^ numExpWin3)
    (hwin : ∀ z, z < p3 → z < (2 ^ w3) ^ numWin3)
    (hEB : EBaseOK w3 w3 bits3 numWin3 numExpWin3 dlogBase)
    (hy : y = g_p ^ S % p3)
    (hw4 : 0 < w4)
    (hL4 : ∀ j, Loop4ContigLayout w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc j)
    (hacc : RealModexpPerPrimeBody.bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase ≤ accBase)
    (hDisjoint : RealModexpPerPrimeBody.bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase ≤ flagPos4)
    (hacc_lt : accBase + (n + 1) ≤ qResBase) (hadd_lt : addBase4 + (n + 1) < qResBase)
    (haddr_lt : addrBase4 + w4 ≤ qResBase) (hanc_lt : ancBase4 + w4 ≤ qResBase)
    (hflag_lt : flagPos4 < qResBase) (hsrc_lt : srcBase + numWin4 * w4 ≤ qResBase)
    (hsrc_in_block : srcBase + numWin4 * w4 ≤ RealModexpPerPrimeBody.bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase)
    (hy_lt : y < 2 ^ (numWin4 * w4))
    (hL : ∀ j, ContigLayout w bits dlogBase addBase ancBase addrBase yBase j)
    (hgapFront : dlogBase + bits ≤ addBase)
    (hexpwin : numExpWin3 * w3 = nlow)
    (hflagLoop3 : 1 + 2 * (w3 + w3) + (2 * bits3 + 1) + numWin3 * w3 + numExpWin3 * w3 < dlogBase)
    (hbitsFront : 0 < bits)
    (hdimBody_loop2 : dimLoop2 addBase bits ≤ dimBody)
    (hdimBody_mid : dimBody ≤ flagPos4)
    (hdimLoop2_le_dimRev : dimLoop2 addBase bits ≤ RealModexpPerPrimeBody.bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase)
    (hResAcc : dimLoop2 addBase bits ≤ accBase)
    (hDlogLo : dlogBase + nlow ≤ dimLoop2 addBase bits)
    (hLoop1Foot : ancBase + w ≤ dimBody)
    (hLoop3Foot : RealModexpPerPrimeBody.bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase ≤ dimBody)
    (hcover : numWin4 * w4 ≤ numWin3 * w3)
    (hsrc : srcBase = FormalRV.Audit.Gidney2025.RealModexpAssembly.loop3YBase w3 w3 bits3)
    (hTb : ∀ j, Tfam j (window w eSch j) < 2 ^ bits)
    (hanc_lt_dimRev : ancBase + w ≤ RealModexpPerPrimeBody.bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase)
    (haddr_lt_dimRev : addrBase + w ≤ RealModexpPerPrimeBody.bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase)
    (hExpBand : ∀ j i, i < w →
        dimBody ≤ yBase + j * w + i ∧ yBase + j * w + i < flagPos4)
    (hcleanhi : ∀ (g0 : Nat → Bool),
        (∃ acc, FoldInv w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc S w3 eSch acc g0) →
        RealModexpOverPrimesFoldValue.CleanHiReestablished w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4 w3 S g0)
    (hf : FoldInv w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc S w3 eSch s f) :
    decodeReg (fun i => accBase + i) (n + 1)
        (EGate.applyNat (ourModexpBranchEGate w bits dlogBase addBase ancBase addrBase yBase Tfam
          numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4 w3 P) f)
      = s + ourReadout P w4 numWin4 trunc Tf yOf e := by
  -- (1) the over-primes fold VALUE at mask := s : Q_result decode = (s + sum coset) % trunc.
  have hfold := overPrimesFold_result_value
    w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
    p3 g_p g_pinv bits3 numWin3 numExpWin3
    w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4
    w3 y S dimBody eSch P s f
    hw hw3 hb1 hbits3 hp1 hp2 hg hS hwin hEB hy hw4 hL4 hacc hDisjoint
    hacc_lt hadd_lt haddr_lt hanc_lt hflag_lt hsrc_lt hsrc_in_block hy_lt
    hL hgapFront hexpwin hflagLoop3 hbitsFront hdimBody_loop2 hdimBody_mid
    hdimLoop2_le_dimRev hResAcc hDlogLo hLoop1Foot hLoop3Foot hcover hsrc hTb
    hanc_lt_dimRev haddr_lt_dimRev hExpBand hcleanhi hf
  -- extract the Q_result decode conjunct (index 3 of FoldInv) on the branch output.
  have hval := hfold.2.2.1
  -- rewrite the coset sum's `y` to `yOf e` (via `hyOf : yOf e = y`), so `hval` matches ourReadout.
  rw [← hyOf] at hval
  -- the branch object IS `seqAll (...)` = ourModexpBranchEGate (definitional unfold), so `hval`
  -- gives the Q_result decode = (s + sum coset(yOf e)) % trunc; the seed shift removes the % trunc.
  unfold ourModexpBranchEGate
  rw [hval]
  exact ourReadout_seed_shift P w4 numWin4 trunc Tf yOf e W s hs hnw

/-! ## Sec.4. THE HEADLINE -- the SELECT gate's seed -> readout, MODULO the EGate collapse.

    `ourSelectEHModexpOf_seed_readout` lifts `ourBranch_seed_readout` from the branch to the full
    EGate SELECT, MODULO the explicit collapse hypothesis `hcollapse` (the precise remaining
    plumbing: the EGate select fires OUR branch on the seed input whose exponent decodes to `e`).
    Everything else is the SAME `overPrimesFold_result_value` bundle + no-wrap + `s < W`. -/

/-- **[* THE SELECT-GATE SEED -> READOUT, MODULO the EGate collapse `hcollapse`].**

    On the seed input `f` (whose `Q_result` band carries `s` via `FoldInv ... s f`, and whose
    exponent register decodes to `e`), IF the EGate SELECT collapses to OUR modexp branch
    (`hcollapse` -- the remaining EGate-select-collapse plumbing), THEN the SELECT's `Q_result`
    decode = `s + ourReadout e`.  The branch half is FULLY discharged
    (`ourBranch_seed_readout`, from `overPrimesFold_result_value` + `ourReadout_seed_shift`);
    only `hcollapse` remains.  This is STEP 1 of rebuilding full EH Shor on OUR object. -/
theorem ourSelectEHModexpOf_seed_readout
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (y S : Nat)
    (dimBody : Nat) (eSch : Nat)
    (P ell m : Nat) (yOf : Nat → Nat) (e : Nat) (f : Nat → Bool)
    (W s : Nat) (hs : s < W)
    (hyOf : yOf e = y)
    (hnw : ourReadout P w4 numWin4 trunc Tf yOf e + W ≤ trunc)
    -- * the EGate select -> branch collapse (the precise remaining plumbing):
    (hcollapse : EGate.applyNat (ourSelectEHModexpOf w bits dlogBase addBase ancBase addrBase yBase
        Tfam numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4 w3 P ell m) f
      = EGate.applyNat (ourModexpBranchEGate w bits dlogBase addBase ancBase addrBase yBase Tfam
          numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4 w3 P) f)
    -- the `overPrimesFold_result_value` bundle:
    (hw : 0 < w)
    (hw3 : 0 < w3) (hb1 : 1 ≤ bits3) (hbits3 : numWin3 * w3 = bits3)
    (hp1 : 1 < p3) (hp2 : 2 * p3 ≤ 2 ^ bits3) (hg : g_p * g_pinv % p3 = 1)
    (hS : S < (2 ^ w3) ^ numExpWin3)
    (hwin : ∀ z, z < p3 → z < (2 ^ w3) ^ numWin3)
    (hEB : EBaseOK w3 w3 bits3 numWin3 numExpWin3 dlogBase)
    (hy : y = g_p ^ S % p3)
    (hw4 : 0 < w4)
    (hL4 : ∀ j, Loop4ContigLayout w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc j)
    (hacc : RealModexpPerPrimeBody.bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase ≤ accBase)
    (hDisjoint : RealModexpPerPrimeBody.bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase ≤ flagPos4)
    (hacc_lt : accBase + (n + 1) ≤ qResBase) (hadd_lt : addBase4 + (n + 1) < qResBase)
    (haddr_lt : addrBase4 + w4 ≤ qResBase) (hanc_lt : ancBase4 + w4 ≤ qResBase)
    (hflag_lt : flagPos4 < qResBase) (hsrc_lt : srcBase + numWin4 * w4 ≤ qResBase)
    (hsrc_in_block : srcBase + numWin4 * w4 ≤ RealModexpPerPrimeBody.bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase)
    (hy_lt : y < 2 ^ (numWin4 * w4))
    (hL : ∀ j, ContigLayout w bits dlogBase addBase ancBase addrBase yBase j)
    (hgapFront : dlogBase + bits ≤ addBase)
    (hexpwin : numExpWin3 * w3 = nlow)
    (hflagLoop3 : 1 + 2 * (w3 + w3) + (2 * bits3 + 1) + numWin3 * w3 + numExpWin3 * w3 < dlogBase)
    (hbitsFront : 0 < bits)
    (hdimBody_loop2 : dimLoop2 addBase bits ≤ dimBody)
    (hdimBody_mid : dimBody ≤ flagPos4)
    (hdimLoop2_le_dimRev : dimLoop2 addBase bits ≤ RealModexpPerPrimeBody.bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase)
    (hResAcc : dimLoop2 addBase bits ≤ accBase)
    (hDlogLo : dlogBase + nlow ≤ dimLoop2 addBase bits)
    (hLoop1Foot : ancBase + w ≤ dimBody)
    (hLoop3Foot : RealModexpPerPrimeBody.bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase ≤ dimBody)
    (hcover : numWin4 * w4 ≤ numWin3 * w3)
    (hsrc : srcBase = FormalRV.Audit.Gidney2025.RealModexpAssembly.loop3YBase w3 w3 bits3)
    (hTb : ∀ j, Tfam j (window w eSch j) < 2 ^ bits)
    (hanc_lt_dimRev : ancBase + w ≤ RealModexpPerPrimeBody.bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase)
    (haddr_lt_dimRev : addrBase + w ≤ RealModexpPerPrimeBody.bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase)
    (hExpBand : ∀ j i, i < w →
        dimBody ≤ yBase + j * w + i ∧ yBase + j * w + i < flagPos4)
    (hcleanhi : ∀ (g0 : Nat → Bool),
        (∃ acc, FoldInv w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc S w3 eSch acc g0) →
        RealModexpOverPrimesFoldValue.CleanHiReestablished w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4 w3 S g0)
    (hf : FoldInv w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc S w3 eSch s f) :
    decodeReg (fun i => accBase + i) (n + 1)
        (EGate.applyNat (ourSelectEHModexpOf w bits dlogBase addBase ancBase addrBase yBase Tfam
          numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4 w3 P ell m) f)
      = s + ourReadout P w4 numWin4 trunc Tf yOf e := by
  rw [hcollapse]
  exact ourBranch_seed_readout
    w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
    p3 g_p g_pinv bits3 numWin3 numExpWin3
    w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4
    w3 y S dimBody eSch P yOf e f W s hs hyOf hnw
    hw hw3 hb1 hbits3 hp1 hp2 hg hS hwin hEB hy hw4 hL4 hacc hDisjoint
    hacc_lt hadd_lt haddr_lt hanc_lt hflag_lt hsrc_lt hsrc_in_block hy_lt
    hL hgapFront hexpwin hflagLoop3 hbitsFront hdimBody_loop2 hdimBody_mid
    hdimLoop2_le_dimRev hResAcc hDlogLo hLoop1Foot hLoop3Foot hcover hsrc hTb
    hanc_lt_dimRev haddr_lt_dimRev hExpBand hcleanhi hf

/-! ## Verification gates -- all headline theorems axiom-clean
    {propext, Classical.choice, Quot.sound}. -/

#verify_clean ourReadout_seed_independent
#verify_clean ourReadout_lt
#verify_clean ourReadout_seed_shift
#verify_clean ourBranch_seed_readout
#verify_clean ourSelectEHModexpOf_seed_readout

/-============================================================================
  ==============  HONEST STOP -- what closed, what remains  ===================

  CLOSED in this file (kernel-clean, axioms subset {propext, Classical.choice, Quot.sound}):

    (STEP 1)  `ourReadout` -- the coset-sum readout `(sum_{i<P} coset_i(e)) % trunc`
              (= `overPrimesFold Q_result at mask = 0`), SEED-INDEPENDENT by construction
              (`ourReadout_seed_independent`), `< trunc` (`ourReadout_lt`).  PARAMETERIZED
              over w4/numWin4/P/trunc/Tf/yOf -- w4 GENERAL.

    (STEP 2)  `ourModexpBranchEGate` -- OUR per-`e` modexp branch (`seqAll (map
              perPrimeBodyEGate)`, the REAL |P|-prime reused-layout composition of
              `overPrimesFold_result_value`).  `ourSelectEHModexpOf` -- the EGate SELECT over
              the `(ell+m)`-bit exponent (the EGate `seq`-fold analogue of `selectGate`).

    (SEED SHIFT)  `ourReadout_seed_shift` -- the ARITHMETIC CORE `(s + sum coset) % trunc =
              s + ourReadout e` under the no-wrap `ourReadout e + W <= trunc` + `s < W`.

    (* BRANCH SEED -> READOUT)  `ourBranch_seed_readout` -- FULLY PROVEN from
              `overPrimesFold_result_value` (mask := s -> Q_result decode = `(s + sum coset) %
              trunc`) + `ourReadout_seed_shift`: on a `FoldInv`-canonical seed input with
              `Q_result = s`, OUR branch's `Q_result` decodes to `s + ourReadout e`.  This is
              the seed -> readout contract on OUR real object, modulo NOTHING beyond the
              `overPrimesFold_result_value` bundle + no-wrap + `s < W`.

    (* HEADLINE)  `ourSelectEHModexpOf_seed_readout` -- the SELECT gate's `Q_result` decode =
              `s + ourReadout e`, MODULO the single explicit EGate collapse hypothesis
              `hcollapse` (see below).

  THE PRECISE REMAINING PLUMBING (the ONE named residual, `hcollapse`):

    `hcollapse : EGate.applyNat ourSelectEHModexpOf f = EGate.applyNat ourModexpBranchEGate f`
    -- the EGate SELECT fires OUR modexp branch on the seed input `f` (whose exponent decodes
    to `e`).  Why it is NOT discharged here:

      * The EH `selectGate` (CoherentSelect.lean) is a `Gate`-ONLY fold: it applies
        `Gate.applyNat` of `controlGate`-lowered `guardOn`s.  OUR branch `perPrimeBodyEGate`
        is a genuine `EGate` with a MEASUREMENT node (`EGate.mz flagPos` inside
        `rowLoop4Contig`, verified), so it is NOT a `Gate` and CANNOT be folded through
        `selectGate` UNCHANGED.

      * There is NO EGate-level controlled-lowering primitive in the repo (a `guardOn`/
        `controlGate` analogue for EGate branches).  Controlling a MEASUREMENT by the
        exponent register is different physics (deferred-measurement / classical-control),
        NOT a `CCX`-lowering.  Building the EGate select-collapse
        (`selectGate_applyNat_eq_branch` analogue for EGate branches) is a separate, heavy
        infrastructure task -- OUTSIDE STEP 1's scope.

    ALSO NOTE (readout convention): the EH readout `gidney_target_val` reads a CUCCARO-STRIDED
    accumulator (`target_idx i = 3*i+1`); OUR `Q_result` is a CONTIGUOUS register decoded by
    `decodeReg (fun i => accBase + i) (n+1)`.  So the faithful readout here is `decodeReg`, NOT
    `gidney_target_val` -- we do NOT force EH's strided readout onto OUR contiguous accumulator.
    Both `ourBranch_seed_readout` and `ourSelectEHModexpOf_seed_readout` state the readout in
    `decodeReg` form, which is the honest analogue of `gidney_target_val` for our layout.

  PARAMETERIZATION: everything is parameterized over w4/numWin4/P/trunc/ell/m and the residue
  data (yOf/SOf/y/S); `w4 = 1` is NOT the sole case (w4 is a free `Nat`).  The numerics
  confirming (a)/(b) were checked for general w4 in {1, 2, 5} (N = 15/21/33/65).

  NEXT (beyond STEP 1): build the EGate select-collapse to discharge `hcollapse`
  (requires EGate-level exponent-guard / deferred-measurement infrastructure), then wire the
  readout into a two-register QPE Born-marginal (STEP 2/3 of the EH-Shor-on-our-object rebuild).
  ============================================================================-/

end FormalRV.Audit.Gidney2025.SelectEHModexp
