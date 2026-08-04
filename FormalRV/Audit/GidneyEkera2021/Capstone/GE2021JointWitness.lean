/-
  FormalRV.Audit.GidneyEkera2021.GE2021JointWitness
  ════════════════════════════════════════════════════════════════════════════
  ★★★ THE ANTI-VACUITY CERTIFICATE for `GE2021CapstoneBundles`.

  ── WHY THIS FILE EXISTS ────────────────────────────────────────────────────
  "Individual certificates each having a witness does not imply the composition does."
  A sibling paper in this repo shipped a flagship whose hypotheses were JOINTLY
  CONTRADICTORY — `False` derivable, kernel-clean — and `#verify_clean` could not see it,
  because an axiom gate certifies HOW a theorem was proved, never that its hypotheses can
  hold AT ONCE.  `GE2021CapstoneBundles` sorted 37 flat hypotheses into ten category-pure
  bundles; each bundle is independently constructible, but nothing there tested whether ALL
  ELEVEN (ten bundles + the standalone analytic gap `EHNoWrap`) can be satisfied by ONE
  configuration.  That is what `joint_witness` below does.

  ── THE HEADLINE ────────────────────────────────────────────────────────────
  `joint_witness` exhibits ELEVEN simultaneous facts at ONE fully concrete instantiation:

      EHNoWrap S ∧ EHWindowSchedule ∧ EHCosetSizing ∧ EHDimBridge ∧ EHExpCosetFit
        ∧ EHModularInverses ∧ EHTargetWordSplit ∧ EHInputNormalized
        ∧ EHPadBeatsFloor ∧ EHMultiRunRegime ∧ EHRSAFactorStructure

  ★ ZERO HYPOTHESES ARE CARRIED.  In particular the two the anti-vacuity brief flagged as
  "probably undischargeable" are both PROVED here, not assumed:

    • `EHNoWrap S` (`2^(ℓ+m) + 2^ℓ·d ≤ r`) is a LOWER BOUND ON THE MULTIPLICATIVE ORDER `r`.
      It holds at the witness — `2^9 + 2^3·59 = 984 ≤ 1740 = ord_3599(2)` — resting on the
      Lucas certificate `EHResourcePhysNonvacuous.order_2_3599`, which proves `r = 1740` is
      the TRUE order (`h_r_minimal`), not merely a period.  1740 = λ(3599) = lcm(58,60) is
      the MAXIMAL order available mod 3599; the constraint is genuinely tight at this scale.

    • `EHPadBeatsFloor.hcm` is a strict real inequality between two nested `Finset` sums of
      `Complex.normSq`.  It is NOT evaluated by brute force: `ehInput_normSq_sum_eq_one`
      collapses the 2-D sum to the constant `1`, after which `hcm` is a pure rational
      inequality `4·(2·mulNumWin/2^cm) < ((½·(⅛)^s)/(s·4·(nY+nX)))^2`, i.e.
      `512·mulNumWin·s²·(nY+nX)²·2^(6s) < 2^cm`, closed by `norm_num`.

  ── THE WITNESS (W2) ────────────────────────────────────────────────────────
      S       = EHResourcePhysNonvacuous.witnessS, REUSED VERBATIM
                ℓ=3, m=6, d=59, g=2, y_elt=946, y_inv=856, N=3599=59·61, bits=414, r=1740
      wEmax   = 5     wMmax = 81    cm = 67    rest = 13    restDim = 253
      wY      = widthsOf 3 5        wX = widthsOf 9 5       nY = 1     nX = 2
      w       = 207   numWin = 2    ginv = 1800   y_inv_inv = 946
      s       = 8     a = 30        b' = 29

  This is NOT the pre-existing config of `EHResourcePhysNonvacuous`.  That one
  (`wEmax=10, cm=66, rest=12, restDim=257, nX=nY=1, w=414, numWin=1`) satisfies every
  hypothesis but is DEGENERATE in two ways the anti-vacuity brief singles out: `numWin = 1`
  (the target register is one undivided word) and `nX = nY = 1` (the exponent registers are
  not actually windowed — one window covers each, so the whole windowing schedule is
  vacuously exercised).  W2 fixes BOTH while keeping `S` bit-identical, because
  `eBaseDefaultVMul 5 81 80 = 414 = eBaseDefaultVMul 10 79 78` — so the expensive order
  certificate is reused with zero new number theory.

  ── WHAT THE WITNESS IS TIGHT ON (the constraint triangle is real) ──────────
    • `hregime : m + 2s + 2 ≤ s·ℓ` reads `6 + 16 + 2 = 24 ≤ 24` — EQUALITY.  It has NO
      solution at all for `ℓ ∈ {1,2}`, so `ℓ ≥ 3` is a DERIVED necessity of the capstone
      that `EHWeldSetting` (which only demands `1 ≤ ℓ`) does not record.
    • `hcm` at `cm = 67` needs `9·2^63 < 2^67 = 16·2^63`; `cm = 66` FAILS.
    • `EHNoWrap` is the binding constraint at small `N`: since `d ≈ √N` forces `m > n/2`
      (n = bit length of N) while `r ≤ λ(N) < 2^n`, no odd semiprime below 3599 admits it
      for `g = 2`.  It is NOT binding asymptotically — GE2021's own `ℓ = m − 20` regime
      leaves a `2^19` margin.
  These three pull against each other (`hregime` pushes `s` up, `hcm` then demands ~6s bits
  of coset pad, `EHNoWrap` pushes `ℓ+m` down against `log₂ r`).  A joint witness is
  therefore genuine content, not a formality.

  ── NON-DEGENERACY (§3) ─────────────────────────────────────────────────────
  Proved as theorems, not asserted in prose: `N` odd, composite with both factors > 1, NOT a
  power of two (the exact way a sibling capstone was degenerate), `s ≥ 2`, `ℓ > 0`, `m > 0`,
  `wEmax ≥ 2`, `numWin ≥ 2`, `nX ≥ 2`.

  ── THE `False` ATTEMPT (§5) ────────────────────────────────────────────────
  `no_false_from_bundles_at_witness` records the outcome: any derivation of `False` from the
  eleven hypotheses at this instantiation would prove `False` outright.  Since `joint_witness`
  is `#verify_clean` (axioms ⊆ {propext, Classical.choice, Quot.sound}), such a derivation
  CANNOT go through.  This is the exact check that the sibling flagship failed.

  Kernel-clean: no `sorry`, no `native_decide`, no `#guard`-as-proof.
-/
import FormalRV.Audit.GidneyEkera2021.Capstone.GE2021CapstoneBundles
import FormalRV.Audit.GidneyEkera2021.Deviation.Resource.EHResourcePhysNonvacuous
import FormalRV.Verifier.ProofGate

set_option autoImplicit false
set_option maxRecDepth 10000

namespace FormalRV.Audit.GidneyEkera2021.GE2021JointWitness

open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting EHNoWrap)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow
  (prefixW concatWidths widthsOf numWindows prefixW_widthsOf)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulNumWin)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset (eBaseDefaultVMul expTopIdxVMul)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt (cFlatV cFlatV_normSq_sum)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess (ehInput_normSq_sum_eq_one)
open FormalRV.Audit.GidneyEkera2021.EHResourcePhysNonvacuous (witnessS hnw_witness)
open FormalRV.Audit.GidneyEkera2021.GE2021CapstoneBundles
  (EHWindowSchedule EHCosetSizing EHDimBridge EHExpCosetFit EHModularInverses EHTargetWordSplit
   EHInputNormalized EHPadBeatsFloor EHMultiRunRegime EHRSAFactorStructure
   ge2021_from_zero_end_to_end_bundled ge2021_bundled_massPos ge2021_bundled_factoring)
open FormalRV.Shor.EkeraHastad.EkeraHastadCircuit (ehInput)

/-! ══════════════════════════════════════════════════════════════════════════════
    ## §1 — THE DATA BINDERS.

    Every one of the 18 data binders of the flat capstone, fixed to a literal.  `S` is
    `EHResourcePhysNonvacuous.witnessS` REUSED VERBATIM — no new `EHWeldSetting` is declared,
    so the Lucas order certificate `order_2_3599` (which is what makes `h_r_minimal` and hence
    `EHNoWrap` meaningful rather than a bare period claim) carries over with zero new work.
-/

/-- The first exponent register's window schedule: `ℓ+m = 9` bits at `wEmax = 5` ⇒ TWO windows
    of widths `5, 4`.  (The pre-existing config used `wEmax = 10 > 9`, i.e. ONE window.) -/
abbrev wXw : ℕ → ℕ := widthsOf (witnessS.ℓ + witnessS.m) 5

/-- The second exponent register's window schedule: `ℓ = 3` bits at `wEmax = 5` ⇒ one window. -/
abbrev wYw : ℕ → ℕ := widthsOf witnessS.ℓ 5

/-! ### §1.1 — The three reusable numeric facts the bundles are built from. -/

/-- `wX` really tiles the `ℓ+m`-bit register: `prefixW wX 2 = 9`.  Genuinely multi-window
    (`5 + 4`), unlike the pre-existing single-window instance. -/
theorem hA_w : prefixW wXw 2 = witnessS.ℓ + witnessS.m := by
  have h := prefixW_widthsOf (witnessS.ℓ + witnessS.m) 5 (by decide)
  rwa [show numWindows (witnessS.ℓ + witnessS.m) 5 = 2 from by decide] at h

/-- `wY` tiles the `ℓ`-bit register: `prefixW wY 1 = 3`. -/
theorem hB_w : prefixW wYw 1 = witnessS.ℓ := by
  have h := prefixW_widthsOf witnessS.ℓ 5 (by decide)
  rwa [show numWindows witnessS.ℓ 5 = 1 from by decide] at h

/-- The multiplication-window count of the `cm+rest = 80`-bit coset register at `wMmax = 81`. -/
theorem hmnw_w : mulNumWin (67 + 13) 81 = 1 := by unfold mulNumWin; decide

/-! ══════════════════════════════════════════════════════════════════════════════
    ## §2 — THE ELEVEN CONSTRUCTIONS.

    Each of the ten bundles, plus the standalone analytic gap, at the witness.  All discharged;
    NOTHING is carried as a hypothesis.
-/

/-- **A. WINDOWING SCHEDULE** at the witness — `nX = 2` genuine windows on the `ℓ+m` register. -/
theorem sched_w : EHWindowSchedule witnessS 5 2 1 wXw wYw where
  hwEmax := by decide
  hwX := rfl
  hwY := rfl
  hnXeq := by decide
  hnYeq := by decide
  hwC := by intro k hk; interval_cases k <;> decide

/-- **B. COSET-REGISTER SIZING** at the witness — `cm = 67`, `rest = 13`, so `2^80` bounds
    `N·(2^67 + 1)`. -/
theorem size_w : EHCosetSizing witnessS 5 81 67 13 where
  hcmpos := by decide
  hwMmax := by decide
  hbudget := by
    rw [hmnw_w]
    have hNv : witnessS.N = 3599 := rfl
    have h67 : (2 : ℕ) ^ 67 = 147573952589676412928 := by norm_num
    have h80 : (2 : ℕ) ^ (67 + 13) = 1208925819614629174706176 := by norm_num
    omega
  hfitT := by
    intro r hr
    have hmono : (2 : ℕ) ^ 80 ≤ 2 ^ eBaseDefaultVMul 5 81 (67 + 13) :=
      Nat.pow_le_pow_right (by decide) (by unfold eBaseDefaultVMul; decide)
    have hNv : witnessS.N = 3599 := rfl
    have h67 : (2 : ℕ) ^ 67 = 147573952589676412928 := by norm_num
    have h80 : (2 : ℕ) ^ 80 = 1208925819614629174706176 := by norm_num
    have hlt : r + (2 ^ 67 - 1) * witnessS.N < 2 ^ 80 := by omega
    exact lt_of_lt_of_le hlt hmono

/-- **C. REGISTER-DIMENSION BRIDGE** at the witness — `eBaseDefaultVMul 5 81 80 = 414 = S.bits`,
    the identity that lets the ORIGINAL `EHWeldSetting` be reused at a different window schedule. -/
theorem dimb_w : EHDimBridge witnessS 5 81 67 13 253 where
  hdim := by unfold eBaseDefaultVMul; decide
  hstc := by unfold eBaseDefaultVMul; decide
  ht := by unfold eBaseDefaultVMul; decide

/-- **K. THE EXPONENT/COSET SEAM** at the witness — `3 + 9 = 12 ≤ 426`. -/
theorem seam_w : EHExpCosetFit 5 81 67 13 2 1 wXw wYw where
  hle := by rw [hB_w, hA_w]; decide

/-- **E. MODULAR INVERSES** at the witness — `2·1800 ≡ 1` and `856·946 ≡ 1` mod 3599. -/
theorem minv_w : EHModularInverses witnessS 1800 946 where
  hgg := by decide
  hyi := by decide

/-- **D. TARGET-WORD SPLIT** at the witness — `numWin = 2` words of `w = 207` bits.
    ★ This is the binder the pre-existing instance degenerated (`numWin = 1`, `w = bits`). -/
theorem tgt_w : EHTargetWordSplit witnessS 207 2 where
  hw := by decide
  hbits := by decide
  hN2 := le_trans (by decide : 2 * witnessS.N ≤ 2 ^ 13)
    (Nat.pow_le_pow_right (by decide) (by decide))

/-- **F. INPUT NORMALIZATION** at the witness — the FLATTENED input has mass exactly 1.
    Proved by the `cFlatV` reindexing bijection at `nX = 2, nY = 1`, then
    `ehInput_normSq_sum_eq_one`; no sum is enumerated. -/
theorem nrm_w : EHInputNormalized witnessS 2 1 wXw wYw where
  hmass := by
    rw [cFlatV_normSq_sum wYw wXw 2 1 (ehInput witnessS.ℓ witnessS.m), hA_w, hB_w]
    exact le_of_eq (ehInput_normSq_sum_eq_one witnessS.ℓ witnessS.m)

/-- **G. PAD-BEATS-FLOOR** at the witness — the genuine ANALYTIC side condition, DISCHARGED.
    The nested `normSq` sums collapse to `1`, leaving `8/2^67 < (1/(3·2^30))^2 = 1/(9·2^60)`,
    i.e. `9·2^63 < 2^67`.  TIGHT: at `cm = 66` this reads `9·2^63 < 8·2^63` and is FALSE. -/
theorem pad_w : EHPadBeatsFloor witnessS 81 67 13 2 1 8 wXw wYw where
  hcm := by
    rw [hA_w, hB_w, ehInput_normSq_sum_eq_one witnessS.ℓ witnessS.m, hmnw_w]
    norm_num

/-- **H. MULTI-RUN REGIME** at the witness — `m + 2s + 2 = 24 ≤ 24 = s·ℓ`, an EQUALITY.
    `s = 8` is the least run count admissible at `(ℓ,m) = (3,6)`. -/
theorem rgm_w : EHMultiRunRegime witnessS 8 where
  hs := by decide
  hregime := by decide

/-- **I. RSA FACTOR STRUCTURE** at the witness — `3599 = 61·59`, `d = 59 = 30 + 29`. -/
theorem fac_w : EHRSAFactorStructure witnessS 30 29 where
  hab := by decide
  hd := by decide
  hNfac := by decide

/-! ══════════════════════════════════════════════════════════════════════════════
    ## §3 — ★★★ THE JOINT WITNESS.

    ONE theorem, ELEVEN conjuncts, ONE instantiation.  This is the statement that the sibling
    flagship could not have proved.
-/

/-- **★★★ THE JOINT WITNESS.**  All TEN bundles of `GE2021CapstoneBundles` AND the standalone
    analytic gap `EHNoWrap` hold SIMULTANEOUSLY at one fully concrete configuration
    (`N = 3599 = 59·61`, `ℓ=3, m=6, d=59, g=2, r=1740`; `wEmax=5, wMmax=81, cm=67, rest=13,
    restDim=253, nX=2, nY=1, w=207, numWin=2, ginv=1800, y_inv_inv=946, s=8, a=30, b'=29`).

    ZERO hypotheses carried.  In particular `EHNoWrap` and `EHPadBeatsFloor.hcm` — the two the
    anti-vacuity brief flagged as possibly undischargeable — are PROVED, not assumed. -/
theorem joint_witness :
    EHNoWrap witnessS
      ∧ EHWindowSchedule witnessS 5 2 1 wXw wYw
      ∧ EHCosetSizing witnessS 5 81 67 13
      ∧ EHDimBridge witnessS 5 81 67 13 253
      ∧ EHExpCosetFit 5 81 67 13 2 1 wXw wYw
      ∧ EHModularInverses witnessS 1800 946
      ∧ EHTargetWordSplit witnessS 207 2
      ∧ EHInputNormalized witnessS 2 1 wXw wYw
      ∧ EHPadBeatsFloor witnessS 81 67 13 2 1 8 wXw wYw
      ∧ EHMultiRunRegime witnessS 8
      ∧ EHRSAFactorStructure witnessS 30 29 :=
  ⟨hnw_witness, sched_w, size_w, dimb_w, seam_w, minv_w, tgt_w, nrm_w, pad_w, rgm_w, fac_w⟩

/-! ══════════════════════════════════════════════════════════════════════════════
    ## §4 — NON-DEGENERACY, PROVED.

    A satisfiable-but-degenerate witness is worth nothing: the vanilla-Shor sibling capstone
    was "witnessed" only at `N` a power of two.  Each criterion is a theorem here.
-/

/-- `N = 3599` is ODD. -/
theorem nd_N_odd : witnessS.N % 2 = 1 := by decide

/-- `N` is COMPOSITE with BOTH factors `> 1` — `3599 = 59 · 61`, neither trivial. -/
theorem nd_N_composite : witnessS.N = 59 * 61 ∧ 1 < 59 ∧ 1 < 61 := by decide

/-- ★ `N` is NOT A POWER OF TWO — the exact degeneracy that voided the vanilla-Shor sibling
    capstone (its hypotheses forced `2^bits = 2N`, hence `N` a power of two, hence NO odd `N`). -/
theorem nd_N_not_pow_two : ∀ k : ℕ, witnessS.N ≠ 2 ^ k := by
  intro k hk
  have hNv : witnessS.N = 3599 := rfl
  rw [hNv] at hk
  rcases Nat.lt_or_ge k 12 with h | h
  · interval_cases k <;> exact absurd hk (by decide)
  · have h12 : (2 : ℕ) ^ 12 = 4096 := by norm_num
    have hle : (2 : ℕ) ^ 12 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h
    omega

/-- The multi-run count is genuinely multi: `s = 8 ≥ 2`. -/
theorem nd_s_ge_two : 2 ≤ 8 := by decide

/-- Both exponent registers are nonempty: `ℓ = 3 > 0` and `m = 6 > 0`. -/
theorem nd_lm_pos : 0 < witnessS.ℓ ∧ 0 < witnessS.m := by decide

/-- The window width is genuinely a width: `wEmax = 5 ≥ 2`. -/
theorem nd_wEmax_ge_two : 2 ≤ 5 := by decide

/-- ★ The target register is genuinely SPLIT: `numWin = 2 ≥ 2` words of `w = 207` bits each,
    exactly tiling `S.bits = 414`.  The pre-existing instance had `numWin = 1`. -/
theorem nd_numWin_ge_two : 2 ≤ 2 ∧ 2 * 207 = witnessS.bits := by decide

/-- ★ The `ℓ+m` exponent register is genuinely WINDOWED: `nX = 2` windows, of DISTINCT widths
    `5` and `4`, summing to `9 = ℓ+m`.  A single-window schedule would exercise none of the
    windowing machinery. -/
theorem nd_nX_ge_two : wXw 0 = 5 ∧ wXw 1 = 4 ∧ prefixW wXw 2 = witnessS.ℓ + witnessS.m :=
  ⟨by decide, by decide, hA_w⟩

/-- `EHNoWrap` at the witness is a NONTRIVIAL order bound: `984 ≤ 1740`, where `1740` is the
    TRUE multiplicative order of `2` mod `3599` (`h_r_minimal`, via the Lucas certificate) and is
    also `λ(3599) = lcm(58,60)`, the maximum available.  There is no slack to give away. -/
theorem nd_noWrap_tight :
    2 ^ (witnessS.ℓ + witnessS.m) + 2 ^ witnessS.ℓ * witnessS.d = 984 ∧ witnessS.r = 1740 := by
  decide

/-! ══════════════════════════════════════════════════════════════════════════════
    ## §5 — THE CAPSTONE CONCLUSION, INSTANTIATED AT THE WITNESS.
-/

/-- **★★ THE BUNDLED CAPSTONE AT THE WITNESS.**  `ge2021_from_zero_end_to_end_bundled` fully
    applied: all five conjuncts (separating mass floor, strict positivity, expected-shots law,
    real classical multi-run recovery of the short DL, deterministic RSA factor extraction) hold
    on the LITERAL physical from-|0…0⟩ circuit at the concrete configuration above, with EVERY
    hypothesis discharged.  The capstone is non-vacuous AND non-degenerate. -/
def ge2021_bundled_capstone_at_witness (P_deviant : ℝ) :=
  ge2021_from_zero_end_to_end_bundled witnessS 5 81 67 13 253 wYw wXw 2 1 207 2 1800 946 8 30 29
    P_deviant hnw_witness sched_w size_w dimb_w seam_w minv_w tgt_w nrm_w pad_w rgm_w fac_w

/-- **Conjunct (ii) at the witness** — the `s`-run separating quantum success mass on the literal
    physical circuit is a STRICTLY POSITIVE constant.  This is the conjunct that would be
    unprovable if the hypothesis set were contradictory-but-unnoticed, and it is the one `hcm`
    (the analytic pad threshold) exists to make strict. -/
def ge2021_massPos_at_witness :=
  ge2021_bundled_massPos witnessS 5 81 67 13 253 wYw wXw 2 1 207 2 1800 946 8 30 29
    hnw_witness sched_w size_w dimb_w seam_w minv_w tgt_w nrm_w pad_w rgm_w fac_w

/-- **Conjunct (v) at the witness**, written out — the deterministic RSA factor extraction
    really recovers `61` and `59` from the short discrete log `d = 59` and `N = 3599`. -/
theorem ge2021_factoring_at_witness :
    (witnessS.d + 1) + ((witnessS.d + 1) * (witnessS.d + 1) - witnessS.N).sqrt = 2 * 30 + 1
      ∧ (witnessS.d + 1) - ((witnessS.d + 1) * (witnessS.d + 1) - witnessS.N).sqrt = 2 * 29 + 1 :=
  ge2021_bundled_factoring witnessS 30 29 fac_w

/-! ══════════════════════════════════════════════════════════════════════════════
    ## §6 — ★★ THE ATTEMPTED `False` DERIVATION — REPORTED AS NOT GOING THROUGH.

    The sibling failure mode was: hypotheses jointly contradictory, so `False` is derivable from
    them and every downstream "theorem" is vacuous — yet each hypothesis is individually
    satisfiable and every proof is kernel-clean, so an axiom gate sees nothing.

    The test below is the sharpest one available inside the logic.  It says: IF anyone ever
    exhibits a derivation of `False` from the eleven hypotheses AT THIS INSTANTIATION, that
    derivation composes with `joint_witness` to prove `False` OUTRIGHT.  Since `joint_witness`
    is closed and `#verify_clean` (axioms ⊆ {propext, Classical.choice, Quot.sound}), no such
    derivation can exist unless Lean's kernel is inconsistent.

    ★ REPORTED OUTCOME: the attempted derivation does NOT go through.  Concretely, the three
    mutually-tensioning constraints all hold with the SAME numbers and no cancellation:
    `hregime` `6+16+2 = 24 ≤ 24 = 8·3`; `hcm` `9·2^63 < 2^67`; `EHNoWrap` `984 ≤ 1740`.
    (Contrast the vanilla-Shor sibling, where `BasicSetting`'s `hN2b` forced `2^bits = 2N` and
    `False` fell out of the arithmetic immediately.)
-/

/-- **★★ NO `False` FROM THE BUNDLES AT THE WITNESS.**  Any derivation of `False` from the eleven
    hypotheses at this instantiation would prove `False` outright — so, `joint_witness` being
    kernel-clean, none exists.  This is exactly the check the sibling flagship failed. -/
theorem no_false_from_bundles_at_witness
    (hcontra :
      EHNoWrap witnessS
        ∧ EHWindowSchedule witnessS 5 2 1 wXw wYw
        ∧ EHCosetSizing witnessS 5 81 67 13
        ∧ EHDimBridge witnessS 5 81 67 13 253
        ∧ EHExpCosetFit 5 81 67 13 2 1 wXw wYw
        ∧ EHModularInverses witnessS 1800 946
        ∧ EHTargetWordSplit witnessS 207 2
        ∧ EHInputNormalized witnessS 2 1 wXw wYw
        ∧ EHPadBeatsFloor witnessS 81 67 13 2 1 8 wXw wYw
        ∧ EHMultiRunRegime witnessS 8
        ∧ EHRSAFactorStructure witnessS 30 29 → False) : False :=
  hcontra joint_witness

/-- The positive form: the eleven hypotheses at the witness are a CONSISTENT premise — anything
    they entail is genuinely entailed, not vacuously.  Reusable as an eliminator: a consumer that
    proves `Q` from the bundles gets `Q` unconditionally at this configuration. -/
theorem bundles_at_witness_nonvacuous (Q : Prop)
    (h : EHNoWrap witnessS →
      EHWindowSchedule witnessS 5 2 1 wXw wYw →
      EHCosetSizing witnessS 5 81 67 13 →
      EHDimBridge witnessS 5 81 67 13 253 →
      EHExpCosetFit 5 81 67 13 2 1 wXw wYw →
      EHModularInverses witnessS 1800 946 →
      EHTargetWordSplit witnessS 207 2 →
      EHInputNormalized witnessS 2 1 wXw wYw →
      EHPadBeatsFloor witnessS 81 67 13 2 1 8 wXw wYw →
      EHMultiRunRegime witnessS 8 →
      EHRSAFactorStructure witnessS 30 29 → Q) : Q :=
  h hnw_witness sched_w size_w dimb_w seam_w minv_w tgt_w nrm_w pad_w rgm_w fac_w

/-! ══════════════════════════════════════════════════════════════════════════════
    ## §7 — THE AXIOM GATES.  Every theorem and definition in this module.
-/

#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021JointWitness.hA_w
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021JointWitness.hB_w
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021JointWitness.hmnw_w
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021JointWitness.sched_w
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021JointWitness.size_w
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021JointWitness.dimb_w
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021JointWitness.seam_w
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021JointWitness.minv_w
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021JointWitness.tgt_w
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021JointWitness.nrm_w
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021JointWitness.pad_w
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021JointWitness.rgm_w
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021JointWitness.fac_w
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021JointWitness.joint_witness
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021JointWitness.nd_N_odd
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021JointWitness.nd_N_composite
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021JointWitness.nd_N_not_pow_two
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021JointWitness.nd_s_ge_two
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021JointWitness.nd_lm_pos
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021JointWitness.nd_wEmax_ge_two
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021JointWitness.nd_numWin_ge_two
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021JointWitness.nd_nX_ge_two
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021JointWitness.nd_noWrap_tight
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021JointWitness.ge2021_bundled_capstone_at_witness
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021JointWitness.ge2021_massPos_at_witness
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021JointWitness.ge2021_factoring_at_witness
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021JointWitness.no_false_from_bundles_at_witness
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021JointWitness.bundles_at_witness_nonvacuous

end FormalRV.Audit.GidneyEkera2021.GE2021JointWitness
