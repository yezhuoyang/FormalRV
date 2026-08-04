/-
  FormalRV.Audit.GidneyEkera2021.GE2021CapstoneBundles
  ════════════════════════════════════════════════════════════════════════════
  THE BUNDLED RESTATEMENT of `GE2021FromZeroEndToEnd.ge2021_from_zero_end_to_end`.

  The original capstone carries **37 Prop hypotheses in one flat signature** and a let-bound
  conclusion conjoining **five** separate claims.  Those 37 hypotheses were already a category
  split — merely flattened.  This module sorts them into **ten independently-constructible,
  category-pure bundles**, lifts the paper's sole analytic gap out to a standalone top-level
  binder, and splits the conclusion so a consumer can require ONE conjunct.

  ★ NOTHING IS RE-PROVED HERE.  Every theorem below is term-mode plumbing over
  `EHResourceRealCircuitPhys.ge2021_realCircuit_multiRun_separating_end_to_end_phys`,
  `EHExpectedShots.expectedShots_law`, `EHResourceCircuitMultiRunEndToEnd.…_multiRun_recovery`
  and `EkeraHastad.ekera_recover_actual`, plus ten ≤6-line arithmetic derivations.  The analytic
  content (`resource_multiSeparating_success_ge`, `pmNorm_phiCoreReal_le`,
  `pmNorm_psiCoreIdeal_le`, `Preg_composedGoodMeasProb_sum_abs_le`, `hdev_of_sqrt_dev`) is strictly
  downstream and untouched.

  ──────────────────────────────────────────────────────────────────────────────
  ★★ THE ONE REAL GAP IS THE FIRST HYPOTHESIS YOU READ.

  `hnw : EHNoWrap S` — Gidney–Ekerå's own Assumption 1 (`2^(ℓ+m) + 2^ℓ·d ≤ S.r`,
  `EkeraHastadFaithfulOracleWeld.lean:434`).  It mentions ONLY `S`, so it is trivially separable,
  and it is deliberately **NOT a field of any bundle**: it stands alone, immediately after the
  data binders, in every theorem in this file that needs it.  Making it impossible to miss is a
  deliverable of this refactor.

  ──────────────────────────────────────────────────────────────────────────────
  ★★★ NON-WEAKENING (§5).  `ge2021_from_zero_end_to_end_of_bundled` re-derives the ORIGINAL
  capstone's conclusion, at its EXACT 55-binder signature, from the bundled form — and
  `nonweakening_signature_identical` machine-checks by `rfl` that its type is *the same Prop* as
  `GE2021FromZeroEndToEnd.ge2021_from_zero_end_to_end`'s.  The converse direction is the bundled
  theorem's own proof (§3), which projects the bundles back onto the flat feeder.  Two-way ⇒ the
  refactor provably changes nothing.

  The bundled form is in fact STRICTLY STRONGER: ten of the original 37 hypotheses
  (`hN, hwEM, hb1, hnw0, hbudget2, hfit0, hfitAll, hA, hB, hnX`) are derivable from the other 27
  plus `EHWeldSetting`'s own fields, and are DROPPED (§2 derives each).  27 is the irreducible core.

  ──────────────────────────────────────────────────────────────────────────────
  WHY NOTHING GOES IN `FormalRV/Contract/`.  The Contract vocabulary's obligations
  (`SpaceBound`, `LayoutSafe`, `FunctionalCorrect`, `CostBound`, …) all quantify over an EMITTED
  CIRCUIT TERM.  Every hypothesis here is a precondition on the CONFIGURATION — none mentions a
  circuit — so in Contract's own vocabulary the whole stack IS the `Pre : Cfg → Prop` argument,
  which offers no reusable field.  `SpaceBound` in particular bounds a WIRE COUNT; `hbudget`/`hfitT`
  are VALUE fits (a residue `j·N+k` stays below `2^(cm+rest)`).  Mapping them would require
  inventing a width function that describes nothing.  And Contract carries no probabilistic or
  measure-theoretic obligation at all, while this capstone's conclusion is a Born-probability
  inequality.  These bundles are therefore GE2021-specific and stay in the Audit layer.

  Kernel-clean: no `sorry`, no `admit`, no `native_decide`, no `#guard`-as-proof; axioms ⊆
  {propext, Classical.choice, Quot.sound} on every theorem (gated at the bottom of the file).
-/
import FormalRV.Audit.GidneyEkera2021.Capstone.GE2021FromZeroEndToEnd
import FormalRV.Audit.GidneyEkera2021.Modexp.MulCoset.EHMulConcreteCapstone
import FormalRV.Audit.GidneyEkera2021.Deviation.Resource.EHResourceCircuitMultiRunEndToEnd
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.GE2021CapstoneBundles

open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting EHNoWrap)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow
  (prefixW concatWidths widthsOf numWindows prefixW_widthsOf)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulNumWin)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset (eBaseDefaultVMul expTopIdxVMul)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPrep (totalTC)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt (cFlatV)
open FormalRV.Audit.GidneyEkera2021.EHMulConcreteCapstone (EHMulConcreteSideConditions)
open FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitPhys
  (P_phys ge2021_realCircuit_multiRun_separating_end_to_end_phys)
open FormalRV.Audit.GidneyEkera2021.EHResourceCircuitMultiRunEndToEnd
  (ge2021_resourceCircuit_multiRun_recovery)
open FormalRV.Audit.GidneyEkera2021.GE2021FromZeroEndToEnd (ge2021_from_zero_end_to_end)
open FormalRV.Shor.EkeraHastad.EkeraHastadCircuit (ehInput)
open FormalRV.Shor.EkeraHastad.EkeraHastad (EHGoodPair ekera_recover_actual)
open FormalRV.Shor.EkeraHastad.EHMultiRunSeparating (sepGoodTuples ehMultiRecover)
open FormalRV.Shor.EkeraHastad.EHExpectedShots (expectedShotsFull expectedShots_law)

/-! ══════════════════════════════════════════════════════════════════════════════
    ## §0 — Two reusable arithmetic facts (the only genuinely new content in this file).
-/

/-- The window count of a nonempty register under a positive window width is positive.  Reusable:
    this is what discharges BOTH `hnX : 0 < nX` and (via `mulNumWin`) `hnw0`. -/
theorem numWindows_pos (L wE : ℕ) (hwE : 0 < wE) (hL : 0 < L) : 0 < numWindows L wE := by
  unfold numWindows
  by_cases h : L % wE = 0
  · rw [if_pos h, Nat.add_zero]
    exact Nat.div_pos (Nat.le_of_dvd hL (Nat.dvd_of_mod_eq_zero h)) hwE
  · rw [if_neg h]; exact Nat.succ_pos _

/-- `0 < S.N` is a FACT ABOUT THE SETTING (`S.h_N : 1 < S.N`), never a hypothesis.  The original
    capstone carried it as the binder `hN`. -/
theorem weldSetting_pos_N (S : EHWeldSetting) : 0 < S.N := by have := S.h_N; omega

/-! ══════════════════════════════════════════════════════════════════════════════
    ## §1 — THE TEN BUNDLES.

    Each is a `Prop` structure over EXACTLY the data its fields mention.  No bundle mixes
    categories, no bundle's construction needs another bundle's proof, and every one is
    independently constructible and independently consumable.  Bundles SHARE DATA (that is what
    parameters are for); none depends on another's PROOF.
-/

/-- **A. WINDOWING SCHEDULE** — the concrete GE2021 exponent tiling
    (`wX = widthsOf (ℓ+m) wEmax`, `wY = widthsOf ℓ wEmax`).  `hwEmax` is this bundle's
    well-formedness axiom, not free-floating "positivity": it is precisely what makes
    `widthsOf`/`numWindows` tile (`prefixW_widthsOf`).  `hA`, `hB`, `hnX` are DERIVED THEOREMS of
    this bundle (§2), not fields. -/
structure EHWindowSchedule (S : EHWeldSetting) (wEmax nX nY : Nat) (wX wY : ℕ → ℕ) : Prop where
  /-- exponent windows are nonempty — the tiling axiom. -/
  hwEmax : 0 < wEmax
  /-- the first exponent register's window-width schedule. -/
  hwX : wX = widthsOf (S.ℓ + S.m) wEmax
  /-- the second exponent register's window-width schedule. -/
  hwY : wY = widthsOf S.ℓ wEmax
  /-- the first register's window count. -/
  hnXeq : nX = numWindows (S.ℓ + S.m) wEmax
  /-- the second register's window count. -/
  hnYeq : nY = numWindows S.ℓ wEmax
  /-- per-window width cap on the concatenated schedule. -/
  hwC : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax

/-- **B. COSET-REGISTER SIZING / VALUE FITS** — the coset pad `cm` and slack `rest` are big enough
    that every residue-plus-pad value fits the register.  `hcmpos`/`hwMmax` are this bundle's
    well-formedness axioms.  `hb1`, `hwEM`, `hnw0`, `hbudget2`, `hfit0`, `hfitAll` are DERIVED (§2).
    NB these are VALUE fits, not wire counts — which is why `Contract.SpaceBound` does not apply. -/
structure EHCosetSizing (S : EHWeldSetting) (wEmax wMmax cm rest : Nat) : Prop where
  /-- the coset pad is nonempty. -/
  hcmpos : 0 < cm
  /-- multiplication windows are nonempty. -/
  hwMmax : 0 < wMmax
  /-- the register budget: modulus + pad + per-window multiples all fit `2^(cm+rest)`. -/
  hbudget : S.N + (2 ^ cm - 1) * S.N + mulNumWin (cm + rest) wMmax * S.N ≤ 2 ^ (cm + rest)
  /-- every residue plus the full pad fits the TARGET register. -/
  hfitT : ∀ r, r < S.N → r + (2 ^ cm - 1) * S.N < 2 ^ eBaseDefaultVMul wEmax wMmax (cm + rest)

/-- **C. REGISTER-DIMENSION BRIDGE** — the three width EQUATIONS tying the synthesized layout
    (`eBaseDefaultVMul`, `totalTC`) to the setting's declared target width `S.bits`.  Pure
    dimension arithmetic; no fit, no positivity, no schedule. -/
structure EHDimBridge (S : EHWeldSetting) (wEmax wMmax cm rest restDim : Nat) : Prop where
  /-- the split of the synthesized base dimension. -/
  hdim : 1 + ((cm + rest) + ((cm + rest) + restDim)) = eBaseDefaultVMul wEmax wMmax (cm + rest)
  /-- the total prep-scratch dimension. -/
  hstc : totalTC (cm + rest) restDim = eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest)
  /-- the synthesized base dimension IS the setting's target width. -/
  ht : eBaseDefaultVMul wEmax wMmax (cm + rest) = S.bits

/-- **K. THE EXPONENT/COSET SEAM** — the one hypothesis that belongs to NO category.  It relates
    the concatenated exponent-register width (bundle A's data: `wX wY nX nY`) to the coset top
    index (bundles B/C's data: `wEmax wMmax cm rest`).  It is not a schedule fact, not a sizing
    fact and not a dimension equation — it is the JOINT FIT between the two, and it cannot be
    stated inside A, B or C without importing the other's data.  Given its own one-field
    structure deliberately, rather than forced into a category. -/
structure EHExpCosetFit (wEmax wMmax cm rest nX nY : Nat) (wX wY : ℕ → ℕ) : Prop where
  /-- the concatenated exponent width does not exceed the coset top index. -/
  hle : prefixW wY nY + prefixW wX nX
    ≤ expTopIdxVMul wEmax wMmax (cm + rest) (prefixW wY nY + prefixW wX nX)

/-- **E. MODULAR INVERSES** — the two classical constants really do invert their bases mod `N`.
    The cleanest self-contained certificate in the whole theorem: pure number theory, footprint
    `{S, ginv, y_inv_inv}`. -/
structure EHModularInverses (S : EHWeldSetting) (ginv y_inv_inv : Nat) : Prop where
  /-- `ginv` inverts the generator mod `N`. -/
  hgg : S.g * ginv % S.N = 1
  /-- `y_inv_inv` inverts `y_inv` mod `N`. -/
  hyi : S.y_inv * y_inv_inv % S.N = 1

/-- **D. TARGET-WORD SPLIT** — the target register splits into `numWin` words of `w` bits, and
    holds `2N` values.  `hN2` is STRICTLY STRONGER than `EHWeldSetting.h_bits` (`N ≤ 2^bits`):
    the factor 2 is real content and cannot be derived from the setting. -/
structure EHTargetWordSplit (S : EHWeldSetting) (w numWin : Nat) : Prop where
  /-- words are nonempty. -/
  hw : 0 < w
  /-- the words exactly tile the target register. -/
  hbits : numWin * w = S.bits
  /-- the target register holds `2N` values (Ekerå–Håstad's doubled range). -/
  hN2 : 2 * S.N ≤ 2 ^ S.bits

/-- **F. INPUT NORMALIZATION** — the FLATTENED Ekerå–Håstad input amplitude vector is
    sub-normalized.  This is NOT a deviation bound: different quantity (the `cFlatV` flattening),
    different footprint (no `cm`/`rest`/`wMmax`/`s`), different discharge ("the input is a unit
    vector") and a different consumer than `EHPadBeatsFloor`.  Kept a separate category for
    exactly that reason. -/
structure EHInputNormalized (S : EHWeldSetting) (nX nY : Nat) (wX wY : ℕ → ℕ) : Prop where
  /-- total flattened input mass is at most one. -/
  hmass : (∑ e ∈ Finset.range (2 ^ (prefixW wY nY + prefixW wX nX)),
      Complex.normSq (cFlatV wY nY (ehInput S.ℓ S.m) e)) ≤ 1

/-- **G. PAD-BEATS-FLOOR THRESHOLD** — the genuine ANALYTIC side-condition: the coset pad is
    large enough that the tracked deviation stays below the `s`-run separating floor.  Its wide
    footprint is MATHEMATICS, not design failure: "the pad beats the s-run floor" cannot be
    written without the pad (`cm`,`rest`,`wMmax`), the window count (`nY+nX`) and the run count
    (`s`).  Note it uses the 2-D sum `∑xx∑yy normSq (ehInput …)`, a DIFFERENT expression from
    `EHInputNormalized`'s `cFlatV` sum. -/
structure EHPadBeatsFloor (S : EHWeldSetting) (wMmax cm rest nX nY s : Nat)
    (wX wY : ℕ → ℕ) : Prop where
  /-- the √-threshold making the mass floor strictly positive. -/
  hcm : (4 * ((∑ xx ∈ Finset.range (2 ^ prefixW wX nX),
        ∑ yy ∈ Finset.range (2 ^ prefixW wY nY), Complex.normSq (ehInput S.ℓ S.m xx yy))
          * (2 * (mulNumWin (cm + rest) wMmax : ℝ) / 2 ^ cm)))
        < (((1 / 2 : ℝ) * (1 / 8) ^ s) / ((s : ℝ) * (4 * (nY + nX)))) ^ 2

/-- **H. MULTI-RUN REGISTER REGIME** — the `s`-run register regime powering the separating
    fraction (GE2021: `1030 ≤ 2008`).  ★ CORRECTION to the naive reading: these are QUANTUM
    hypotheses, not post-processing ones — both are arguments of
    `EHResourceSeparatingMass.resource_multiSeparating_success_ge`, and NEITHER is used by the
    classical recovery or the factor extraction.  Filing them in an L3 certificate would put
    quantum-mass hypotheses in a classical bundle. -/
structure EHMultiRunRegime (S : EHWeldSetting) (s : Nat) : Prop where
  /-- at least one run. -/
  hs : 1 ≤ s
  /-- the register regime `m + 2s + 2 ≤ s·ℓ`. -/
  hregime : S.m + 2 * s + 2 ≤ s * S.ℓ

/-- **I. L3 CLASSICAL POST-PROCESSING (RSA factor structure)** — `N = (2a+1)(2b'+1)` with the
    short DL `d = a + b'`.  This IS the whole L3 certificate; `EHMultiRunRegime` is not part of
    it. -/
structure EHRSAFactorStructure (S : EHWeldSetting) (a b' : Nat) : Prop where
  /-- the balanced-prime ordering. -/
  hab : b' ≤ a
  /-- the short DL splits as `a + b'`. -/
  hd : S.d = a + b'
  /-- the RSA modulus factors accordingly. -/
  hNfac : S.N = (2 * a + 1) * (2 * b' + 1)

/-! ══════════════════════════════════════════════════════════════════════════════
    ## §2 — THE TEN DERIVATIONS.

    Each of the original capstone's ten redundant hypotheses, recovered from the bundles.  This is
    what licenses DROPPING them: the bundled form needs 27, the flat form demanded 37, and 37 ⟹ 27
    is projection while 27 ⟹ 37 is these ten lemmas.  Dropping a derivable hypothesis is a
    STRENGTHENING, so the non-weakening obligation (§5) is unaffected.
-/

namespace EHCosetSizing

variable {S : EHWeldSetting} {wEmax wMmax cm rest : Nat}

/-- (1) `hb1 : 1 ≤ cm + rest` ⟸ `hcmpos`. -/
theorem hb1 (h : EHCosetSizing S wEmax wMmax cm rest) : 1 ≤ cm + rest := by
  have := h.hcmpos; omega

/-- (2) `hwEM : 0 < wEmax + wMmax` ⟸ `hwMmax`. -/
theorem hwEM (h : EHCosetSizing S wEmax wMmax cm rest) : 0 < wEmax + wMmax := by
  have := h.hwMmax; omega

/-- (3) `hnw0 : 0 < mulNumWin (cm+rest) wMmax` ⟸ `hb1` + `hwMmax`. -/
theorem hnw0 (h : EHCosetSizing S wEmax wMmax cm rest) : 0 < mulNumWin (cm + rest) wMmax := by
  unfold mulNumWin; exact numWindows_pos _ _ h.hwMmax h.hb1

/-- (4) `hbudget2 : 2^cm · N ≤ 2^(cm+rest)` ⟸ `hbudget` (drop the two nonnegative summands). -/
theorem hbudget2 (h : EHCosetSizing S wEmax wMmax cm rest) : 2 ^ cm * S.N ≤ 2 ^ (cm + rest) := by
  have hb := h.hbudget
  have h1 : (2 ^ cm - 1) * S.N = 2 ^ cm * S.N - S.N := by rw [Nat.sub_mul, one_mul]
  have h2 : (1 : Nat) ≤ 2 ^ cm := Nat.one_le_two_pow
  have h3 : S.N ≤ 2 ^ cm * S.N := Nat.le_mul_of_pos_left S.N (by omega)
  omega

/-- (5) `hfit0 : (2^cm − 1)·N < 2^(cm+rest)` ⟸ `hbudget2` + `0 < N`. -/
theorem hfit0 (h : EHCosetSizing S wEmax wMmax cm rest) :
    (2 ^ cm - 1) * S.N < 2 ^ (cm + rest) := by
  have hN := weldSetting_pos_N S
  have hb2 := h.hbudget2
  have h1 : (2 ^ cm - 1) * S.N = 2 ^ cm * S.N - S.N := by rw [Nat.sub_mul, one_mul]
  have h2 : (1 : Nat) ≤ 2 ^ cm := Nat.one_le_two_pow
  have h3 : S.N ≤ 2 ^ cm * S.N := Nat.le_mul_of_pos_left S.N (by omega)
  omega

/-- (6) `hfitAll : ∀ r : Fin N, r + (2^cm − 1)·N < 2^(cm+rest)` ⟸ `hbudget2` + `0 < N`. -/
theorem hfitAll (h : EHCosetSizing S wEmax wMmax cm rest) :
    ∀ r : Fin S.N, r.val + (2 ^ cm - 1) * S.N < 2 ^ (cm + rest) := by
  intro r
  have hN := weldSetting_pos_N S
  have hb2 := h.hbudget2
  have h1 : (2 ^ cm - 1) * S.N = 2 ^ cm * S.N - S.N := by rw [Nat.sub_mul, one_mul]
  have h2 : (1 : Nat) ≤ 2 ^ cm := Nat.one_le_two_pow
  have h3 : S.N ≤ 2 ^ cm * S.N := Nat.le_mul_of_pos_left S.N (by omega)
  have := r.isLt
  omega

end EHCosetSizing

namespace EHWindowSchedule

variable {S : EHWeldSetting} {wEmax nX nY : Nat} {wX wY : ℕ → ℕ}

/-- (7) `hA : prefixW wX nX = ℓ + m` ⟸ the schedule (`prefixW_widthsOf`). -/
theorem hA (h : EHWindowSchedule S wEmax nX nY wX wY) : prefixW wX nX = S.ℓ + S.m := by
  have hx := h.hwX; have hn := h.hnXeq
  subst hx; subst hn; exact prefixW_widthsOf _ _ h.hwEmax

/-- (8) `hB : prefixW wY nY = ℓ` ⟸ the schedule (`prefixW_widthsOf`). -/
theorem hB (h : EHWindowSchedule S wEmax nX nY wX wY) : prefixW wY nY = S.ℓ := by
  have hy := h.hwY; have hn := h.hnYeq
  subst hy; subst hn; exact prefixW_widthsOf _ _ h.hwEmax

/-- (9) `hnX : 0 < nX` ⟸ `hnXeq` + `hwEmax` + `S.h_ℓ`. -/
theorem hnX (h : EHWindowSchedule S wEmax nX nY wX wY) : 0 < nX := by
  have hn := h.hnXeq
  subst hn
  exact numWindows_pos _ _ h.hwEmax (by have := S.h_ℓ; omega)

end EHWindowSchedule
-- (10) `hN : 0 < S.N` is `weldSetting_pos_N` (§0) — a fact about the setting, not a bundle field.

/-! ══════════════════════════════════════════════════════════════════════════════
    ## §3 — THE BUNDLED CAPSTONE.

    `EHNoWrap S` stands ALONE at the top.  Everything else arrives as ten category-pure bundles.
    The proof is projection + the untouched flat feeder: this direction is exactly
    "27 ⟹ 37 ⟹ conclusion".
-/

/-- **★★★ GE2021 FROM-|0…0⟩ END-TO-END, BUNDLED.**

    Identical conclusion to `GE2021FromZeroEndToEnd.ge2021_from_zero_end_to_end` — the same five
    facts about the same literal physical circuit `P_phys` — restated over ten category-pure
    bundles instead of 37 flat hypotheses, with the paper's sole analytic gap `EHNoWrap S` hoisted
    to a standalone top-level binder.

    Ten hypotheses of the flat form are ABSENT because they are derivable (§2): `hN`, `hwEM`,
    `hb1`, `hnw0`, `hbudget2`, `hfit0`, `hfitAll`, `hA`, `hB`, `hnX`.  The `P` of the conclusion is
    DEFEQ to the flat form's `P` — the differing arguments are proofs of `Prop`s, so definitional
    proof irrelevance applies (this is what makes the whole refactor legal, and §5 machine-checks
    the consequence).

    Pure assembly.  Nothing re-proved. -/
theorem ge2021_from_zero_end_to_end_bundled
    (S : EHWeldSetting) (wEmax wMmax cm rest restDim : Nat) (wY wX : ℕ → ℕ)
    (nX nY w numWin ginv y_inv_inv s a b' : Nat) (P_deviant : ℝ)
    -- ★★★ THE ONE REAL ANALYTIC GAP — Gidney–Ekerå's own Assumption 1.  Standalone, never bundled.
    (hnw : EHNoWrap S)
    -- the ten category-pure bundles:
    (sched : EHWindowSchedule S wEmax nX nY wX wY)
    (size : EHCosetSizing S wEmax wMmax cm rest)
    (dimb : EHDimBridge S wEmax wMmax cm rest restDim)
    (seam : EHExpCosetFit wEmax wMmax cm rest nX nY wX wY)
    (minv : EHModularInverses S ginv y_inv_inv)
    (tgt : EHTargetWordSplit S w numWin)
    (nrm : EHInputNormalized S nX nY wX wY)
    (pad : EHPadBeatsFloor S wMmax cm rest nX nY s wX wY)
    (rgm : EHMultiRunRegime S s)
    (fac : EHRSAFactorStructure S a b') :
    let P := P_phys S wEmax wMmax cm rest restDim wY wX nX nY ginv y_inv_inv
      size.hb1 (weldSetting_pos_N S) S.h_N size.hbudget2 dimb.hstc sched.hA sched.hB
    let dev := 4 * ((↑(nY + nX)) * Real.sqrt (4 * ((∑ xx ∈ Finset.range (2 ^ prefixW wX nX),
          ∑ yy ∈ Finset.range (2 ^ prefixW wY nY), Complex.normSq (ehInput S.ℓ S.m xx yy))
            * (2 * (mulNumWin (cm + rest) wMmax : ℝ) / 2 ^ cm))))
    -- (i) s-run separating quantum success-mass floor, on the LITERAL circuit:
    ((1 / 2 : ℝ) * (1 / 8) ^ s - (s : ℝ) * dev ≤ ∑ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∏ i, P (J i))
    -- (ii) the mass is strictly positive:
      ∧ (0 < ∑ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∏ i, P (J i))
    -- (iii) the expected-shots law (main.tex:1124), parametric in `P_deviant`:
      ∧ (expectedShotsFull s (1 - P_deviant) (99 / 100)
          = ((s : ℝ) + 1) / ((1 - P_deviant) * (99 / 100)))
    -- (iv) real classical EH recovery of the short DL on every separating good tuple:
      ∧ (∀ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∀ K : Fin s → ℕ,
          (∀ i, EHGoodPair S.m S.ℓ S.d (J i : ℕ) (K i)) →
            ehMultiRecover S.m S.ℓ s (fun i => (J i : ℕ)) K = S.d)
    -- (v) the deterministic RSA factor extraction:
      ∧ ((S.d + 1) + ((S.d + 1) * (S.d + 1) - S.N).sqrt = 2 * a + 1
          ∧ (S.d + 1) - ((S.d + 1) * (S.d + 1) - S.N).sqrt = 2 * b' + 1) := by
  intro P dev
  have hphys := ge2021_realCircuit_multiRun_separating_end_to_end_phys S wEmax wMmax cm rest
    restDim wY wX nX nY w numWin ginv y_inv_inv s sched.hwEmax size.hwMmax size.hwEM size.hb1
    size.hnw0 sched.hnX minv.hgg minv.hyi sched.hwC size.hbudget seam.hle size.hfit0 size.hfitAll
    size.hfitT sched.hwX sched.hwY sched.hnXeq sched.hnYeq size.hcmpos (weldSetting_pos_N S)
    size.hbudget2 dimb.hdim dimb.hstc sched.hA sched.hB dimb.ht tgt.hw tgt.hbits tgt.hN2 nrm.hmass
    hnw rgm.hs rgm.hregime pad.hcm a b' fac.hab fac.hd fac.hNfac
  obtain ⟨hmassFloor, hmassPos, hrecover, hfactors⟩ := hphys
  exact ⟨hmassFloor, hmassPos, expectedShots_law s P_deviant, hrecover, hfactors⟩

/-! ══════════════════════════════════════════════════════════════════════════════
    ## §4 — THE CONCLUSION SPLIT (the spec-driven half).

    All five conjuncts ARE independently stateable, and they need STRICTLY DIFFERENT hypothesis
    sets.  A consumer that wants only the E(shots) law, only classical recovery, or only factoring
    can now take it with 0, 0 and ONE bundle respectively — the flat capstone forced all 37.

    ⚠ HONEST RESIDUAL on (i)/(ii).  Their true minimum EXCLUDES `EHRSAFactorStructure`: neither
    mentions `a`, `b'`, and the RSA relation is nowhere used in the quantum argument.  It cannot be
    removed HERE by hoisting, because the feeder itself bundles it —
    `…_end_to_end_phys` and, one level below it,
    `EHResourceRealCircuitUncond.ge2021_realCircuit_multiRun_separating_end_to_end_uncond:106`
    both DEMAND `(a b' : ℕ) (hab) (hd) (hNfac)` in their signatures while proving the mass floor
    without them.  Freeing (i)/(ii) means splitting `_uncond`'s own four-way conclusion, i.e.
    re-entering the `Preg`-level assembly (`hP0/hP1/hQ0/hQ1/hdevL1`).  That is the SAME defect this
    refactor addresses, one layer down, and it is reported rather than proved.
    Likewise (i)'s true minimum excludes `EHPadBeatsFloor` — `hcm` is used ONLY to make (ii)
    strict — and that too is blocked by the feeder's joint conclusion.
-/

/-- **(i) alone** — the `s`-run separating quantum success-mass floor on the literal physical
    circuit.  Independently consumable.  (`P_deviant` is gone: the quantum conjuncts never
    mention it.) -/
theorem ge2021_bundled_massFloor
    (S : EHWeldSetting) (wEmax wMmax cm rest restDim : Nat) (wY wX : ℕ → ℕ)
    (nX nY w numWin ginv y_inv_inv s a b' : Nat)
    (hnw : EHNoWrap S)
    (sched : EHWindowSchedule S wEmax nX nY wX wY)
    (size : EHCosetSizing S wEmax wMmax cm rest)
    (dimb : EHDimBridge S wEmax wMmax cm rest restDim)
    (seam : EHExpCosetFit wEmax wMmax cm rest nX nY wX wY)
    (minv : EHModularInverses S ginv y_inv_inv)
    (tgt : EHTargetWordSplit S w numWin)
    (nrm : EHInputNormalized S nX nY wX wY)
    (pad : EHPadBeatsFloor S wMmax cm rest nX nY s wX wY)
    (rgm : EHMultiRunRegime S s)
    (fac : EHRSAFactorStructure S a b') :
    let P := P_phys S wEmax wMmax cm rest restDim wY wX nX nY ginv y_inv_inv
      size.hb1 (weldSetting_pos_N S) S.h_N size.hbudget2 dimb.hstc sched.hA sched.hB
    let dev := 4 * ((↑(nY + nX)) * Real.sqrt (4 * ((∑ xx ∈ Finset.range (2 ^ prefixW wX nX),
          ∑ yy ∈ Finset.range (2 ^ prefixW wY nY), Complex.normSq (ehInput S.ℓ S.m xx yy))
            * (2 * (mulNumWin (cm + rest) wMmax : ℝ) / 2 ^ cm))))
    (1 / 2 : ℝ) * (1 / 8) ^ s - (s : ℝ) * dev
      ≤ ∑ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∏ i, P (J i) :=
  (ge2021_from_zero_end_to_end_bundled S wEmax wMmax cm rest restDim wY wX nX nY w numWin ginv
    y_inv_inv s a b' 0 hnw sched size dimb seam minv tgt nrm pad rgm fac).1

/-- **(ii) alone** — the separating mass is a strictly positive constant. -/
theorem ge2021_bundled_massPos
    (S : EHWeldSetting) (wEmax wMmax cm rest restDim : Nat) (wY wX : ℕ → ℕ)
    (nX nY w numWin ginv y_inv_inv s a b' : Nat)
    (hnw : EHNoWrap S)
    (sched : EHWindowSchedule S wEmax nX nY wX wY)
    (size : EHCosetSizing S wEmax wMmax cm rest)
    (dimb : EHDimBridge S wEmax wMmax cm rest restDim)
    (seam : EHExpCosetFit wEmax wMmax cm rest nX nY wX wY)
    (minv : EHModularInverses S ginv y_inv_inv)
    (tgt : EHTargetWordSplit S w numWin)
    (nrm : EHInputNormalized S nX nY wX wY)
    (pad : EHPadBeatsFloor S wMmax cm rest nX nY s wX wY)
    (rgm : EHMultiRunRegime S s)
    (fac : EHRSAFactorStructure S a b') :
    let P := P_phys S wEmax wMmax cm rest restDim wY wX nX nY ginv y_inv_inv
      size.hb1 (weldSetting_pos_N S) S.h_N size.hbudget2 dimb.hstc sched.hA sched.hB
    0 < ∑ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∏ i, P (J i) :=
  (ge2021_from_zero_end_to_end_bundled S wEmax wMmax cm rest restDim wY wX nX nY w numWin ginv
    y_inv_inv s a b' 0 hnw sched size dimb seam minv tgt nrm pad rgm fac).2.1

/-- **(iii) alone** — the expected-shots law needs **ZERO** hypotheses: no bundle, no `EHNoWrap`,
    not even a setting.  It is purely parametric in `s` and `P_deviant`
    (Gidney–Ekerå main.tex:1124). -/
theorem ge2021_bundled_expectedShots (s : ℕ) (P_deviant : ℝ) :
    expectedShotsFull s (1 - P_deviant) (99 / 100)
      = ((s : ℝ) + 1) / ((1 - P_deviant) * (99 / 100)) :=
  expectedShots_law s P_deviant

/-- **(iv) alone** — the REAL classical Ekerå–Håstad lattice recovery needs **ZERO** of the 37
    hypotheses.  It uses only `EHWeldSetting`'s own fields (`h_ℓ`, `h_m`, `h_dlt`), through
    `ehMultiRecover_eq_d`.  In particular it does NOT need `EHNoWrap`, the windowing schedule, the
    coset sizing, or the multi-run regime. -/
theorem ge2021_bundled_recovery (S : EHWeldSetting) (s : ℕ) :
    ∀ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∀ K : Fin s → ℕ,
      (∀ i, EHGoodPair S.m S.ℓ S.d (J i : ℕ) (K i)) →
        ehMultiRecover S.m S.ℓ s (fun i => (J i : ℕ)) K = S.d :=
  fun J hJ K hK => ge2021_resourceCircuit_multiRun_recovery S s J hJ K hK

/-- **(v) alone** — the deterministic RSA factor extraction needs EXACTLY ONE bundle,
    `EHRSAFactorStructure`.  Not the quantum stack, not `EHNoWrap`, not the regime. -/
theorem ge2021_bundled_factoring (S : EHWeldSetting) (a b' : ℕ)
    (fac : EHRSAFactorStructure S a b') :
    (S.d + 1) + ((S.d + 1) * (S.d + 1) - S.N).sqrt = 2 * a + 1
      ∧ (S.d + 1) - ((S.d + 1) * (S.d + 1) - S.N).sqrt = 2 * b' + 1 :=
  ekera_recover_actual fac.hab fac.hd fac.hNfac

/-! ══════════════════════════════════════════════════════════════════════════════
    ## §5 — ★★ THE NON-WEAKENING OBLIGATION.

    The single most important deliverable.  `ge2021_from_zero_end_to_end_of_bundled` derives the
    ORIGINAL capstone's conclusion — at the original's EXACT 55-binder signature, verbatim — from
    `ge2021_from_zero_end_to_end_bundled`, by CONSTRUCTING the ten bundles out of the flat
    hypotheses.  Then `nonweakening_signature_identical` machine-checks by `rfl` that its type is
    literally the same `Prop` as the original's: `Eq` forces Lean to unify the two 55-binder
    telescopes, so a single differing binder, order swap or implicitness change would fail
    elaboration.  Together with §3 (whose proof is the converse projection), the refactor is
    proven to change nothing.

    Note which flat hypotheses are NOT consumed below: `hwEM`, `hb1`, `hnw0`, `hnX`, `hfit0`,
    `hfitAll`, `hN`, `hbudget2`, `hA`, `hB` — the ten redundant ones.  The bundled form does not
    ask for them, which is why it is strictly stronger.
-/

/-- **★★ NON-WEAKENING.**  The ORIGINAL flat capstone's conclusion, at the ORIGINAL's exact
    signature, derived FROM the bundled form.  The refactor is at least as strong. -/
theorem ge2021_from_zero_end_to_end_of_bundled
    (S : EHWeldSetting) (wEmax wMmax cm rest restDim : Nat) (wY wX : ℕ → ℕ)
    (nX nY w numWin ginv y_inv_inv s : Nat) (P_deviant : ℝ)
    (hwEmax : 0 < wEmax) (hwMmax : 0 < wMmax) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ cm + rest)
    (hnw0 : 0 < mulNumWin (cm + rest) wMmax) (hnX : 0 < nX)
    (hgg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1)
    (hwC : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax)
    (hbudget : S.N + (2 ^ cm - 1) * S.N + mulNumWin (cm + rest) wMmax * S.N ≤ 2 ^ (cm + rest))
    (hle : prefixW wY nY + prefixW wX nX
      ≤ expTopIdxVMul wEmax wMmax (cm + rest) (prefixW wY nY + prefixW wX nX))
    (hfit0 : (2 ^ cm - 1) * S.N < 2 ^ (cm + rest))
    (hfitAll : ∀ r : Fin S.N, r.val + (2 ^ cm - 1) * S.N < 2 ^ (cm + rest))
    (hfitT : ∀ r, r < S.N → r + (2 ^ cm - 1) * S.N < 2 ^ eBaseDefaultVMul wEmax wMmax (cm + rest))
    (hwX : wX = widthsOf (S.ℓ + S.m) wEmax) (hwY : wY = widthsOf S.ℓ wEmax)
    (hnXeq : nX = numWindows (S.ℓ + S.m) wEmax) (hnYeq : nY = numWindows S.ℓ wEmax)
    (hcmpos : 0 < cm) (hN : 0 < S.N) (hbudget2 : 2 ^ cm * S.N ≤ 2 ^ (cm + rest))
    (hdim : 1 + ((cm + rest) + ((cm + rest) + restDim)) = eBaseDefaultVMul wEmax wMmax (cm + rest))
    (hstc : totalTC (cm + rest) restDim = eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest))
    (hA : prefixW wX nX = S.ℓ + S.m) (hB : prefixW wY nY = S.ℓ)
    (ht : eBaseDefaultVMul wEmax wMmax (cm + rest) = S.bits)
    (hw : 0 < w) (hbits : numWin * w = S.bits) (hN2 : 2 * S.N ≤ 2 ^ S.bits)
    (hmass : (∑ e ∈ Finset.range (2 ^ (prefixW wY nY + prefixW wX nX)),
        Complex.normSq (cFlatV wY nY (ehInput S.ℓ S.m) e)) ≤ 1)
    (hnw : EHNoWrap S) (hs : 1 ≤ s) (hregime : S.m + 2 * s + 2 ≤ s * S.ℓ)
    (hcm : (4 * ((∑ xx ∈ Finset.range (2 ^ prefixW wX nX),
          ∑ yy ∈ Finset.range (2 ^ prefixW wY nY), Complex.normSq (ehInput S.ℓ S.m xx yy))
            * (2 * (mulNumWin (cm + rest) wMmax : ℝ) / 2 ^ cm)))
          < (((1 / 2 : ℝ) * (1 / 8) ^ s) / ((s : ℝ) * (4 * (nY + nX)))) ^ 2)
    (a b' : ℕ) (hab : b' ≤ a) (hd : S.d = a + b') (hNfac : S.N = (2 * a + 1) * (2 * b' + 1)) :
    let P := P_phys S wEmax wMmax cm rest restDim wY wX nX nY ginv y_inv_inv hb1 hN S.h_N hbudget2
      hstc hA hB
    let dev := 4 * ((↑(nY + nX)) * Real.sqrt (4 * ((∑ xx ∈ Finset.range (2 ^ prefixW wX nX),
          ∑ yy ∈ Finset.range (2 ^ prefixW wY nY), Complex.normSq (ehInput S.ℓ S.m xx yy))
            * (2 * (mulNumWin (cm + rest) wMmax : ℝ) / 2 ^ cm))))
    ((1 / 2 : ℝ) * (1 / 8) ^ s - (s : ℝ) * dev ≤ ∑ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∏ i, P (J i))
      ∧ (0 < ∑ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∏ i, P (J i))
      ∧ (expectedShotsFull s (1 - P_deviant) (99 / 100)
          = ((s : ℝ) + 1) / ((1 - P_deviant) * (99 / 100)))
      ∧ (∀ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∀ K : Fin s → ℕ,
          (∀ i, EHGoodPair S.m S.ℓ S.d (J i : ℕ) (K i)) →
            ehMultiRecover S.m S.ℓ s (fun i => (J i : ℕ)) K = S.d)
      ∧ ((S.d + 1) + ((S.d + 1) * (S.d + 1) - S.N).sqrt = 2 * a + 1
          ∧ (S.d + 1) - ((S.d + 1) * (S.d + 1) - S.N).sqrt = 2 * b' + 1) := by
  intro P dev
  -- CONSTRUCT the ten bundles from the flat hypotheses.  Each is built independently; none needs
  -- another's proof.  Ten of the flat hypotheses are simply not used.
  exact ge2021_from_zero_end_to_end_bundled S wEmax wMmax cm rest restDim wY wX nX nY w numWin
    ginv y_inv_inv s a b' P_deviant hnw
    ⟨hwEmax, hwX, hwY, hnXeq, hnYeq, hwC⟩
    ⟨hcmpos, hwMmax, hbudget, hfitT⟩
    ⟨hdim, hstc, ht⟩
    ⟨hle⟩
    ⟨hgg, hyi⟩
    ⟨hw, hbits, hN2⟩
    ⟨hmass⟩
    ⟨hcm⟩
    ⟨hs, hregime⟩
    ⟨hab, hd, hNfac⟩

/-- **★★ THE NON-WEAKENING CHECK ITSELF.**  `Eq` forces Lean to unify the full 55-binder types of
    the derived-from-bundles theorem and the ORIGINAL flat capstone.  It elaborates only if they
    are the SAME `Prop` — same binders, same order, same explicitness, same conclusion — and `rfl`
    then closes it by definitional proof irrelevance.  A weakened restatement could not typecheck
    here.  This is the machine-checked statement that the refactor loses nothing. -/
theorem nonweakening_signature_identical :
    @ge2021_from_zero_end_to_end_of_bundled = @ge2021_from_zero_end_to_end := rfl

/-! ══════════════════════════════════════════════════════════════════════════════
    ## §6 — REUSE: the pre-existing side-condition record as a DERIVED VIEW.

    `EHMulConcreteCapstone.EHMulConcreteSideConditions` already carries TEN of these hypotheses —
    but it MIXES four categories (positivity + number theory + sizing + dimension), so it must not
    be reused wholesale under "no bundle may mix categories".  It is instead RECOVERED from the
    category-pure bundles, so its existing consumers (including the measured-unary sibling
    capstone `EHMeasuredUnaryMultiRun.ehMul_measuredUnary_from_zero_factors_end_to_end_FULL`,
    which carries the identical 37-hypothesis stack PLUS a redundant copy of this record) keep
    working unchanged while new work states the pure bundles.
-/

/-- The legacy mixed-category side-condition record, built from four category-pure bundles.
    Note it needs neither `EHDimBridge.hdim` nor `EHDimBridge.hstc` — only `ht`. -/
theorem mulConcreteSideConditions_ofBundles
    {S : EHWeldSetting} {wEmax wMmax cm rest nX nY ginv y_inv_inv : Nat} {wX wY : ℕ → ℕ}
    {restDim : Nat}
    (sched : EHWindowSchedule S wEmax nX nY wX wY)
    (size : EHCosetSizing S wEmax wMmax cm rest)
    (dimb : EHDimBridge S wEmax wMmax cm rest restDim)
    (minv : EHModularInverses S ginv y_inv_inv) :
    EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv :=
  { hwEmax := sched.hwEmax
    hwMmax := size.hwMmax
    hcm := size.hcmpos
    hgg := minv.hgg
    hyi := minv.hyi
    hbudget := size.hbudget
    hfit0 := size.hfit0
    hfitAll := size.hfitAll
    hfitT := size.hfitT
    ht := dimb.ht }

/-! ══════════════════════════════════════════════════════════════════════════════
    ## §7 — THE AXIOM GATES.  Every theorem in this module, including the non-weakening check.
-/

#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021CapstoneBundles.numWindows_pos
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021CapstoneBundles.weldSetting_pos_N
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021CapstoneBundles.EHCosetSizing.hb1
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021CapstoneBundles.EHCosetSizing.hwEM
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021CapstoneBundles.EHCosetSizing.hnw0
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021CapstoneBundles.EHCosetSizing.hbudget2
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021CapstoneBundles.EHCosetSizing.hfit0
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021CapstoneBundles.EHCosetSizing.hfitAll
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021CapstoneBundles.EHWindowSchedule.hA
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021CapstoneBundles.EHWindowSchedule.hB
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021CapstoneBundles.EHWindowSchedule.hnX
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021CapstoneBundles.ge2021_from_zero_end_to_end_bundled
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021CapstoneBundles.ge2021_bundled_massFloor
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021CapstoneBundles.ge2021_bundled_massPos
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021CapstoneBundles.ge2021_bundled_expectedShots
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021CapstoneBundles.ge2021_bundled_recovery
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021CapstoneBundles.ge2021_bundled_factoring
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021CapstoneBundles.ge2021_from_zero_end_to_end_of_bundled
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021CapstoneBundles.nonweakening_signature_identical
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021CapstoneBundles.mulConcreteSideConditions_ofBundles

end FormalRV.Audit.GidneyEkera2021.GE2021CapstoneBundles
