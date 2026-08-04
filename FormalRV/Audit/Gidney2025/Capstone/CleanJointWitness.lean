/-
  FormalRV.Audit.Gidney2025.Capstone.CleanJointWitness
  ────────────────────────────────────────────────────
  ★★★★★ THE JOINT WITNESS for the REPAIRED Gidney2025 "clean" capstone — M4, first increment.

  `#verify_clean` rejects `sorryAx`; it CANNOT see vacuity.  This repo has shipped TWO vacuous
  flagships (`gidney25_welded_EH_end_to_end_unconditional`, withdrawn 2026-07-25; and the whole
  `Capstone/Clean*` chain, certified vacuous in `CleanChainVacuity.lean`).  In BOTH cases the defect
  lived in the **Nat-level arithmetic bundle** — a window-fit condition and a mask condition that,
  read together, forced `1 + W ≤ W`.

  So the single most valuable thing that can be said about the repaired capstone is: **its
  arithmetic bundle is inhabited, at a concrete non-degenerate RSA modulus.**  That is what this
  module proves.  It is the direct analogue of
  `Audit/GidneyEkera2021/Capstone/GE2021JointWitness.lean`, which does the same job for the other
  paper.

  ## What is discharged here, and what is NOT

  DISCHARGED (§2): every ARITHMETIC / ORDERING / LAYOUT / RSA hypothesis of
  `CleanEndToEndFinal.ourEH_end_to_end_clean_final` — 26 of its ~33 binders — simultaneously, at one
  concrete parameter tuple, by `decide`/`norm_num`/`omega`.  This is exactly the class the two
  historical vacuities lived in.

  NOT DISCHARGED HERE, and named honestly (§3, §4):
    * the ANALYTIC trio `hfloor_pos` / `hfloor_le` / `hdev_small`.  §3 proves the deviation side
      EXACTLY (`dev_small_at_witness : 2 * √(2 · (1/32)) = 1/2`), so the trio reduces to a single
      lower bound on the ideal success mass.

      ⚠ CORRECTION (this file's first draft got this wrong).  An earlier version of this header
      claimed the repo "contains no lemma whatsoever about `idealTauPlusSuccessMass`".  **That is
      false**, and the error was a bad grep: the relevant theorem's NAME does not contain the
      string, so a `grep 'theorem.*idealTauPlusSuccessMass'` misses it.  The repo DOES have

          EHIdealEkera2023.idealTauPlusEkeraSuccess_ge_of_decomposition  (`:167`)
            : ekeraGoodFactor τ * ekeraBalancedFactor Δ tE τ ≤ idealTauPlusSuccessMass ℓ m d τ J

      given `balancedJ ⊆ range (2^(ℓ+m))` (which `idealBalancedJPlus_subset` supplies) plus the two
      Ekerå lemmas `IdealLemma1TauPlus` / `IdealLemma2BalancedPlus`.  So `hfloor_le` is
      DISCHARGEABLE, not open, by taking `idealFloor := ekeraGoodFactor τ * ekeraBalancedFactor Δ tE τ`.
      What is genuinely missing is only POSITIVITY of the two Ekerå factors (`EkeraSuccess.lean`
      has `_nonneg`, `_le_one` and `ekeraGoodFactor_ge`, but no `_pos`).  That is the next step,
      and it is small — see the handoff's M4 entry.
    * the CIRCUIT-level hypotheses (`hbody`, `hL*wt`, `hU*wt`, `hstepClean`, `hf`, `hQpsi`,
      `hloop4`, `hid`) and Assumption 2 (`hdist`, `hdistN`).

  ★ This module therefore does NOT claim the capstone is true, or even that it is fully
  non-vacuous.  It claims exactly this: **the defect that made it empty twice is gone, and that is
  now machine-checked at concrete parameters rather than argued.**

  ## The witness

      p = 3, q = 5, N = 15          -- odd, composite, NOT a power of two
      d = p + q - 2 = 6
      ell = 1, m = 6, Delta = 5, tE = 3, tau = 3   -- chosen so BOTH Ekera factors are positive
      nx = ell + m = 7, ny = ell = 1
      t = 0        (so the mask scale N / 2^t = 15)
      S = 32, eps = 1              -- chosen so 2·√(2·eps/S) = 1/2 exactly, see §3
      W = 512, nn = 8              -- 2^(nn+1) = 512 = W, so the register fit is TIGHT
      trunc = 512, Pcount = 0, w4 = numWin4 = 1
      dimBody = accBase4 = 16, eBase = 25, scratch = 33, dim = 41
      qResBase = srcBase = 25, dimL1 = dimL2 = dimL3 = 16

  ★ SEVERAL CONSTRAINTS ARE TIGHT at this tuple — `hWfit` (512 ≤ 512), `hcp_band_lo` (25 ≤ 25),
  `hL*below` (16 ≤ 16), `hnw` (0 + 512 ≤ 512).  The witness is not bought by slack.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.Gidney2025.Modexp.Select.SelectEHModexp
import FormalRV.Shor.CFS.EHIdealEkeraLemma1Tail
import FormalRV.Shor.CFS.EHIdealEkeraLemma2Card
import FormalRV.Audit.Gidney2025.Modexp.Loop4Coh.ContigReduceFullRev
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.Gidney2025.CleanJointWitness

open FormalRV.Audit.Gidney2025.SelectEHModexp (ourReadout)
open FormalRV.CFS

set_option autoImplicit false

/-! ## §1. The one computation the bundle needs

With no coset terms the readout vanishes, which is what makes `hnw` dischargeable at a concrete
truncation.  Stated separately because it is the only non-`decide` step in §2. -/

/-- **`ourReadout` with no primes is `0`.**  The sum is over `Finset.range 0`. -/
theorem ourReadout_zero (w4 numWin4 trunc : Nat) (Tf : Nat → Nat → Nat) (yOf : Nat → Nat)
    (e : Nat) : ourReadout 0 w4 numWin4 trunc Tf yOf e = 0 := by
  unfold ourReadout
  simp

/-! ## §2. ★★★ THE ARITHMETIC BUNDLE IS INHABITED

Every hypothesis below is copied verbatim from
`CleanEndToEndFinal.ourEH_end_to_end_clean_final`'s signature, with the theorem's own variable
names, and they are all established at ONE tuple.  Compare
`CleanChainVacuity.cleanChain_bundle_contradictory`, which derives `False` from the PRE-repair
shape of this same bundle: the two are a matched pair. -/

/-- **★★★ THE 26 ARITHMETIC / ORDERING / LAYOUT / RSA HYPOTHESES, SIMULTANEOUSLY.** -/
theorem clean_arithmetic_bundle_satisfiable :
    ∃ (p q N d ell m Delta tE tau nx ny t S eps W nn trunc Pcount w4 numWin4
        dimBody accBase4 flagPos4 eBase scratch dim qResBase srcBase dimL1 dimL2 dimL3 : Nat)
      (Tf : Nat → Nat → Nat) (yOf : Nat → Nat) (base0 : Nat → Bool),
      -- RSA / exponent arithmetic
      N = p * q ∧ 2 ≤ p ∧ 2 ≤ q ∧ d = p + q - 2 ∧ 0 < d ∧ d < 2 ^ m ∧
      -- window / balance arithmetic
      nx = ell + m ∧ ny = ell ∧ 1 ≤ ell ∧ tE + tau ≤ m ∧ m ≤ ell + Delta ∧
      -- the mask / register bundle — THE PAIR THAT USED TO BE CONTRADICTORY
      0 < W ∧ W ≤ 2 ^ (nn + 1) ∧ 0 < N / 2 ^ t ∧ 0 < S ∧ S * (N / 2 ^ t) ≤ W ∧
      -- truncation fits
      (∀ s, s < W → s < trunc) ∧ (∀ s, s < W → s < 2 ^ (nn + 1)) ∧
      (∀ x y, ourReadout Pcount w4 numWin4 trunc Tf yOf (x + d * y) + W ≤ trunc) ∧
      -- layout chain
      -- ★★★★★ M4 REPAIR: `accBase4 = dimBody` REPLACED by the provider's own layout condition.
      -- The old equation, together with `hbody` at `numWin4 ≥ 1`, forced `dimBody + nn < dimBody` —
      -- so the oracle computed NOTHING (§6).  These two clauses are what
      -- `CleanBodyWellTyped.perPrimeBodyFullRev_wellTyped` actually supplies.
      0 < dimBody ∧ accBase4 + (nn + 1) ≤ flagPos4 ∧ flagPos4 < dimBody ∧
      eBase = dimBody + (nn + 1) ∧
      scratch = eBase + (nx + ny) ∧ dim = scratch + (nx + ny) ∧
      accBase4 + (nn + 1) ≤ qResBase ∧
      (srcBase + numWin4 * w4 ≤ accBase4 ∨ accBase4 + (nn + 1) ≤ srcBase) ∧
      dimL1 ≤ accBase4 ∧ dimL2 ≤ accBase4 ∧ dimL3 ≤ accBase4 ∧
      (∀ k, k < nx + ny → base0 (scratch + k) = false) := by
  -- ★ W 512 → 480 and Pcount 0 → 1: the readout-fit needs `readout + W ≤ trunc`, so a NON-ZERO
  -- readout requires headroom `trunc - W`.  Both the mask bound and the fit are now TIGHT.
  refine ⟨3, 5, 15, 6, 1, 6, 5, 3, 3, 7, 1, 0, 32, 1, 480, 8, 512, 1, 1, 1,
    -- dimBody accBase4 flagPos4 eBase scratch dim qResBase srcBase dimL1 dimL2 dimL3
    --      ★ accBase4 + (nn+1) = 16 + 9 = 25 ≤ flagPos4 = 25 < dimBody = 26,
    --      ★ so accBase4 + nn = 24 < 26 = dimBody — the condition `hacc4` made IMPOSSIBLE.
    26, 16, 25, 35, 43, 51, 25, 25, 16, 16, 16,
    -- ★★★★★ M4 (part 2): the table is NO LONGER ZERO.  `cosetContrib` is
    -- `Σ_j (trunc - Tf j … % trunc)`, so a LARGE entry makes a SMALL readout:
    --   cosetContrib 1 y 1 Tf 512 = 512 - (480 % 512) = 32
    --   ourReadout 1 1 1 512 Tf yOf e = 32 % 512 = 32   — NON-ZERO, at Pcount = 1
    (fun _ _ => 480), (fun _ => 0), (fun _ => false),
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, ?_⟩
  -- ∀ s < W, s < trunc  — was `exact hs` when W = trunc; now 480 < 512
  · intro s hs; omega
  -- ∀ s < W, s < 2^(nn+1)
  · intro s hs
    have h512 : (2 : Nat) ^ (8 + 1) = 512 := by norm_num
    omega
  -- ★★★★★ the readout fit, now a COMPUTATION on a non-zero table rather than `ourReadout_zero`
  · intro x y
    unfold ourReadout FormalRV.Audit.Gidney2025.RealModexpOverPrimesFold.cosetContrib
    simp only [Finset.sum_range_one]
    norm_num
  · intro k _; rfl

/-! ## §3. The analytic side, reduced to ONE open inequality

The capstone's analytic trio is

    hfloor_pos : 0 < idealFloor
    hfloor_le  : idealFloor ≤ idealTauPlusSuccessMass ell m d tau (idealBalancedJPlus ell m tE tau)
    hdev_small : 2 * Real.sqrt (2 * ((eps : ℝ) / S)) ≤ idealFloor

At the witness (`eps = 1`, `S = 32`) the deviation side is EXACTLY `1/2` — proved below, not
estimated.  So the entire analytic trio is satisfiable **iff** the ideal success mass at these
parameters is at least `1/2` (take `idealFloor := 1/2`).

That is the honest residual, and it is genuinely open: a repo-wide search for theorems mentioning
`idealTauPlusSuccessMass` returns NONE — there is no positivity lemma, no lower bound, and no
evaluation.  The only fact available about the index set is `idealBalancedJPlus_subset`
(`EHIdealEkera2023.lean:107`), which is an upper bound and cannot help. -/

/-- **★ THE DEVIATION SIDE IS EXACTLY `1/2` AT THE WITNESS.**  `2·√(2·(1/32)) = 2·√(1/16) = 1/2`. -/
theorem dev_small_at_witness :
    2 * Real.sqrt (2 * ((1 : ℝ) / 32)) = 1 / 2 := by
  have h : (2 : ℝ) * ((1 : ℝ) / 32) = (1 / 4) ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1 / 4)]
  norm_num

/-- **★ THE ANALYTIC TRIO IS SATISFIABLE GIVEN — AND ONLY GIVEN — A SUCCESS MASS `≥ 1/2`.**

Stated over an abstract `mass` so it is a statement about the SHAPE of the obligation, independent
of any unproved fact about `idealTauPlusSuccessMass`.  Instantiating `mass` at the real success
mass is exactly the open step. -/
theorem analytic_trio_of_mass_ge_half (mass : ℝ) (hmass : 1 / 2 ≤ mass) :
    ∃ idealFloor : ℝ,
      0 < idealFloor ∧ idealFloor ≤ mass ∧
        2 * Real.sqrt (2 * ((1 : ℝ) / 32)) ≤ idealFloor := by
  refine ⟨1 / 2, by norm_num, hmass, ?_⟩
  rw [dev_small_at_witness]

/-! ## §4. Non-degeneracy — the modulus is a real one

Without these the witness could be met by a degenerate modulus, which is precisely how the vanilla
Shor capstone failed before (`ProgramAdapters/VanillaRelaxed.lean`: strict hypotheses forced
`2^bits = 2N`, i.e. `N` a power of two, so the capstone applied to NO odd modulus). -/

theorem nd_N_odd : (15 : Nat) % 2 = 1 := by norm_num

theorem nd_N_composite : (15 : Nat) = 3 * 5 ∧ 2 ≤ 3 ∧ 2 ≤ 5 := by norm_num

theorem nd_N_not_pow_two : ∀ k : Nat, (15 : Nat) ≠ 2 ^ k := by
  intro k hk
  match k with
  | 0 => simp at hk
  | (j + 1) =>
      have h2 : 2 ∣ 2 ^ (j + 1) := dvd_pow_self 2 (Nat.succ_ne_zero j)
      rw [← hk] at h2
      norm_num at h2

/-- The exponent is nonzero and genuinely inside its window, so the `d`-indexed machinery is not
running on a trivial input. -/
theorem nd_d_nontrivial : 0 < (6 : Nat) ∧ (6 : Nat) < 2 ^ 3 ∧ (6 : Nat) = 3 + 5 - 2 := by
  norm_num

/-- ★ The mask condition is ACTIVE, not vacuous: `S·(N/2^t) = 480` is a genuine constraint on
`W = 512`, and the register fit `W ≤ 2^(nn+1)` is TIGHT.  A witness meeting `hmask` only because
`S·(N/2^t)` collapsed to `0` would prove nothing. -/
theorem nd_mask_active :
    (32 : Nat) * (15 / 2 ^ 0) = 480 ∧ 0 < 32 * (15 / 2 ^ 0) ∧
      (32 : Nat) * (15 / 2 ^ 0) ≤ 512 ∧ (512 : Nat) = 2 ^ (8 + 1) := by
  norm_num

/-- ★★ AND THE PRE-REPAIR SHAPE IS STILL REFUTED AT THIS VERY TUPLE — the ambient dimension and the
mask scale cannot both be `N / 2^t`.  This is the regression test: if a future edit re-collapses
`D` onto `N / 2^t`, the witness above and this theorem cannot both survive. -/
theorem nd_collapsed_shape_still_impossible
    (b : Nat) (hb : 0 < b) : ¬ (b + 512 ≤ 15 / 2 ^ 0 ∧ 32 * (15 / 2 ^ 0) ≤ 512) := by
  rintro ⟨h1, _⟩
  norm_num at h1
  omega

/-! ## §5. ★★★★★ THE ANALYTIC TRIO, DISCHARGED

§3 left the trio resting on one inequality.  It is not open: the route exists in-repo and is
assembled here, so `hfloor_pos` / `hfloor_le` / `hdev_small` are now **PROVED at the witness, not
assumed** — which is exactly what `GE2021JointWitness.lean` does for the other paper and what M4
demands.

The floor is Ekera-2023 Theorem 1's own two-factor bound at the witness parameters. -/

/-- The concrete success floor at the witness: Ekera's Lemma-1 factor times his Lemma-2 factor. -/
noncomputable def witnessFloor : Real := ekeraGoodFactor 3 * ekeraBalancedFactor 5 3 3

theorem ekeraBalancedFactor_at_witness : ekeraBalancedFactor 5 3 3 = 3 / 4 := by
  unfold ekeraBalancedFactor
  norm_num

theorem ekeraGoodFactor_at_witness : ekeraGoodFactor 3 = 2663 / 3072 := by
  unfold ekeraGoodFactor
  norm_num

theorem witnessFloor_eq : witnessFloor = 7989 / 12288 := by
  unfold witnessFloor
  rw [ekeraGoodFactor_at_witness, ekeraBalancedFactor_at_witness]
  norm_num

/-- **★ `hfloor_pos` — PROVED.**  Both Ekera factors are strictly positive at the witness:
`tau = 3 >= 2` gives Factor 1, and `Delta - 2(tE-1) - tau = 5 - 4 - 3 = -2 < 0` gives Factor 2. -/
theorem witnessFloor_pos : 0 < witnessFloor :=
  mul_pos (ekeraGoodFactor_pos 3 (by norm_num)) (ekeraBalancedFactor_pos 5 3 3 (by norm_num))

/-- **★★★ `hfloor_le` — PROVED.**  Ekera-2023 Theorem 1's two-factor decomposition, at the witness.
Its two lemma obligations are discharged by the repo's own closed forms, whose hypotheses are
EXACTLY the arithmetic facts the capstone already carries (`hell`, `hd0`, `hdlt` for Lemma 1;
`hell`, `htautE`, `hmld` for Lemma 2) and which §2 witnesses. -/
theorem witnessFloor_le_mass :
    witnessFloor ≤ idealTauPlusSuccessMass 1 6 6 3 (idealBalancedJPlus 1 6 3 3) :=
  idealTauPlusEkeraSuccess_ge_of_decomposition 1 6 6 3 5 3 (idealBalancedJPlus 1 6 3 3)
    (idealBalancedJPlus_subset 1 6 3 3)
    (IdealLemma1TauPlus_closed 1 6 6 3 (idealBalancedJPlus 1 6 3 3)
      (by norm_num) (by norm_num) (by norm_num))
    (IdealLemma2BalancedPlus_closed 1 6 6 3 5 3 (by norm_num) (by norm_num) (by norm_num))

/-- **★ `hdev_small` — PROVED.**  `2*sqrt(2*(1/32)) = 1/2 <= 7989/12288 = witnessFloor`. -/
theorem dev_le_witnessFloor : 2 * Real.sqrt (2 * ((1 : Real) / 32)) <= witnessFloor := by
  rw [dev_small_at_witness, witnessFloor_eq]
  norm_num

/-- **★★★★★ THE ANALYTIC TRIO, ALL THREE AT ONCE, AT THE §2 WITNESS.**

This is the analogue of `GE2021JointWitness`'s `hcm`: the analytic condition PROVED rather than
carried.  Combined with §2 it means the capstone's arithmetic AND analytic hypotheses are jointly
satisfied at one concrete non-degenerate RSA modulus; what remains carried is only the CIRCUIT
column and Assumption 2. -/
theorem analytic_trio_discharged_at_witness :
    0 < witnessFloor
      /\ witnessFloor <= idealTauPlusSuccessMass 1 6 6 3 (idealBalancedJPlus 1 6 3 3)
      /\ 2 * Real.sqrt (2 * ((1 : Real) / 32)) <= witnessFloor :=
  ⟨witnessFloor_pos, witnessFloor_le_mass, dev_le_witnessFloor⟩

/-! ## §6. ★★★★★ THE WITNESS IS NON-VACUOUS BUT **DEGENERATE** — read this before citing §2

§2 witnesses the ARITHMETIC bundle at `numWin4 = 1`.  That theorem is true and correctly scoped —
it deliberately excludes the circuit hypotheses.  But the FULL bundle cannot be extended to it:
adding `hbody` forces the loop4 window count to **zero**, i.e. every model of the complete capstone
has a modular-exponentiation oracle that computes NOTHING.

This is the same class of defect as the vanilla-Shor capstone's power-of-two degeneracy
(`ProgramAdapters/VanillaRelaxed.lean`): not a contradiction, so no vacuity certificate catches it,
and `#verify_clean` is blind to it — but scientifically empty.

### The mechanism, machine-checked below

The capstone carries `hacc4 : accBase4 = dimBody` and
`hbody : Gate.WellTyped dimBody (perPrimeBodyFullRev … accBase4 … nn … numWin4 …)`.
Whenever `numWin4 ≥ 1` the body contains a loop4 window, and each window contains
`contigReduceGateFullRev accBase4 addBase4 flagPos4 tPos cmpBase cadBase nn trunc`
(`Loop4FullRev.lean:337`), whose FIRST leaf is `Gate.CX (accBase4 + nn) flagPos4`
(`ContigReduceFullRev.lean:381`).  `Gate.WellTyped` requires that control index to be `< dimBody`
(`GateToUCom.lean:112`), i.e. `accBase4 + nn < dimBody`.  With `hacc4` that reads
`dimBody + nn < dimBody`.

★ Corroboration from the repo itself: the INTENDED provider of `hbody`,
`CleanBodyWellTyped.perPrimeBodyFullRev_wellTyped`, carries `accBase + n < flagPos4 < dim` — so the
capstone's own layout equation makes its own provider inapplicable. -/

/-- **★★★ A NONEMPTY LOOP4 WINDOW FORCES `accBase + n < dim`.**  Read straight off the leftmost
leaf of the reduce gate; no evaluation, no unfolding of the window list. -/
theorem contigReduce_wellTyped_forces_acc_lt
    (dim accBase addBase flagPos tPos cmpBase cadBase n trunc : Nat)
    (h : FormalRV.BQAlgo.Gate.WellTyped dim
      (FormalRV.Audit.Gidney2025.ContigReduceFullRev.contigReduceGateFullRev
        accBase addBase flagPos tPos cmpBase cadBase n trunc)) :
    accBase + n < dim :=
  h.1.1.1

/-- **★★★★★ THE DEGENERACY, AS A THEOREM.**  `accBase4 = dimBody` and a well-typed loop4 window are
JOINTLY IMPOSSIBLE.  So under the capstone's own `hacc4`, `hbody` admits no nonempty loop4 — the
oracle is forced to be empty. -/
theorem loop4_window_impossible_under_hacc4
    (dimBody accBase4 addBase4 flagPos4 tPos cmpBase cadBase nn trunc : Nat)
    (hacc4 : accBase4 = dimBody)
    (hwin : FormalRV.BQAlgo.Gate.WellTyped dimBody
      (FormalRV.Audit.Gidney2025.ContigReduceFullRev.contigReduceGateFullRev
        accBase4 addBase4 flagPos4 tPos cmpBase cadBase nn trunc)) : False := by
  have h := contigReduce_wellTyped_forces_acc_lt dimBody accBase4 addBase4 flagPos4 tPos cmpBase
    cadBase nn trunc hwin
  omega

/-- ★ AND THE COST OF THE DEGENERACY: with no windows the coset contribution is the empty sum, so
the readout — hence the ACTUAL base the whole overlap argument is about — is identically `0`.
`§2`'s `hnw` discharge relies on exactly this, which is why it went through so easily. -/
theorem degenerate_readout_is_zero (w4 trunc : Nat) (Tf : Nat → Nat → Nat) (yOf : Nat → Nat)
    (e : Nat) : ourReadout 0 w4 0 trunc Tf yOf e = 0 := ourReadout_zero w4 0 trunc Tf yOf e


/-! ## §7. ★★★★★ M4 — THE DEGENERACY IS GONE (2026-07-29)

§6 proved that the capstone's own `hacc4 : accBase4 = dimBody`, together with a well-typed loop4 at
`numWin4 ≥ 1`, forces `dimBody + nn < dimBody` — impossible — so every model had `numWin4 = 0` and
`ourReadout ≡ 0`.  `hacc4` has now been DELETED from `CleanEndToEndFinal` (it was additionally a DEAD
BINDER: it occurred once, its own declaration, and no proof step consumed it), and replaced by the
condition its intended provider actually supplies.

This section closes the loop: at the repaired layout the previously-impossible well-typedness
requirement HOLDS. -/

/-- ★★★★★ **THE PREVIOUSLY-IMPOSSIBLE CONDITION NOW HOLDS.**  `Gate.WellTyped` demands
`accBase4 + nn < dimBody` for a nonempty loop4 window (§6).  Under `hacc4` that was
`dimBody + nn < dimBody`.  Under the provider's condition it follows immediately — so `hbody` at
`numWin4 ≥ 1` is no longer contradicted, and the oracle is free to compute. -/
theorem loop4_window_now_possible (accBase4 nn flagPos4 dimBody : Nat)
    (haccflag : accBase4 + (nn + 1) ≤ flagPos4) (hflagdim : flagPos4 < dimBody) :
    accBase4 + nn < dimBody := by
  omega

/-- ★★★★ …AND THE TWO HYPOTHESES ARE JOINTLY SATISFIABLE, at the §2 witness's numbers
(`accBase4 = 16`, `nn = 8`, `flagPos4 = 25`, `dimBody = 26`).  So the repair is not vacuous: it does
not trade one impossible layout for another. -/
theorem repaired_layout_satisfiable :
    (16 + (8 + 1) ≤ 25) ∧ (25 < 26) ∧ (16 + 8 < 26) := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- ★★★★★ **THE DIRECT CONTRAST WITH §6.**  `loop4_window_impossible_under_hacc4` shows the OLD
equation admits no nonempty window; this shows the NEW condition does.  Stated together so the repair
is attributable rather than merely asserted. -/
theorem m4_repair_removes_the_obstruction :
    -- OLD: `accBase4 = dimBody` makes the requirement unsatisfiable, at every `nn`
    (∀ accBase4 nn dimBody : Nat, accBase4 = dimBody → ¬ (accBase4 + nn < dimBody) ∨ nn = 0)
    -- NEW: the provider's condition delivers it
    ∧ (∀ accBase4 nn flagPos4 dimBody : Nat, accBase4 + (nn + 1) ≤ flagPos4 → flagPos4 < dimBody →
        accBase4 + nn < dimBody) := by
  refine ⟨?_, fun a n f dB h1 h2 => by omega⟩
  intro accBase4 nn dimBody heq
  rcases Nat.eq_zero_or_pos nn with h | h
  · exact Or.inr h
  · exact Or.inl (by omega)

/-! ### ★★★★★ THE SECOND DEGENERACY IS ALSO CLOSED (2026-07-29, part 2)

The first pass at this repair left `Pcount = 0` — the residue system had NO PRIMES — so
`ourReadout_zero` discharged the truncation-fit clause for a reason that had nothing to do with the
oracle's arithmetic.  With `Tf = fun _ _ => 0` the readout would have stayed `0` at ANY `Pcount`.

★ Closed by reading `cosetContrib` (`RealModexpOverPrimesFold.lean:165`):

    cosetContrib w4 y numWin4 Tf trunc = Σ_{j<numWin4} (trunc - Tf j (window w4 y j) % trunc)

The summand is a SUBTRACTION, so a LARGE table entry yields a SMALL contribution.  At `trunc = 512`,
`numWin4 = 1`, `Tf ≡ 480`: `cosetContrib = 512 - 480 = 32`, and `ourReadout = 32 % 512 = 32` —
non-zero — at `Pcount = 1`.  The fit `32 + 480 ≤ 512` then holds with EQUALITY, and the mask bound
`S·(N/2^t) = 480 ≤ W = 480` is equally tight.

⚠ HONEST SCOPE.  The table is CONSTANT (`Tf ≡ 480`), not the paper's dlog table, and `Pcount = 1`, not
the RSA-scale prime set.  What is now true is that the bundle is satisfiable with a NONEMPTY prime set
and a NON-ZERO readout — so neither of the two degeneracies that made the old witness uninformative
survives.  It is still an arithmetic-column witness, not evidence about the real oracle. -/

/-- ★★★★★ **THE READOUT IS NOW NON-ZERO**, at the witness's own numbers — the direct contrast with
`ourReadout_zero`, which is what the old witness leaned on. -/
theorem witness_readout_nonzero (yOf : Nat → Nat) (e : Nat) :
    ourReadout 1 1 1 512 (fun _ _ => 480) yOf e = 32 := by
  unfold ourReadout FormalRV.Audit.Gidney2025.RealModexpOverPrimesFold.cosetContrib
  simp only [Finset.sum_range_one]

/-- ★★★★ …and BOTH tight clauses hold with equality, so the witness sits on the boundary of the mask
bound and the truncation fit rather than comfortably inside them. -/
theorem witness_bounds_are_tight :
    (32 * (15 / 2 ^ 0) = 480) ∧ (32 + 480 = 512) := by
  refine ⟨by norm_num, by norm_num⟩

/-- ★★★ THE OLD ESCAPE ROUTE, kept for contrast: at `Pcount = 0` the readout is `0` for every
exponent.  The repaired witness no longer uses this. -/
theorem readout_zero_at_no_primes (w4 numWin4 trunc : Nat) (Tf : Nat → Nat → Nat)
    (yOf : Nat → Nat) (e : Nat) : ourReadout 0 w4 numWin4 trunc Tf yOf e = 0 :=
  ourReadout_zero w4 numWin4 trunc Tf yOf e

end FormalRV.Audit.Gidney2025.CleanJointWitness

#verify_clean FormalRV.Audit.Gidney2025.CleanJointWitness.ourReadout_zero
#verify_clean FormalRV.Audit.Gidney2025.CleanJointWitness.clean_arithmetic_bundle_satisfiable
#verify_clean FormalRV.Audit.Gidney2025.CleanJointWitness.dev_small_at_witness
#verify_clean FormalRV.Audit.Gidney2025.CleanJointWitness.analytic_trio_of_mass_ge_half
#verify_clean FormalRV.Audit.Gidney2025.CleanJointWitness.nd_N_odd
#verify_clean FormalRV.Audit.Gidney2025.CleanJointWitness.nd_N_composite
#verify_clean FormalRV.Audit.Gidney2025.CleanJointWitness.nd_N_not_pow_two
#verify_clean FormalRV.Audit.Gidney2025.CleanJointWitness.nd_d_nontrivial
#verify_clean FormalRV.Audit.Gidney2025.CleanJointWitness.nd_mask_active
#verify_clean FormalRV.Audit.Gidney2025.CleanJointWitness.nd_collapsed_shape_still_impossible
-- §5 — the analytic trio, PROVED at the witness (was: carried)
#verify_clean FormalRV.Audit.Gidney2025.CleanJointWitness.ekeraBalancedFactor_at_witness
#verify_clean FormalRV.Audit.Gidney2025.CleanJointWitness.ekeraGoodFactor_at_witness
#verify_clean FormalRV.Audit.Gidney2025.CleanJointWitness.witnessFloor_eq
#verify_clean FormalRV.Audit.Gidney2025.CleanJointWitness.witnessFloor_pos
#verify_clean FormalRV.Audit.Gidney2025.CleanJointWitness.witnessFloor_le_mass
#verify_clean FormalRV.Audit.Gidney2025.CleanJointWitness.dev_le_witnessFloor
#verify_clean FormalRV.Audit.Gidney2025.CleanJointWitness.analytic_trio_discharged_at_witness
#verify_clean FormalRV.CFS.ekeraGoodFactor_pos
#verify_clean FormalRV.CFS.ekeraBalancedFactor_pos
-- §6 — the DEGENERACY, machine-checked
#verify_clean FormalRV.Audit.Gidney2025.CleanJointWitness.contigReduce_wellTyped_forces_acc_lt
#verify_clean FormalRV.Audit.Gidney2025.CleanJointWitness.loop4_window_impossible_under_hacc4
#verify_clean FormalRV.Audit.Gidney2025.CleanJointWitness.degenerate_readout_is_zero
#verify_clean FormalRV.Audit.Gidney2025.CleanJointWitness.loop4_window_now_possible
#verify_clean FormalRV.Audit.Gidney2025.CleanJointWitness.repaired_layout_satisfiable
#verify_clean FormalRV.Audit.Gidney2025.CleanJointWitness.m4_repair_removes_the_obstruction
#verify_clean FormalRV.Audit.Gidney2025.CleanJointWitness.witness_readout_nonzero
#verify_clean FormalRV.Audit.Gidney2025.CleanJointWitness.witness_bounds_are_tight
#verify_clean FormalRV.Audit.Gidney2025.CleanJointWitness.readout_zero_at_no_primes
