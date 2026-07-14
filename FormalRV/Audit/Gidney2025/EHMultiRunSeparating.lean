/-
  FormalRV.Audit.Gidney2025.EHMultiRunSeparating
  ════════════════════════════════════════════════════════════════════════════
  THE CORRECT (MULTI-RUN) Ekerå–Håstad recovery uniqueness — Ekerå Lemma 2 proper.

  The single-run predicate `EHRecovery.EHSeparating m ℓ j` is VACUOUS at GE2021's parameters: by
  Dirichlet, for `ℓ ≤ m − 1` (GE2021 uses `ℓ = m − 20`) some short `δ` has `|{δj}_{2^{ℓ+m}}| ≤ 2^ℓ ≤
  2^{m-1}` for EVERY `j`, so NO `j` is separating (see the scope caveats in `EHRecovery.lean` /
  `EHSeparatingFraction.lean`).  Ekerå–Håstad recover `d` from `s` good pairs JOINTLY (1702.00249
  §"Computing d from a set of s good pairs", the `s+1`-dimensional lattice `L`, Def.).  This file
  builds the correct object: the s-RUN separating predicate, and proves that s-separating tuples admit
  a UNIQUE short candidate `d` — total recovery — with NO idealized `fun _ => d`.

  PAPER (READ): `Library/1702.00249/source/iacr-arxiv.tex`.  A lattice vector `u ∈ L` has last
  coordinate `a` and `i`-th coordinate `≡ a·j_i (mod 2^{ℓ+m})` (l.722–725); a SHORT vector (all
  `|u_i| < 2^{m-3}`, `lemma:lattice` l.745) is exactly a nonzero `δ = a` colliding on all runs
  (`|{δ·j_i}_{2^{ℓ+m}}|` small ∀ i).  Two good candidates `d ≠ d'` differ by such a short vector
  (`δ = d'−d`), so "no short vector" ⟺ unique recovery.  Lemma 2's count (l.750–769): the fraction of
  good s-tuples with a short vector is `≤ 2^{1+(m-2)(s+1)}/2^{s(ℓ+m-1)} = 2^{m-1-sℓ-s} ≤ 2^{-s-1}`
  when `m ≤ s·ℓ` — POSITIVE separating fraction (non-vacuous) exactly in the `ℓ ≈ m/s` regime
  (Theorem l.805, `ℓ` close to `m/s`).

  ───────────────────────────────────────────────────────────────────────────
  WHAT IS PROVEN HERE (kernel-clean):
    • `EHJointCollision` / `EHMultiSeparating` — the s-run collision / separating predicates.
    • `eh_joint_nonseparating_iff_witness` — the s-dim bad-set characterization.
    • `eh_multirun_recovery_unique` (★) — s-separating + `d, z'` both good on ALL `s` runs ⟹ `z' = d`
      (the non-vacuous analog of `eh_recovery_unique`; per-run `cresid_sub_le`, jointly a collision).
    • `ehMultiRecover` + `ehMultiRecover_eq_d` (★) — the genuine recovery FUNCTION of the `s` pairs
      `(J,K)` that PROVABLY equals `d` on s-separating tuples (no idealized constant).
    • `EHMultiSeparatingFractionBound` + `ehMultiRecover_total_on_sep` — the NAMED Ekerå-Lemma-2
      fraction obligation (positive `c`, non-vacuous for `m < s·ℓ`) + total recovery on the retained
      s-separating good tuples.

  ★ HONEST SCOPE.  The recovery UNIQUENESS (`eh_multirun_recovery_unique`) is fully PROVEN — it is the
  correct fix for the single-run vacuity.  The separating FRACTION is a NAMED obligation
  (`EHMultiSeparatingFractionBound`, explicit positive `c`, carrying `m < s·ℓ`): the paper's Lemma 2
  count is the κ-sum-over-lattices argument (l.750–769) whose full formalization (the lattice family,
  the 2-adic-valuation case split) is substantial combinatorics recorded here as an obligation, NOT a
  `sorry`.  Unlike the single-run `EHSeparatingFractionBound` (forced `c ≤ 0`), this obligation is
  SATISFIABLE with `c > 0` in-regime — that is the whole point.

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Audit.Gidney2025.EHRecovery
import FormalRV.Audit.Gidney2025.EkeraCombinatorics
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.Gidney2025.EHMultiRunSeparating

open scoped Classical
open FormalRV.Audit.Gidney2025.EkeraHastad (cresid EHGoodPair)
open FormalRV.Audit.Gidney2025.EHRecovery (cresid_sub_le)
open FormalRV.Audit.Gidney2025.EkeraCombinatorics (count_good_pairs_lower_bound_general)

/-! ## §1. The s-run collision / separating predicates. -/

/-- **Joint collision.**  A short `δ` collides on ALL `s` runs: `|{δ·J i}_{2^{ℓ+m}}| ≤ 2^{m-1}` for
    every `i` (the last coordinate `δ` of a short lattice vector — 1702.00249 l.722–725/745). -/
def EHJointCollision (m ℓ s : ℕ) (J : Fin s → ℕ) (δ : ℤ) : Prop :=
  ∀ i : Fin s, |cresid (δ * (J i : ℤ)) (2 ^ (ℓ + m))| ≤ 2 ^ (m - 1)

/-- **s-separating tuple.**  The tuple `J` of first registers is s-separating when NO short nonzero
    `δ` (`0 < |δ| < 2^m`) is a joint collision — i.e. the lattice `L` has no short vector, so the good
    candidate `d` is unique.  For `s ≥ 2` with `m < s·ℓ` this holds for a positive fraction of good
    tuples (Ekerå Lemma 2), UNLIKE the vacuous single-run `EHRecovery.EHSeparating`. -/
def EHMultiSeparating (m ℓ s : ℕ) (J : Fin s → ℕ) : Prop :=
  ∀ δ : ℤ, δ ≠ 0 → |δ| < 2 ^ m → ¬ EHJointCollision m ℓ s J δ

/-! ## §2. The s-dimensional bad-set characterization. -/

/-- **★ NON-s-SEPARATING ⟺ a short joint-collision witness.**  The s-run analog of
    `EHSeparatingFraction.eh_nonseparating_iff_witness`: `J` fails to be s-separating iff SOME short
    nonzero `δ` collides on ALL `s` runs.  Pure logic; exposes the bad tuples as a union over short
    `δ` of `s`-fold products of balanced-window sets (the shape the Lemma-2 count consumes). -/
theorem eh_joint_nonseparating_iff_witness (m ℓ s : ℕ) (J : Fin s → ℕ) :
    ¬ EHMultiSeparating m ℓ s J ↔
      ∃ δ : ℤ, δ ≠ 0 ∧ |δ| < 2 ^ m ∧
        ∀ i : Fin s, |cresid (δ * (J i : ℤ)) (2 ^ (ℓ + m))| ≤ 2 ^ (m - 1) := by
  constructor
  · intro h
    unfold EHMultiSeparating at h
    push_neg at h
    exact h
  · rintro ⟨δ, h0, hlt, hall⟩ hsep
    exact hsep δ h0 hlt hall

/-! ## §3. The multi-run recovery uniqueness (★ the non-vacuous fix) + recovery function. -/

/-- **★★ MULTI-RUN RECOVERY UNIQUENESS — Ekerå Lemma 2's determination half.**  If the tuple `J` is
    s-separating, `d` and `z'` are both `< 2^m` and both form good pairs `(J i, K i)` on EVERY run,
    then `z' = d`.  Proof: `δ = z'−d` has `0 < |δ| < 2^m`, and on each run the two good residues
    differ by `{δ·J i}` with `|{δ·J i}| ≤ 2^{m-1}` (`cresid_sub_le`, no wrap since
    `4·2^{m-2} = 2^m < 2^{ℓ+m}`), so `δ` is a JOINT collision — contradicting s-separating.  The
    non-vacuous analog of `EHRecovery.eh_recovery_unique`: for `m < s·ℓ`, s-separating tuples exist. -/
theorem eh_multirun_recovery_unique (m ℓ s d z' : ℕ) (J K : Fin s → ℕ)
    (hℓ : 1 ≤ ℓ) (hm : 2 ≤ m) (hd : d < 2 ^ m) (hz' : z' < 2 ^ m)
    (hsep : EHMultiSeparating m ℓ s J)
    (hdgood : ∀ i, EHGoodPair m ℓ d (J i) (K i))
    (hz'good : ∀ i, EHGoodPair m ℓ z' (J i) (K i)) :
    z' = d := by
  by_contra hne
  have hzZ : (z' : ℤ) < 2 ^ m := by exact_mod_cast hz'
  have hdZ : (d : ℤ) < 2 ^ m := by exact_mod_cast hd
  have hδne : ((z' : ℤ) - d) ≠ 0 := by intro h; exact hne (by omega)
  have hδlt : |(z' : ℤ) - d| < 2 ^ m := by rw [abs_lt]; omega
  have hnw : 4 * (2 : ℤ) ^ (m - 2) < (2 : ℤ) ^ (ℓ + m) := by
    have h1 : (4 : ℤ) * 2 ^ (m - 2) = 2 ^ m := by
      rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
    rw [h1]; exact pow_lt_pow_right₀ (by norm_num) (by omega)
  have h2 : (2 : ℤ) * 2 ^ (m - 2) = 2 ^ (m - 1) := by
    have he : m - 1 = (m - 2) + 1 := by omega
    rw [he, pow_succ]; ring
  have hcoll : EHJointCollision m ℓ s J ((z' : ℤ) - d) := by
    intro i
    have hAB : ((z' : ℤ) - d) * (J i : ℤ)
        = ((z' : ℤ) * (J i) + 2 ^ m * (K i)) - ((d : ℤ) * (J i) + 2 ^ m * (K i)) := by ring
    rw [hAB]
    have hsub := cresid_sub_le ((z' : ℤ) * (J i) + 2 ^ m * (K i)) ((d : ℤ) * (J i) + 2 ^ m * (K i))
      (2 ^ (ℓ + m)) (2 ^ (m - 2)) (by positivity) (hz'good i) (hdgood i) hnw
    rwa [h2] at hsub
  exact hsep ((z' : ℤ) - d) hδne hδlt hcoll

/-- **The multi-run recovery FUNCTION.**  From the `s` measured good pairs `(J,K)`, return the
    (unique, when `J` is s-separating) short candidate `z < 2^m` that is good on all runs — a genuine
    function of the `s` measurements, not the constant `fun _ => d`. -/
noncomputable def ehMultiRecover (m ℓ s : ℕ) (J K : Fin s → ℕ) : ℕ :=
  if h : ∃ z, z < 2 ^ m ∧ ∀ i, EHGoodPair m ℓ z (J i) (K i) then h.choose else 0

/-- **★★ THE MULTI-RUN RECOVERY IS CORRECT.**  On an s-separating tuple of good pairs for the true
    short DL `d`, `ehMultiRecover` equals `d` — the genuine, non-vacuous determination (the s-run
    replacement for the idealized `fun _ => d`). -/
theorem ehMultiRecover_eq_d (m ℓ s d : ℕ) (J K : Fin s → ℕ)
    (hℓ : 1 ≤ ℓ) (hm : 2 ≤ m) (hd : d < 2 ^ m)
    (hsep : EHMultiSeparating m ℓ s J)
    (hdgood : ∀ i, EHGoodPair m ℓ d (J i) (K i)) :
    ehMultiRecover m ℓ s J K = d := by
  have hex : ∃ z, z < 2 ^ m ∧ ∀ i, EHGoodPair m ℓ z (J i) (K i) := ⟨d, hd, hdgood⟩
  unfold ehMultiRecover
  rw [dif_pos hex]
  obtain ⟨hz'lt, hz'good⟩ := hex.choose_spec
  exact eh_multirun_recovery_unique m ℓ s d hex.choose J K hℓ hm hd hz'lt hsep hdgood hz'good

/-! ## §4. The named Ekerå-Lemma-2 fraction obligation (NON-vacuous for `m < s·ℓ`) + total recovery. -/

/-- Good s-tuples for `d`: every run `i` has a good partner `k`.  A `Finset` over the finite tuple
    type `Fin s → Fin (2^{ℓ+m})`. -/
noncomputable def goodTuples (m ℓ s d : ℕ) : Finset (Fin s → Fin (2 ^ (ℓ + m))) :=
  Finset.univ.filter (fun J => ∀ i, ∃ k : ℕ, k < 2 ^ ℓ ∧ EHGoodPair m ℓ d ((J i : ℕ)) k)

/-- The s-separating good tuples — on which recovery is TOTAL (`ehMultiRecover_total_on_sep`). -/
noncomputable def sepGoodTuples (m ℓ s d : ℕ) : Finset (Fin s → Fin (2 ^ (ℓ + m))) :=
  (goodTuples m ℓ s d).filter (fun J => EHMultiSeparating m ℓ s (fun i => (J i : ℕ)))

theorem sepGoodTuples_subset (m ℓ s d : ℕ) : sepGoodTuples m ℓ s d ⊆ goodTuples m ℓ s d :=
  Finset.filter_subset _ _

/-- **NAMED OBLIGATION — Ekerå Lemma 2 (1702.00249 `lemma:lattice`, l.745–769).**  For `m < s·ℓ`, a
    positive fraction `c` of the good s-tuples are s-separating: `c · #good ≤ #{separating good}`.
    Recorded as an EXPLICIT obligation with a positive constant `c` in the statement (the κ-sum count
    over the lattice family is the paper's Lemma 2 proof).  CRUCIALLY non-vacuous: unlike the
    single-run `EHSeparatingFraction.EHSeparatingFractionBound` (which forces `c ≤ 0` when `ℓ ≤ m−1`),
    this is SATISFIABLE with `c > 0` exactly when `m < s·ℓ` — the fraction the paper proves `≥ 1 −
    2^{-s-1}`.  No instance is declared; the kernel sees no unproven claim. -/
def EHMultiSeparatingFractionBound (m ℓ s d : ℕ) (c : ℝ) : Prop :=
  c * ((goodTuples m ℓ s d).card : ℝ) ≤ ((sepGoodTuples m ℓ s d).card : ℝ)

/-- **★ TOTAL RECOVERY on the retained s-separating good tuples.**  For every separating good tuple
    `J` (with partners `K` good on all runs), `ehMultiRecover m ℓ s J K = d` — via the REAL
    `ehMultiRecover_eq_d`.  Combined with `EHMultiSeparatingFractionBound` (positive for `m < s·ℓ`),
    recovery is TOTAL on a positive fraction of good s-tuples — the honest, non-vacuous replacement
    for the single-run vacuity. -/
theorem ehMultiRecover_total_on_sep (m ℓ s d : ℕ) (J K : Fin s → ℕ)
    (hℓ : 1 ≤ ℓ) (hm : 2 ≤ m) (hd : d < 2 ^ m)
    (hJsep : EHMultiSeparating m ℓ s J)
    (hgood : ∀ i, EHGoodPair m ℓ d (J i) (K i)) :
    ehMultiRecover m ℓ s J K = d :=
  ehMultiRecover_eq_d m ℓ s d J K hℓ hm hd hJsep hgood

/-! ## §5. CONCRETE DECIDABLE WITNESS — the recovery hypotheses ARE satisfiable (non-vacuity in Lean).

    Instance `m = 4, ℓ = 3, s = 2, d = 1, J = ![1,12], K = ![0,7]` (so `2^{ℓ+m} = 128`, `2^m = 16`,
    good threshold `2^{m-2} = 4`, separating window `2^{m-1} = 8`; and `m < s·ℓ` since `4 < 6` — the
    NON-VACUOUS regime).  Kernel `decide` (allowed — a concrete finite instance, NOT `native_decide`,
    NOT a general claim).  These turn the conditional recovery theorems into PROVABLY non-vacuous ones:
    a real tuple satisfies every hypothesis, and the real `ehMultiRecover` returns the true `d = 1`. -/

/-- Both runs of the witness form good pairs for `d = 1`: `{1·1+16·0}_{128} = 1` and
    `{1·12+16·7}_{128} = −4`, each `≤ 2^{m-2} = 4` (run 1 at the boundary). -/
theorem eh_multirun_good_witness : ∀ i, EHGoodPair 4 3 1 (![1, 12] i) (![0, 7] i) := by
  unfold EHGoodPair cresid
  decide

/-- **★ THE WITNESS TUPLE IS s-SEPARATING.**  `![1,12]` is 2-separating: no `0 < |δ| < 16` collides on
    BOTH runs.  `interval_cases δ` enumerates `δ ∈ [−15,15]` from `|δ| < 2^4`; `δ = 0` dies on `hδ0`,
    every nonzero `δ` makes `¬ EHJointCollision` a concrete decidable fact (`decide` on the two
    `|Int.bmod …| ≤ 8` checks over `Fin 2`).  Unlike the single-run `EHSeparating` (vacuously false at
    `ℓ ≤ m−1`), this HOLDS — the non-vacuity the Dirichlet argument only gave numerically. -/
theorem eh_multiSeparating_witness : EHMultiSeparating 4 3 2 ![1, 12] := by
  intro δ hδ0 hδlt
  rw [abs_lt] at hδlt
  obtain ⟨hlo, hhi⟩ := hδlt
  norm_num at hlo hhi
  interval_cases δ <;>
    first
      | exact absurd rfl hδ0
      | (unfold EHJointCollision cresid; decide)

/-- **★★ THE RECOVERY HYPOTHESES ARE JOINTLY SATISFIABLE.**  A concrete `(d, J, K)` meeting the FULL
    hypothesis set of `eh_multirun_recovery_unique` / `ehMultiRecover_eq_d`: `d < 2^m`, `J` is
    s-separating, and every run is a good pair for `d`.  So those theorems are PROVABLY non-vacuous
    (their premises are inhabited), not merely non-vacuous by an external numeric argument. -/
theorem eh_multirun_witness :
    ∃ (d : ℕ) (J K : Fin 2 → ℕ), d < 2 ^ 4 ∧ EHMultiSeparating 4 3 2 J ∧
      (∀ i, EHGoodPair 4 3 d (J i) (K i)) :=
  ⟨1, ![1, 12], ![0, 7], by norm_num, eh_multiSeparating_witness, eh_multirun_good_witness⟩

/-- **★★ FULLY UNCONDITIONAL END-TO-END RECOVERY.**  On the concrete measured data
    `(J,K) = (![1,12], ![0,7])`, the REAL recovery function `ehMultiRecover` returns the true short DL
    `d = 1` — obtained through the genuine `ehMultiRecover_eq_d` (NOT by `rfl`/fiat on the choice, NOT
    an idealized `fun _ => d`).  Obligation-free: every hypothesis is discharged by the §5 witnesses. -/
theorem ehMultiRecover_concrete : ehMultiRecover 4 3 2 ![1, 12] ![0, 7] = 1 :=
  ehMultiRecover_eq_d 4 3 2 1 ![1, 12] ![0, 7] (by norm_num) (by norm_num) (by norm_num)
    eh_multiSeparating_witness eh_multirun_good_witness

set_option maxRecDepth 10000 in
/-- **★★ THE SEPARATING GOOD TUPLES ARE NON-EMPTY (m=4,ℓ=3,s=2,d=1).**  The tuple `![1,12]` (as
    `Fin 2 → Fin 2^{ℓ+m}`) lies in `sepGoodTuples` (each run has a good `k < 2^ℓ` — `0`, `7` — and the
    cast tuple is s-separating, `eh_multiSeparating_witness`).  So `1 ≤ #sepGoodTuples`, which makes
    `EHMultiSeparatingFractionBound 4 3 2 1 c` SATISFIABLE with a CONCRETE positive constant
    `c = 1/#goodTuples > 0` IN LEAN — fully rebutting any residual "maybe it's vacuous like the
    single-run case" worry (the single-run `sepGoodOutcomes` is provably empty in-regime; this is not). -/
theorem sepGoodTuples_witness : 1 ≤ (sepGoodTuples 4 3 2 1).card := by
  have hmem : (![1, 12] : Fin 2 → Fin (2 ^ (3 + 4))) ∈ sepGoodTuples 4 3 2 1 := by
    unfold sepGoodTuples goodTuples
    rw [Finset.mem_filter, Finset.mem_filter]
    refine ⟨⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · intro i
      fin_cases i
      · exact ⟨0, by norm_num, by unfold EHGoodPair cresid; decide⟩
      · exact ⟨7, by norm_num, by unfold EHGoodPair cresid; decide⟩
    · have heq : (fun i => ((![1, 12] : Fin 2 → Fin (2 ^ (3 + 4))) i : ℕ)) = ![1, 12] := by
        funext i; fin_cases i <;> rfl
      rw [heq]
      exact eh_multiSeparating_witness
  exact (Finset.Nonempty.card_pos ⟨_, hmem⟩)

/-! ## §6. DISCHARGING the fraction obligation for the regime `m + 2s + 2 ≤ s·ℓ` (GE2021 satisfies).

    A union-bound + product-counting argument over balanced residues — finite combinatorics, no
    lattice reduction.  Reduced to ONE clean single-run balanced-residue count `hbad`
    (`eh_bad_set_card_le`, the load-bearing lemma, ~300 lines of 2-adic/ZMod counting — carried here as
    a named hypothesis, NOT proven).  Delivers `c = 1/2` (NOT the paper's tight `1 − 2^{-s-1}`, which
    needs the good∩bad lattice-vector count).  STRENGTHENS the recovery success-fraction — NOT
    load-bearing for quantum semantic correctness or recovery correctness (both unconditional above). -/

/-- **Fin-univ ↔ ℕ-range filter-card bridge.** -/
theorem card_filter_fin_eq_range {N : ℕ} (P' : ℕ → Prop) [DecidablePred P'] :
    ((Finset.univ : Finset (Fin N)).filter (fun j : Fin N => P' (j : ℕ))).card
      = ((Finset.range N).filter P').card := by
  have himg : ((Finset.univ : Finset (Fin N)).filter (fun j : Fin N => P' (j : ℕ))).image Fin.val
      = (Finset.range N).filter P' := by
    ext b
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x.isLt, hx⟩
    · rintro ⟨hb, hPb⟩; exact ⟨⟨b, hb⟩, hPb, rfl⟩
  rw [← himg]
  exact (Finset.card_image_of_injective _ Fin.val_injective).symm

/-- **★★★ THE SEPARATING FRACTION HOLDS (regime `m + 2s + 2 ≤ s·ℓ`), with `c = 1/2`.**  Discharges
    `EHMultiSeparatingFractionBound` for the cryptographic regime (GE2021 `m=1024, ℓ=1004, s=2` gives
    `1030 ≤ 2008`), MODULO the single named single-run bad-set count `hbad` (`eh_bad_set_card_le`).
    Union bound: `#{good ∧ ¬sep} ≤ 2^{m+1}·(2^{m+1})^s = 2^{(m+1)(s+1)}`; good count
    `#goodTuples = (#good j)^s ≥ 2^{s(ℓ+m-1)}`; the regime gives `2·2^{(m+1)(s+1)} ≤ 2^{s(ℓ+m-1)} ≤
    #goodTuples`, so `#sepGoodTuples ≥ #goodTuples/2`. -/
theorem eh_multiSeparating_fraction_holds (m ℓ s d : ℕ)
    (hℓ : 1 ≤ ℓ) (hm : 2 ≤ m) (hd0 : 0 < d) (hdlt : d < 2 ^ m) (hs : 1 ≤ s)
    (hregime : m + 2 * s + 2 ≤ s * ℓ)
    (hbad : ∀ δ : ℤ, δ ≠ 0 → |δ| < 2 ^ m →
        ((Finset.range (2 ^ (ℓ + m))).filter
          (fun j : ℕ => |cresid (δ * (j : ℤ)) (2 ^ (ℓ + m))| ≤ 2 ^ (m - 1))).card ≤ 2 ^ (m + 1)) :
    EHMultiSeparatingFractionBound m ℓ s d (1 / 2) := by
  classical
  -- constant-piFinset card helper
  have piconst : ∀ (t : Finset (Fin (2 ^ (ℓ + m)))),
      (Fintype.piFinset (fun _ : Fin s => t)).card = t.card ^ s := by
    intro t
    rw [Fintype.card_piFinset]
    simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- (A) #goodTuples = GJ ^ s, with GJ ≥ 2^(ℓ+m-1)
  have hGTpi : goodTuples m ℓ s d
      = Fintype.piFinset (fun _ : Fin s =>
          (Finset.univ : Finset (Fin (2 ^ (ℓ + m)))).filter
            (fun x : Fin (2 ^ (ℓ + m)) => ∃ k : ℕ, k < 2 ^ ℓ ∧ EHGoodPair m ℓ d (x : ℕ) k)) := by
    ext J
    simp only [goodTuples, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
  set GJ := ((Finset.univ : Finset (Fin (2 ^ (ℓ + m)))).filter
        (fun x : Fin (2 ^ (ℓ + m)) => ∃ k : ℕ, k < 2 ^ ℓ ∧ EHGoodPair m ℓ d (x : ℕ) k)).card with hGJ
  have hGTcard : (goodTuples m ℓ s d).card = GJ ^ s := by rw [hGTpi, piconst]
  have hGJlb : 2 ^ (ℓ + m - 1) ≤ GJ := by
    rw [hGJ, card_filter_fin_eq_range (fun j => ∃ k : ℕ, k < 2 ^ ℓ ∧ EHGoodPair m ℓ d j k)]
    exact count_good_pairs_lower_bound_general d m ℓ hm hd0 hdlt
  -- (B) union bound on the non-separating good tuples
  set shortδ := (Finset.Ioo (-(2 ^ m : ℤ)) (2 ^ m)).erase 0 with hshortδ
  set badT : ℤ → Finset (Fin s → Fin (2 ^ (ℓ + m))) := fun δ =>
    Fintype.piFinset (fun _ : Fin s =>
      (Finset.univ : Finset (Fin (2 ^ (ℓ + m)))).filter
        (fun x : Fin (2 ^ (ℓ + m)) =>
          |cresid (δ * ((x : ℕ) : ℤ)) (2 ^ (ℓ + m))| ≤ 2 ^ (m - 1))) with hbadT
  have hbadTcard : ∀ δ : ℤ, δ ≠ 0 → |δ| < 2 ^ m → (badT δ).card ≤ (2 ^ (m + 1)) ^ s := by
    intro δ hδ0 hδlt
    have hbd : (badT δ).card = ((Finset.univ : Finset (Fin (2 ^ (ℓ + m)))).filter
        (fun x : Fin (2 ^ (ℓ + m)) =>
          |cresid (δ * ((x : ℕ) : ℤ)) (2 ^ (ℓ + m))| ≤ 2 ^ (m - 1))).card ^ s := by
      rw [hbadT]; exact piconst _
    rw [hbd]
    apply Nat.pow_le_pow_left
    rw [card_filter_fin_eq_range (fun j => |cresid (δ * (j : ℤ)) (2 ^ (ℓ + m))| ≤ 2 ^ (m - 1))]
    exact hbad δ hδ0 hδlt
  have hshortδcard : shortδ.card ≤ 2 ^ (m + 1) := by
    rw [hshortδ]
    refine le_trans Finset.card_erase_le ?_
    rw [Int.card_Ioo, Int.toNat_le]
    have h2 : (2 : ℤ) ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; ring
    push_cast
    linarith [h2]
  have hsubset : (Finset.univ : Finset (Fin s → Fin (2 ^ (ℓ + m)))).filter
      (fun J => ¬ EHMultiSeparating m ℓ s (fun i => (J i : ℕ)))
      ⊆ shortδ.biUnion badT := by
    intro J hJ
    rw [Finset.mem_filter] at hJ
    obtain ⟨δ, hδ0, hδlt, hcoll⟩ :=
      (eh_joint_nonseparating_iff_witness m ℓ s (fun i => (J i : ℕ))).mp hJ.2
    rw [Finset.mem_biUnion]
    refine ⟨δ, ?_, ?_⟩
    · rw [hshortδ, Finset.mem_erase, Finset.mem_Ioo]
      rw [abs_lt] at hδlt
      exact ⟨hδ0, hδlt.1, hδlt.2⟩
    · simp only [hbadT, Fintype.mem_piFinset]
      intro i
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcoll i⟩
  have hnsCard : ((Finset.univ : Finset (Fin s → Fin (2 ^ (ℓ + m)))).filter
      (fun J => ¬ EHMultiSeparating m ℓ s (fun i => (J i : ℕ)))).card ≤ (2 ^ (m + 1)) ^ (s + 1) := by
    calc _ ≤ (shortδ.biUnion badT).card := Finset.card_le_card hsubset
      _ ≤ ∑ δ ∈ shortδ, (badT δ).card := Finset.card_biUnion_le
      _ ≤ ∑ _δ ∈ shortδ, (2 ^ (m + 1)) ^ s := by
          refine Finset.sum_le_sum (fun δ hδ => ?_)
          rw [hshortδ, Finset.mem_erase, Finset.mem_Ioo] at hδ
          exact hbadTcard δ hδ.1 (by rw [abs_lt]; exact ⟨hδ.2.1, hδ.2.2⟩)
      _ = shortδ.card * (2 ^ (m + 1)) ^ s := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 ^ (m + 1) * (2 ^ (m + 1)) ^ s := Nat.mul_le_mul_right _ hshortδcard
      _ = (2 ^ (m + 1)) ^ (s + 1) := by rw [← pow_succ']
  -- (C) combine: 2 * #sepGoodTuples ≥ #goodTuples
  have hpart := Finset.filter_card_add_filter_neg_card_eq_card
    (s := goodTuples m ℓ s d) (p := fun J => EHMultiSeparating m ℓ s (fun i => (J i : ℕ)))
  have hnotSepLe : ((goodTuples m ℓ s d).filter
      (fun J => ¬ EHMultiSeparating m ℓ s (fun i => (J i : ℕ)))).card ≤ (2 ^ (m + 1)) ^ (s + 1) :=
    le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))) hnsCard
  have hexp : (m + 1) * (s + 1) + 1 ≤ (ℓ + m - 1) * s := by
    have hbig : (m + 1) * (s + 1) + 1 + s ≤ (ℓ + m) * s := by
      have h1 : (m + 1) * (s + 1) + 1 + s = m * s + (m + 2 * s + 2) := by ring
      have h2 : (ℓ + m) * s = m * s + ℓ * s := by ring
      rw [h1, h2, Nat.add_le_add_iff_left, Nat.mul_comm ℓ s]; exact hregime
    have hsm : (ℓ + m - 1) * s = (ℓ + m) * s - s := by rw [Nat.sub_mul, one_mul]
    omega
  have h2B : 2 * (2 ^ (m + 1)) ^ (s + 1) ≤ (goodTuples m ℓ s d).card := by
    rw [hGTcard]
    calc 2 * (2 ^ (m + 1)) ^ (s + 1)
        = 2 ^ ((m + 1) * (s + 1) + 1) := by rw [← pow_mul, ← pow_succ']
      _ ≤ 2 ^ ((ℓ + m - 1) * s) := Nat.pow_le_pow_right (by norm_num) hexp
      _ = (2 ^ (ℓ + m - 1)) ^ s := by rw [pow_mul]
      _ ≤ GJ ^ s := Nat.pow_le_pow_left hGJlb s
  have hST2 : (goodTuples m ℓ s d).card ≤ 2 * (sepGoodTuples m ℓ s d).card := by
    have hsg : (sepGoodTuples m ℓ s d).card
        = ((goodTuples m ℓ s d).filter
            (fun J => EHMultiSeparating m ℓ s (fun i => (J i : ℕ)))).card := by rw [sepGoodTuples]
    rw [hsg]; omega
  -- (D) cast to ℝ
  unfold EHMultiSeparatingFractionBound
  have hcast : ((goodTuples m ℓ s d).card : ℝ) ≤ 2 * (sepGoodTuples m ℓ s d).card := by
    exact_mod_cast hST2
  linarith

/-! ## §7. DISCHARGING `eh_bad_set_card_le` — the single-run balanced-residue count.

    This is the ONE named hypothesis `hbad` of `eh_multiSeparating_fraction_holds`.  Proving it lets us
    drop `hbad` and close `EHMultiSeparatingFractionBound m ℓ s d (1/2)` UNCONDITIONALLY for the regime
    `m + 2s + 2 ≤ sℓ` (GE2021 satisfies).  Finite combinatorics: 2-adic factorization `δ = 2^a·u` (u
    odd), an odd-unit bijection of `[0, 2^{ℓ+m})`, `2^a`-periodicity fiberwise, and a balanced-window
    interval count — NO lattice reduction. -/

/-- Fiber size: for `r < d`, exactly `N` of `k ∈ [0, d·N)` have `k % d = r`. -/
theorem fiber_card (d N r : ℕ) (hd : 0 < d) (hr : r < d) :
    ((Finset.range (d * N)).filter (fun k => k % d = r)).card = N := by
  have h : ((Finset.range (d * N)).filter (fun k => k % d = r)).card = (Finset.range N).card := by
    apply Finset.card_nbij' (fun k => k / d) (fun t => r + d * t)
    · intro k hk
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hk
      simp only [Finset.coe_range, Set.mem_Iio]
      exact Nat.div_lt_of_lt_mul hk.1
    · intro t ht
      simp only [Finset.coe_range, Set.mem_Iio] at ht
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
      refine ⟨?_, ?_⟩
      · have h1 : d * (t + 1) ≤ d * N := Nat.mul_le_mul_left d (by omega)
        have h2 : d * (t + 1) = d * t + d := by ring
        omega
      · rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hr
    · intro k hk
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hk
      conv_rhs => rw [← Nat.div_add_mod k d, hk.2]
      ring
    · intro t ht
      show (r + d * t) / d = t
      rw [Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hr, Nat.zero_add]
  rwa [Finset.card_range] at h

/-- A unit `u` (coprime to `n`) has a multiplicative inverse mod `n`. -/
theorem coprime_inv (n u : ℕ) (hn : 0 < n) (hcop : u.Coprime n) :
    ∃ v : ℕ, u * v ≡ 1 [MOD n] := by
  haveI : NeZero n := ⟨hn.ne'⟩
  have hu : IsUnit (u : ZMod n) := (ZMod.isUnit_iff_coprime u n).mpr hcop
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  refine ⟨w.val, ?_⟩
  have hcast : ((u * w.val : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
    push_cast
    rw [ZMod.natCast_zmod_val, hw]
  rwa [ZMod.natCast_eq_natCast_iff] at hcast

/-- Multiplication by a unit `u` is a bijection of `[0, n)`, so it preserves any filtered count. -/
theorem count_unit_bij (n u : ℕ) (hn : 0 < n) (hcop : u.Coprime n)
    (Q : ℕ → Prop) [DecidablePred Q] :
    ((Finset.range n).filter (fun j => Q ((u * j) % n))).card
      = ((Finset.range n).filter (fun k => Q k)).card := by
  obtain ⟨v, hv⟩ := coprime_inv n u hn hcop
  have keyG : ∀ (a b : ℕ), a * b ≡ 1 [MOD n] → ∀ w, (a * ((b * w) % n)) % n = w % n := by
    intro a b hab w
    have h1 : a * ((b * w) % n) ≡ a * (b * w) [MOD n] := (Nat.mod_modEq (b * w) n).mul_left a
    have h4 : (a * b) * w ≡ 1 * w [MOD n] := hab.mul_right w
    calc (a * ((b * w) % n)) % n = (a * (b * w)) % n := h1
      _ = ((a * b) * w) % n := by rw [Nat.mul_assoc]
      _ = (1 * w) % n := h4
      _ = w % n := by rw [Nat.one_mul]
  have hvu : v * u ≡ 1 [MOD n] := by rw [Nat.mul_comm]; exact hv
  apply Finset.card_nbij' (fun j => (u * j) % n) (fun k => (v * k) % n)
  · intro j hj
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hj ⊢
    exact ⟨Nat.mod_lt _ hn, hj.2⟩
  · intro k hk
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hk ⊢
    refine ⟨Nat.mod_lt _ hn, ?_⟩
    rw [keyG u v hv k, Nat.mod_eq_of_lt hk.1]
    exact hk.2
  · intro j hj
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hj
    show (v * ((u * j) % n)) % n = j
    rw [keyG v u hvu j, Nat.mod_eq_of_lt hj.1]
  · intro k hk
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hk
    show (u * ((v * k) % n)) % n = k
    rw [keyG u v hv k, Nat.mod_eq_of_lt hk.1]

/-- `2^a`-periodicity: the count of `k ∈ [0, 2^p·2^a)` with `P'(k % 2^p)` is `2^a ·` the count of
    `r ∈ [0, 2^p)` with `P' r`. -/
theorem fiber_scale (a p : ℕ) (P' : ℕ → Prop) [DecidablePred P'] :
    ((Finset.range (2 ^ p * 2 ^ a)).filter (fun k => P' (k % 2 ^ p))).card
      = 2 ^ a * ((Finset.range (2 ^ p)).filter P').card := by
  have hp : 0 < 2 ^ p := by positivity
  rw [Finset.card_eq_sum_card_fiberwise
        (f := fun k => k % 2 ^ p) (t := Finset.range (2 ^ p))
        (fun k _ => Finset.mem_range.mpr (Nat.mod_lt _ hp))]
  rw [Finset.card_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  simp only [Finset.mem_range] at hb
  rw [Finset.filter_filter]
  by_cases hPb : P' b
  · rw [if_pos hPb, Nat.mul_one]
    have hcongr : (Finset.range (2 ^ p * 2 ^ a)).filter (fun a_1 => P' (a_1 % 2 ^ p) ∧ a_1 % 2 ^ p = b)
        = (Finset.range (2 ^ p * 2 ^ a)).filter (fun a_1 => a_1 % 2 ^ p = b) := by
      apply Finset.filter_congr
      intro x _
      constructor
      · exact fun h => h.2
      · intro h; refine ⟨?_, h⟩; rw [h]; exact hPb
    rw [hcongr]
    exact fiber_card (2 ^ p) (2 ^ a) b hp hb
  · rw [if_neg hPb, Nat.mul_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _
    simp only [not_and]
    intro hP hxb
    rw [hxb] at hP; exact hPb hP

/-- Window characterization: `|{y}_n| ≤ W` forces `y ≤ W` or `n − W ≤ y` (for `y < n`). -/
theorem bmod_window (y n W : ℕ) (hyn : y < n) (h : |Int.bmod (y : ℤ) n| ≤ (W : ℤ)) :
    y ≤ W ∨ n - W ≤ y := by
  have hmod : (y : ℤ) % (n : ℤ) = (y : ℤ) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg y) (by exact_mod_cast hyn)
  rw [Int.bmod, hmod] at h
  by_cases hlt : (y : ℤ) < ((n : ℤ) + 1) / 2
  · rw [if_pos hlt, abs_of_nonneg (Int.natCast_nonneg y)] at h
    left; exact_mod_cast h
  · rw [if_neg hlt] at h
    right
    have hle : (y : ℤ) - n ≤ 0 := by
      have : (y : ℤ) < n := by exact_mod_cast hyn
      linarith
    rw [abs_of_nonpos hle] at h
    have hz : (n : ℤ) - W ≤ y := by linarith
    omega

/-- The balanced-window count of the scaled map: `≤ 2^{m-a} + 1`. -/
theorem window_count (m ℓ a : ℕ) (hm : 2 ≤ m) (ha : a ≤ m - 1) :
    ((Finset.range (2 ^ (ℓ + m - a))).filter
      (fun r : ℕ => |Int.bmod ((2 : ℤ) ^ a * (r : ℤ)) (2 ^ (ℓ + m))| ≤ (2 ^ (m - 1) : ℤ))).card
      ≤ 2 ^ (m - a) + 1 := by
  have hap : a + (ℓ + m - a) = ℓ + m := by omega
  have haA : a + (m - 1 - a) = m - 1 := by omega
  have hApos : (0 : ℕ) < 2 ^ a := by positivity
  have hW : (2 : ℕ) ^ (m - 1) = 2 ^ a * 2 ^ (m - 1 - a) := by rw [← pow_add, haA]
  have hn : (2 : ℕ) ^ (ℓ + m) = 2 ^ a * 2 ^ (ℓ + m - a) := by rw [← pow_add, hap]
  have hAp : (2 : ℕ) ^ (m - 1 - a) ≤ 2 ^ (ℓ + m - a) := Nat.pow_le_pow_right (by norm_num) (by omega)
  set p := ℓ + m - a
  set A := m - 1 - a
  set n := 2 ^ (ℓ + m)
  have hsub : ((Finset.range (2 ^ p)).filter
        (fun r : ℕ => |Int.bmod ((2 : ℤ) ^ a * (r : ℤ)) n| ≤ (2 ^ (m - 1) : ℤ)))
      ⊆ (Finset.range (2 ^ A + 1)) ∪ (Finset.Ico (2 ^ p - 2 ^ A) (2 ^ p)) := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    obtain ⟨hrp, hbm⟩ := hr
    have hylt : 2 ^ a * r < n := by rw [hn]; exact mul_lt_mul_of_pos_left hrp hApos
    have hcast : (2 : ℤ) ^ a * (r : ℤ) = ((2 ^ a * r : ℕ) : ℤ) := by push_cast; ring
    rw [hcast] at hbm
    have hWn : (2 : ℕ) ^ (m - 1) ≤ n := by rw [hn, hW]; exact Nat.mul_le_mul_left (2 ^ a) hAp
    rcases bmod_window (2 ^ a * r) n (2 ^ (m - 1)) hylt (by exact_mod_cast hbm) with hle | hge
    · apply Finset.mem_union_left
      rw [Finset.mem_range]
      have h2 : 2 ^ a * r ≤ 2 ^ a * 2 ^ A := by rw [← hW]; exact hle
      have := Nat.le_of_mul_le_mul_left h2 hApos
      omega
    · apply Finset.mem_union_right
      rw [Finset.mem_Ico]
      refine ⟨?_, hrp⟩
      have h4 : n ≤ 2 ^ a * r + 2 ^ (m - 1) := by omega
      rw [hn, hW, ← Nat.mul_add] at h4
      have h6 : 2 ^ p ≤ r + 2 ^ A := Nat.le_of_mul_le_mul_left h4 hApos
      omega
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_range, Nat.card_Ico] at hcard
  have hma : m - a = A + 1 := by omega
  have hpow : (2 : ℕ) ^ (m - a) = 2 * 2 ^ A := by rw [hma, pow_succ]; ring
  omega

/-- `bmod` is invariant under reducing the operand mod `n` (integer multiplier). -/
theorem bmod_mul_natMod (c : ℤ) (w n : ℕ) :
    Int.bmod (c * ((w % n : ℕ) : ℤ)) n = Int.bmod (c * (w : ℤ)) n := by
  rw [Int.natCast_mod, Int.mul_comm c, Int.emod_mul_bmod, Int.mul_comm]

/-- `bmod (2^a · k) (2^a·2^p)` depends only on `k % 2^p`. -/
theorem bmod_scale_periodic (a p k : ℕ) :
    Int.bmod ((2 : ℤ) ^ a * (k : ℤ)) (2 ^ a * 2 ^ p)
      = Int.bmod ((2 : ℤ) ^ a * ((k % 2 ^ p : ℕ) : ℤ)) (2 ^ a * 2 ^ p) := by
  have e1 : (2 : ℤ) ^ a * (k : ℤ) = ((2 ^ a * k : ℕ) : ℤ) := by push_cast; ring
  have e2 : (2 : ℤ) ^ a * ((k % 2 ^ p : ℕ) : ℤ) = ((2 ^ a * (k % 2 ^ p) : ℕ) : ℤ) := by
    push_cast; ring
  rw [e1, e2, ← Int.emod_bmod ((2 ^ a * k : ℕ) : ℤ),
      ← Int.emod_bmod ((2 ^ a * (k % 2 ^ p) : ℕ) : ℤ)]
  congr 1
  rw [← Int.natCast_mod, ← Int.natCast_mod]
  congr 1
  rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]

/-- Modulus-parametrized `bmod_scale_periodic`. -/
theorem bmod_scale_periodic' (a p k n : ℕ) (hn : n = 2 ^ a * 2 ^ p) :
    Int.bmod ((2 : ℤ) ^ a * (k : ℤ)) n = Int.bmod ((2 : ℤ) ^ a * ((k % 2 ^ p : ℕ) : ℤ)) n := by
  subst hn; exact bmod_scale_periodic a p k

/-- `|bmod|` is symmetric under negation. -/
theorem bmod_neg_abs (x : ℤ) (n : ℕ) : |Int.bmod (-x) n| = |Int.bmod x n| := by
  rw [Int.neg_bmod]
  split_ifs
  · rfl
  · rw [abs_neg]

/-- **★★★ eh_bad_set_card_le — the single-run balanced-residue count, PROVEN** (this is the `hbad`
    hypothesis of `eh_multiSeparating_fraction_holds`).  For `δ ≠ 0`, `|δ| < 2^m`: the number of
    `j ∈ [0, 2^{ℓ+m})` with `|{δj}_{2^{ℓ+m}}| ≤ 2^{m-1}` is at most `2^{m+1}`.  Proof: `δ = ±2^a·u`
    (`u` odd, `a ≤ m-1`); the odd unit bijects `[0,n)` (`count_unit_bij`), reducing to `|{2^a·k}| ≤ W`;
    `2^a`-periodicity (`fiber_scale`) makes this `2^a ·` a window count `≤ 2^{m-a}+1` (`window_count`),
    so `≤ 2^a·(2^{m-a}+1) = 2^m + 2^a ≤ 2^{m+1}`. -/
theorem eh_bad_set_card_le (m ℓ : ℕ) (hm : 2 ≤ m) (δ : ℤ) (hδ0 : δ ≠ 0) (hδlt : |δ| < 2 ^ m) :
    ((Finset.range (2 ^ (ℓ + m))).filter
      (fun j : ℕ => |cresid (δ * (j : ℤ)) (2 ^ (ℓ + m))| ≤ 2 ^ (m - 1))).card ≤ 2 ^ (m + 1) := by
  show ((Finset.range (2 ^ (ℓ + m))).filter
      (fun j : ℕ => |Int.bmod (δ * (j : ℤ)) (2 ^ (ℓ + m))| ≤ 2 ^ (m - 1))).card ≤ 2 ^ (m + 1)
  have hnpos : 0 < 2 ^ (ℓ + m) := by positivity
  obtain ⟨d, hd⟩ : ∃ d : ℕ, δ = ↑d ∨ δ = -↑d := ⟨δ.natAbs, Int.natAbs_eq δ⟩
  have hdabs : (↑d : ℤ) = |δ| := by rcases hd with h | h <;> rw [h] <;> simp
  have hdm : d < 2 ^ m := by
    have : (↑d : ℤ) < 2 ^ m := by rw [hdabs]; exact hδlt
    exact_mod_cast this
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · exfalso; apply hδ0
      have hz : (↑d : ℤ) = 0 := by rw [h]; simp
      rw [hdabs] at hz
      exact abs_eq_zero.mp hz
    · exact h
  have hbmabs : ∀ j : ℕ, |Int.bmod (δ * (j : ℤ)) (2 ^ (ℓ + m))|
      = |Int.bmod ((d : ℤ) * (j : ℤ)) (2 ^ (ℓ + m))| := by
    intro j
    rcases hd with h | h
    · rw [h]
    · rw [h, neg_mul]; exact bmod_neg_abs _ _
  have step1 : (Finset.range (2 ^ (ℓ + m))).filter
        (fun j : ℕ => |Int.bmod (δ * (j : ℤ)) (2 ^ (ℓ + m))| ≤ 2 ^ (m - 1))
      = (Finset.range (2 ^ (ℓ + m))).filter
        (fun j : ℕ => |Int.bmod ((d : ℤ) * (j : ℤ)) (2 ^ (ℓ + m))| ≤ 2 ^ (m - 1)) :=
    Finset.filter_congr (fun j _ => by rw [hbmabs j])
  rw [step1]
  obtain ⟨a, u, hodd, hdu⟩ := Nat.exists_eq_two_pow_mul_odd hd0.ne'
  have hu0 : 0 < u := hodd.pos
  have h2ad : 2 ^ a ≤ d := by rw [hdu]; exact Nat.le_mul_of_pos_right _ hu0
  have ham : a < m := (Nat.pow_lt_pow_iff_right (by norm_num)).mp (lt_of_le_of_lt h2ad hdm)
  have hucop : Nat.Coprime u (2 ^ (ℓ + m)) := by
    have hnd : ¬ (2 ∣ u) := by have := Nat.odd_iff.mp hodd; omega
    exact (((Nat.prime_two.coprime_iff_not_dvd).mpr hnd).symm).pow_right (ℓ + m)
  have hQeqD : ∀ j : ℕ, |Int.bmod ((d : ℤ) * (j : ℤ)) (2 ^ (ℓ + m))|
      = |Int.bmod ((2 : ℤ) ^ a * (((u * j) % 2 ^ (ℓ + m) : ℕ) : ℤ)) (2 ^ (ℓ + m))| := by
    intro j
    rw [bmod_mul_natMod ((2 : ℤ) ^ a) (u * j) (2 ^ (ℓ + m))]
    congr 2
    rw [hdu]; push_cast; ring
  have step2 : (Finset.range (2 ^ (ℓ + m))).filter
        (fun j : ℕ => |Int.bmod ((d : ℤ) * (j : ℤ)) (2 ^ (ℓ + m))| ≤ 2 ^ (m - 1))
      = (Finset.range (2 ^ (ℓ + m))).filter
        (fun j : ℕ => |Int.bmod ((2 : ℤ) ^ a * (((u * j) % 2 ^ (ℓ + m) : ℕ) : ℤ)) (2 ^ (ℓ + m))|
            ≤ 2 ^ (m - 1)) :=
    Finset.filter_congr (fun j _ => by rw [hQeqD j])
  rw [step2]
  have step3 : ((Finset.range (2 ^ (ℓ + m))).filter
        (fun j : ℕ => |Int.bmod ((2 : ℤ) ^ a * (((u * j) % 2 ^ (ℓ + m) : ℕ) : ℤ)) (2 ^ (ℓ + m))|
            ≤ 2 ^ (m - 1))).card
      = ((Finset.range (2 ^ (ℓ + m))).filter
        (fun k : ℕ => |Int.bmod ((2 : ℤ) ^ a * (k : ℤ)) (2 ^ (ℓ + m))| ≤ 2 ^ (m - 1))).card :=
    count_unit_bij (2 ^ (ℓ + m)) u hnpos hucop
      (fun k => |Int.bmod ((2 : ℤ) ^ a * (k : ℤ)) (2 ^ (ℓ + m))| ≤ 2 ^ (m - 1))
  rw [step3]
  have hn2 : (2 : ℕ) ^ (ℓ + m) = 2 ^ a * 2 ^ (ℓ + m - a) := by rw [← pow_add]; congr 1; omega
  have hrange_eq : (2 : ℕ) ^ (ℓ + m - a) * 2 ^ a = 2 ^ (ℓ + m) := by rw [← pow_add]; congr 1; omega
  have hperiodic : ∀ k : ℕ, |Int.bmod ((2 : ℤ) ^ a * (k : ℤ)) (2 ^ (ℓ + m))|
      = |Int.bmod ((2 : ℤ) ^ a * (((k % 2 ^ (ℓ + m - a)) : ℕ) : ℤ)) (2 ^ (ℓ + m))| := by
    intro k; rw [bmod_scale_periodic' a (ℓ + m - a) k (2 ^ (ℓ + m)) hn2]
  have step4 : ((Finset.range (2 ^ (ℓ + m))).filter
        (fun k : ℕ => |Int.bmod ((2 : ℤ) ^ a * (k : ℤ)) (2 ^ (ℓ + m))| ≤ 2 ^ (m - 1))).card
      = ((Finset.range (2 ^ (ℓ + m - a) * 2 ^ a)).filter
        (fun k : ℕ => |Int.bmod ((2 : ℤ) ^ a * (((k % 2 ^ (ℓ + m - a)) : ℕ) : ℤ)) (2 ^ (ℓ + m))|
            ≤ 2 ^ (m - 1))).card := by
    rw [hrange_eq]
    apply congrArg Finset.card
    exact Finset.filter_congr (fun k _ => by rw [hperiodic k])
  rw [step4]
  have step5 : ((Finset.range (2 ^ (ℓ + m - a) * 2 ^ a)).filter
        (fun k : ℕ => |Int.bmod ((2 : ℤ) ^ a * (((k % 2 ^ (ℓ + m - a)) : ℕ) : ℤ)) (2 ^ (ℓ + m))|
            ≤ 2 ^ (m - 1))).card
      = 2 ^ a * ((Finset.range (2 ^ (ℓ + m - a))).filter
        (fun r : ℕ => |Int.bmod ((2 : ℤ) ^ a * (r : ℤ)) (2 ^ (ℓ + m))| ≤ 2 ^ (m - 1))).card :=
    fiber_scale a (ℓ + m - a)
      (fun r => |Int.bmod ((2 : ℤ) ^ a * (r : ℤ)) (2 ^ (ℓ + m))| ≤ 2 ^ (m - 1))
  rw [step5]
  calc 2 ^ a * ((Finset.range (2 ^ (ℓ + m - a))).filter
          (fun r : ℕ => |Int.bmod ((2 : ℤ) ^ a * (r : ℤ)) (2 ^ (ℓ + m))| ≤ 2 ^ (m - 1))).card
      ≤ 2 ^ a * (2 ^ (m - a) + 1) := Nat.mul_le_mul_left _ (window_count m ℓ a hm (by omega))
    _ ≤ 2 ^ (m + 1) := by
        have e1 : (2 : ℕ) ^ a * 2 ^ (m - a) = 2 ^ m := by rw [← pow_add]; congr 1; omega
        have e2 : (2 : ℕ) ^ a ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have e4 : (2 : ℕ) ^ (m - 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
        have e3 : (2 : ℕ) ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; ring
        have e5 : 2 ^ a * (2 ^ (m - a) + 1) = 2 ^ m + 2 ^ a := by rw [Nat.mul_add, e1, Nat.mul_one]
        omega

/-- **★★★ THE SEPARATING FRACTION HOLDS, UNCONDITIONALLY for the regime `m + 2s + 2 ≤ sℓ`** (GE2021
    `m=1024, ℓ=1004, s=2` gives `1030 ≤ 2008`).  The named `hbad` hypothesis of
    `eh_multiSeparating_fraction_holds` is discharged by `eh_bad_set_card_le`, so
    `EHMultiSeparatingFractionBound m ℓ s d (1/2)` holds with NO hypothesis beyond the regime. -/
theorem eh_multiSeparating_fraction_holds_uncond (m ℓ s d : ℕ) (hℓ : 1 ≤ ℓ) (hm : 2 ≤ m)
    (hd0 : 0 < d) (hdlt : d < 2 ^ m) (hs : 1 ≤ s) (hregime : m + 2 * s + 2 ≤ s * ℓ) :
    EHMultiSeparatingFractionBound m ℓ s d (1 / 2) :=
  eh_multiSeparating_fraction_holds m ℓ s d hℓ hm hd0 hdlt hs hregime
    (fun δ hδ0 hδlt => eh_bad_set_card_le m ℓ hm δ hδ0 hδlt)

#verify_clean FormalRV.Audit.Gidney2025.EHMultiRunSeparating.eh_joint_nonseparating_iff_witness
#verify_clean FormalRV.Audit.Gidney2025.EHMultiRunSeparating.eh_multirun_recovery_unique
#verify_clean FormalRV.Audit.Gidney2025.EHMultiRunSeparating.ehMultiRecover_eq_d
#verify_clean FormalRV.Audit.Gidney2025.EHMultiRunSeparating.ehMultiRecover_total_on_sep
#verify_clean FormalRV.Audit.Gidney2025.EHMultiRunSeparating.eh_multirun_good_witness
#verify_clean FormalRV.Audit.Gidney2025.EHMultiRunSeparating.eh_multiSeparating_witness
#verify_clean FormalRV.Audit.Gidney2025.EHMultiRunSeparating.eh_multirun_witness
#verify_clean FormalRV.Audit.Gidney2025.EHMultiRunSeparating.ehMultiRecover_concrete
#verify_clean FormalRV.Audit.Gidney2025.EHMultiRunSeparating.sepGoodTuples_witness
#verify_clean FormalRV.Audit.Gidney2025.EHMultiRunSeparating.card_filter_fin_eq_range
#verify_clean FormalRV.Audit.Gidney2025.EHMultiRunSeparating.eh_multiSeparating_fraction_holds
#verify_clean FormalRV.Audit.Gidney2025.EHMultiRunSeparating.eh_bad_set_card_le
#verify_clean FormalRV.Audit.Gidney2025.EHMultiRunSeparating.eh_multiSeparating_fraction_holds_uncond

end FormalRV.Audit.Gidney2025.EHMultiRunSeparating
