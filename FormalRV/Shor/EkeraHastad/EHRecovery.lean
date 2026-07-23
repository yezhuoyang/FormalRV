/-
  FormalRV.Shor.EkeraHastad.EHRecovery
  ════════════════════════════════════════════════════════════════════════════
  THEOREM A — the Ekerå–Håstad measurement DETERMINES the short discrete log.

  This closes the DETERMINISTIC core of the classical post-processing gap flagged
  in `Audit/GidneyEkera2021/EkeraHastadEndToEnd.lean:114-130`: the idealized
  `hrecover := fun _ => S.d` (satisfiable by returning the KNOWN answer — "no
  computational teeth", caveat (1) "certain vs probabilistic"/(3) "existence vs
  efficiency") is replaced here by a GENUINE recovery FUNCTION of the measurement
  `(j,k)` that PROVABLY equals `d` — on any good outcome whose first register `j`
  is SEPARATING.

  Elementary `Int.bmod` (= `cresid`) arithmetic — NO lattice/CVP infrastructure:
  the "good vector lies within the search radius" half is already
  `eh_good_vector_within_radius` (EkeraHastad.lean:152); the missing half is
  UNIQUENESS, which is exactly this file.

  What remains (honest): (a) the analytic concentration — that a constant fraction
  of good outcomes have SEPARATING `j` (Ekerå Lemma 2, the lattice-balanced set);
  (b) EFFICIENCY — `ehRecover` here is defined by unique choice, not the 2-D
  lattice-reduction algorithm.  This file supplies the DETERMINATION ("the
  measurement fixes `d`"), which the idealized `hrecover` did not.

  ⚠ SCOPE CAVEAT (2026-07-13) — THIS IS THE s = 1 (SINGLE-RUN) CASE, VACUOUS FOR GE2021.
  `EHSeparating m ℓ j` demands `2^{m-1} < |{δj}_{2^{ℓ+m}}|` for ALL `0 < |δ| < 2^m`.  By
  Dirichlet's approximation theorem, among `δ = 1 … 2^m − 1` some `δ` achieves
  `|{δj}_{2^{ℓ+m}}| ≤ 2^{ℓ+m}/2^m = 2^ℓ`; so if `ℓ ≤ m − 1` (GE2021 uses `ℓ = m − 20`) then
  `2^ℓ ≤ 2^{m-1}` and `EHSeparating` is UNIVERSALLY FALSE — no `j` is separating.  Hence
  `eh_recovery_unique`, `ehRecover_eq_d` (and the single-run bridge in `EHSeparatingFraction.lean`)
  are TRUE but VACUOUSLY inapplicable at GE2021's parameters (`sepGoodOutcomes = ∅`).  The correct,
  non-vacuous object is the s-RUN separating predicate (`EHMultiRunSeparating.lean`): recovery uses
  `s` good pairs jointly, and s-separating (no short `δ` collides on ALL `s` runs) holds for a
  positive fraction when `m < s·ℓ` (Ekerå Lemma 2 proper, 1702.00249 lemma:lattice).  The lemmas here
  are the `s = 1` special case and are retained (they are correct for `ℓ ≥ m`).
-/
import FormalRV.Shor.EkeraHastad.EkeraHastad

namespace FormalRV.Shor.EkeraHastad.EHRecovery

open scoped Classical
open FormalRV.Shor.EkeraHastad.EkeraHastad (cresid EHGoodPair)

/-- **Separating first-register outcome.**  `j` is *separating* (registers `ℓ+m`, `ℓ`) when no
    short nonzero `δ` sends `j` near `0`: `2^{m-1} < |{δ·j}_{2^{ℓ+m}}|` for every `0 < |δ| < 2^m`.
    This is exactly the condition under which the good pair pins down `d`: two distinct short
    candidates `z, z'` would give `{(z−z')·j}` small, which a separating `j` forbids. -/
def EHSeparating (m ℓ j : ℕ) : Prop :=
  ∀ δ : ℤ, δ ≠ 0 → |δ| < 2 ^ m → (2 : ℤ) ^ (m - 1) < |cresid (δ * (j : ℤ)) (2 ^ (ℓ + m))|

/-- **No-wrap subadditivity of the balanced residue** (Ekerå–Håstad `|{a−b}_n| ≤ |{a}_n|+|{b}_n|`
    when the sum does not wrap).  If `|{A}_n| ≤ bd`, `|{B}_n| ≤ bd`, and `4·bd < n`, then
    `|{A−B}_n| ≤ 2·bd`.  Proof: `{A−B}_n = {{A}_n − {B}_n}_n` (congruence); the inner value `c`
    has `|c| ≤ 2·bd < n/2`, so it is already in the balanced range (`{c}_n = c` via
    `dvd_bmod_sub_self` + the range bounds). -/
theorem cresid_sub_le (A B : ℤ) (n : ℕ) (bd : ℤ) (hn : 0 < n)
    (hA : |cresid A n| ≤ bd) (hB : |cresid B n| ≤ bd) (hnw : 4 * bd < (n : ℤ)) :
    |cresid (A - B) n| ≤ 2 * bd := by
  unfold cresid at hA hB ⊢
  have hred : Int.bmod (A - B) n = Int.bmod (Int.bmod A n - Int.bmod B n) n := by
    rw [Int.bmod_sub_bmod, Int.sub_bmod_bmod]
  set c : ℤ := Int.bmod A n - Int.bmod B n with hc
  rw [abs_le] at hA hB
  have hcabs : -(2 * bd) ≤ c ∧ c ≤ 2 * bd := by rw [hc]; omega
  have hdvd : (n : ℤ) ∣ Int.bmod c n - c := Int.dvd_bmod_sub_self
  have hlo := @Int.le_bmod c n hn
  have hhi := @Int.bmod_lt c n hn
  have hbmodc : Int.bmod c n = c := by
    have hz : Int.bmod c n - c = 0 :=
      Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd (by omega)
    omega
  rw [hred, hbmodc, abs_le]
  exact hcabs

/-- **★ THEOREM A — the measurement DETERMINES the short DL.**  If `(j,k)` is a good pair for the
    true short DL `d` (`d < 2^m`), the first register `j` is SEPARATING, and `z' < 2^m` is ANY other
    good candidate for the same `(j,k)`, then `z' = d`.  Hence a good, separating outcome admits a
    UNIQUE short candidate — the measurement fixes `d`.  Proof: `δ = z'−d` has `0 < |δ| < 2^m`, and
    the two good residues differ by `{δ·j}` with `|{δ·j}| ≤ 2^{m-1}` (`cresid_sub_le`, no wrap since
    `4·2^{m-2}=2^m < 2^{ℓ+m}` for `ℓ≥1`), contradicting `EHSeparating`. -/
theorem eh_recovery_unique (m ℓ d j k z' : ℕ)
    (hℓ : 1 ≤ ℓ) (hm : 2 ≤ m) (hd : d < 2 ^ m) (hz' : z' < 2 ^ m)
    (hsep : EHSeparating m ℓ j)
    (hdgood : EHGoodPair m ℓ d j k) (hz'good : EHGoodPair m ℓ z' j k) :
    z' = d := by
  by_contra hne
  have hzZ : (z' : ℤ) < 2 ^ m := by exact_mod_cast hz'
  have hdZ : (d : ℤ) < 2 ^ m := by exact_mod_cast hd
  have hδne : ((z' : ℤ) - d) ≠ 0 := by intro h; exact hne (by omega)
  have hδlt : |(z' : ℤ) - d| < 2 ^ m := by rw [abs_lt]; omega
  -- the good residues of `z'` and `d` differ by `{(z'−d)·j}`
  have hAB : ((z' : ℤ) - d) * (j : ℤ)
      = ((z' : ℤ) * j + 2 ^ m * k) - ((d : ℤ) * j + 2 ^ m * k) := by ring
  have hnw : 4 * (2 : ℤ) ^ (m - 2) < (2 : ℤ) ^ (ℓ + m) := by
    have h1 : (4 : ℤ) * 2 ^ (m - 2) = 2 ^ m := by
      rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
    rw [h1]
    exact pow_lt_pow_right₀ (by norm_num) (by omega)
  have hbound : |cresid (((z' : ℤ) - d) * j) (2 ^ (ℓ + m))| ≤ 2 ^ (m - 1) := by
    rw [hAB]
    have hsub := cresid_sub_le ((z' : ℤ) * j + 2 ^ m * k) ((d : ℤ) * j + 2 ^ m * k)
      (2 ^ (ℓ + m)) (2 ^ (m - 2)) (by positivity) hz'good hdgood hnw
    have h2 : (2 : ℤ) * 2 ^ (m - 2) = 2 ^ (m - 1) := by
      have he : m - 1 = (m - 2) + 1 := by omega
      rw [he, pow_succ]; ring
    rwa [h2] at hsub
  exact absurd (hsep ((z' : ℤ) - d) hδne hδlt) (by linarith)

/-- **The recovery FUNCTION of the measurement.**  From an outcome `(j,k)`, `ehRecover` returns the
    (unique, when `j` is separating) short candidate `z < 2^m` that forms a good pair — a genuine
    function of the *measurement data*, not the constant `fun _ => d`.  (Defined by choice, i.e. not
    the efficient 2-D lattice algorithm — see the file header.) -/
noncomputable def ehRecover (m ℓ j k : ℕ) : ℕ :=
  if h : ∃ z, z < 2 ^ m ∧ EHGoodPair m ℓ z j k then h.choose else 0

/-- **★ THE RECOVERY IS CORRECT.**  On a good outcome for the true short DL `d` with a SEPARATING
    `j`, the measurement-derived `ehRecover m ℓ j k` equals `d`.  This replaces the idealized
    `hrecover := fun _ => d` with a genuine `latticePostProcess`-style function that PROVABLY recovers
    `d` from `(j,k)` — the determination the idealization lacked. -/
theorem ehRecover_eq_d (m ℓ d j k : ℕ)
    (hℓ : 1 ≤ ℓ) (hm : 2 ≤ m) (hd : d < 2 ^ m)
    (hsep : EHSeparating m ℓ j) (hdgood : EHGoodPair m ℓ d j k) :
    ehRecover m ℓ j k = d := by
  have hex : ∃ z, z < 2 ^ m ∧ EHGoodPair m ℓ z j k := ⟨d, hd, hdgood⟩
  unfold ehRecover
  rw [dif_pos hex]
  obtain ⟨hz'lt, hz'good⟩ := hex.choose_spec
  exact eh_recovery_unique m ℓ d j k hex.choose hℓ hm hd hz'lt hsep hdgood hz'good

#print axioms eh_recovery_unique
#print axioms ehRecover_eq_d

end FormalRV.Shor.EkeraHastad.EHRecovery
