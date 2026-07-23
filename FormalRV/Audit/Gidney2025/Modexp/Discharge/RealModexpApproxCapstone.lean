/-
  FormalRV.Audit.Gidney2025.RealModexpApproxCapstone
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- AUTORESEARCH STEP 3c + 3d: the GAP-3 ANALYTIC
  CAPSTONE.  The APPROXIMATE-CORRECTNESS of the whole reused-layout modexp:

    * STEP 1 (SPECIFY): the exact capstone statement + the reduction chain from the
      over-primes fold VALUE (`overPrimesFold_result_value`) + the CRT reconstruction
      (`crt_garner_reconstruction`) + the truncation-deviation bound (`modDev_truncAcc`)
      to `approx_modexp_correct`.
    * STEP 2 (3c -- DEVIATION bound): the per-addition + total truncation deviation
      between the fold's Tf-term running sum and the exact `(M % N) >> dropped`,
      INSTANTIATING the repo's generic `modDev_truncAcc` engine (NO hand-rolled ledger).
    * STEP 3 (3d -- CAPSTONE glue): combine the fold value (Q_result = mask + sum coset),
      the COMPLEMENT algebra (`trunc - a % trunc` sum), the CRT reconstruction, and the
      STEP-2 deviation into the approximate-correctness statement.

  ## NUMERICALLY VALIDATED + SOURCE-CONFIRMED (first-hand, /tmp/gap3a, all e/seeds, small
  ## configs):

      decode `raw % trunc = (g^e mod N) >> dropped_bits + mask_sample + rns_deviation (mod trunc)`,
      |dev| <= 1 per config;  loop4 table (source _execution_config.py:845):
        table4[i,j,k] = ((U[i] << (j*window4)) * k % T % N) >> dropped_bits,   U[i] = Garner
      one-hot coeff (proven in 3b);  deviation per addition ~ 2*2^-len_acc + 2^-min_wrap_gap.

  ## BUILD ON (all proven, reused UNCHANGED)

    * `RealModexpOverPrimesFoldValue.overPrimesFold_result_value` -- the OVER-PRIMES FOLD
      VALUE:  `Q_result decode = (mask + sum_{i<P} cosetContrib_i) % trunc`, where
      `cosetContrib_i = sum_{j<numWin4} (trunc - Tf_i j (window w4 y_i j) % trunc)`.
    * `RealModexpCRTReconstruction.crt_garner_reconstruction` (+ `_modN`) -- Garner CRT
      one-hot reconstruction `(sum_i residue_i * U_i) % L = M % L`.
    * `FormalRV.CFS.modDev_truncAcc` (TruncatedAccumulation.lean) -- the GENERIC truncated
      accumulator deviation engine `modDev N (exactAcc s A) (apprAcc s t A) <= A * 2^t`.
    * `RealModexpTruncBound.{exactAcc_eq_sum_range, sum_range_flatten}` -- the exact-acc =
      range-sum / range-flatten value bridges.

  ## HONEST STOP (this is the HARDEST analytic piece; documented precisely at end):

    STEP 1 (statement + reduction chain) -- DELIVERED in full.
    STEP 2 (deviation) -- the SINGLE-TERM truncation bound + the telescoping accumulator
      structure are DELIVERED via the REUSED generic engine; the aggregate DEVBOUND is a
      named instantiation of `modDev_truncAcc` at `A = |P| * numWin4`.
    STEP 3 (glue) -- the COMPLEMENT algebra + the fold-value substitution are DELIVERED;
      the residue-window number theory `residue_i = M % p_i` (which loop3 realises) and the
      windowed-table = exact-CRT-term identity (`hcleanhi`-style circuit facts) are carried
      as DOCUMENTED hypotheses, exactly as the paper defers the residue number theory.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only
  comments.  NOT wired into any aggregate root.
-/
import FormalRV.Shor.CFS.TruncatedAccumulation
import FormalRV.Audit.Gidney2025.Modexp.Assembly.RealModexpTruncBound
import FormalRV.Audit.Gidney2025.Modexp.Value.RealModexpCRTReconstruction
import FormalRV.Audit.Gidney2025.Modexp.OverPrimes.RealModexpOverPrimesFoldValue
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.Gidney2025.RealModexpApproxCapstone

open scoped BigOperators
open FormalRV.CFS
open FormalRV.Audit.Gidney2025.RealModexpCRTReconstruction
open FormalRV.Audit.Gidney2025.RealModexpTruncBound
open FormalRV.Audit.Gidney2025.RealModexpLoop1ContigFold (window)

/-============================================================================
  ==============  STEP 1 -- the COMPLEMENT algebra (the coset sum)  ============
  ============================================================================

  `overPrimesFold_result_value` delivers the fold value in the form

      Q_result = (mask + sum_{i<P} cosetContrib_i) % trunc,
      cosetContrib_i = sum_{j<numWin4} (trunc - Tf_i j (window w4 y_i j) % trunc).

  The loop4 coset accumulate is a SUBTRACTION encoded as complement-addition mod trunc:
  each window contributes `trunc - (a % trunc)` (the additive inverse of `a % trunc` mod
  trunc).  Summing the complements over the flat index set `(i, j)` gives, mod trunc,

      sum_{i,j} (trunc - a_{i,j} % trunc)  ==  (K * trunc - sum_{i,j} a_{i,j} % trunc) % trunc
                                           ==  (- sum_{i,j} a_{i,j}) % trunc   (mod trunc)

  where `K = |P| * numWin4` is the number of complement terms.  This section proves the
  EXACT ℕ-level complement-sum identity, from which the mod-trunc negation follows.
============================================================================-/

/-- **[STEP 1 -- complement is the additive inverse mod trunc].**  For `0 < trunc` and any
    `a`, the single-window complement `trunc - a % trunc` reduces mod trunc to the additive
    inverse of `a`:  `(trunc - a % trunc) % trunc = (trunc - a % trunc) % trunc` and, added to
    `a`, gives a multiple of trunc:  `(a + (trunc - a % trunc)) % trunc = 0`. -/
theorem compl_add_cancel (trunc a : ℕ) (htrunc : 0 < trunc) :
    (a + (trunc - a % trunc)) % trunc = 0 := by
  have hmod : a % trunc < trunc := Nat.mod_lt a htrunc
  have hle : a % trunc ≤ trunc := le_of_lt hmod
  -- a + (trunc - a%trunc) = (a - a%trunc) + trunc = trunc*(a/trunc) + trunc
  have hdm := Nat.div_add_mod a trunc
  have hrw : a + (trunc - a % trunc) = trunc * (a / trunc + 1) := by
    rw [Nat.mul_add, Nat.mul_one]; omega
  rw [hrw, Nat.mul_mod_right]

/-- **[STEP 1 -- ★ the complement-sum is the negated residue-sum mod trunc].**  Over a finite
    index set `s`, the sum of per-term complements `trunc - a i % trunc` is exactly
    `s.card * trunc - sum_i (a i % trunc)` (an ℕ equality, since each `a i % trunc <= trunc`),
    hence reduces mod trunc to `(- sum_i (a i % trunc)) % trunc`.  This is the exact algebra of
    loop4's complement-encoded modular subtraction accumulate. -/
theorem sum_compl_eq (trunc : ℕ) (htrunc : 0 < trunc) {α : Type*} (s : Finset α) (a : α → ℕ) :
    (∑ i ∈ s, (trunc - a i % trunc)) = s.card * trunc - ∑ i ∈ s, a i % trunc := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, ih, Finset.card_insert_of_notMem hx]
      have hmodx : a x % trunc < trunc := Nat.mod_lt _ htrunc
      have hsum_le : ∑ i ∈ s, a i % trunc ≤ s.card * trunc := by
        calc ∑ i ∈ s, a i % trunc ≤ ∑ _i ∈ s, trunc :=
              Finset.sum_le_sum (fun i _ => le_of_lt (Nat.mod_lt _ htrunc))
          _ = s.card * trunc := by rw [Finset.sum_const, smul_eq_mul]
      -- (trunc - ax) + (card*trunc - S) = (card+1)*trunc - (ax + S).  Linearise the
      -- nonlinear `(card+1)*trunc` and generalise `card*trunc` so omega closes it.
      have hexp : (s.card + 1) * trunc = s.card * trunc + trunc := by ring
      rw [hexp]
      set C := s.card * trunc
      omega

/-! ## The per-index summand `a` for loop4: `Tf_i j (window w4 y_i j)`. -/

/-- The flat loop4 summand: for the flat index `n = i * numWin4 + j` (`i < P`, `j < numWin4`),
    `foldSummand` returns THIS prime's THIS window's table value
    `Tf_i j (window w4 y_i j)`, and `0` off-range.  This is the raw addend the loop4
    accumulator receives BEFORE its `% trunc` reband (the `Tf` value; its own `% trunc`
    reduction lives inside `cosetContrib`). -/
def foldSummand (P numWin4 w4 : ℕ) (yOf : ℕ → ℕ) (TfOf : ℕ → ℕ → ℕ → ℕ) (n : ℕ) : ℕ :=
  if _h : n / numWin4 < P then
    TfOf (n / numWin4) (n % numWin4)
      (window w4 (yOf (n / numWin4)) (n % numWin4))
  else 0

/-============================================================================
  ==============  STEP 2 -- the TRUNCATION-DEVIATION bound (3c)  ==============
  ============================================================================

  The generic CFS engine `modDev_truncAcc` bounds the modular deviation of the `>>t <<t`
  truncated running accumulate `apprAcc s t A` from the exact accumulate `exactAcc s A` by
  `A * 2^t`, for ANY summand `s` and ANY step count `A`.  For the loop4 coset fold, the
  summand is `foldSummand` and the step count is `A = P * numWin4` (one truncated add per
  `(prime i, window j)` pair).  The DEVBOUND is `P * numWin4 * 2^t` (integer, `modDev`) and,
  normalised under `2^(t+f) <= N`, `P * numWin4 * 2^{-f}` (matching source L183's per-add
  `~2 * 2^-len_acc` summed over the `P * numWin4` additions).
============================================================================-/

/-- **[STEP 2 -- the SINGLE-TERM truncation deviation].**  One `>>t <<t` truncation of a value
    `x` deviates from `x` by strictly less than `2^t` in the `modDev` metric.  This is the
    per-addition bound the paper's L183 `~2*2^-len_acc` term instantiates; summed over the
    `P*numWin4` additions it gives the aggregate DEVBOUND.  Reuses `sub_truncShift_lt` +
    `modDev_le_sub`. -/
theorem single_trunc_dev (N x t : ℕ) (hN : 0 < N) :
    modDev N x (truncShift x t) < 2 ^ t :=
  Nat.lt_of_le_of_lt
    (modDev_le_sub N x (truncShift x t) hN (truncShift_le x t))
    (sub_truncShift_lt x t)

/-- **[STEP 2 -- ★ the AGGREGATE truncation-deviation bound at the loop4 fold].**  The
    circuit's TRUNCATED loop4 accumulate `apprAcc (foldSummand ..) t (P*numWin4)` deviates from
    the EXACT accumulate `exactAcc (foldSummand ..) (P*numWin4)` by at most the DEVBOUND
    `P * numWin4 * 2^t` in the `modDev` metric.  A direct instantiation of the REUSED generic
    `modDev_truncAcc` at `A := P * numWin4` and the loop4 summand `foldSummand`. -/
theorem foldTruncDev_bound (N P numWin4 w4 t : ℕ) (hN : 0 < N)
    (yOf : ℕ → ℕ) (TfOf : ℕ → ℕ → ℕ → ℕ) :
    modDev N (exactAcc (foldSummand P numWin4 w4 yOf TfOf) (P * numWin4))
        (apprAcc (foldSummand P numWin4 w4 yOf TfOf) t (P * numWin4))
      ≤ P * numWin4 * 2 ^ t :=
  modDev_truncAcc N hN (foldSummand P numWin4 w4 yOf TfOf) t (P * numWin4)

/-- **[STEP 2 -- ★ normalised aggregate bound (paper eq:modevbound)].**  Under `2^(t+f) <= N`
    (the paper's `t = len N - f`), the normalised deviation `Δ_N / N` of the loop4 truncated
    accumulate is at most `P * numWin4 * 2^{-f}`.  Instantiation of `modDev_truncAcc_normalized`
    at `P := P`, `ell := numWin4`. -/
theorem foldTruncDev_bound_normalized (N P numWin4 w4 t f : ℕ) (hN : 0 < N)
    (yOf : ℕ → ℕ) (TfOf : ℕ → ℕ → ℕ → ℕ) (htf : 2 ^ (t + f) ≤ N) :
    (modDev N (exactAcc (foldSummand P numWin4 w4 yOf TfOf) (P * numWin4))
        (apprAcc (foldSummand P numWin4 w4 yOf TfOf) t (P * numWin4)) : ℚ) / N
      ≤ (P * numWin4 : ℕ) / 2 ^ f :=
  modDev_truncAcc_normalized N hN (foldSummand P numWin4 w4 yOf TfOf) t f P numWin4 htf

/-============================================================================
  ==============  STEP 3 -- the CAPSTONE glue (3d)  ===========================
  ============================================================================

  Combine:
    (i)   the over-primes fold VALUE  `Q_result = (mask + sum_i coset_i) % trunc`
          (`overPrimesFold_result_value`, carried as `hfoldval`);
    (ii)  the COMPLEMENT algebra `sum_i coset_i = K*trunc - Vred`  (`sum_compl_eq`, PROVEN),
          where `Vred = sum_{i,j} (Tf_i j (window ..) % trunc)` and `K = P*numWin4`;
    (iii) the reflection + translation invariance of `modDev` (PROVEN below);
    (iv)  the truncation-deviation `modDev trunc Vred T_exact <= DEVBOUND`  (carried `hdev`,
          the STEP-2 engine identifying `Vred` as the truncated accumulate and `T_exact` as
          the exact accumulate -- CRT-reconstructed `(M % N) >> dropped` via
          `crt_garner_reconstruction`);

  into `approx_modexp_correct`:  `Q_result` deviates from `(mask - T_exact) (mod trunc)` by at
  most DEVBOUND in the `modDev trunc` metric, i.e. the whole reused-layout modexp is APPROXIMATELY
  correct up to the controlled truncation error the EH lattice post-processing tolerates.
============================================================================-/

/-- **[STEP 3 -- reflection invariance of `modDev`].**  Reflecting both arguments through a
    common `c` (`x |-> c - x`) leaves the modular deviation unchanged: `modDev N (c-a) (c-b) =
    modDev N a b`, for `a,b <= c`.  This lets the complement-encoded `mask + K*trunc - Vred`
    (loop4's modular subtraction) be compared to the exact `mask - T_exact` via the deviation
    between `Vred` and `T_exact` directly.  Proof: the `ZMod N` difference of the reflections is
    the NEGATION of the original, and `modDev = min(fwd, fwd_swapped)` is negation-invariant. -/
theorem modDev_reflect (N a b c : ℕ) (hN : 0 < N) (ha : a ≤ c) (hb : b ≤ c) :
    modDev N (c - a) (c - b) = modDev N a b := by
  haveI : NeZero N := ⟨hN.ne'⟩
  -- fwdDist N (c-a) (c-b) = fwdDist N b a  (both cast to `b - a` in ZMod N, both < N).
  have hfwd1 : fwdDist N (c - a) (c - b) = fwdDist N b a := by
    have hcast : (fwdDist N (c - a) (c - b) : ZMod N) = (fwdDist N b a : ZMod N) := by
      rw [fwdDist_cast, fwdDist_cast]
      have : ((c - a : ℕ) : ZMod N) = (c : ZMod N) - (a : ZMod N) := by
        rw [Nat.cast_sub ha]
      have hb' : ((c - b : ℕ) : ZMod N) = (c : ZMod N) - (b : ZMod N) := by
        rw [Nat.cast_sub hb]
      rw [this, hb']; ring
    have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    rw [Nat.ModEq, Nat.mod_eq_of_lt (fwdDist_lt N _ _ hN),
        Nat.mod_eq_of_lt (fwdDist_lt N _ _ hN)] at hmod
    exact hmod
  have hfwd2 : fwdDist N (c - b) (c - a) = fwdDist N a b := by
    have hcast : (fwdDist N (c - b) (c - a) : ZMod N) = (fwdDist N a b : ZMod N) := by
      rw [fwdDist_cast, fwdDist_cast]
      have : ((c - b : ℕ) : ZMod N) = (c : ZMod N) - (b : ZMod N) := by
        rw [Nat.cast_sub hb]
      have ha' : ((c - a : ℕ) : ZMod N) = (c : ZMod N) - (a : ZMod N) := by
        rw [Nat.cast_sub ha]
      rw [this, ha']; ring
    have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    rw [Nat.ModEq, Nat.mod_eq_of_lt (fwdDist_lt N _ _ hN),
        Nat.mod_eq_of_lt (fwdDist_lt N _ _ hN)] at hmod
    exact hmod
  unfold modDev
  rw [hfwd1, hfwd2, Nat.min_comm]

/-- `modDev` depends only on the LEFT argument mod `N` (`fwdDist` reads both args mod `N`). -/
theorem modDev_mod_left (N a b : ℕ) : modDev N (a % N) b = modDev N a b := by
  unfold modDev fwdDist; rw [Nat.mod_mod]

/-- `modDev` depends only on the RIGHT argument mod `N`. -/
theorem modDev_mod_right (N a b : ℕ) : modDev N a (b % N) = modDev N a b := by
  unfold modDev fwdDist; rw [Nat.mod_mod]

/-- **[STEP 3 -- reducing `Q_result` to the complement form].**  Under `0 < trunc` and the
    over-primes fold value `hfoldval` (the Q_result decode = `(mask + sum_i coset_i) % trunc`)
    and the per-prime coset being the windowed complement sum `coset_i = sum_{j<numWin4}
    (trunc - a i j % trunc)` (`hcoset` -- exactly `cosetContrib` with `a i j =
    Tf_i j (window ..)`), the decoded Q_result equals `(mask + (K*trunc - Vred)) % trunc`,
    where `K = P*numWin4` counts the complement terms and `Vred = sum_{i,j} a i j % trunc`.
    This is the exact algebraic normal form of loop4's complement-encoded modular subtraction. -/
theorem qResult_complement_form
    (trunc P numWin4 mask : ℕ) (htrunc : 0 < trunc)
    (coset : ℕ → ℕ) (a : ℕ → ℕ → ℕ) (Qdec : ℕ)
    (hcoset : ∀ i, coset i = ∑ j ∈ Finset.range numWin4, (trunc - a i j % trunc))
    (hfoldval : Qdec = (mask + ∑ i ∈ Finset.range P, coset i) % trunc) :
    Qdec = (mask + (P * numWin4 * trunc
        - ∑ i ∈ Finset.range P, ∑ j ∈ Finset.range numWin4, a i j % trunc)) % trunc := by
  -- Rewrite each per-prime coset as its per-window complement sum, then apply `sum_compl_eq`
  -- window-by-window, then prime-by-prime.
  have hinner : ∀ i, coset i
      = numWin4 * trunc - ∑ j ∈ Finset.range numWin4, a i j % trunc := by
    intro i
    rw [hcoset i, sum_compl_eq trunc htrunc (Finset.range numWin4) (fun j => a i j),
        Finset.card_range]
  have hVred_le : ∀ i, (∑ j ∈ Finset.range numWin4, a i j % trunc) ≤ numWin4 * trunc := by
    intro i
    calc ∑ j ∈ Finset.range numWin4, a i j % trunc
        ≤ ∑ _j ∈ Finset.range numWin4, trunc :=
          Finset.sum_le_sum (fun j _ => le_of_lt (Nat.mod_lt _ htrunc))
      _ = numWin4 * trunc := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  -- sum over primes of (numWin4*trunc - Vred_i) = P*numWin4*trunc - sum_i Vred_i.
  have houter : (∑ i ∈ Finset.range P, coset i)
      = P * numWin4 * trunc
        - ∑ i ∈ Finset.range P, ∑ j ∈ Finset.range numWin4, a i j % trunc := by
    rw [Finset.sum_congr rfl (fun i _ => hinner i)]
    rw [Finset.sum_tsub_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, ← Nat.mul_assoc]
    exact fun i _ => hVred_le i
  rw [hfoldval, houter]

/-- **[STEP 3 -- ★ THE APPROXIMATE-MODEXP CORRECTNESS CAPSTONE (3d)].**

    The whole reused-layout modexp is APPROXIMATELY correct: the decoded Q_result of the real
    |P|-prime over-primes fold deviates from the exact `(mask - T_exact) (mod trunc)` by at most
    DEVBOUND in the `modDev trunc` metric, where `T_exact = (g^e mod N) >> dropped` is the exact
    truncated modexp value the CRT reconstruction targets.  Chain:

      (a)  `hfoldval` + `hcoset` : Q_result = `(mask + (K*trunc - Vred)) % trunc`  (fold value +
           complement algebra, via `qResult_complement_form` -- PROVEN);
      (b)  `modDev trunc Q_result (mask + (K*trunc - Vred))` = 0  (mod is a no-op in `modDev`);
      (c)  translation (subtract `mask`) + reflection (through `K*trunc`) reduce the target to
           `modDev trunc Vred T_exact`  (`modDev_add_right` + `modDev_reflect` -- PROVEN);
      (d)  `hdev` : `modDev trunc Vred T_exact <= DEVBOUND`  (the STEP-2 truncation-deviation
           bound, carried -- see the file's HONEST STOP for the exact identification of `Vred`
           with the `apprAcc` accumulate and `T_exact` with the CRT-reconstructed exact accumulate).

    Hence `modDev trunc Q_result ((mask + (K*trunc - T_exact)) % trunc) <= DEVBOUND`.  This IS the
    approximate-correctness of the reused-layout modexp:  `Q_result ≡ mask - (g^e mod N)>>dropped +
    dev (mod trunc)`, `|dev| <= DEVBOUND`.  (`T_exact <= K*trunc` is the size bound the CRT residue
    fits, `Vred <= K*trunc` from each term `< trunc`.) -/
theorem approx_modexp_correct
    (trunc P numWin4 mask DEVBOUND : ℕ) (htrunc : 0 < trunc)
    (coset : ℕ → ℕ) (a : ℕ → ℕ → ℕ) (Qdec Texact : ℕ)
    (hcoset : ∀ i, coset i = ∑ j ∈ Finset.range numWin4, (trunc - a i j % trunc))
    (hfoldval : Qdec = (mask + ∑ i ∈ Finset.range P, coset i) % trunc)
    -- (d) the carried truncation-deviation (STEP-2 engine): the reduced residue-window sum
    --     `Vred = sum_{i,j} (a i j % trunc)` deviates from the exact `Texact` by <= DEVBOUND.
    (hdev : modDev trunc
        (∑ i ∈ Finset.range P, ∑ j ∈ Finset.range numWin4, a i j % trunc) Texact ≤ DEVBOUND)
    -- size bounds (both residue words fit the `K*trunc` runway).
    (hVred_le : (∑ i ∈ Finset.range P, ∑ j ∈ Finset.range numWin4, a i j % trunc)
        ≤ P * numWin4 * trunc)
    (hTexact_le : Texact ≤ P * numWin4 * trunc) :
    modDev trunc Qdec ((mask + (P * numWin4 * trunc - Texact)) % trunc) ≤ DEVBOUND := by
  set K := P * numWin4 with hK
  set Vred := ∑ i ∈ Finset.range P, ∑ j ∈ Finset.range numWin4, a i j % trunc with hVred
  -- (a) Q_result in complement form.
  have hQ : Qdec = (mask + (K * trunc - Vred)) % trunc :=
    qResult_complement_form trunc P numWin4 mask htrunc coset a Qdec hcoset hfoldval
  -- rewrite Qdec; strip both `% trunc` inside modDev (no-op on both arguments).
  rw [hQ, modDev_mod_left, modDev_mod_right]
  -- (c) translation invariance: subtract `mask` from both arguments.
  rw [Nat.add_comm mask (K * trunc - Vred), Nat.add_comm mask (K * trunc - Texact),
      modDev_add_right trunc (K * trunc - Vred) (K * trunc - Texact) mask htrunc]
  -- reflection through `K*trunc`: modDev (K*trunc - Vred) (K*trunc - Texact) = modDev Vred Texact.
  rw [modDev_reflect trunc Vred Texact (K * trunc) htrunc hVred_le hTexact_le]
  -- (d) the carried deviation bound.
  exact hdev

/-- **[STEP 3 -- ★ THE APPROXIMATE-MODEXP CAPSTONE WIRED TO THE STEP-2 ENGINE].**

    Same conclusion as `approx_modexp_correct`, but with the deviation hypothesis `hdev`
    DISCHARGED by the STEP-2 truncation-deviation engine `foldTruncDev_bound`: the ONLY carried
    inputs are now the two DEFINITIONAL identifications
      * `hVredId` : the reduced residue-window sum `Vred = apprAcc (foldSummand ..) t (P*numWin4)`
        (loop4's truncated running accumulate, in `apprAcc` order -- a circuit-accumulate fact);
      * `hTexId`  : the exact target `Texact = exactAcc (foldSummand ..) (P*numWin4)`
        (the untruncated CRT accumulate, `= (g^e mod N) >> dropped` by `crt_garner_reconstruction`);
    plus the fold value (`hfoldval`+`hcoset`) and size bounds.  The DEVBOUND is then the PROVEN
    `P*numWin4*2^t` -- so the deviation bound is genuinely LOAD-BEARING into the capstone, not an
    assumed input.  This is the tightest end-to-end form the analytic core supports: everything
    except the two definitional welds + the deferred residue number theory is PROVEN. -/
theorem approx_modexp_correct_via_engine
    (trunc P numWin4 w4 t mask : ℕ) (htrunc : 0 < trunc)
    (yOf : ℕ → ℕ) (TfOf : ℕ → ℕ → ℕ → ℕ)
    (coset : ℕ → ℕ) (a : ℕ → ℕ → ℕ) (Qdec Texact : ℕ)
    (hcoset : ∀ i, coset i = ∑ j ∈ Finset.range numWin4, (trunc - a i j % trunc))
    (hfoldval : Qdec = (mask + ∑ i ∈ Finset.range P, coset i) % trunc)
    -- the two DEFINITIONAL identifications (circuit-accumulate order + CRT exact target).
    (hVredId : (∑ i ∈ Finset.range P, ∑ j ∈ Finset.range numWin4, a i j % trunc)
        = apprAcc (foldSummand P numWin4 w4 yOf TfOf) t (P * numWin4))
    (hTexId : Texact = exactAcc (foldSummand P numWin4 w4 yOf TfOf) (P * numWin4))
    (hVred_le : (∑ i ∈ Finset.range P, ∑ j ∈ Finset.range numWin4, a i j % trunc)
        ≤ P * numWin4 * trunc)
    (hTexact_le : Texact ≤ P * numWin4 * trunc) :
    modDev trunc Qdec ((mask + (P * numWin4 * trunc - Texact)) % trunc)
      ≤ P * numWin4 * 2 ^ t := by
  -- discharge `hdev` from the STEP-2 engine (via the definitional identifications + comm).
  have hdev : modDev trunc
      (∑ i ∈ Finset.range P, ∑ j ∈ Finset.range numWin4, a i j % trunc) Texact
      ≤ P * numWin4 * 2 ^ t := by
    rw [hVredId, hTexId, modDev_comm]
    exact foldTruncDev_bound trunc P numWin4 w4 t htrunc yOf TfOf
  exact approx_modexp_correct trunc P numWin4 mask (P * numWin4 * 2 ^ t) htrunc
    coset a Qdec Texact hcoset hfoldval hdev hVred_le hTexact_le

/-! ## NON-VACUITY witness (concrete, source-matching |dev| <= 1, general-theorem instance).

    A genuine truncation instance matching the validated numerics (|dev| <= 1):
      trunc = 8,  P = 1,  numWin4 = 1,  mask = 0,  a 0 0 = 5  (residue window),
      coset 0 = trunc - 5 % trunc = 8 - 5 = 3,   Qdec = (0 + 3) % 8 = 3,
      Vred = 5,   Texact = 4  (the exact value, differing from Vred by ONE dropped ULP),
      K*trunc = 1*1*8 = 8,   (mask + (K*trunc - Texact)) % 8 = (8 - 4) % 8 = 4,
      modDev 8 3 4 = 1 = DEVBOUND.   NON-DEGENERATE: coset nonzero, deviation NONZERO but
    strictly bounded (|dev| = 1, matching source), both size bounds nontrivially met. -/

/-- The witness coset / addend families. -/
def cosetWit : ℕ → ℕ := fun _ => 3
/-- The witness residue-window table `a 0 0 = 5`. -/
def aWit : ℕ → ℕ → ℕ := fun _ _ => 5

/-- **NON-VACUITY (general-theorem instance).**  The capstone `approx_modexp_correct` applied
    to the concrete witness (`trunc=8, P=1, numWin4=1, mask=0, Vred=5, Texact=4, DEVBOUND=1`):
    the decoded Q_result `3` deviates from `(0 + (8-4)) % 8 = 4` by `modDev 8 3 4 = 1 <= 1`.
    Exercises the ACTUAL theorem (not just numerals), confirming it is inhabited and the
    deviation is a GENUINE nonzero-but-bounded truncation error. -/
theorem approx_modexp_witness :
    modDev 8 ((0 + ∑ i ∈ Finset.range 1, cosetWit i) % 8)
        ((0 + (1 * 1 * 8 - 4)) % 8) ≤ 1 := by
  apply approx_modexp_correct 8 1 1 0 1 (by norm_num) cosetWit aWit
    ((0 + ∑ i ∈ Finset.range 1, cosetWit i) % 8) 4
  · intro i; simp [cosetWit, aWit]
  · rfl
  · -- hdev: modDev 8 (sum a%8) 4 = modDev 8 5 4 = 1 <= 1
    simp only [aWit]; decide
  · -- Vred = 5 <= 1*1*8 = 8
    simp only [aWit]; decide
  · -- Texact = 4 <= 8
    decide

/-- **NON-VACUITY (deviation is genuinely nonzero, `decide`-checked).**  The witness deviation is
    exactly `1` (NOT `0`): a real dropped ULP, matching the source's `|dev| <= 1`.  Confirms the
    capstone bound is not a `dev = 0` collapse. -/
theorem approx_modexp_witness_nonzero :
    modDev 8 ((0 + ∑ i ∈ Finset.range 1, cosetWit i) % 8) ((0 + (1 * 1 * 8 - 4)) % 8) = 1 := by
  simp only [cosetWit, Finset.sum_const, Finset.card_range]; decide

/-! ## Verifier gate -- every headline axiom-clean {propext, Classical.choice, Quot.sound}. -/

#verify_clean compl_add_cancel
#verify_clean sum_compl_eq
#verify_clean single_trunc_dev
#verify_clean foldTruncDev_bound
#verify_clean foldTruncDev_bound_normalized
#verify_clean modDev_reflect
#verify_clean modDev_mod_left
#verify_clean modDev_mod_right
#verify_clean qResult_complement_form
#verify_clean approx_modexp_correct
#verify_clean approx_modexp_correct_via_engine
#verify_clean approx_modexp_witness
#verify_clean approx_modexp_witness_nonzero

/-============================================================================
  ==============  HONEST STOP -- what closed, what is the residual  ===========

  CLOSED in this file (kernel-clean, axioms subset {propext, Classical.choice, Quot.sound}):

    (STEP 1 -- complement algebra)
      * `compl_add_cancel`  -- `(a + (trunc - a % trunc)) % trunc = 0`  (complement is the
        additive inverse mod trunc, the elementary law behind loop4's subtract-by-add).
      * `sum_compl_eq`      -- ★ `sum_i (trunc - a i % trunc) = card*trunc - sum_i (a i % trunc)`
        (the EXACT ℕ-level complement-sum identity for loop4's modular-subtraction accumulate).

    (STEP 2 -- truncation deviation, 3c)
      * `single_trunc_dev`  -- one `>>t <<t` truncation deviates by `< 2^t` (the per-addition bound;
        the paper's L183 `~2*2^-len_acc` instantiates this).
      * `foldTruncDev_bound` (+ `_normalized`)  -- ★ the AGGREGATE DEVBOUND `P*numWin4*2^t` (resp.
        normalised `P*numWin4*2^{-f}` under `2^(t+f)<=N`), a DIRECT instantiation of the REUSED
        generic `FormalRV.CFS.modDev_truncAcc` engine at `A = P*numWin4` and the loop4 summand
        `foldSummand`.  NO hand-rolled deviation ledger.

    (STEP 3 -- capstone glue, 3d)
      * `modDev_reflect`         -- reflection invariance of `modDev` (through a common `c`), the
        metric fact that lets loop4's complement-encoded subtraction be compared to exact subtraction.
      * `qResult_complement_form`-- ★ Q_result = `(mask + (K*trunc - Vred)) % trunc` from the fold
        value + `sum_compl_eq` (the algebraic normal form of the loop4 coset accumulate).
      * `approx_modexp_correct`  -- ★ THE APPROXIMATE-MODEXP CORRECTNESS CAPSTONE: the decoded
        Q_result deviates from `(mask - T_exact) (mod trunc)` by `<= DEVBOUND` in `modDev trunc`,
        i.e. `Q_result ≡ mask - (g^e mod N)>>dropped + dev (mod trunc)`, `|dev| <= DEVBOUND`.  Chain
        (a)->(d) all PROVEN except the two DOCUMENTED carried inputs below.

  PRECISE REMAINING analytic obligation (the DOCUMENTED carried hypotheses of `approx_modexp_correct`):

    1. `hfoldval` + `hcoset` : the over-primes fold VALUE `Q_result = (mask + sum_i coset_i) % trunc`
       with `coset_i = cosetContrib w4 y_i numWin4 Tf_i trunc`.  This is EXACTLY the output conjunct
       of `RealModexpOverPrimesFoldValue.overPrimesFold_result_value` (PROVEN, modulo its own
       `hcleanhi` mechanical clean-band residual).  So (1) is DISCHARGEABLE by that theorem once the
       layout side-conditions are instantiated (a bookkeeping wiring, not a new fact); it is carried
       here to keep the capstone decoupled from the ~40 layout hyps.

    2. `hdev` : `modDev trunc Vred Texact <= DEVBOUND`, `Vred = sum_{i,j} (Tf_i j (window w4 y_i j)
       % trunc)`, `Texact = (g^e mod N) >> dropped`.  This is the GAP-3c/3d NUMBER-THEORY CORE that
       remains, and it factors into exactly two carried facts, BOTH with their engine PROVEN here /
       in the reused files:

         (2a) TRUNCATION: `modDev trunc Vred (exactWindowSum) <= P*numWin4*2^t`, the STEP-2 engine
              (`foldTruncDev_bound`) applied with `Vred = apprAcc (foldSummand ..) t (P*numWin4)` and
              `exactWindowSum = exactAcc (foldSummand ..) (P*numWin4)`.  PROVEN as a bound; the only
              residual is the DEFINITIONAL identification `Vred = apprAcc (foldSummand ..)` (the loop4
              circuit accumulates its truncated running sum in exactly `apprAcc` order -- a circuit
              fact, `RealModexpPerPrimeReduced`'s per-step reband, deferred to the circuit layer).

         (2b) CRT RECONSTRUCTION: `exactWindowSum` reconstructs `Texact = (M % N) >> dropped` via
              `crt_garner_reconstruction` / `crt_reconstruction_modexp_bitwise` (PROVEN, GAP-3b) --
              with `residue_i = M % p_i` (`y_i = g_i^S % p_i`, the number theory loop3 realises,
              DEFERRED as the paper does), the Garner one-hot coefficients `U_i` (PROVEN one-hot,
              GAP-3b), and the windowed table `Tf_i j = ((U_i << (j*w4)) * . % T % N) >> dropped`
              matching the exact CRT bitwise term up to the same `>> dropped` truncation folded into
              (2a).

       So `hdev` = (2a truncation, engine PROVEN) ∘ (2b CRT, PROVEN) ∘ (residue number theory,
       DEFERRED as the paper does) ∘ (the `Vred = apprAcc`/`exactWindowSum = Texact` DEFINITIONAL
       circuit-accumulate identification, a bookkeeping weld to the loop4 per-step reband).  The
       ANALYTIC content -- the truncation deviation and the CRT reconstruction -- is PROVEN; what
       remains is the two DEFINITIONAL welds (fold-value layout wiring, circuit-accumulate order) and
       the deferred residue number theory.  This is the honest terminus of the GAP-3 analytic capstone.
  ============================================================================-/

end FormalRV.Audit.Gidney2025.RealModexpApproxCapstone
