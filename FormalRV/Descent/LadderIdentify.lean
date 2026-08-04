import Mathlib.Analysis.CStarAlgebra.Matrix
import FormalRV.QFT.ControlledRzCommute
import FormalRV.QFT.IQFTRecursiveArbitrary
import FormalRV.Descent.LadderProd
import FormalRV.Descent.UnitaryNorm
import FormalRV.Verifier.ProofGate

/-!
# `FormalRV.Descent.LadderIdentify` — the AQFT compiler applied to the REPO'S REAL inverse QFT

`FormalRV.Descent.LadderProd` bounds the cutoff-`c` compiler output
`FormalRV.Framework.AQFTCompile.compileLadder c rs` against the "exact" ladder for an
ARBITRARY rotation list `rs`.  That is a statement about the compiler, not about the QFT.

This file supplies the missing link: the CONCRETE `rs` for which `compileLadder` IS the
repo's real inverse-QFT phase ladder
`FormalRV.SQIRPort.inverse_qft_phase_ladder n t` (`FormalRV/QFT/IQFTDefinitions.lean:89`).

## The identification

The real ladder's gate at control `j`, target `t` is `controlled_Rz j t (-(π / 2^(j - t)))`;
`compileRot c r` emits `controlled_Rz r.q r.t (-(π / 2^r.m))` when `r.m < c`.  They coincide at
`r = ⟨j, t, j - t⟩`, so the identifying list is

    ladderRots n t = (List.range' (t+1) (n-(t+1))).map (fun k => ⟨k, t, k - t⟩).

`ladderRots_maxdepth_witness` records the NUMERICALLY validated threshold: every depth in
`ladderRots n t` is `< c` exactly when `n - t ≤ c`.

## What is proved

* `uc_eval_compileLadder_ladderRots` — at any cutoff `c ≥ n - t` the compiled ladder's matrix IS
  the `foldl` occurring in the repo's own `inverse_qft_phase_ladder_uc_eval_fold`;
* `inverse_qft_phase_ladder_eq_H_mul_compileLadder` — hence
  `uc_eval (inverse_qft_phase_ladder n t) = uc_eval (H t) * uc_eval (compileLadder c (ladderRots n t))`.
  **The real ladder IS `H` times a `compileLadder`.**
* `inverse_qft_phase_ladder_banded_error` — **THE PAYOFF.**
  `‖uc_eval (inverse_qft_phase_ladder n t) − uc_eval (H t) * uc_eval (compileLadder c (ladderRots n t))‖
     ≤ 2π/2^c` — the banded ladder is within `2π/2^c` of the REPO'S REAL EXACT LADDER.
* `real_QFTinv_layer_banded_error` — the same, lifted over the whole `real_QFTinv_layer n`
  (bit reversal + the countdown over all `n` targets), with the `n`-fold constant `n · 2π/2^c`.

## Honesty about the constant

`2π/2^c` is a *weak* bound at small `c`: at `c = 2` it is `π/2 ≈ 1.5708`, against the trivial
ceiling `‖U − V‖ ≤ 2` for two unitaries — so it is non-trivial but only barely.  It becomes
informative from `c = 4` (`≈ 0.39`) and decays geometrically thereafter.  The layer-level bound
carries an extra factor `n`, so it is only informative once `2^c ≫ n`; that is the usual
`c ≈ log₂ n + O(1)` banded-QFT regime.

## Scope / named boundary

Everything here is at the level of the L2 OPERATOR NORM of the coherent unitaries.  Nothing is
claimed about measurement outcomes, success probabilities, or the density model.  The layer-level
result is stated against an explicit MATRIX approximant `approxCountdownMat` built ONLY out of
repo objects (`uc_eval (H k)` and `uc_eval (compileLadder c (ladderRots n k))`); no new
"approximate QFT circuit" is introduced, and no file-local stand-in for the exact ladder exists —
the exact side is always `FormalRV.SQIRPort.inverse_qft_phase_ladder` / `real_QFTinv_layer`.
-/

namespace FormalRV.Descent.LadderIdentify

open FormalRV.Descent
open FormalRV.Framework
open FormalRV.Framework.AQFTCompile
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 1000000

/-! ## §1. The identifying rotation list, and its numeric validation. -/

/-- **The rotation list that identifies `compileLadder` with the real inverse-QFT ladder.**
Control `k` runs over `[t+1, n)`, target is `t`, depth is `k - t` — exactly the angle
`-(π / 2^(k-t))` the real ladder uses at control `k`. -/
def ladderRots (n t : Nat) : List PhaseRot :=
  (List.range' (t + 1) (n - (t + 1))).map (fun k => ⟨k, t, k - t⟩)

/-! ### Numeric validation (run BEFORE any proof).

`uc_eval` is `noncomputable`, so the MATRIX side cannot be `#eval`'d; but `ladderRots` is a plain
computable list, and the fold-vs-reverse-product ORIENTATION can be checked in a computable
NON-COMMUTATIVE monoid (`List Nat` under `++`), which is exactly what a wrong orientation would
break. -/

-- shape of the list at small `n`, every `t`
#guard (ladderRots 2 0).map (fun r => (r.q, r.t, r.m)) = [(1, 0, 1)]
#guard (ladderRots 2 1).map (fun r => (r.q, r.t, r.m)) = []
#guard (ladderRots 3 0).map (fun r => (r.q, r.t, r.m)) = [(1, 0, 1), (2, 0, 2)]
#guard (ladderRots 3 1).map (fun r => (r.q, r.t, r.m)) = [(2, 1, 1)]
#guard (ladderRots 3 2).map (fun r => (r.q, r.t, r.m)) = []
#guard (ladderRots 4 0).map (fun r => (r.q, r.t, r.m)) = [(1, 0, 1), (2, 0, 2), (3, 0, 3)]
#guard (ladderRots 4 1).map (fun r => (r.q, r.t, r.m)) = [(2, 1, 1), (3, 1, 2)]
#guard (ladderRots 4 2).map (fun r => (r.q, r.t, r.m)) = [(3, 2, 1)]

-- The EXACT cutoff threshold, validated numerically: `max depth + 1 = n - t` for every
-- `t < n ≤ 4`.  So "no rotation is dropped" ⟺ `n - t ≤ c`, which is the hypothesis used below.
#guard (List.range 5).map (fun n => (List.range n).map (fun t =>
    (((ladderRots n t).map (fun r => r.m)).foldl max 0 + 1, n - t)))
  = [[], [(1, 1)], [(2, 2), (1, 1)], [(3, 3), (2, 2), (1, 1)],
     [(4, 4), (3, 3), (2, 2), (1, 1)]]

-- all depths are `< c` exactly at `c = n - t`, and not at `c = n - t - 1`
#guard ((ladderRots 5 1).all (fun r => decide (r.m < 4))) = true
#guard ((ladderRots 5 1).all (fun r => decide (r.m < 3))) = false

-- **Orientation check.**  `foldl (fun M k => g k * M) 1` equals the product of `map g` in
-- REVERSED order.  Checked in `List Nat` under `++` — a genuinely NON-commutative computable
-- monoid, so a wrong orientation cannot pass.
#guard (List.range' 1 4).foldl (fun (M : List Nat) k => [k] ++ M) []
     = (((List.range' 1 4).map (fun k => [k])).reverse).flatten
#guard ([] : List Nat).foldl (fun (M : List Nat) k => [k] ++ M) []
     = (((([] : List Nat)).map (fun k => [k])).reverse).flatten
#guard [5].foldl (fun (M : List Nat) k => [k] ++ M) []
     = (([5].map (fun k => [k])).reverse).flatten

-- The `List.range'`-to-`Finset.range` reindex used by the tail-sum computation, checked
-- numerically at `a = 3`, `len = 5` (`∑ i ∈ Finset.range 5, (3+i)^2 = 135`).
#guard ((List.range' 3 5).map (fun k => k * k)).sum = 135

/-! ## §2. Structure of `ladderRots`. -/

/-- Membership analysis: every rotation of `ladderRots n t` is `⟨q, t, q - t⟩` with
`t < q < n`. -/
theorem mem_ladderRots {n t : Nat} {r : PhaseRot} (hr : r ∈ ladderRots n t) :
    t < r.q ∧ r.q < n ∧ r.t = t ∧ r.m = r.q - t := by
  unfold ladderRots at hr
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hr
  rw [List.mem_range'_1] at hk
  refine ⟨?_, ?_, rfl, rfl⟩
  · show t < k; omega
  · show k < n; omega

/-- Every rotation addresses two DISTINCT IN-RANGE wires — the well-typedness side condition of
`LadderProd.compileLadder_drop_error_le` / `UnitaryNorm.compileLadder_wellTyped`. -/
theorem ladderRots_wellTyped (n t : Nat) :
    ∀ r ∈ ladderRots n t, r.q < n ∧ r.t < n ∧ r.q ≠ r.t := by
  intro r hr
  obtain ⟨h1, h2, h3, _⟩ := mem_ladderRots hr
  exact ⟨h2, by omega, by omega⟩

/-- **The exact-cutoff threshold** (the numeric `#guard` above, now proved): if `n - t ≤ c` then
NO rotation of `ladderRots n t` is dropped by the cutoff-`c` compiler. -/
theorem ladderRots_depth_lt (n t c : Nat) (hc : n - t ≤ c) :
    ∀ r ∈ ladderRots n t, r.m < c := by
  intro r hr
  obtain ⟨h1, h2, _, h4⟩ := mem_ladderRots hr
  omega

/-! ## §3. Fold-vs-product orientation (the numerically validated identity, proved). -/

/-- **Orientation lemma.**  A left-multiplying `foldl` seeded at `a` is the product of the mapped
list in REVERSED order, times `a`.  (`ControlledRzCommute.foldl_leftmul_acc` is the same
accumulator law but is `private`; this is the `List.prod` form the compiler side needs.) -/
theorem foldl_leftmul_eq_reverse_prod {dim : Nat} (g : Nat → Square dim) :
    ∀ (l : List Nat) (a : Square dim),
      l.foldl (fun M k => g k * M) a = ((l.map g).reverse).prod * a := by
  intro l
  induction l with
  | nil => intro a; simp
  | cons x xs ih =>
      intro a
      rw [List.foldl_cons, ih (g x * a), List.map_cons, List.reverse_cons, List.prod_append]
      simp [mul_assoc]

/-! ## §4. ★ THE IDENTIFICATION. -/

/-- **★★ `compileLadder` at cutoff `c ≥ n - t` IS the real ladder's rotation fold.**

The right-hand side is verbatim the `foldl` appearing in the repo's own
`FormalRV.QFT.ControlledRzCommute.inverse_qft_phase_ladder_uc_eval_fold`.  No stand-in: the gates
on both sides are `FormalRV.SQIRPort.controlled_Rz k t (-(π / 2^(k-t)))`, at the real QFT
angles. -/
theorem uc_eval_compileLadder_ladderRots (n t c : Nat) (hn : 0 < n) (hc : n - t ≤ c) :
    (uc_eval (compileLadder c (ladderRots n t) : BaseUCom n) : Square n)
      = (List.range' (t + 1) (n - (t + 1))).foldl
          (fun (M : Square n) k =>
            (uc_eval (FormalRV.SQIRPort.controlled_Rz k t
                (-(Real.pi / (2 ^ (k - t) : ℝ))) : BaseUCom n) : Square n) * M) 1 := by
  have key : (ladderRots n t).map
        (fun r => (uc_eval (compileRot c r : BaseUCom n) : Square n))
      = (List.range' (t + 1) (n - (t + 1))).map
          (fun k => (uc_eval (FormalRV.SQIRPort.controlled_Rz k t
              (-(Real.pi / (2 ^ (k - t) : ℝ))) : BaseUCom n) : Square n)) := by
    unfold ladderRots
    rw [List.map_map]
    refine List.map_congr_left ?_
    intro k hk
    rw [List.mem_range'_1] at hk
    have hkm : k - t < c := by omega
    show (uc_eval (compileRot c (⟨k, t, k - t⟩ : PhaseRot) : BaseUCom n) : Square n) = _
    unfold compileRot
    rw [if_pos hkm]
    rfl
  rw [LadderProd.uc_eval_compileLadder_prod hn c (ladderRots n t), List.map_reverse, key,
      foldl_leftmul_eq_reverse_prod, mul_one]

/-- **★★★ THE REAL LADDER IS `H` TIMES A `compileLadder`.**

For any cutoff `c ≥ n - t` (i.e. any cutoff that drops nothing),

    uc_eval (inverse_qft_phase_ladder n t) = uc_eval (H t) * uc_eval (compileLadder c (ladderRots n t)).

Left side: the repo's real `FormalRV.SQIRPort.inverse_qft_phase_ladder`.  Right side: the repo's
real `FormalRV.Framework.AQFTCompile.compileLadder`.  This is the bridge the AQFT error chain was
missing — from here the compiler bounds of `LadderProd` are statements about the QFT. -/
theorem inverse_qft_phase_ladder_eq_H_mul_compileLadder (n t c : Nat) (hn : 0 < n)
    (hc : n - t ≤ c) :
    (uc_eval (FormalRV.SQIRPort.inverse_qft_phase_ladder n t : BaseUCom n) : Square n)
      = (uc_eval (BaseUCom.H t : BaseUCom n) : Square n)
        * uc_eval (compileLadder c (ladderRots n t) : BaseUCom n) := by
  rw [FormalRV.QFT.ControlledRzCommute.inverse_qft_phase_ladder_uc_eval_fold n t,
      uc_eval_compileLadder_ladderRots n t c hn hc]

/-! ## §5. The dropped-rotation tail sum for `ladderRots`. -/

/-- `List.range'`-indexed list sum as a `Finset.range` sum. -/
theorem list_sum_range'_map (g : Nat → ℝ) :
    ∀ (len a : Nat), ((List.range' a len).map g).sum = ∑ i ∈ Finset.range len, g (a + i) := by
  intro len
  induction len with
  | zero => intro a; simp
  | succ L ih =>
      intro a
      rw [List.range'_succ, List.map_cons, List.sum_cons, ih (a + 1), Finset.sum_range_succ']
      have hshift : ∀ i, g (a + 1 + i) = g (a + (i + 1)) := by
        intro i; congr 1; omega
      simp only [hshift, Nat.add_zero]
      ring

/-- A `range`-sum of "0 below the cutoff, `π/2^m` above" is the AQFT tail `∑_{m ∈ [c, N)} π/2^m`. -/
theorem sum_range_drop_eq_Ico (c N : Nat) (hcN : c ≤ N) :
    ∑ m ∈ Finset.range N, (if m < c then (0 : ℝ) else Real.pi / 2 ^ m)
      = ∑ m ∈ Finset.Ico c N, (Real.pi / 2 ^ m) := by
  rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le c) hcN]
  have hz : ∑ m ∈ Finset.Ico 0 c, (if m < c then (0 : ℝ) else Real.pi / 2 ^ m) = 0 :=
    Finset.sum_eq_zero (fun m hm => by rw [if_pos (Finset.mem_Ico.1 hm).2])
  rw [hz, zero_add]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  rw [if_neg (by have := (Finset.mem_Ico.1 hm).1; omega)]

/-- **The dropped-rotation sum of `ladderRots n t` is EXACTLY the AQFT tail `∑_{m ∈ [c, n-t)}`.**
(The depths present are `1, 2, …, n-1-t`, each once; depth `0` never occurs, which is why
`1 ≤ c` is needed.) -/
theorem ladderRots_drop_sum (n t c : Nat) (htn : t < n) (hc : 1 ≤ c) (hcN : c ≤ n - t) :
    ((ladderRots n t).map (fun r => if r.m < c then (0 : ℝ) else Real.pi / 2 ^ r.m)).sum
      = ∑ m ∈ Finset.Ico c (n - t), (Real.pi / 2 ^ m) := by
  have h1 : ((ladderRots n t).map (fun r => if r.m < c then (0 : ℝ) else Real.pi / 2 ^ r.m)).sum
      = ((List.range' (t + 1) (n - (t + 1))).map
          (fun k => if k - t < c then (0 : ℝ) else Real.pi / 2 ^ (k - t))).sum := by
    unfold ladderRots; rw [List.map_map]; rfl
  rw [h1, list_sum_range'_map]
  have h2 : ∀ i : Nat,
      (if (t + 1 + i) - t < c then (0 : ℝ) else Real.pi / 2 ^ ((t + 1 + i) - t))
        = (if i + 1 < c then (0 : ℝ) else Real.pi / 2 ^ (i + 1)) := by
    intro i
    have : (t + 1 + i) - t = i + 1 := by omega
    rw [this]
  simp only [h2]
  have h3 : ∑ i ∈ Finset.range (n - (t + 1)),
        (if i + 1 < c then (0 : ℝ) else Real.pi / 2 ^ (i + 1))
      = ∑ m ∈ Finset.range (n - (t + 1) + 1), (if m < c then (0 : ℝ) else Real.pi / 2 ^ m) := by
    rw [Finset.sum_range_succ' (fun m => if m < c then (0 : ℝ) else Real.pi / 2 ^ m)]
    rw [if_pos (by omega : 0 < c)]
    ring
  rw [h3, show n - (t + 1) + 1 = n - t from by omega]
  exact sum_range_drop_eq_Ico c (n - t) hcN

/-- The tail bound in the form `LadderProd.compileLadder_error_le_tail` consumes, with the
cutoff-vs-width case split absorbed into `max c (n - t)`.  Only hypothesis: `1 ≤ c`. -/
theorem ladderRots_drop_sum_le (n t c : Nat) (hc : 1 ≤ c) :
    ((ladderRots n t).map (fun r => if r.m < c then (0 : ℝ) else Real.pi / 2 ^ r.m)).sum
      ≤ ∑ m ∈ Finset.Ico c (max c (n - t)), (Real.pi / 2 ^ m) := by
  rcases Nat.lt_or_ge c (n - t) with h | h
  · rw [max_eq_right (le_of_lt h)]
    exact le_of_eq (ladderRots_drop_sum n t c (by omega) hc (le_of_lt h))
  · have hz : ((ladderRots n t).map
        (fun r => if r.m < c then (0 : ℝ) else Real.pi / 2 ^ r.m)).sum = 0 := by
      refine List.sum_eq_zero ?_
      intro x hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
      exact if_pos (ladderRots_depth_lt n t c h r hr)
    rw [hz]
    exact Finset.sum_nonneg (fun m _ => by positivity)

/-! ## §6. ★★★ THE PAYOFF — banded vs the REPO'S REAL exact ladder. -/

/-- `‖uc_eval (H t)‖ ≤ 1` (via `UnitaryNorm`), needed so that multiplying by the Hadamard does not
inflate the error bound. -/
theorem norm_uc_eval_H_le_one (n t : Nat) (ht : t < n) :
    ‖(uc_eval (BaseUCom.H t : BaseUCom n) : Square n)‖ ≤ 1 :=
  UnitaryNorm.norm_uc_eval_le_one _ (FormalRV.Framework.BaseUCom.H_well_typed t ht)

/-- **★★★ THE HEADLINE.**  The cutoff-`c` banded ladder is within `2π/2^c` of the REPO'S REAL
exact inverse-QFT phase ladder `FormalRV.SQIRPort.inverse_qft_phase_ladder n t`:

    ‖uc_eval (inverse_qft_phase_ladder n t)
        − uc_eval (H t) * uc_eval (compileLadder c (ladderRots n t))‖ ≤ 2π/2^c.

Hypotheses: `t < n` (the target is a real wire) and `1 ≤ c` (a cutoff of `0` keeps nothing and is
outside the AQFT tail's range).  Nothing is assumed about norms.

CONSTANT HONESTY: at `c = 2` the bound is `π/2 ≈ 1.571` against the trivial ceiling `2` for two
unitaries — non-trivial but weak; it decays as `2π/2^c` and is informative from `c = 4`. -/
theorem inverse_qft_phase_ladder_banded_error (n t c : Nat) (ht : t < n) (hc : 1 ≤ c) :
    ‖(uc_eval (FormalRV.SQIRPort.inverse_qft_phase_ladder n t : BaseUCom n) : Square n)
        - (uc_eval (BaseUCom.H t : BaseUCom n) : Square n)
            * uc_eval (compileLadder c (ladderRots n t) : BaseUCom n)‖
      ≤ 2 * Real.pi / 2 ^ c := by
  have hn : 0 < n := by omega
  -- the exact side, as `H t` times the cutoff-`(n-t)` (i.e. lossless) compiled ladder
  rw [inverse_qft_phase_ladder_eq_H_mul_compileLadder n t (n - t) hn (le_refl _)]
  rw [← Matrix.mul_sub]
  refine le_trans (norm_mul_le _ _) ?_
  have hinner : ‖(uc_eval (compileLadder (n - t) (ladderRots n t) : BaseUCom n) : Square n)
      - uc_eval (compileLadder c (ladderRots n t) : BaseUCom n)‖ ≤ 2 * Real.pi / 2 ^ c :=
    LadderProd.compileLadder_error_le_tail hn c (n - t) (max c (n - t)) (le_max_left _ _)
      (ladderRots n t) (ladderRots_wellTyped n t)
      (ladderRots_depth_lt n t (n - t) (le_refl _))
      (ladderRots_drop_sum_le n t c hc)
  have hH := norm_uc_eval_H_le_one n t ht
  have hnn : (0 : ℝ) ≤ 2 * Real.pi / 2 ^ c := by positivity
  nlinarith [norm_nonneg ((uc_eval (compileLadder (n - t) (ladderRots n t) : BaseUCom n) : Square n)
      - uc_eval (compileLadder c (ladderRots n t) : BaseUCom n)),
    norm_nonneg (uc_eval (BaseUCom.H t : BaseUCom n) : Square n)]

/-- `‖uc_eval (inverse_qft_phase_ladder n t)‖ ≤ 1`, obtained through the identification (no
separate unitarity argument for the ladder is needed). -/
theorem norm_uc_eval_inverse_qft_phase_ladder_le_one (n t : Nat) (ht : t < n) :
    ‖(uc_eval (FormalRV.SQIRPort.inverse_qft_phase_ladder n t : BaseUCom n) : Square n)‖ ≤ 1 := by
  have hn : 0 < n := by omega
  rw [inverse_qft_phase_ladder_eq_H_mul_compileLadder n t (n - t) hn (le_refl _)]
  refine le_trans (norm_mul_le _ _) ?_
  have h1 := norm_uc_eval_H_le_one n t ht
  have h2 : ‖(uc_eval (compileLadder (n - t) (ladderRots n t) : BaseUCom n) : Square n)‖ ≤ 1 :=
    UnitaryNorm.norm_uc_eval_compileLadder_le_one _ _ hn (ladderRots_wellTyped n t)
  nlinarith [norm_nonneg (uc_eval (BaseUCom.H t : BaseUCom n) : Square n),
    norm_nonneg (uc_eval (compileLadder (n - t) (ladderRots n t) : BaseUCom n) : Square n)]

/-! ## §7. Lift to the FULL layer `real_QFTinv_layer n`.

`real_QFTinv_layer n = bit_reversal_swaps n ; countdown n n` and
`countdown n (k+1) = inverse_qft_phase_ladder n k ; countdown n k`
(`FormalRV/QFT/IQFTCircuitCorrectness/CountdownDecomposition.lean`), so at the matrix level

    uc_eval (countdown n (k+1)) = uc_eval (countdown n k) * uc_eval (ladder n k).

The approximant below replaces each ladder factor by `uc_eval (H k) * uc_eval (compileLadder c …)`
— repo objects only. -/

/-- **The banded approximant of the countdown**, as a matrix built only from repo objects. -/
noncomputable def approxCountdownMat (n c : Nat) : Nat → Square n
  | 0 => 1
  | k + 1 => approxCountdownMat n c k
      * ((uc_eval (BaseUCom.H k : BaseUCom n) : Square n)
          * uc_eval (compileLadder c (ladderRots n k) : BaseUCom n))

theorem norm_approxCountdownMat_le_one (n c : Nat) (hn : 0 < n) :
    ∀ k, k ≤ n → ‖approxCountdownMat n c k‖ ≤ 1 := by
  intro k
  induction k with
  | zero => intro _; exact LadderProd.norm_one_le_one
  | succ k ih =>
      intro hk
      have hkn : k < n := by omega
      have h0 := ih (by omega)
      have h1 := norm_uc_eval_H_le_one n k hkn
      have h2 : ‖(uc_eval (compileLadder c (ladderRots n k) : BaseUCom n) : Square n)‖ ≤ 1 :=
        UnitaryNorm.norm_uc_eval_compileLadder_le_one _ _ hn (ladderRots_wellTyped n k)
      show ‖approxCountdownMat n c k * _‖ ≤ 1
      refine le_trans (norm_mul_le _ _) ?_
      have h3 : ‖(uc_eval (BaseUCom.H k : BaseUCom n) : Square n)
          * uc_eval (compileLadder c (ladderRots n k) : BaseUCom n)‖ ≤ 1 := by
        refine le_trans (norm_mul_le _ _) ?_
        nlinarith [norm_nonneg (uc_eval (BaseUCom.H k : BaseUCom n) : Square n),
          norm_nonneg (uc_eval (compileLadder c (ladderRots n k) : BaseUCom n) : Square n)]
      nlinarith [norm_nonneg (approxCountdownMat n c k),
        norm_nonneg ((uc_eval (BaseUCom.H k : BaseUCom n) : Square n)
          * uc_eval (compileLadder c (ladderRots n k) : BaseUCom n))]

/-- **★★ THE COUNTDOWN ERROR.**  Over the first `k` targets the banded approximant is within
`k · 2π/2^c` of the repo's real `real_QFTinv_layer.countdown n k`. -/
theorem countdown_banded_error (n c : Nat) (hn : 0 < n) (hc : 1 ≤ c) :
    ∀ k, k ≤ n →
      ‖(uc_eval (FormalRV.SQIRPort.real_QFTinv_layer.countdown n k : BaseUCom n) : Square n)
          - approxCountdownMat n c k‖ ≤ (k : ℝ) * (2 * Real.pi / 2 ^ c) := by
  intro k
  induction k with
  | zero =>
      intro _
      rw [FormalRV.SQIRPort.countdown_zero, uc_eval_SKIP_eq_one hn]
      show ‖(1 : Square n) - approxCountdownMat n c 0‖ ≤ _
      rw [show approxCountdownMat n c 0 = (1 : Square n) from rfl, sub_self, norm_zero]
      simp
  | succ k ih =>
      intro hk
      have hkn : k < n := by omega
      have hIH := ih (by omega)
      rw [FormalRV.SQIRPort.countdown_succ]
      rw [LadderProd.uc_eval_seq]
      -- A * B − A' * B' = (A − A') * B + A' * (B − B')
      set A : Square n :=
        uc_eval (FormalRV.SQIRPort.real_QFTinv_layer.countdown n k : BaseUCom n) with hA
      set A' : Square n := approxCountdownMat n c k with hA'
      set B : Square n :=
        uc_eval (FormalRV.SQIRPort.inverse_qft_phase_ladder n k : BaseUCom n) with hB
      set B' : Square n := (uc_eval (BaseUCom.H k : BaseUCom n) : Square n)
        * uc_eval (compileLadder c (ladderRots n k) : BaseUCom n) with hB'
      have hsplit : A * B - A' * B' = (A - A') * B + A' * (B - B') := by noncomm_ring
      show ‖A * B - approxCountdownMat n c (k + 1)‖ ≤ _
      rw [show approxCountdownMat n c (k + 1) = A' * B' from rfl, hsplit]
      have hnB : ‖B‖ ≤ 1 := norm_uc_eval_inverse_qft_phase_ladder_le_one n k hkn
      have hnA' : ‖A'‖ ≤ 1 := norm_approxCountdownMat_le_one n c hn k (by omega)
      have hBB' : ‖B - B'‖ ≤ 2 * Real.pi / 2 ^ c :=
        inverse_qft_phase_ladder_banded_error n k c hkn hc
      have step : ‖(A - A') * B + A' * (B - B')‖ ≤ ‖A - A'‖ * ‖B‖ + ‖A'‖ * ‖B - B'‖ :=
        le_trans (norm_add_le _ _) (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      refine le_trans step ?_
      have e1 : ‖A - A'‖ * ‖B‖ ≤ (k : ℝ) * (2 * Real.pi / 2 ^ c) := by
        nlinarith [norm_nonneg (A - A'), norm_nonneg B]
      have e2 : ‖A'‖ * ‖B - B'‖ ≤ 2 * Real.pi / 2 ^ c := by
        nlinarith [norm_nonneg A', norm_nonneg (B - B'),
          (by positivity : (0:ℝ) ≤ 2 * Real.pi / 2 ^ c)]
      push_cast
      linarith

/-- **★★★ THE FULL LAYER.**  The banded compilation of the whole real inverse-QFT layer
`FormalRV.SQIRPort.real_QFTinv_layer n` — bit reversal plus the countdown over ALL `n` targets —
is within `n · 2π/2^c` of it.

The approximant is `approxCountdownMat n c n * uc_eval (bit_reversal_swaps n)`: the bit-reversal
cascade is carried EXACTLY (it contains no rotations, so the compiler does not touch it), and each
ladder is replaced by `uc_eval (H k) * uc_eval (compileLadder c (ladderRots n k))`.

Honest reading of the constant: informative only once `2^c ≫ n`, i.e. `c ≳ log₂ n + 3`. -/
theorem real_QFTinv_layer_banded_error (n c : Nat) (hn : 0 < n) (hc : 1 ≤ c) :
    ‖(uc_eval (FormalRV.SQIRPort.real_QFTinv_layer n : BaseUCom n) : Square n)
        - approxCountdownMat n c n
            * uc_eval (FormalRV.SQIRPort.bit_reversal_swaps n : BaseUCom n)‖
      ≤ (n : ℝ) * (2 * Real.pi / 2 ^ c) := by
  rw [FormalRV.SQIRPort.real_QFTinv_layer_decomp, LadderProd.uc_eval_seq, ← Matrix.sub_mul]
  refine le_trans (norm_mul_le _ _) ?_
  have h1 := countdown_banded_error n c hn hc n (le_refl _)
  have h2 : ‖(uc_eval (FormalRV.SQIRPort.bit_reversal_swaps n : BaseUCom n) : Square n)‖ ≤ 1 :=
    UnitaryNorm.norm_uc_eval_le_one _ (FormalRV.SQIRPort.bit_reversal_swaps_well_typed n hn)
  nlinarith [norm_nonneg ((uc_eval (FormalRV.SQIRPort.real_QFTinv_layer.countdown n n
      : BaseUCom n) : Square n) - approxCountdownMat n c n),
    norm_nonneg (uc_eval (FormalRV.SQIRPort.bit_reversal_swaps n : BaseUCom n) : Square n),
    (by positivity : (0:ℝ) ≤ (n : ℝ) * (2 * Real.pi / 2 ^ c))]

/-! ## §8. Non-vacuity.

`#verify_clean` sees axioms, not satisfiability.  The headline hypotheses are `t < n` and
`1 ≤ c`; here is an explicit witness in which a rotation is genuinely DROPPED (so the theorem is
not being applied to a ladder where the banded circuit equals the exact one). -/

/-- Joint witness at `n = 4`, `t = 0`, `c = 2`: the depths present are `1, 2, 3`; depths `2` and
`3` are DROPPED, so the compiled ladder genuinely differs from the exact one and the dropped-sum
is the strictly positive `π/4 + π/8`. -/
theorem banded_error_hypotheses_witness :
    (0 : ℕ) < 4 ∧ (1 : ℕ) ≤ 2 ∧
    (ladderRots 4 0).map (fun r => r.m) = [1, 2, 3] ∧
    ((ladderRots 4 0).filter (fun r => decide (¬ r.m < 2))).length = 2 ∧
    ((ladderRots 4 0).map (fun r => if r.m < 2 then (0 : ℝ) else Real.pi / 2 ^ r.m)).sum
      = Real.pi / 4 + Real.pi / 8 := by
  refine ⟨by norm_num, by norm_num, by decide, by decide, ?_⟩
  show (0 : ℝ) + (Real.pi / 2 ^ 2 + (Real.pi / 2 ^ 3 + 0)) = _
  norm_num

/-! ## Gates. -/

#verify_clean FormalRV.Descent.LadderIdentify.mem_ladderRots
#verify_clean FormalRV.Descent.LadderIdentify.ladderRots_wellTyped
#verify_clean FormalRV.Descent.LadderIdentify.ladderRots_depth_lt
#verify_clean FormalRV.Descent.LadderIdentify.foldl_leftmul_eq_reverse_prod
#verify_clean FormalRV.Descent.LadderIdentify.uc_eval_compileLadder_ladderRots
#verify_clean FormalRV.Descent.LadderIdentify.inverse_qft_phase_ladder_eq_H_mul_compileLadder
#verify_clean FormalRV.Descent.LadderIdentify.list_sum_range'_map
#verify_clean FormalRV.Descent.LadderIdentify.sum_range_drop_eq_Ico
#verify_clean FormalRV.Descent.LadderIdentify.ladderRots_drop_sum
#verify_clean FormalRV.Descent.LadderIdentify.ladderRots_drop_sum_le
#verify_clean FormalRV.Descent.LadderIdentify.norm_uc_eval_H_le_one
#verify_clean FormalRV.Descent.LadderIdentify.inverse_qft_phase_ladder_banded_error
#verify_clean FormalRV.Descent.LadderIdentify.norm_uc_eval_inverse_qft_phase_ladder_le_one
#verify_clean FormalRV.Descent.LadderIdentify.norm_approxCountdownMat_le_one
#verify_clean FormalRV.Descent.LadderIdentify.countdown_banded_error
#verify_clean FormalRV.Descent.LadderIdentify.real_QFTinv_layer_banded_error
#verify_clean FormalRV.Descent.LadderIdentify.banded_error_hypotheses_witness

end FormalRV.Descent.LadderIdentify
