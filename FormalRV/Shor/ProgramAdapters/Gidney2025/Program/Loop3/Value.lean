/-
  FormalRV.Shor.ProgramAdapters.Gidney2025.Loop3Value — **loop3's INNER FOLD: the windowed
  multiply.**

  ## What loop3 does, and where the content is

  `pyLoop3` (`Gidney2025Direct.lean:2357`) is a nest.  The OUTER fold walks the dlog windows
  `j = 2 … W3a−1`, each round multiplying the running result by `X_j = g_p^(l_j · 2^(j·w3))`.  The
  INNER fold walks the RESULT's own windows `k < W3b`, reassembling `res` from its `w3`-bit windows
  and multiplying by `X_j` — mod `p`, one window at a time:

      h_{k+1} = (h_k + (res window k) · 2^(k·w3) mod p · X mod p) mod p ,   h_0 = 0

  §1 proves that inner fold is exactly `res · X (mod p)`.  That is the step where the windowing
  actually has to be correct, and it is the first real consumer of
  `WindowDecomposition.sum_windows_eq_of_covers`.

  ## ⚠ The coverage precondition is REAL, and the shipped environment violates it

  The reassembly is `res` only when the `W3b` windows COVER `res` — the program says so in a comment
  (`:2372-2373`) and nothing enforced it.  Measured (`validate_g25_frozen_weld.py` §K):

      W3a·w3 = W3b·w3 = 24 ≥ 16 :  pyLoop3 = g_p^dlog mod p on 30/30
      smallD's 4·2 = 8   < 16   :  only 15/30

  ⇒ **At the shipped `smallD` parameters loop3 computes the wrong value on half the exponents.**
  So `hcov` below is not bookkeeping; it is the hypothesis that fails in practice.
-/
import FormalRV.Shor.CFS.ModularAccumulation
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.WindowDecomposition
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.PowModBridge
import FormalRV.Shor.Program.Gidney2025Direct
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.Loop3Value

open FormalRV.CFS (foldl_mod_add_congr)
open FormalRV.Shor.ProgramAdapters.Gidney2025.WindowDecomposition
  (sum_windows_eq sum_windows_eq_of_covers sum_windows_eq_mod Covers)
open FormalRV.Shor.ProgramAdapters.Gidney2025.PowModBridge (powMod_mul powMod_lt)
open FormalRV.Shor.Program.Gidney2025Direct (pAt gpAt lookup3aVal lookup3cVal pyLoop3)
open FormalRV.Shor.Program.Gidney2025Residue (powMod)

/-! ## §1. `List.range` sums and `Finset.range` sums -/

/-- The accumulation law produces a `List.map … |>.sum`; the windowing law consumes a
    `Finset.range` sum.  This is the bridge. -/
theorem list_range_map_sum (f : Nat → Nat) :
    ∀ n, ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  intro n
  induction n with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
                   Finset.sum_range_succ]; simp

/-! ## §2. ★★★ THE INNER FOLD IS A WINDOWED MULTIPLY -/

/-- **★★★ loop3's INNER FOLD = `res · X` (mod p).**

    Three steps: the accumulation law turns the fold into a sum; the summands are congruent to
    `(window k)·2^(k·w3)·X` because `%p` is idempotent under a product; and the windowing law
    reassembles `∑_k (window k)·2^(k·w3) = res` — under COVERAGE, which is the hypothesis the
    shipped parameters violate. -/
theorem loop3_inner_fold (p X res W3b w3 : Nat) (hcov : res < 2 ^ (W3b * w3)) :
    ((List.range W3b).foldl
        (fun h k => (h + ((res / 2 ^ (k * w3)) % 2 ^ w3) * 2 ^ (k * w3) % p * X % p) % p) 0)
      ≡ res * X [MOD p] := by
  -- (1) the fold is the sum of its summands
  have hfold := foldl_mod_add_congr p
    (fun k => ((res / 2 ^ (k * w3)) % 2 ^ w3) * 2 ^ (k * w3) % p * X % p) (List.range W3b) 0
  -- (2) each summand is congruent to the unreduced product
  have hterm : ∀ k, ((res / 2 ^ (k * w3)) % 2 ^ w3) * 2 ^ (k * w3) % p * X % p
      ≡ ((res / 2 ^ (k * w3)) % 2 ^ w3) * 2 ^ (k * w3) * X [MOD p] := by
    intro k
    calc ((res / 2 ^ (k * w3)) % 2 ^ w3) * 2 ^ (k * w3) % p * X % p
        ≡ ((res / 2 ^ (k * w3)) % 2 ^ w3) * 2 ^ (k * w3) % p * X [MOD p] := Nat.mod_modEq _ _
      _ ≡ ((res / 2 ^ (k * w3)) % 2 ^ w3) * 2 ^ (k * w3) * X [MOD p] :=
            Nat.ModEq.mul_right _ (Nat.mod_modEq _ _)
  -- (3) the summands' sum is `res * X`, by the windowing law
  have hsum : ((List.range W3b).map
        (fun k => ((res / 2 ^ (k * w3)) % 2 ^ w3) * 2 ^ (k * w3) % p * X % p)).sum
      ≡ res * X [MOD p] := by
    have hmap : ∀ (L : List Nat),
        (L.map (fun k => ((res / 2 ^ (k * w3)) % 2 ^ w3) * 2 ^ (k * w3) % p * X % p)).sum
          ≡ (L.map (fun k => ((res / 2 ^ (k * w3)) % 2 ^ w3) * 2 ^ (k * w3) * X)).sum [MOD p] := by
      intro L
      induction L with
      | nil => simpa using Nat.ModEq.refl 0
      | cons a t ih => simp only [List.map_cons, List.sum_cons]; exact Nat.ModEq.add (hterm a) ih
    refine (hmap (List.range W3b)).trans ?_
    have hdist : ((List.range W3b).map
        (fun k => ((res / 2 ^ (k * w3)) % 2 ^ w3) * 2 ^ (k * w3) * X)).sum
        = (∑ k ∈ Finset.range W3b, ((res / 2 ^ (k * w3)) % 2 ^ w3) * 2 ^ (k * w3)) * X := by
      rw [list_range_map_sum, Finset.sum_mul]
    rw [hdist, sum_windows_eq w3 W3b res hcov]
  exact hfold.trans (by simpa using hsum)

/-- The same, with the coverage stated through the named obligation. -/
theorem loop3_inner_fold_of_covers (p X res W3b w3 len : Nat)
    (hc : Covers w3 W3b len) (hres : res < 2 ^ len) :
    ((List.range W3b).foldl
        (fun h k => (h + ((res / 2 ^ (k * w3)) % 2 ^ w3) * 2 ^ (k * w3) % p * X % p) % p) 0)
      ≡ res * X [MOD p] :=
  loop3_inner_fold p X res W3b w3
    (Nat.lt_of_lt_of_le hres (Nat.pow_le_pow_right (by norm_num) hc))

/-! ## §3. ★★ COVERAGE IS LOAD-BEARING — exhibited, not asserted

Without §3 the hypothesis could be read as bookkeeping.  It is the hypothesis that FAILS at the
shipped parameters. -/

-- ★ WITH coverage the inner fold reassembles exactly: w3=2, W3b=4 covers 8 bits, res=201 < 256,
-- X=1, p=1000 ⇒ the fold returns 201.
#guard (List.range 4).foldl
  (fun h k => (h + ((201 / 2 ^ (k * 2)) % 2 ^ 2) * 2 ^ (k * 2) % 1000 * 1 % 1000) % 1000) 0 = 201

-- ★★ WITHOUT coverage it does NOT: res = 300 needs 9 bits, and the fold returns 44, not 300.
#guard (List.range 4).foldl
  (fun h k => (h + ((300 / 2 ^ (k * 2)) % 2 ^ 2) * 2 ^ (k * 2) % 1000 * 1 % 1000) % 1000) 0 = 44

/-- ★ Stated as a theorem: the two reassemblies differ, so `hcov` cannot be dropped.
    ⚠ Two `rfl` value equations rather than a `decide` on the disequality — the repo bans `decide`
    in theorems, and pinning the numbers is the stronger fact. -/
theorem coverage_cannot_be_dropped :
    (List.range 4).foldl
        (fun h k => (h + ((201 / 2 ^ (k * 2)) % 2 ^ 2) * 2 ^ (k * 2) % 1000 * 1 % 1000) % 1000) 0
      = 201
  ∧ (List.range 4).foldl
        (fun h k => (h + ((300 / 2 ^ (k * 2)) % 2 ^ 2) * 2 ^ (k * 2) % 1000 * 1 % 1000) % 1000) 0
      = 44 :=
  ⟨rfl, rfl⟩

/-! ## §3b. ★★★★★ THE OUTER INVARIANT

Each round `j` multiplies the running result by `X_j = g_p^(l_j · 2^(j·w3))`, so across the rounds
the EXPONENTS ADD.  That is `PowModBridge.powMod_mul`, which was the blocker a round ago and is now
proved.  The running exponent is `expPrefix`. -/

/-- Window `j` of the dlog. -/
def lHiOf (w3 dlog j : Nat) : Nat := (dlog / 2 ^ (j * w3)) % 2 ^ w3

/-- The exponent accumulated after `n` rounds: the startup's low `2·w3` bits, then one dlog window
    per round.  `pyLoop3`'s rounds run `j = 2 … W3a−1`, hence the `t + 2`. -/
def expPrefix (w3 dlog : Nat) : Nat → Nat
  | 0 => dlog % 2 ^ (2 * w3)
  | t + 1 => expPrefix w3 dlog t + lHiOf w3 dlog (t + 2) * 2 ^ ((t + 2) * w3)

/-- `lookup3aVal` at the address `pyLoop3` actually forms.  The two halves of the composed address
    decode back to `lHi` and `lLo`, which is what lets §2's abstract inner-fold lemma apply. -/
theorem lookup3aVal_at (w3 i j k lHi lLo : Nat) (hlo : lLo < 2 ^ w3) :
    lookup3aVal w3 i j k (lHi * 2 ^ w3 + lLo)
      = lLo * 2 ^ (k * w3) % pAt i * powMod (gpAt i) (lHi * 2 ^ (j * w3)) (pAt i) % pAt i := by
  have hcomm : lHi * 2 ^ w3 + lLo = lLo + lHi * 2 ^ w3 := by ring
  have hmod : (lHi * 2 ^ w3 + lLo) % 2 ^ w3 = lLo := by
    rw [hcomm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo]
  have hdiv : (lHi * 2 ^ w3 + lLo) / 2 ^ w3 = lHi := by
    rw [hcomm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos w3),
        Nat.div_eq_of_lt hlo, Nat.zero_add]
  show lookup3aVal w3 i j k (lHi * 2 ^ w3 + lLo) = _
  unfold lookup3aVal
  rw [hmod, hdiv]

/-- A `% p` accumulation fold is always below `p`. -/
theorem innerFold_lt (p X res W3b w3 : Nat) (hp : 0 < p) :
    ((List.range W3b).foldl
        (fun h k => (h + ((res / 2 ^ (k * w3)) % 2 ^ w3) * 2 ^ (k * w3) % p * X % p) % p) 0) < p := by
  have h : ∀ (L : List Nat) (a : Nat), a < p →
      (L.foldl (fun h k => (h + ((res / 2 ^ (k * w3)) % 2 ^ w3) * 2 ^ (k * w3) % p * X % p) % p) a)
        < p := by
    intro L
    induction L with
    | nil => intro a ha; exact ha
    | cons t L' ih => intro a _; exact ih _ (Nat.mod_lt _ hp)
  exact h (List.range W3b) 0 hp

/-- Congruent values below the modulus are equal — the step that turns §2's `ModEq` into the
    equation the outer induction needs. -/
theorem eq_of_modEq_of_lt {a b p : Nat} (h : a ≡ b [MOD p]) (ha : a < p) (hb : b < p) : a = b := by
  have := h
  unfold Nat.ModEq at this
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

/-- One round of loop3's outer fold, in the shape §2's lemma consumes. -/
def round (w3 W3b i dlog res t : Nat) : Nat :=
  (List.range W3b).foldl
    (fun h k => (h + ((res / 2 ^ (k * w3)) % 2 ^ w3) * 2 ^ (k * w3) % pAt i
        * powMod (gpAt i) (lHiOf w3 dlog (t + 2) * 2 ^ ((t + 2) * w3)) (pAt i) % pAt i) % pAt i) 0

/-- `pyLoop3` IS that fold — the address decomposition of `lookup3aVal_at` is what makes it so. -/
theorem pyLoop3_eq_fold (w3 W3a W3b i dlog : Nat) :
    pyLoop3 w3 W3a W3b i dlog
      = (List.range (W3a - 2)).foldl (round w3 W3b i dlog)
          (lookup3cVal i (dlog % 2 ^ (2 * w3))) := by
  simp only [pyLoop3]
  congr 1
  funext res t
  simp only [round, lHiOf]
  congr 1
  funext h k
  rw [lookup3aVal_at w3 i (t + 2) k (dlog / 2 ^ ((t + 2) * w3) % 2 ^ w3)
        ((res / 2 ^ (k * w3)) % 2 ^ w3) (Nat.mod_lt _ (Nat.two_pow_pos w3))]

/-- **★★★★★ loop3's OUTER INVARIANT.**  After `n` rounds the running result is `g_p` raised to the
    accumulated exponent.  The induction is one application of §2's inner-fold lemma plus
    `PowModBridge.powMod_mul` — the law that was blocked a round ago. -/
theorem loop3_outer (w3 W3b i dlog ell : Nat) (hp : 2 ≤ pAt i)
    (hcov : Covers w3 W3b ell) (hpell : pAt i ≤ 2 ^ ell) :
    ∀ n, (∀ t, t ≤ n → expPrefix w3 dlog t < 2 ^ 128) →
      (List.range n).foldl (round w3 W3b i dlog) (lookup3cVal i (dlog % 2 ^ (2 * w3)))
        = powMod (gpAt i) (expPrefix w3 dlog n) (pAt i) := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ t ih =>
      intro hfuel
      have hres := ih (fun u hu => hfuel u (by omega))
      rw [List.range_succ, List.foldl_append, hres]
      -- the running value is below `p`, hence within the windows' reach
      have hlt : powMod (gpAt i) (expPrefix w3 dlog t) (pAt i) < pAt i :=
        powMod_lt _ _ _ hp (hfuel t (by omega))
      have hcovres : powMod (gpAt i) (expPrefix w3 dlog t) (pAt i) < 2 ^ (W3b * w3) :=
        Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hlt hpell)
          (Nat.pow_le_pow_right (by norm_num) hcov)
      -- §2: the round multiplies by `X`
      have hinner := loop3_inner_fold (pAt i)
        (powMod (gpAt i) (lHiOf w3 dlog (t + 2) * 2 ^ ((t + 2) * w3)) (pAt i))
        (powMod (gpAt i) (expPrefix w3 dlog t) (pAt i)) W3b w3 hcovres
      -- `powMod_mul`: the exponents add
      have hmul : powMod (gpAt i) (expPrefix w3 dlog (t + 1)) (pAt i)
          = powMod (gpAt i) (expPrefix w3 dlog t) (pAt i)
            * powMod (gpAt i) (lHiOf w3 dlog (t + 2) * 2 ^ ((t + 2) * w3)) (pAt i) % pAt i := by
        show powMod (gpAt i) (expPrefix w3 dlog t
              + lHiOf w3 dlog (t + 2) * 2 ^ ((t + 2) * w3)) (pAt i) = _
        exact powMod_mul _ _ _ _ hp (hfuel (t + 1) (by omega))
      refine eq_of_modEq_of_lt ?_ (innerFold_lt _ _ _ _ _ (by omega))
        (powMod_lt _ _ _ hp (hfuel (t + 1) (by omega)))
      show round w3 W3b i dlog _ t ≡ _ [MOD pAt i]
      rw [hmul]
      exact hinner.trans (Nat.mod_modEq _ _).symm

/-! ## §3c. ★★★★★ THE WINDOW REASSEMBLY — and loop3 CLOSED

The accumulated exponent IS the dlog, under coverage.  Pure window arithmetic: no circuit, no
semantics, just `sum_windows_eq_mod` with the startup's first two windows folded in. -/

/-- `expPrefix` is the windowed sum over `[0, n+2)` — the startup contributes windows 0 and 1, and
    each round contributes one more. -/
theorem expPrefix_eq_sum (w3 dlog : Nat) : ∀ n,
    expPrefix w3 dlog n
      = ∑ k ∈ Finset.range (n + 2), ((dlog / 2 ^ (k * w3)) % 2 ^ w3) * 2 ^ (k * w3) := by
  intro n
  induction n with
  | zero =>
      show dlog % 2 ^ (2 * w3)
          = ∑ k ∈ Finset.range 2, ((dlog / 2 ^ (k * w3)) % 2 ^ w3) * 2 ^ (k * w3)
      rw [sum_windows_eq_mod w3 2 dlog]
  | succ t ih =>
      show expPrefix w3 dlog t + lHiOf w3 dlog (t + 2) * 2 ^ ((t + 2) * w3) = _
      rw [ih]
      conv_rhs => rw [Finset.sum_range_succ]
      rfl

/-- ...hence it is `dlog` truncated to the windows' reach. -/
theorem expPrefix_eq_mod (w3 dlog n : Nat) :
    expPrefix w3 dlog n = dlog % 2 ^ ((n + 2) * w3) := by
  rw [expPrefix_eq_sum, sum_windows_eq_mod]

/-- **...and exactly `dlog` under coverage.** -/
theorem expPrefix_eq (w3 dlog n : Nat) (hcov : dlog < 2 ^ ((n + 2) * w3)) :
    expPrefix w3 dlog n = dlog := by
  rw [expPrefix_eq_mod, Nat.mod_eq_of_lt hcov]

/-- **★★★★★★ loop3 IS `g_p^dlog mod p`.**  The whole gadget, from the frozen program's own
    definition, under exactly the two coverage conditions the program's comment states
    (`Gidney2025Direct.lean:2372-2373`) and nothing else.

    Measured before it was proved: 30/30 with coverage, and only 15/30 at `smallD`'s shape, where
    coverage fails (`validate_g25_frozen_weld.py` §K). -/
theorem pyLoop3_correct (w3 W3a W3b i dlog ell : Nat) (hp : 2 ≤ pAt i) (hW3a : 2 ≤ W3a)
    (hcovRes : Covers w3 W3b ell) (hpell : pAt i ≤ 2 ^ ell)
    (hcovDlog : dlog < 2 ^ (W3a * w3))
    (hfuel : ∀ t, t ≤ W3a - 2 → expPrefix w3 dlog t < 2 ^ 128) :
    pyLoop3 w3 W3a W3b i dlog = powMod (gpAt i) dlog (pAt i) := by
  have hW : W3a - 2 + 2 = W3a := Nat.sub_add_cancel hW3a
  rw [pyLoop3_eq_fold, loop3_outer w3 W3b i dlog ell hp hcovRes hpell (W3a - 2) hfuel,
      expPrefix_eq w3 dlog (W3a - 2) (by rw [hW]; exact hcovDlog)]

/-! ## §4. ✅ loop3 IS CLOSED

`pyLoop3_correct` is the whole gadget: `pyLoop3 w3 W3a W3b i dlog = g_p^dlog mod p`, under exactly
the two coverage conditions the frozen file states in a comment (`Gidney2025Direct.lean:2372-2373`)
plus the fuel bound `PowModBridge` exposed.  Nothing is assumed that the program does not already
document.

The chain: `pyLoop3_eq_fold` (address decomposition) → `loop3_outer` (the rounds multiply, so the
exponents add — via `PowModBridge.powMod_mul`) → `expPrefix_eq` (the windows reassemble `dlog`). -/

/-! ## §5. Verifier gate -/

#verify_clean list_range_map_sum
#verify_clean loop3_inner_fold
#verify_clean loop3_inner_fold_of_covers
#verify_clean lookup3aVal_at
#verify_clean innerFold_lt
#verify_clean eq_of_modEq_of_lt
#verify_clean pyLoop3_eq_fold
#verify_clean loop3_outer
#verify_clean expPrefix_eq_sum
#verify_clean expPrefix_eq_mod
#verify_clean expPrefix_eq
#verify_clean pyLoop3_correct
#verify_clean coverage_cannot_be_dropped

end FormalRV.Shor.ProgramAdapters.Gidney2025.Loop3Value
