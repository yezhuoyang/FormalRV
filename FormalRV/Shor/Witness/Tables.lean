import Mathlib.Tactic

/-!
# Lookup tables of a Shor `requires` block as functions of their index

An authored table clause fixes every entry of an array by a formula over a few loop indices, and at
cryptographic size it ranges over about 10⁹ entries, so no witness can list them. This module
instead decodes an index into its loop indices and evaluates the formula: `decodeTable` for the
modular lookup table `T[((2m + pass)·nw + k)·ts + a] = f m pass k a` and `decodePhase` for the
packed phase table `Tbar`. `decodeTable_at` and `decodePhase_at` prove the clause for every entry at
once, and `decodeTable_clause`, `decodeTable_bound` and `decodePhase_clause` state the clauses in
the shape a `requires` reader states them; no entry is computed.
-/

namespace FormalRV.Shor.Witness

/-- `(x · t + a) / t = x` and `(x · t + a) % t = a` for `a < t`. -/
theorem divMod_of_lt {x t a : ℕ} (ha : a < t) : (x * t + a) / t = x ∧ (x * t + a) % t = a := by
  have ht : 0 < t := by omega
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ ht, Nat.div_eq_of_lt ha, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]

/-! ## §1. The modular lookup table -/

/-- The table whose entry at `((2m + pass)·nw + k)·ts + a` is `f m pass k a`. -/
def decodeTable (nw ts : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ) (j : ℕ) : ℕ :=
  f (j / ts / nw / 2) (j / ts / nw % 2) (j / ts % nw) (j % ts)

/-- The table clause, for every entry. -/
theorem decodeTable_at {nw ts : ℕ} (f : ℕ → ℕ → ℕ → ℕ → ℕ) {m pass k a : ℕ}
    (hp : pass < 2) (hk : k < nw) (ha : a < ts) :
    decodeTable nw ts f (((2 * m + pass) * nw + k) * ts + a) = f m pass k a := by
  obtain ⟨h1, h2⟩ := divMod_of_lt (x := (2 * m + pass) * nw + k) ha
  obtain ⟨h3, h4⟩ := divMod_of_lt (x := 2 * m + pass) hk
  have h5 : (2 * m + pass) / 2 = m := by omega
  have h6 : (2 * m + pass) % 2 = pass := by omega
  simp only [decodeTable, h1, h2, h3, h4, h5, h6]

/-- The table's word bound, from a bound on its formula. -/
theorem decodeTable_lt {nw ts B : ℕ} {f : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hf : ∀ m pass k a, f m pass k a < B) (j : ℕ) : decodeTable nw ts f j < B :=
  hf _ _ _ _

/-- A formula reduced mod `N` is below any `2^W ≥ N`. -/
theorem mod_lt_pow {x N W : ℕ} (hN : 0 < N) (hW : N < 2 ^ W) : x % N < 2 ^ W :=
  lt_trans (Nat.mod_lt _ hN) hW

/-! ## §2. The packed phase table -/

/-- The table whose entry at `(b·ts)·(W·2^h) + i·2^h + lo` is `F b i lo`. -/
def decodePhase (ts W h : ℕ) (F : ℕ → ℕ → ℕ → ℕ) (j : ℕ) : ℕ :=
  F (j / (ts * (W * 2 ^ h))) (j / 2 ^ h % W) (j % 2 ^ h)

/-- The phase-table clause, for every entry. -/
theorem decodePhase_at {ts W h : ℕ} (F : ℕ → ℕ → ℕ → ℕ) {b i lo : ℕ}
    (hts : 0 < ts) (hi : i < W) (hlo : lo < 2 ^ h) :
    decodePhase ts W h F ((b * ts) * (W * 2 ^ h) + i * 2 ^ h + lo) = F b i lo := by
  have hS : i * 2 ^ h + lo < ts * (W * 2 ^ h) := by
    have hp : 0 < 2 ^ h := by positivity
    have e1 : i * 2 ^ h + lo < W * 2 ^ h := by nlinarith
    have e2 : W * 2 ^ h ≤ ts * (W * 2 ^ h) := Nat.le_mul_of_pos_left _ hts
    omega
  have hj : (b * ts) * (W * 2 ^ h) + i * 2 ^ h + lo =
      b * (ts * (W * 2 ^ h)) + (i * 2 ^ h + lo) := by
    ring
  obtain ⟨h1, -⟩ := divMod_of_lt (x := b) hS
  have hj2 : (b * ts) * (W * 2 ^ h) + i * 2 ^ h + lo = (b * ts * W + i) * 2 ^ h + lo := by ring
  obtain ⟨h3, h4⟩ := divMod_of_lt (x := b * ts * W + i) hlo
  have h5 : (b * ts * W + i) % W = i := by
    rw [show b * ts * W + i = i + (b * ts) * W by ring, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hi]
  simp only [decodePhase]
  rw [hj, h1, ← hj, hj2, h3, h4, h5]

/-! ## §3. The clauses in the shape a `requires` reader states them -/

/-- `∀ m < M, ∀ pass < 2, ∀ k < nw, ∀ a < ts, T[((2m + pass)·nw + k)·ts + a] = f m pass k a`. -/
theorem decodeTable_clause (M nw ts : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ) :
    ∀ m, m < M → ∀ pass, pass < 2 → ∀ k, k < nw → ∀ a, a < ts →
      decodeTable nw ts f (((2 * m + pass) * nw + k) * ts + a) = f m pass k a :=
  fun _ _ _ hp _ hk _ ha => decodeTable_at f hp hk ha

/-- `∀ j < K, T[j] < 2^W` for a formula reduced mod `N < 2^W`. -/
theorem decodeTable_bound (K nw ts N W : ℕ) (e : ℕ → ℕ → ℕ → ℕ → ℕ) (hN : 0 < N)
    (hW : N < 2 ^ W) :
    ∀ j, j < K → decodeTable nw ts (fun m pass k a => e m pass k a % N) j < 2 ^ W :=
  fun _ _ => mod_lt_pow hN hW

/-- `∀ b < B, ∀ i < W, ∀ lo < 2^h, Tbar[(b·ts)·(W·2^h) + i·2^h + lo] = F b i lo`. -/
theorem decodePhase_clause (B W h ts : ℕ) (hts : 0 < ts) (F : ℕ → ℕ → ℕ → ℕ) :
    ∀ b, b < B → ∀ i, i < W → ∀ lo, lo < 2 ^ h →
      decodePhase ts W h F ((b * ts) * (W * 2 ^ h) + i * 2 ^ h + lo) = F b i lo :=
  fun _ _ _ hi _ hlo => decodePhase_at F hts hi hlo

end FormalRV.Shor.Witness
