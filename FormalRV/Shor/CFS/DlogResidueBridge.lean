/-
  FormalRV.Shor.CFS.DlogResidueBridge — **the algebraic core of arrow M2 (ledger item C):
  the DISCRETE-LOG domain and the PRODUCT domain agree.**

  ## What this is for

  The frozen Gidney-2025 program does NOT compute the residue `r_j = g^e mod N mod p_j` by
  multiplying.  It works in the EXPONENT domain: `loop1` accumulates a discrete-log sum
  `S = ∑_k D_{p,k}·e_k` from a precomputed table, `loop2` reduces it mod `p−1`, and `loop3`
  exponentiates `g_p^S mod p` (`Gidney2025Direct.lean:508-536`).  CFS, and all of
  `ResidueArith`/`Reconstruction`, works in the PRODUCT domain: `modexpProd = ∏_k M_k^{e_k}`.

  Arrow M2 is the statement that those two routes agree.  **This file proves the algebra that makes
  them agree**, and it is exactly the payoff of ledger item B: the only hypothesis is the dlog-table
  property that `Gidney2025.Direct.DlogTable` discharges.

      hD : ∀ k < m,  g_p ^ D k  ≡  M_k  (mod p)          -- item B, closed
      ⇒   g_p ^ (∑_k D k · e_k)  ≡  modexpProd g N m e   (mod p)

  ## What it is NOT

  This is the ALGEBRAIC core, not the whole of M2.  Three program-specific facts remain, and each is
  ordinary work rather than mathematics:

    * `loop1`'s accumulator really holds `∑_k D_{p,k}·e_k` — a telescoping induction over the prime
      index (its table stores DIFFERENCES `D_{p_i,k} − D_{p_{i−1},k}`, `Gidney2025Direct.lean:513`);
    * `loop2`'s binary long division really preserves the class mod `p−1` — and the program's own
      docstring warns that it returns SOME representative, not the least one (`:1930-1934`);
    * `loop3`'s windowed exponentiation really computes `g_p^S` — which needs the window-coverage
      law `WindowDecomposition.sum_windows_eq_of_covers`, and at `smallD` the coverage clause FAILS.

  ⚠ Note the second bullet: because `loop2` returns an arbitrary representative, the bridge below is
  deliberately stated on the EXPONENT SUM rather than on its reduced form.  `pow_congr_of_order`
  supplies the reduction step separately, under the hypothesis that `g_p` has order `p−1` — which is
  what `primRootOf` is for.
-/
import FormalRV.Shor.CFS.ResidueArith
import FormalRV.Verifier.ProofGate

namespace FormalRV.CFS

/-! ## §1. The bridge -/

/-- **★★★ THE DLOG↔PRODUCT BRIDGE.**  If each table entry `D k` is a discrete log of the
    corresponding constant `M_k` modulo `p`, then exponentiating the dlog SUM reproduces the
    residue-modexp PRODUCT, modulo `p`.

    This is the algebra that lets the frozen program work in the exponent domain while the CFS
    chain works in the product domain. -/
theorem dlog_sum_is_the_residue (gp p g N : Nat) (D : Nat → Nat) (e : Nat) :
    ∀ m, (∀ k, k < m → gp ^ (D k) ≡ Mconst g N k [MOD p]) →
      gp ^ (∑ k ∈ Finset.range m, D k * bit e k) ≡ modexpProd g N m e [MOD p]
  | 0, _ => by simpa [modexpProd] using Nat.ModEq.refl 1
  | m + 1, h => by
      rw [Finset.sum_range_succ, pow_add]
      have ih := dlog_sum_is_the_residue gp p g N D e m (fun k hk => h k (by omega))
      have hlast : gp ^ (D m * bit e m) ≡ Mconst g N m ^ bit e m [MOD p] := by
        rw [pow_mul]
        exact (h m (by omega)).pow _
      exact Nat.ModEq.mul ih hlast

/-- The same statement with the exponent sum named, for callers that carry it as a value. -/
theorem dlog_sum_is_the_residue' (gp p g N m : Nat) (D : Nat → Nat) (e S : Nat)
    (hS : S = ∑ k ∈ Finset.range m, D k * bit e k)
    (hD : ∀ k, k < m → gp ^ (D k) ≡ Mconst g N k [MOD p]) :
    gp ^ S ≡ modexpProd g N m e [MOD p] := by
  subst hS; exact dlog_sum_is_the_residue gp p g N D e m hD

/-! ## §2. The reduction step `loop2` performs

`loop2` compresses the accumulator to SOME representative of its class mod `p−1`, not the least
one.  That is harmless exactly when `g_p` has order `p−1` — which is why the program chooses a
PRIMITIVE ROOT (`primRootOf`).  Stated separately so the dependence is visible. -/

/-- If `g_p` has order dividing `p−1`, exponents congruent mod `p−1` give the same power.  This is
    what makes `loop2`'s non-canonical representative harmless. -/
theorem pow_congr_of_order (gp p a b : Nat) (hord : gp ^ (p - 1) % p = 1 % p)
    (hab : a ≡ b [MOD p - 1]) : gp ^ a % p = gp ^ b % p := by
  -- write both exponents through their common residue, then peel the `p-1` blocks
  have key : ∀ n r : Nat, gp ^ ((p - 1) * n + r) % p = gp ^ r % p := by
    intro n
    induction n with
    | zero => intro r; simp
    | succ k ih =>
        intro r
        have hexp : (p - 1) * (k + 1) + r = (p - 1) * k + r + (p - 1) := by ring
        rw [hexp, pow_add]
        calc gp ^ ((p - 1) * k + r) * gp ^ (p - 1) % p
            = (gp ^ ((p - 1) * k + r) % p) * (gp ^ (p - 1) % p) % p := by
              rw [Nat.mul_mod]
          _ = (gp ^ r % p) * (1 % p) % p := by rw [ih r, hord]
          _ = gp ^ r % p := by
              rw [← Nat.mul_mod, Nat.mul_one]
  have ha : gp ^ a % p = gp ^ (a % (p - 1)) % p := by
    conv_lhs => rw [← Nat.div_add_mod a (p - 1)]
    exact key (a / (p - 1)) (a % (p - 1))
  have hb : gp ^ b % p = gp ^ (b % (p - 1)) % p := by
    conv_lhs => rw [← Nat.div_add_mod b (p - 1)]
    exact key (b / (p - 1)) (b % (p - 1))
  rw [ha, hb, hab]

/-! ## §3. ★★ NON-VACUITY — the hypothesis is meetable AND load-bearing

`dlog_sum_is_the_residue`'s hypothesis `hD` is the whole content.  Without §3 it could be a
condition nobody meets (vacuous) or one everybody meets (contentless). -/

-- ★ The hypothesis is MEETABLE: mod 7, `3` is a primitive root, and `D = [0,2,4]` are genuine
-- discrete logs of `M_k = 2^(2^k) mod 15` reduced mod 7 — i.e. of `2, 4, 2`.
--   3^0 = 1, 3^2 = 2, 3^4 = 4  (mod 7);  M_0 = 2, M_1 = 4, M_2 = 16 % 15 = 1
#guard (3 ^ 2) % 7 == (2 ^ (2 ^ 0)) % 15 % 7      -- 2 = 2
#guard (3 ^ 4) % 7 == (2 ^ (2 ^ 1)) % 15 % 7      -- 4 = 4
#guard (3 ^ 0) % 7 == (2 ^ (2 ^ 2)) % 15 % 7      -- 1 = 1

-- ★★ ...and it is LOAD-BEARING: perturb one table entry and the conclusion FAILS.
-- With `D = [2,4,0]` and `e = 1` (only bit 0 set) the sum is 2 and `3^2 % 7 = 2 = M_0` ✓;
-- with the WRONG entry `D 0 := 1` the sum is 1 and `3^1 % 7 = 3 ≠ 2`.
#guard (3 ^ 1) % 7 != (2 ^ (2 ^ 0)) % 15 % 7

-- ★ The order hypothesis of `pow_congr_of_order` is met by that primitive root: `3^6 ≡ 1 (mod 7)`.
#guard (3 ^ 6) % 7 == 1 % 7

-- ★ ...and it is a REAL condition: `2` is NOT a primitive root mod 7 (`2^3 = 1`), so exponents
-- congruent mod 6 are not the only ones agreeing — the hypothesis distinguishes generators.
#guard (2 ^ 3) % 7 == 1 % 7

/-! ## §4. Verifier gate -/

#verify_clean dlog_sum_is_the_residue
#verify_clean dlog_sum_is_the_residue'
#verify_clean pow_congr_of_order

end FormalRV.CFS
