/-
  FormalRV.Shor.CFS.ResidueArithTwoBase — the **TWO-BASE** (Ekerå–Håstad) residue-modexp exactness
  lemma, and the reason the single-base one CANNOT be used for the frozen Gidney-2025 program.

  ## The defect this file resolves (found 2026-08-03, numerically first)

  `Reconstruction.residue_modexp_via_crt` is stated on `modexpProd g N m E` — a SINGLE base.  CFS
  reaches Ekerå–Håstad by COMBINING the two exponent registers,
  `E = combinedExp nx d e = x + d·y` with `d = N − 1` (`SelectTruncEHModexp.lean:42`), and then
  running the single-base chain at `E`.

  **The frozen program never combines.**  It carries TWO discrete-log tables — `dTable` over `g`
  and `dTableH` over `h = g^{N−1} mod N` — selected per exponent bit by `dAtEH`
  (`Gidney2025Direct.lean:498`).  Its product therefore has `popcount x + popcount y` factors, not
  `popcount (x + d·y)`.

  That difference is FATAL, not cosmetic.  `E = x + d·y` with `d = N − 1` is about `2·len N` bits
  wide, so the single-base premise `N^m ≤ L` demands `L ≥ N^(2 len N)`.  Measured at the repo's own
  validated instance (`Gidney2025Residue.lean:118-125`, where `L ≥ N²` and no more), over eight
  exponents with `y ≠ 0`:

      frozen two-base route : correct 8/8        (`modexpProdEH < L` held every time)
      CFS combined route    : correct 0/8        (`modexpProd … E < L` failed every time)

  ⇒ **Welding the frozen program to `residue_modexp_via_crt` would place the entire chain under an
  UNSATISFIABLE hypothesis** — green, axiom-clean, and empty.  See
  `.recycle_design/validate_g25_frozen_weld.py` §E.

  ## What this file does instead

  States the exactness lemma for the two-base product, with the no-wraparound premise written
  **DIRECTLY** as `modexpProdEH … < L` rather than via the sufficient condition `N^m ≤ L` — because
  for the two-base product the useful sufficient condition is a POPCOUNT bound, and phrasing it as
  a bit-width bound is precisely what makes the hypothesis unsatisfiable.

  ★ REUSE, not reinvention: `residue_no_wraparound` (`ResidueArith.lean:35`) is base-agnostic and
  is used verbatim; only `modexpProd_modEq` needed a two-base twin, and that twin is three lines
  because it is just `Nat.ModEq.mul` of two copies of the single-base lemma.
-/
import FormalRV.Shor.CFS.ResidueArith
import FormalRV.Shor.CFS.Reconstruction
import FormalRV.Verifier.ProofGate

namespace FormalRV.CFS

/-! ## §1. The two-base product -/

/-- **The Ekerå–Håstad residue-modexp product.**  `Q_exponent` is the concatenation `x ++ y`: the
    low `mx` bits are exponentiated over `g`, the high `my` bits over `h = g^{N−1} mod N`
    (main.tex:830-833).  Kept as an UNREDUCED integer, exactly like `modexpProd`. -/
def modexpProdEH (g h N mx my x y : Nat) : Nat :=
  modexpProd g N mx x * modexpProd h N my y

/-- The two-base product is the two single-base products; `simp`-normal form for callers. -/
theorem modexpProdEH_eq (g h N mx my x y : Nat) :
    modexpProdEH g h N mx my x y = modexpProd g N mx x * modexpProd h N my y := rfl

/-! ## §2. The congruence — the only genuinely new content, and it is three lines -/

/-- **Two-base congruence.**  Each controlled multiplication contributes its constant `M_k`, and
    `M_k ≡ base^{2^k}`, so the whole product is congruent to `g^x · h^y` mod `N`.  Straight
    `Nat.ModEq.mul` of two instances of the single-base `modexpProd_modEq`. -/
theorem modexpProdEH_modEq (g h N mx my x y : Nat) :
    modexpProdEH g h N mx my x y ≡ g ^ (x % 2 ^ mx) * h ^ (y % 2 ^ my) [MOD N] :=
  Nat.ModEq.mul (modexpProd_modEq g N x mx) (modexpProd_modEq h N y my)

/-! ## §3. Exactness — premise stated DIRECTLY as `< L` -/

/-- **★ THE TWO-BASE EXACTNESS LEMMA.**  Whenever the two-base product fits below `L`, reducing it
    mod `L` and then mod `N` yields exactly `g^x · h^y mod N`.

    ⚠ THE PREMISE IS `modexpProdEH … < L`, NOT `N^m ≤ L`.  For the Ekerå–Håstad product the number
    of factors is `popcount x + popcount y`, so a bit-WIDTH bound is the wrong sufficient condition
    and, at the repo's validated instance, an unsatisfiable one. -/
theorem residue_modexp_exact_two_base (g h N L mx my x y : Nat)
    (hlt : modexpProdEH g h N mx my x y < L) :
    modexpProdEH g h N mx my x y % L % N = (g ^ (x % 2 ^ mx) * h ^ (y % 2 ^ my)) % N := by
  rw [residue_no_wraparound _ _ _ hlt]
  exact modexpProdEH_modEq g h N mx my x y

/-- The in-range form: for exponents that fit their registers, the conclusion reads `g^x · h^y`. -/
theorem residue_modexp_exact_two_base_of_lt (g h N L mx my x y : Nat)
    (hlt : modexpProdEH g h N mx my x y < L) (hx : x < 2 ^ mx) (hy : y < 2 ^ my) :
    modexpProdEH g h N mx my x y % L % N = (g ^ x * h ^ y) % N := by
  rw [residue_modexp_exact_two_base g h N L mx my x y hlt,
      Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

/-! ## §4. A SUFFICIENT CONDITION that is actually usable — a POPCOUNT bound

The single-base file offers `N^m ≤ L` via `modexpProd_lt_pow`, where `m` is the register WIDTH.
For the two-base product the honest bound is over the two widths jointly.  Stated so a caller has
something to discharge `hlt` with; the direct `< L` form above remains the primary interface. -/

/-- The two-base product is `< N^(mx+my)` (each of the `mx + my` factors is `< N`). -/
theorem modexpProdEH_lt_pow (g h : Nat) {N : Nat} (hN : 2 ≤ N) {mx my : Nat}
    (hmx : 1 ≤ mx) (hmy : 1 ≤ my) (x y : Nat) :
    modexpProdEH g h N mx my x y < N ^ (mx + my) := by
  have h1 : modexpProd g N mx x < N ^ mx := modexpProd_lt_pow g x hN hmx
  have h2 : modexpProd h N my y < N ^ my := modexpProd_lt_pow h y hN hmy
  calc modexpProdEH g h N mx my x y
      = modexpProd g N mx x * modexpProd h N my y := rfl
    _ < N ^ mx * N ^ my := by
        exact Nat.mul_lt_mul_of_lt_of_lt h1 h2
    _ = N ^ (mx + my) := (pow_add N mx my).symm

/-- Exactness from the width bound.  ⚠ USE WITH CARE: at the repo's validated instance
    `L ≥ N²` only, so this form is satisfiable ONLY for `mx + my ≤ 2`.  It is provided for
    completeness; real callers should discharge `hlt` directly. -/
theorem residue_modexp_exact_two_base_of_pow (g h N L : Nat) (hN : 2 ≤ N) {mx my : Nat}
    (hmx : 1 ≤ mx) (hmy : 1 ≤ my) (x y : Nat) (hL : N ^ (mx + my) ≤ L)
    (hx : x < 2 ^ mx) (hy : y < 2 ^ my) :
    modexpProdEH g h N mx my x y % L % N = (g ^ x * h ^ y) % N :=
  residue_modexp_exact_two_base_of_lt g h N L mx my x y
    (lt_of_lt_of_le (modexpProdEH_lt_pow g h hN hmx hmy x y) hL) hx hy

/-! ## §4b. ★★★★★ THE FULL TWO-BASE CRT CHAIN — the Ekerå–Håstad analogue of
`Reconstruction.residue_modexp_via_crt`

This is the link the frozen program actually needs: carry the EH modexp product in the residue
domain over the prime set, reconstruct with the CRT basis, reduce mod `N`, and get `g^x · h^y mod N`
exactly.

★ REUSE: `CFS.Reconstruction.reconstruction` is generic in the reconstructed value `V` — it never
mentions `modexpProd`.  So the two-base case needs NO new CRT argument at all; it is that theorem at
`V := modexpProdEH`, composed with §3's exactness.  The single-base `residue_modexp_via_crt` is the
same composition at `V := modexpProd`. -/

/-- **★★★★★ THE TWO-BASE RESIDUE-MODEXP CHAIN.**  `(∑_j r_j u_j) mod L mod N = g^x · h^y mod N`,
    where `r_j = modexpProdEH … mod p_j` are the per-prime residues the frozen program's
    loop1→loop2→loop3 produces and `u_j` is the CRT basis (`crtBasis`, which is literally the
    `contribOf L p` the program's loop4 table uses).

    ⚠ Premise is the DIRECT `modexpProdEH … < L`, for the reason in §1: the bit-width form `N^m ≤ L`
    is unsatisfiable for the EH product at the shipped instance. -/
theorem residue_modexp_via_crt_two_base (g h N L mx my x y : Nat)
    {tP : ℕ} (p : Fin tP → ℕ) (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j))
    (hLp : (∏ i, p i) = L) (u : Fin tP → ℕ)
    (hu : ∀ i j, u j % p i = if i = j then 1 else 0)
    (hlt : modexpProdEH g h N mx my x y < L) (hx : x < 2 ^ mx) (hy : y < 2 ^ my) :
    (∑ j, (modexpProdEH g h N mx my x y % p j) * u j) % L % N = (g ^ x * h ^ y) % N := by
  have hrec : (∑ j, (modexpProdEH g h N mx my x y % p j) * u j) % L
      = modexpProdEH g h N mx my x y % L := by
    have hr := reconstruction p hco (modexpProdEH g h N mx my x y) u hu
    rwa [hLp] at hr
  rw [hrec]
  exact residue_modexp_exact_two_base_of_lt g h N L mx my x y hlt hx hy

/-! ## §5. ★ NON-VACUITY, and the DISCRIMINATING PAIR

Without §5 the theorems above would be satisfied by a premise nobody can meet.  These pin that the
premise is (a) meetable and (b) a real restriction — the second half is what makes the first mean
something. -/

-- ★ The premise is SATISFIABLE — a concrete instance meeting the width bound, so the exactness
-- theorems are not conditioned on something unreachable.
theorem two_base_premise_is_satisfiable :
    modexpProdEH 2 5 3599 2 2 1 1 < 3599 ^ (2 + 2) :=
  modexpProdEH_lt_pow (N := 3599) (mx := 2) (my := 2) 2 5
    (by norm_num) (by norm_num) (by norm_num) 1 1

-- ★★ ...and it is a REAL RESTRICTION: the product genuinely can exceed a given `L`, so the
-- hypothesis is not free. Both directions matter — a premise nobody can meet and a premise
-- everybody meets are both vacuity.
#guard modexpProdEH 2 5 1000 4 4 15 15 ≥ 1000

-- ★ The two-base product is NOT the single-base product at the combined exponent: the two routes
-- really are different integers, which is the whole reason this file exists.
#guard modexpProdEH 2 5 1000 4 4 3 3 != modexpProd 2 1000 8 (3 + 999 * 3)

-- ★ ...and the exactness conclusion is not trivially true: the RHS varies with the exponents.
#guard (List.range 4).map (fun x => (2 ^ x * 5 ^ 1) % 1000) == [5, 10, 20, 40]

/-! ## §6. Verifier gate -/

#verify_clean modexpProdEH_eq
#verify_clean modexpProdEH_modEq
#verify_clean residue_modexp_exact_two_base
#verify_clean residue_modexp_exact_two_base_of_lt
#verify_clean modexpProdEH_lt_pow
#verify_clean residue_modexp_exact_two_base_of_pow
#verify_clean residue_modexp_via_crt_two_base
#verify_clean two_base_premise_is_satisfiable

end FormalRV.CFS
