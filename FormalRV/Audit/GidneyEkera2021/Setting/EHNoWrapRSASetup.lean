/-
  FormalRV.Audit.GidneyEkera2021.EHNoWrapRSASetup
  ════════════════════════════════════════════════════════════════════════════
  REDUCING `EHNoWrap` to its minimal RSA residuals: one dischargeable BY CONSTRUCTION, one IRREDUCIBLE WHP.

  `EHNoWrapStructural.ehNoWrap_of_carmichael_balanced` reduced `EHNoWrap S` (the EH no-wrap /
  order-size condition `2^(ℓ+m) + 2^ℓ·d ≤ r`, 1702.00249 l.453) to THREE labelled RSA conditions
  plus one arithmetic side-condition:

    (1) balanced primes    `2^a ≤ p−1`, `2^b ≤ q−1`
    (2) maximal-order `g`  `S.r = λ(N) = Carmichael N`
    (3) small shared factor `gcd(p−1, q−1) ≤ 2^c`
    (+) arithmetic fit     `c + (2m−19) ≤ a + b`

  Here we SHARPEN each condition into what it really is.  (1) becomes DETERMINISTIC; (2)'s EXISTENCE is
  proven and it is dischargeable BY CONSTRUCTION (`g` is a free parameter); leaving (3) — small
  `gcd(p−1,q−1)` — as the ONE genuinely IRREDUCIBLE residual (`p, q` are fixed by `N`, cannot be chosen).
  ⚠️ The reduction theorems below carry BOTH (2) `hord : gIsMaxOrder S` AND (3) `hgcd` as live,
  unproven hypotheses; the distinction is HOW each is discharged (construction vs. WHP-over-instance),
  NOT that (2) is already proven away — it is not.

  ─ CONDITION (1) — DETERMINISTIC, PROVEN.  For an RSA modulus `N = pq` with balanced `~n/2`-bit
    primes, `2^a ≤ p−1` is NOT a probabilistic assumption — it follows from the key-generation SIZE
    constraint alone.  `balanced_of_bitlength` derives `2^a ≤ p−1` from the strict lower bit bound
    `2^a < p` (which any prime exceeding `2^a` satisfies).  So (1) is discharged from the setup sizes.

  ─ CONDITION (2) — EXISTENCE PROVEN, DISCHARGEABLE BY CONSTRUCTION, "chosen g" NAMED.  A maximal-order
    element of `(ZMod N)ˣ` EXISTS as a THEOREM: `(ZMod N)ˣ` is a finite commutative group, so it has an
    element whose order equals its exponent (`Monoid.exists_orderOf_eq_exponent`), and that exponent IS
    the Carmichael function `λ(N)` (`ArithmeticFunction.carmichael_eq_exponent`).  This is
    `exists_maxOrder_unit` / `exists_maxOrder_elt` below — a maximal-order generator provably exists.
    The setting's order field `S.r` is literally the Mathlib `orderOf (g : ZMod N)` (`r_eq_orderOf`,
    grounding the hand-rolled minimal-period fields `h_r_pos/period/minimal` in the group-theoretic
    order).  Hence "the CHOSEN `g` is maximal order" is the precise, checkable predicate
    `gIsMaxOrder S : S.r = λ(N)`, equivalently `orderOf (S.g : ZMod S.N) = λ(N)`
    (`gIsMaxOrder_iff_orderOf`).
    ⚠️ `hord : gIsMaxOrder S` REMAINS a live hypothesis of the reduction below — it is NOT proven
    universally (not every unit is maximal-order in the non-cyclic `(ZMod pq)ˣ`).  But UNLIKE (3) it is
    DISCHARGEABLE BY CONSTRUCTION: `g` is a FREE algorithm parameter, a maximal-order `g` PROVABLY
    EXISTS (`exists_maxOrder_unit`), and attainment is decidably CHECKABLE at key generation (compute
    `orderOf`).  So it is a good-CHOICE condition with proven existence, not an irreducible obstruction —
    distinct in kind from (3), which cannot be chosen at all.

  ─ CONDITION (3) — THE IRREDUCIBLE WHP ASSUMPTION.  `gcd(p−1, q−1) ≤ 2^c` is the genuine
    "with-high-probability over random RSA" condition, carried as an explicit named hypothesis and NOT
    faked.  It is load-bearing because `r = λ(N) = lcm(p−1,q−1) = (p−1)(q−1)/gcd(p−1,q−1)`; the order
    `r ≥ 2^(2m−19)` needs the shared factor small so the lcm is not deflated below the window size.
    UNLIKE (2)'s `g`, the primes `p, q` are FIXED by the modulus `N` to be factored and CANNOT be
    chosen, so this can only be ASSUMED to hold WHP over random RSA — never chosen or constructed; that
    is what makes it the irreducible residual.  For random balanced primes `gcd(p−1,q−1)` is typically
    `2` (both `p−1,q−1` even, larger common factors rare), so `c = 1` holds with enormous slack (see
    `ge2021_rsa2048_arith_fit`: at the `n = 2048` schedule `m = 1023` only `c ≤ 19` is required, i.e.
    `gcd ≤ 2^19`).  But a SPECIFIC instance can fail, so this is NOT a theorem.  Proving the DENSITY
    (the fraction of RSA instances with small `gcd(p−1,q−1)`) needs divisor-sum / gcd-distribution
    bounds over random primes that Mathlib does not have (no `∑_{d<B} φ(d)` estimate, no
    gcd-distribution for random primes).

  ★ HONEST SCOPE.  After this file, `EHNoWrap S` — hence (via `EHOracleBornWeld` / `EHNoWrapReindex`)
  the FLAT-LADDER oracle-Born correctness — rests on TWO number-theoretic hypotheses of the reduction:
  (2) `hord : gIsMaxOrder S` (a maximal-order `g`) and (3) `hgcd : gcd(p−1, q−1) ≤ 2^c`.  Of these, (2)
  is DISCHARGEABLE BY CONSTRUCTION (existence PROVEN here, `g` freely chosen, attainment checkable) and
  (1) is DETERMINISTIC (proven from the sizes) with the arithmetic fit discharged from the balanced
  sizes; so the ONE genuinely IRREDUCIBLE residual is the small-gcd condition (3) — a WHP-over-random-RSA
  assumption the paper ALSO makes (it makes `EHNoWrap` satisfiable via `ℓ = m − 20`, without proving the
  density).  Fully proving the small-gcd density is beyond Mathlib and beyond-paper.  (The downstream
  `EHNoWrapReindex`/`EHOracleBornWeld` bridge additionally needs CONSTRUCTIVE, non-WHP circuit-layout /
  modular-inverse side-conditions — `hbits, hw, hN1, hN2, hg, hyi` — which are mechanical, not
  number-theoretic residuals.  Still scoped to `ladderThenQFT`; the ≥ 1/16 approximate in-place fold and
  the resource-optimized gray/coset/runway circuit remain SEPARATE welds.)
-/
import FormalRV.Audit.GidneyEkera2021.Setting.EHNoWrapStructural
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHNoWrapRSASetup

open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting EHNoWrap)
open FormalRV.Audit.GidneyEkera2021.EHNoWrapStructural (ehNoWrap_of_carmichael_balanced)
open ArithmeticFunction

/-! ## §1. Condition (2) — maximal-order generator: EXISTENCE (proven) + precise naming.

The generator `g` must have MAXIMAL multiplicative order `λ(N)`.  We prove such a `g` EXISTS (it is a
theorem, not an assumption) and pin down the precise per-`g` predicate. -/

/-- **★ A maximal-order UNIT of `(ZMod N)ˣ` exists** (`N ≠ 0`).  The finite commutative group
    `(ZMod N)ˣ` has an element whose order equals its exponent (`Monoid.exists_orderOf_eq_exponent`,
    using `Monoid.ExponentExists.of_finite`), and that exponent is the Carmichael function `λ(N)`
    (`ArithmeticFunction.carmichael_eq_exponent`).  So a maximal-order generator provably exists —
    condition (2) is achievable, not vacuous. -/
theorem exists_maxOrder_unit (N : ℕ) (hN : N ≠ 0) :
    ∃ u : (ZMod N)ˣ, orderOf u = ArithmeticFunction.Carmichael N := by
  haveI : NeZero N := ⟨hN⟩
  obtain ⟨u, hu⟩ :=
    Monoid.exists_orderOf_eq_exponent (G := (ZMod N)ˣ) Monoid.ExponentExists.of_finite
  exact ⟨u, by rw [hu, ArithmeticFunction.carmichael_eq_exponent hN]⟩

/-- **★ A maximal-order ELEMENT of `ZMod N` exists** — the same existence, phrased as a unit *element*
    `x : ZMod N` (with `IsUnit x`) of order `λ(N)`, matching the form `orderOf (g : ZMod N)` used by
    the setting.  Via `orderOf_units`. -/
theorem exists_maxOrder_elt (N : ℕ) (hN : N ≠ 0) :
    ∃ x : ZMod N, IsUnit x ∧ orderOf x = ArithmeticFunction.Carmichael N := by
  obtain ⟨u, hu⟩ := exists_maxOrder_unit N hN
  exact ⟨(u : ZMod N), u.isUnit, by rw [← hu, orderOf_units]⟩

/-- **★ The setting's order field `S.r` IS the Mathlib multiplicative order of `g` in `ZMod N`.**
    Grounds the hand-rolled minimal-positive-period fields (`h_r_pos`, `h_r_period`, `h_r_minimal`)
    in the genuine group-theoretic `orderOf (S.g : ZMod S.N)`, via `orderOf_eq_iff` and the
    `Nat.ModEq ↔ ZMod`-equality bridge `ZMod.natCast_eq_natCast_iff`. -/
theorem r_eq_orderOf (S : EHWeldSetting) : S.r = orderOf (S.g : ZMod S.N) := by
  haveI : NeZero S.N := ⟨by have := S.h_N; omega⟩
  have cast_iff : ∀ s : ℕ, (S.g : ZMod S.N) ^ s = 1 ↔ S.g ^ s ≡ 1 [MOD S.N] := by
    intro s
    rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod S.N), ZMod.natCast_eq_natCast_iff]
  symm
  rw [orderOf_eq_iff S.h_r_pos]
  exact ⟨(cast_iff S.r).mpr S.h_r_period,
    fun m hm hm0 h => S.h_r_minimal m hm0 hm ((cast_iff m).mp h)⟩

/-- **The precise "chosen `g` is maximal order" predicate** — `S.r = λ(N)`.  Existence
    (`exists_maxOrder_unit`) shows it is satisfiable; a specific `g` attaining it is verified at key
    generation (not automatic in the non-cyclic `(ZMod pq)ˣ`). -/
def gIsMaxOrder (S : EHWeldSetting) : Prop :=
  S.r = ArithmeticFunction.Carmichael S.N

/-- **★ `gIsMaxOrder` is exactly "g's `ZMod` unit has maximal order `λ(N)`."**  Combining
    `r_eq_orderOf` with the definition, the checkable predicate is the genuine group-theoretic
    `orderOf (S.g : ZMod S.N) = λ(N)`. -/
theorem gIsMaxOrder_iff_orderOf (S : EHWeldSetting) :
    gIsMaxOrder S ↔ orderOf (S.g : ZMod S.N) = ArithmeticFunction.Carmichael S.N := by
  unfold gIsMaxOrder; rw [r_eq_orderOf S]

/-! ## §2. Condition (1) — balanced primes from bit-length (DETERMINISTIC). -/

/-- **★ Balanced-prime bound from a bit-length lower bound (deterministic).**  A prime (indeed any
    natural) exceeding `2^a` satisfies `2^a ≤ p − 1`.  This is the key-generation size constraint,
    NOT a probabilistic assumption — condition (1) is discharged from the setup sizes. -/
theorem balanced_of_bitlength {p a : ℕ} (hpsz : 2 ^ a < p) : 2 ^ a ≤ p - 1 := by
  have : (1 : ℕ) ≤ 2 ^ a := Nat.one_le_two_pow
  omega

/-! ## §3. The reduction — `EHNoWrap` from RSA setup (maximal-order `g` + the irreducible small-gcd). -/

/-- **★★★ `EHNoWrap` from RSA setup, with condition (1) DETERMINISTIC.**  Given the GE2021 register
    convention `ℓ + 20 ≤ m`, distinct odd primes `p, q` with `N = pq`, a MAXIMAL-ORDER `g`
    (`hord : gIsMaxOrder S`; existence proven in §1, dischargeable by construction), the balanced
    bit-length LOWER bounds `2^a < p`, `2^b < q` (deterministic key-gen sizes, §2), the arithmetic fit
    `c + (2m−19) ≤ a + b`, and the small-gcd assumption `gcd(p−1,q−1) ≤ 2^c`, we get `EHNoWrap S`.
    Condition (1) is discharged internally via `balanced_of_bitlength`; the rest composes
    `ehNoWrap_of_carmichael_balanced`.  TWO number-theoretic hypotheses remain live: `hord` (a
    maximal-order `g` — dischargeable by CONSTRUCTION, existence proven) and `hgcd` (small gcd — the
    IRREDUCIBLE WHP residual, since `p, q` are fixed by `N`).  See the file header for the distinction. -/
theorem ehNoWrap_of_rsa_setup (S : EHWeldSetting) {p q a b c : ℕ}
    (hℓm : S.ℓ + 20 ≤ S.m)
    (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q)
    (hN : S.N = p * q) (hord : gIsMaxOrder S)
    (hpsz : 2 ^ a < p) (hqsz : 2 ^ b < q)
    (hgcd : Nat.gcd (p - 1) (q - 1) ≤ 2 ^ c)
    (harith : c + (2 * S.m - 19) ≤ a + b) :
    EHNoWrap S := by
  have hpa : (1 : ℕ) ≤ 2 ^ a := Nat.one_le_two_pow
  have hp0 : 0 < p - 1 := by omega
  exact ehNoWrap_of_carmichael_balanced S hℓm hp hq hp2 hq2 hpq hN hord hp0
    (balanced_of_bitlength hpsz) (balanced_of_bitlength hqsz) hgcd harith

/-- **★★★ `EHNoWrap` for BALANCED RSA at the GE2021 schedule — arithmetic fit AUTO-discharged.**  For
    balanced primes each exceeding `2^m` (`2^S.m < p`, `2^S.m < q` — i.e. `a = b = m`; the GE2021
    primes are `n/2 = (m+1)`-bit, so `2^m` is the lower edge, exceeded strictly since `p, q` are odd
    primes), the arithmetic fit `c + (2m−19) ≤ 2m` reduces to `c ≤ 19`, so `EHNoWrap S` follows from:
    a maximal-order `g` (`hord`; existence proven §1, dischargeable by construction), and the small-gcd
    assumption `gcd(p−1,q−1) ≤ 2^c` with `c ≤ 19` (i.e. `gcd(p−1,q−1) ≤ 2^19`).  The odd-prime side
    conditions `p, q ≠ 2` are derived from the sizes (`2^m ≥ 2`).  This ISOLATES the small-gcd
    condition as the one IRREDUCIBLE WHP residual (the maximal-order `g` being the separate,
    construction-dischargeable hypothesis), with the fit's slack made explicit. -/
theorem ehNoWrap_of_rsa_balanced (S : EHWeldSetting) {p q c : ℕ}
    (hℓm : S.ℓ + 20 ≤ S.m)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hN : S.N = p * q) (hord : gIsMaxOrder S)
    (hpsz : 2 ^ S.m < p) (hqsz : 2 ^ S.m < q)
    (hgcd : Nat.gcd (p - 1) (q - 1) ≤ 2 ^ c) (hc : c ≤ 19) :
    EHNoWrap S := by
  have hℓ := S.h_ℓ
  have h2m : (2 : ℕ) ≤ 2 ^ S.m := by
    have := Nat.pow_le_pow_right (show 1 ≤ 2 by norm_num) (show 1 ≤ S.m by omega)
    simpa using this
  have hp2 : p ≠ 2 := by omega
  have hq2 : q ≠ 2 := by omega
  exact ehNoWrap_of_rsa_setup S hℓm hp hq hp2 hq2 hpq hN hord hpsz hqsz hgcd (by omega)

/-- **★ The arithmetic fit at the exact GE2021 `n = 2048` schedule (`m = 1023`).**  With balanced
    `1024`-bit primes (`a = b = m = 1023`), the fit `c + (2·1023 − 19) ≤ 1023 + 1023` holds iff
    `c ≤ 19` — i.e. the one irreducible residual is `gcd(p−1,q−1) ≤ 2^19`, satisfied with vast slack by
    the typical `gcd = 2` (`c = 1`).  Documents the small-gcd condition's slack WITHOUT faking it. -/
theorem ge2021_rsa2048_arith_fit (c : ℕ) (hc : c ≤ 19) :
    c + (2 * 1023 - 19) ≤ 1023 + 1023 := by omega

#verify_clean FormalRV.Audit.GidneyEkera2021.EHNoWrapRSASetup.exists_maxOrder_unit
#verify_clean FormalRV.Audit.GidneyEkera2021.EHNoWrapRSASetup.exists_maxOrder_elt
#verify_clean FormalRV.Audit.GidneyEkera2021.EHNoWrapRSASetup.r_eq_orderOf
#verify_clean FormalRV.Audit.GidneyEkera2021.EHNoWrapRSASetup.gIsMaxOrder_iff_orderOf
#verify_clean FormalRV.Audit.GidneyEkera2021.EHNoWrapRSASetup.balanced_of_bitlength
#verify_clean FormalRV.Audit.GidneyEkera2021.EHNoWrapRSASetup.ehNoWrap_of_rsa_setup
#verify_clean FormalRV.Audit.GidneyEkera2021.EHNoWrapRSASetup.ehNoWrap_of_rsa_balanced
#verify_clean FormalRV.Audit.GidneyEkera2021.EHNoWrapRSASetup.ge2021_rsa2048_arith_fit

end FormalRV.Audit.GidneyEkera2021.EHNoWrapRSASetup
