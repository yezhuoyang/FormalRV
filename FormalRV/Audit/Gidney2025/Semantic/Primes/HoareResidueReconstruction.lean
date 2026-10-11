import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareContributionValues
import FormalRV.Shor.Program.Gidney2025ResidueCRT

/-! The reconstruction law of the instance's prime table (finding S2, stage 6, theorem T2 at the
audit's tables).

`CrtUnits T P` says that every coefficient `contribOf(resProd(P), pAt(i))` is `1` modulo its own
prime.  It is what rebuilds a number below `resProd(P)` from its residues (`crt_sum_of_crtUnits`),
and it holds for a table of distinct primes (`crtUnits_of_distinct_primes`).

**It is not a consequence of the parsed `requires` of `gidney2025`.**  No conjunct there says that
the `pAt(i)` are primes or pairwise coprime: the per-prime clauses (`2 ≤ pAt(i) ≤ 2^ell`, the
Fermat clause of `gpAt(i)`, the window-logarithm table) hold index by index, and the two clauses
on `resProd(P)` (`modN^W1 ≤ resProd(P)`, `2^f * bmodAbs(resProd(P), modN) < modN`) see only the
product.  A table that lists one prime twice satisfies all of them, and `CrtUnits` fails for it
(`not_crtUnits_of_repeated`): the coefficient of the repeated prime is `0`. -/
set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareResidueReconstruction
open scoped BigOperators
open Finset
open HoareDlogTables (Tables)
open HoareContributionValues (crtCoefficient resProdN)
open FormalRV.Shor.Program.Gidney2025Residue (coprime_of_units crt_sum_modEq_of_units
  coeff_unit_of_distinct_primes)

/-- ★ **The reconstruction law of the prime table**: every coefficient
`contribOf(resProd(P), pAt(i)) = (L / p_i) * ((L / p_i)^(p_i - 2) mod p_i)` is `1` modulo its own
prime `p_i`. -/
def CrtUnits (T : Tables) (P : Nat) : Prop :=
  ∀ i < P, crtCoefficient (resProdN T P) (T.pr i) % T.pr i = 1

/-- The law as a congruence, at moduli above `1`. -/
theorem CrtUnits.modEq {T : Tables} {P : Nat} (h : CrtUnits T P) (hp2 : ∀ i < P, 2 ≤ T.pr i)
    (i : Nat) (hi : i < P) :
    (∏ k ∈ range P, T.pr k) / T.pr i *
      (((∏ k ∈ range P, T.pr k) / T.pr i) ^ (T.pr i - 2) % T.pr i) ≡ 1 [MOD T.pr i] := by
  have h1 := h i hi
  unfold crtCoefficient resProdN at h1
  unfold Nat.ModEq
  rw [h1, Nat.mod_eq_of_lt (hp2 i hi)]

/-- ★ Distinct primes satisfy the law (Fermat). -/
theorem crtUnits_of_distinct_primes (T : Tables) (P : Nat) (hp : ∀ i < P, (T.pr i).Prime)
    (hinj : ∀ i < P, ∀ k < P, T.pr i = T.pr k → i = k) : CrtUnits T P := by
  intro i hi
  have h := coeff_unit_of_distinct_primes T.pr P hp hinj i hi
  unfold Nat.ModEq at h
  rwa [Nat.mod_eq_of_lt (hp i hi).one_lt] at h

/-- ★ **T2 at the instance's table.** Under the law, the residues modulo the `pAt(i)` rebuild any
`X` modulo `resProd(P)`: `Σ_i (X mod p_i) · contribOf(L, p_i) ≡ X (mod L)`. -/
theorem crt_sum_of_crtUnits {T : Tables} {P : Nat} (h : CrtUnits T P)
    (hp2 : ∀ i < P, 2 ≤ T.pr i) (X : Nat) :
    ∑ i ∈ range P, X % T.pr i * crtCoefficient (resProdN T P) (T.pr i) ≡
      X [MOD resProdN T P] :=
  crt_sum_modEq_of_units T.pr
    (fun i => ((∏ k ∈ range P, T.pr k) / T.pr i) ^ (T.pr i - 2) % T.pr i) P (h.modEq hp2) X

/-- ★ The law forces the primes of the table to be pairwise coprime. -/
theorem CrtUnits.coprime {T : Tables} {P : Nat} (h : CrtUnits T P) (hp2 : ∀ i < P, 2 ≤ T.pr i) :
    ∀ i < P, ∀ k < P, i ≠ k → Nat.Coprime (T.pr i) (T.pr k) :=
  coprime_of_units T.pr
    (fun i => ((∏ k ∈ range P, T.pr k) / T.pr i) ^ (T.pr i - 2) % T.pr i) P (h.modEq hp2)

/-- ★ A table that repeats a prime does not satisfy the law. -/
theorem not_crtUnits_of_repeated (T : Tables) (P i k : Nat) (hp2 : ∀ j < P, 2 ≤ T.pr j)
    (hi : i < P) (hk : k < P) (hik : i ≠ k) (heq : T.pr i = T.pr k) : ¬ CrtUnits T P := by
  intro h
  have hc := h.coprime hp2 i hi k hk hik
  rw [heq, Nat.coprime_self] at hc
  have := hp2 k hk
  omega

#verify_clean crtUnits_of_distinct_primes
#verify_clean crt_sum_of_crtUnits
#verify_clean CrtUnits.coprime
#verify_clean not_crtUnits_of_repeated

end FormalRV.Audit.Gidney2025.HoareResidueReconstruction
