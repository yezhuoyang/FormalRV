import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareContributionValues
import FormalRV.Shor.Program.Gidney2025ResidueCRT

/-!
# CRT reconstruction law of the instance's prime table

This module states the reconstruction law of the instance's prime table. `CrtUnits T P` says that every
coefficient `contribOf(resProd(P), pAt(i))` is `1` modulo its own prime. It is what rebuilds a number below
`resProd(P)` from its residues (`crt_sum_of_crtUnits`), and it holds for a table of distinct primes
(`crtUnits_of_distinct_primes`).

## The clause of the parsed `requires`

The parsed `requires` of `gidney2025` states the law: its 65th and last conjunct is
`∀ i < P . contribOf(resProd(P), pAt(i)) % pAt(i) = 1` (`crtClause`), and at a context that carries the
tables that clause is `CrtUnits` (`holds_crtClause_iff`). No other conjunct gives it: the per-prime clauses
(`2 ≤ pAt(i) ≤ 2^ell`, the Fermat clause of `gpAt(i)`, the window-logarithm table) hold index by index, and
the two clauses on `resProd(P)` (`modN^W1 ≤ resProd(P)`, `2^f * bmodAbs(resProd(P), modN) < modN`) see only
the product. A table that lists one prime twice satisfies all of those, and `CrtUnits` fails for it
(`not_crtUnits_of_repeated`): the coefficient of the repeated prime is `0`.

## References

Theorem T2 at the audit's tables in `docs/design/GIDNEY2025_S2_REPAIR.md`; finding S12 of
`docs/maintenance/SOUNDNESS_AUDIT_2026-10-10.md`.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareResidueReconstruction
open scoped BigOperators
open Finset
open HoareDlogTables (Tables)
open HoareContributionValues (crtCoefficient resProdN)
open FormalRV.Shor.Program.Gidney2025Residue (coprime_of_units crt_sum_modEq_of_units
  coeff_unit_of_distinct_primes)

/-- **The reconstruction law of the prime table**: every coefficient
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

/-- Distinct primes satisfy the law (Fermat). -/
theorem crtUnits_of_distinct_primes (T : Tables) (P : Nat) (hp : ∀ i < P, (T.pr i).Prime)
    (hinj : ∀ i < P, ∀ k < P, T.pr i = T.pr k → i = k) : CrtUnits T P := by
  intro i hi
  have h := coeff_unit_of_distinct_primes T.pr P hp hinj i hi
  unfold Nat.ModEq at h
  rwa [Nat.mod_eq_of_lt (hp i hi).one_lt] at h

/-- **T2 at the instance's table.** Under the law, the residues modulo the `pAt(i)` rebuild any
`X` modulo `resProd(P)`: `Σ_i (X mod p_i) · contribOf(L, p_i) ≡ X (mod L)`. -/
theorem crt_sum_of_crtUnits {T : Tables} {P : Nat} (h : CrtUnits T P)
    (hp2 : ∀ i < P, 2 ≤ T.pr i) (X : Nat) :
    ∑ i ∈ range P, X % T.pr i * crtCoefficient (resProdN T P) (T.pr i) ≡
      X [MOD resProdN T P] :=
  crt_sum_modEq_of_units T.pr
    (fun i => ((∏ k ∈ range P, T.pr k) / T.pr i) ^ (T.pr i - 2) % T.pr i) P (h.modEq hp2) X

/-- The law forces the primes of the table to be pairwise coprime. -/
theorem CrtUnits.coprime {T : Tables} {P : Nat} (h : CrtUnits T P) (hp2 : ∀ i < P, 2 ≤ T.pr i) :
    ∀ i < P, ∀ k < P, i ≠ k → Nat.Coprime (T.pr i) (T.pr k) :=
  coprime_of_units T.pr
    (fun i => ((∏ k ∈ range P, T.pr k) / T.pr i) ^ (T.pr i - 2) % T.pr i) P (h.modEq hp2)

/-- A table that repeats a prime does not satisfy the law. -/
theorem not_crtUnits_of_repeated (T : Tables) (P i k : Nat) (hp2 : ∀ j < P, 2 ≤ T.pr j)
    (hi : i < P) (hk : k < P) (hik : i ≠ k) (heq : T.pr i = T.pr k) : ¬ CrtUnits T P := by
  intro h
  have hc := h.coprime hp2 i hi k hk hik
  rw [heq, Nat.coprime_self] at hc
  have := hp2 k hk
  omega

/-! ### The clause of the parsed `requires` -/

section clause
open HoareContributionValues (contribOf_app_value resProd_app_value)
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs pAt_app_value)

/-- The residue-system clause of the program text,
`∀ i < P . contribOf(resProd(P), pAt(i)) % pAt(i) = 1`: the 65th and last conjunct of the parsed
`requires` of `gidney2025` (pinned to the parse by `TopFramed.c64`,
`Composition/Success/AccumulatorDeviation`). -/
def crtClause : SProp' :=
  .allLt "i" (.var "P")
    (.cmp .eq
      (.mod (.app "contribOf" [.app "resProd" [.var "P"], .app "pAt" [.var "i"]])
        (.app "pAt" [.var "i"]))
      (.lit 1))

/-- One coefficient modulo its own prime, in the source's arithmetic: the left side of the clause
at index `i`. -/
theorem crtCoefficient_mod_value (F : Nat) (c : Ctx) (T : Tables) (hT : T.At c) (p i : Nat)
    (hP : c.lookupVar "P" = (p : ℂ)) (hp2 : 2 ≤ T.pr i) :
    SExpr.evalF gDefs (F + 4) (c.withVar "i" (i : ℂ))
        (.mod (.app "contribOf" [.app "resProd" [.var "P"], .app "pAt" [.var "i"]])
          (.app "pAt" [.var "i"])) =
      ((crtCoefficient (resProdN T p) (T.pr i) % T.pr i : Nat) : ℂ) := by
  have hT' : T.At (c.withVar "i" (i : ℂ)) := hT.withVar "i" _
  have vi (f : Nat) : SExpr.evalF gDefs f (c.withVar "i" (i : ℂ)) (.var "i") = (i : ℂ) :=
    valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar])
  have vP (f : Nat) : SExpr.evalF gDefs f (c.withVar "i" (i : ℂ)) (.var "P") = (p : ℂ) :=
    valN_var _ _ _ _ _ (by rw [← hP]; simp [Ctx.withVar, Ctx.lookupVar])
  have vp (f : Nat) : SExpr.evalF gDefs (f + 2) (c.withVar "i" (i : ℂ)) (.app "pAt" [.var "i"]) =
      (T.pr i : ℂ) := pAt_app_value f _ (.var "i") i (vi _) T.pr hT'.1
  exact valN_mod _ _ _ _ _ _ _
    (contribOf_app_value (F + 1) _ _ _ (resProdN T p) (T.pr i)
      (resProd_app_value F _ (.var "P") p T hT' (vP _)) (vp _) (by omega))
    (vp _) (by omega)

/-- **The clause is the reconstruction law.** At a context that carries the tables `T` and binds
`P` to `p`, with every prime at least `2`, the parsed clause holds exactly when `CrtUnits T p`
does. -/
theorem holds_crtClause_iff (F : Nat) (c : Ctx) (T : Tables) (hT : T.At c) (p : Nat)
    (hP : c.lookupVar "P" = (p : ℂ)) (hp2 : ∀ i < p, 2 ≤ T.pr i) :
    SProp'.holds gDefs (F + 4) c crtClause ↔ CrtUnits T p := by
  have hPn : toN (SExpr.evalF gDefs (F + 4) c (.var "P")) = p :=
    valN_toN (valN_var _ _ _ _ _ hP)
  constructor
  · intro h i hi
    exact eq_of_holds gDefs (F + 4) _ _ _ _ 1
      (crtCoefficient_mod_value F c T hT p i hP (hp2 i hi)) (evalF_lit_any _ _ _ _)
      (h i (by rw [hPn]; exact hi))
  · intro h i hi
    rw [hPn] at hi
    exact holds_eq gDefs (F + 4) _ _ _ _ 1
      (crtCoefficient_mod_value F c T hT p i hP (hp2 i hi)) (evalF_lit_any _ _ _ _) (h i hi)

end clause

#verify_clean crtUnits_of_distinct_primes
#verify_clean crt_sum_of_crtUnits
#verify_clean CrtUnits.coprime
#verify_clean not_crtUnits_of_repeated
#verify_clean crtCoefficient_mod_value
#verify_clean holds_crtClause_iff

end FormalRV.Audit.Gidney2025.HoareResidueReconstruction
