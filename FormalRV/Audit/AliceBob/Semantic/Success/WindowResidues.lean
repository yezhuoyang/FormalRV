import Batteries.Tactic.OpenPrivate
import FormalRV.Audit.AliceBob.Semantic.Success.TopClauses
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareResidueWindowWord

/-!
# The window residues of each prime, from the `requires` of `alicebob`

This module proves the window residues of Gidney2025 (`Primes/HoareResidueWindowWord`, theorem T1 of
its success bound) from the `requires` of `alicebob` (`abtrow.requires`): the residue register of
prime `i` after loops 1 to 3 holds `X(y) mod pAt(i)` (`ab_residueValue_eq_wordX`), with the window
word `X(y) = wordX u y` below `modN ^ W1 ≤ resProd(P)` (`ab_wordX_lt_pow`, `ab_pow_le_resProd`) and
equal, modulo `modN`, to the two-base power of the exponent word (`ab_wordX_mod_modN`).

`ab_resAt_product` is the residue value of `Primes/HoareDlogAdmission.resAt_product_of_top`: the
parsed residue is the product, modulo the prime, of the window products the exponent word selects.
It reads clauses 1 to 4, 19, 25, 55, 56, 59 and 63 of the `requires`; `ab_pow_le_resProd` reads
clause 61. The window word and the residue values are Gidney2025's definitions.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.AliceBob.Semantic.Success

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.TopFramed
open FormalRV.Audit.AliceBob.Semantic.Top
open ResourceProof (gDefs)
open HoareDlogTables (Tables)
open HoareContributionValues (residueValue residueValue_of_lt resProdN resProd_app_value)
open HoareResidueWindowWord (wordX)
open FormalRV.Shor.Witness (winProd winWord winWord_lt winWord_mod_of_lt)
open scoped BigOperators

open private residue_product from FormalRV.Audit.Gidney2025.Semantic.Primes.HoareDlogAdmission

/-- The parsed residue is the product, modulo the prime, of the window products the exponent word
selects: one entry of the window table per window. -/
theorem ab_resAt_product (i F : Nat) (c : Ctx) (v : String → Nat) (y : Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (T : Tables) (hT : T.At c) (hi : i < v "P")
    (hr : SProp'.holds gDefs (F + 2 * i + v "W1" + v "w1" + 14) c abtrow.requires) :
    SExpr.evalF gDefs (F + 2 * i + v "W1" + v "w1" + 14) c (.app "resAt" [.lit i, .lit y]) =
      (((∏ j ∈ Finset.range (v "W1"), winProd (v "baseG") (v "baseH") (v "modN") (v "w1")
        (v "mx") (v "m") j (y / 2 ^ (j * v "w1") % 2 ^ v "w1")) % T.pr i : Nat) : ℂ) := by
  let G := F + 2 * i + v "W1" + v "w1" + 10
  have hr4 : SProp'.holds gDefs (G + 4) c abtrow.requires := hr
  have N := ab_top_num _ c v hv hr
  have hlt := ab_exp_lt _ c v hv hr
  have hW := ab_window_count _ c v hv hr
  have hp := ab_prime_values (G + 2) c v hv T hT hr4 i hi
  have hn1 := ab_modN_gt_one (G + 3) c v hv hr4
  have ht := ab_table_powers G c v hv T hT
    (fun k hk ↦ by
      have := (ab_prime_values (G + 2) c v hv T hT hr4 k hk).1
      omega) hn1 hr4
  rw [HoarePrimeResidueValue.resAt_app_value i F c _ _ (v "P") (v "mx")
    (v "D") (v "w1") (v "W1") y T hT (by have := hp.1; omega)
    (hv "P") (hv "mx") (hv "D") (hv "w1") (hv "W1")
    (evalF_lit_any _ _ _ _) (evalF_lit_any _ _ _ _)]
  rw [residue_product T (v "W1") (v "w1") y (v "P") i (v "D") (v "cl") (v "baseG") (v "baseH")
    (v "modN") (v "mx") (v "m") (lt_of_le_of_lt hW hlt) N.clD hp.2.1 hi
    (by have := hp.1; omega) (ht i hi)]

/-- `X(y) < modN ^ W1`: one factor below `modN` per window. -/
theorem ab_wordX_lt_pow (FL : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hr : SProp'.holds gDefs FL c abtrow.requires) (hFL : 1 ≤ FL) (y : Nat) :
    wordX v y < v "modN" ^ v "W1" := by
  obtain ⟨F, rfl⟩ : ∃ F, FL = F + 1 := ⟨FL - 1, by omega⟩
  have hn := ab_modN_gt_one F c v hv hr
  have N := ab_top_num _ c v hv hr
  have hW : 0 < v "W1" := by
    rcases Nat.eq_zero_or_pos (v "W1") with h | h
    · have h1 := N.mW
      rw [h, zero_mul] at h1
      have := N.mxy; have := N.mx1
      omega
    · exact h
  exact winWord_lt _ _ _ _ _ _ _ y (by omega) hW

/-- Modulo `modN` the window word is the two-base power `baseG^(y mod 2^mx) * baseH^(y / 2^mx)`,
for an exponent word `y` of `m` bits. -/
theorem ab_wordX_mod_modN (FL : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hr : SProp'.holds gDefs FL c abtrow.requires) (y : Nat) (hy : y < 2 ^ v "m") :
    wordX v y % v "modN" =
      v "baseG" ^ (y % 2 ^ v "mx") * v "baseH" ^ (y / 2 ^ v "mx") % v "modN" := by
  have N := ab_top_num FL c v hv hr
  exact winWord_mod_of_lt _ _ _ _ _ _ _ y (by have := N.mxy; omega) N.mW hy

/-- `modN ^ W1 ≤ resProd(P)`, clause 61 at the instance's primes: the residue system holds every
window word without wrap-around. -/
theorem ab_pow_le_resProd (FL : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hr : SProp'.holds gDefs FL c abtrow.requires) (T : Tables) (hT : T.At c) (hFL : 3 ≤ FL) :
    v "modN" ^ v "W1" ≤ resProdN T (v "P") := by
  obtain ⟨F, rfl⟩ : ∃ F, FL = F + 3 := ⟨FL - 3, by omega⟩
  exact le_of_holds _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "modN")) (valN_var _ _ _ _ _ (hv "W1")))
    (resProd_app_value F c (.var "P") (v "P") T hT (valN_var _ _ _ _ _ (hv "P")))
    (ab_clause (F + 3) c hr 61)

/-- The residue register of prime `i` after loops 1 to 3 holds `X(y) mod p_i`: the source's
`resAt(i, y)`, as the natural number `residueValue`, is the window word modulo `pAt(i)`. -/
theorem ab_residueValue_eq_wordX (FL : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hr : SProp'.holds gDefs FL c abtrow.requires) (T : Tables) (hT : T.At c)
    (hFL : 2 * v "P" + v "W1" + v "w1" + 14 ≤ FL) (i : Nat) (hi : i < v "P") (y : Nat) :
    residueValue T (v "P") (v "D") (v "w1") (v "W1") i y = wordX v y % T.pr i := by
  obtain ⟨F, rfl⟩ : ∃ F, FL = F + 2 * i + v "W1" + v "w1" + 14 :=
    ⟨FL - (2 * i + v "W1" + v "w1" + 14), by omega⟩
  have hp := ab_prime_values (F + 2 * i + v "W1" + v "w1" + 12) c v hv T hT hr i hi
  have hp1 : 1 < T.pr i := by have := hp.1; omega
  have h1 := ab_resAt_product i F c v y hv T hT hi hr
  have h2 := HoarePrimeResidueValue.resAt_app_value i F c (.lit i) (.lit y) (v "P") (v "mx")
    (v "D") (v "w1") (v "W1") y T hT hp1 (hv "P") (hv "mx") (hv "D") (hv "w1") (hv "W1")
    (evalF_lit_any _ _ _ _) (evalF_lit_any _ _ _ _)
  rw [residueValue_of_lt T _ _ _ _ i y hp1]
  unfold wordX winWord
  exact_mod_cast h2.symm.trans h1

#verify_clean ab_resAt_product
#verify_clean ab_wordX_lt_pow
#verify_clean ab_wordX_mod_modN
#verify_clean ab_pow_le_resProd
#verify_clean ab_residueValue_eq_wordX

end FormalRV.Audit.AliceBob.Semantic.Success
