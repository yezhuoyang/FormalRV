import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareDlogAdmission
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareContributionValues
import FormalRV.Shor.Witness.WindowProductWord

/-!
# The window residues of each prime

This module proves the window residues (`window_residues`): the residue register of prime `i` after loops 1
to 3 holds `X(y) mod pAt(i)`, where the window word `X(y)` (`wordX`) is the product over the `W1` loop-1
windows of the window products `winProd(w1, mx, j, y_j)`, each already reduced modulo `modN`; hence
`X(y) < modN ^ W1 ≤ resProd(P)` and the residue system holds `X(y)` exactly. Modulo `modN` the window word
is the two-base power `baseG^x * baseH^y'` of the exponent word (`wordX_mod_modN`). Every fact is read off
the parsed top `requires`; the residue value is `resAt_product_of_top`. This is theorem T1 of
`docs/design/GIDNEY2025_S2_REPAIR.md`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.Gidney2025.HoareResidueWindowWord
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs gTopReq)
open HoareDlogTables (Tables)
open HoareContributionValues (residueValue residueValue_of_lt resProdN resProd_app_value)
open FormalRV.Shor.Witness (winWord winWord_lt winWord_mod_of_lt)

/-- **The window word `X(y)`** of the instance: the product, over the `W1` loop-1 windows, of
the window products (each reduced modulo `modN`) that the exponent word `y` selects. -/
def wordX (v : String → Nat) (y : Nat) : Nat :=
  winWord (v "baseG") (v "baseH") (v "modN") (v "w1") (v "mx") (v "m") (v "W1") y

section top
variable (FL : Nat) (c : Ctx) (v : String → Nat)
  (hv : ∀ name, c.lookupVar name = (v name : ℂ))
  (htop : SProp'.holds gDefs FL c gTopReq.requires)
include hv htop

/-- The exponent word's layout, read off the parsed top `requires`: the `W1` windows of `w1` bits
cover the `m` bits, `m = mx + my`, and `1 ≤ mx`. -/
theorem word_layout : v "m" ≤ v "W1" * v "w1" ∧ v "mx" + v "my" = v "m" ∧ 1 ≤ v "mx" := by
  have hf : SProp'.holds gDefs FL c
      (.and (.cmp .le (.var "m") (.mul (.var "W1") (.var "w1")))
        (.and (.cmp .eq (.add (.var "mx") (.var "my")) (.var "m"))
          (.cmp .le (.lit 1) (.var "mx")))) := by
    unfold gTopReq at htop
    simp only [SProp'.holds] at htop ⊢
    tauto
  have V (s : String) := valN_var gDefs FL c s (v s) (hv s)
  exact ⟨le_of_holds _ _ _ _ _ _ _ (V "m") (evalF_mul_nat _ _ _ _ _ _ _ (V "W1") (V "w1")) hf.1,
    eq_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (V "mx") (V "my")) (V "m") hf.2.1,
    le_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (V "mx") hf.2.2⟩

/-- There is at least one window. -/
theorem windows_pos : 0 < v "W1" := by
  obtain ⟨h1, h2, h3⟩ := word_layout FL c v hv htop
  rcases Nat.eq_zero_or_pos (v "W1") with h | h
  · rw [h, zero_mul] at h1; omega
  · exact h

/-- `X(y) < modN ^ W1`: one factor below `modN` per window. -/
theorem wordX_lt_pow (hFL : 1 ≤ FL) (y : Nat) : wordX v y < v "modN" ^ v "W1" := by
  obtain ⟨F, rfl⟩ : ∃ F, FL = F + 1 := ⟨FL - 1, by omega⟩
  have hn := HoareDlogAdmission.modN_gt_one_of_top F c v hv htop
  exact winWord_lt _ _ _ _ _ _ _ y (by omega) (windows_pos _ c v hv htop)

/-- Modulo `modN` the window word is the two-base power `baseG^(y mod 2^mx) * baseH^(y / 2^mx)`,
for an exponent word `y` of `m` bits. -/
theorem wordX_mod_modN (y : Nat) (hy : y < 2 ^ v "m") :
    wordX v y % v "modN" =
      v "baseG" ^ (y % 2 ^ v "mx") * v "baseH" ^ (y / 2 ^ v "mx") % v "modN" := by
  obtain ⟨h1, h2, -⟩ := word_layout FL c v hv htop
  exact winWord_mod_of_lt _ _ _ _ _ _ _ y (by omega) h1 hy

variable (T : Tables) (hT : T.At c)
include hT

/-- `modN ^ W1 ≤ resProd(P)`, the `requires` conjunct at the instance's primes: the residue
system holds every window word without wrap-around. -/
theorem pow_le_resProd (hFL : 3 ≤ FL) : v "modN" ^ v "W1" ≤ resProdN T (v "P") := by
  have hf : SProp'.holds gDefs FL c
      (.cmp .le (.pow (.var "modN") (.var "W1")) (.app "resProd" [.var "P"])) := by
    unfold gTopReq at htop
    simp only [SProp'.holds] at htop ⊢
    tauto
  obtain ⟨F, rfl⟩ : ∃ F, FL = F + 3 := ⟨FL - 3, by omega⟩
  exact le_of_holds _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "modN")) (valN_var _ _ _ _ _ (hv "W1")))
    (resProd_app_value F c (.var "P") (v "P") T hT (valN_var _ _ _ _ _ (hv "P"))) hf

/-- The residue register of prime `i` after loops 1 to 3 holds `X(y) mod p_i`: the source's
`resAt(i, y)`, as the natural number `residueValue`, is the window word modulo `pAt(i)`. -/
theorem residueValue_eq_wordX (hFL : 2 * v "P" + v "W1" + v "w1" + 14 ≤ FL) (i : Nat)
    (hi : i < v "P") (y : Nat) :
    residueValue T (v "P") (v "D") (v "w1") (v "W1") i y = wordX v y % T.pr i := by
  obtain ⟨F, rfl⟩ : ∃ F, FL = F + 2 * i + v "W1" + v "w1" + 14 :=
    ⟨FL - (2 * i + v "W1" + v "w1" + 14), by omega⟩
  have hp := HoarePrimeAdmission.prime_values_of_top (F + 2 * i + v "W1" + v "w1" + 12) c v hv T
    hT htop i hi
  have hp1 : 1 < T.pr i := by have := hp.1; omega
  have h1 := HoareDlogAdmission.resAt_product_of_top i F c v y hv T hT hi htop
  have h2 := HoarePrimeResidueValue.resAt_app_value i F c (.lit i) (.lit y) (v "P") (v "mx")
    (v "D") (v "w1") (v "W1") y T hT hp1 (hv "P") (hv "mx") (hv "D") (hv "w1") (hv "W1")
    (evalF_lit_any _ _ _ _) (evalF_lit_any _ _ _ _)
  rw [residueValue_of_lt T _ _ _ _ i y hp1]
  unfold wordX winWord
  exact_mod_cast h2.symm.trans h1

/-- **T1, the window residues.** Under the parsed top `requires`, for every prime index
`i < P` and exponent word `y`: the residue is `X(y) mod p_i`, and
`X(y) < modN ^ W1 ≤ resProd(P)`. -/
theorem window_residues (hFL : 2 * v "P" + v "W1" + v "w1" + 14 ≤ FL) :
    (∀ i < v "P", ∀ y, residueValue T (v "P") (v "D") (v "w1") (v "W1") i y =
      wordX v y % T.pr i) ∧
    (∀ y, wordX v y < v "modN" ^ v "W1") ∧ v "modN" ^ v "W1" ≤ resProdN T (v "P") :=
  ⟨fun i hi y => residueValue_eq_wordX FL c v hv htop T hT hFL i hi y,
    fun y => wordX_lt_pow FL c v hv htop (by omega) y,
    pow_le_resProd FL c v hv htop T hT (by omega)⟩

end top

#verify_clean word_layout
#verify_clean wordX_lt_pow
#verify_clean wordX_mod_modN
#verify_clean pow_le_resProd
#verify_clean residueValue_eq_wordX
#verify_clean window_residues

end FormalRV.Audit.Gidney2025.HoareResidueWindowWord
