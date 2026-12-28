import FormalRV.Audit.Semantic.Shared.FullState.Runway.RwWords
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Runway.RwError
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Runway.RwTable
import FormalRV.Audit.SharedGadgets.Semantic.Lookup.HoareStraddledExponent

/-!
# The vector error of the runway modular exponentiation: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Runway.RwVector` that read no
program: `rresN`, `table_facts`, `rres_succ`. Beverland2022 and GidneyEkera2021 use them.
`FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Runway.RwVector` keeps the rest.
-/

set_option autoImplicit false

/-! ## The runway modular exponentiation's vector error

The pass tables give `mult_coset` its sums (`table_sum_rw`). The machine words of the register
triples are distinct, so the actual and ideal uniform vectors differ by the support difference
times one amplitude's weight: at most `4·nM·(P·nW + 1) / 2^cm`. -/

namespace FormalRV.Audit.SharedGadgets.Runway

open FormalRV.Audit.Shared.Runway
open scoped BigOperators symmDiff
open FormalRV.Core
open FormalRV.QParamSpec.BasisRail (bitN bitN_lt_two)
open FormalRV.Audit.SharedGadgets.FullState FormalRV.Audit.SharedGadgets.WordContract
open FormalRV.Audit.SharedGadgets.HoareStraddledExponent (factorSN factorS_lt factorS_inverse)
open FormalRV.QParamSpec.BasisPermutationOverlap (sum_normSq_sub_eq_card_symmDiff)
open FormalRV.QParamSpec.BasisUniformSupport (family_coeff family_normalized)

/-! ### The table facts -/

/-- the running residue: the product of the factors of the first `k` exponent windows -/
def rresN (N g gInv wE nA nE k e : Nat) : Nat :=
  (∏ j ∈ Finset.range k, factorSN N g gInv wE nA nE j (eWin wE e j)) % N

section Table

variable {T : Nat → Nat} {P G L cm N g gInv wE W nA nE nM nW tSize : Nat}

theorem mrEnt_table (hT : ∀ m < nM, ∀ pass < 2, ∀ k < nW, ∀ a < 2 ^ (wE + W),
      T (((2 * m + pass) * nW + k) * tSize + a) = tableRwN P N g gInv wE W G L nA nE m pass k a)
    {m pass j e : Nat} (hm : m < nM) (hp : pass < 2) (hj : j < nW) (y : Nat) :
    mrEnt T P G L m pass nW tSize wE W y (eWin wE e m) j =
      tableRwN P N g gInv wE W G L nA nE m pass j
        (eWin wE e m + 2 ^ wE * ((vwWordN P G L y >>> (j * W)) % 2 ^ W)) := by
  unfold mrEnt
  rw [Nat.add_assoc]
  apply hT m hm pass hp j hj
  have h1 : eWin wE e m < 2 ^ wE := Nat.mod_lt _ (Nat.two_pow_pos _)
  have h2 : (vwWordN P G L y >>> (j * W)) % 2 ^ W < 2 ^ W := Nat.mod_lt _ (Nat.two_pow_pos _)
  have h3 : 2 ^ wE * ((vwWordN P G L y >>> (j * W)) % 2 ^ W) + 2 ^ wE ≤ 2 ^ wE * 2 ^ W := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h2
  rw [pow_add]
  omega

/-- the table facts `mult_coset` consumes, from the top table law -/
theorem table_facts (hP : 0 < P) (hG : 0 < G) (hGL : G < L) (hL2 : L < 2 * G)
    (hcover : vwWidthN P G L ≤ nW * W) (hN : 0 < N) (hInv : g * gInv % N = 1 % N)
    (hT : ∀ m < nM, ∀ pass < 2, ∀ k < nW, ∀ a < 2 ^ (wE + W),
      T (((2 * m + pass) * nW + k) * tSize + a) = tableRwN P N g gInv wE W G L nA nE m pass k a)
    {k : Nat} (hk : k < nM) (e : Nat) :
    (∀ y, (∑ j ∈ Finset.range nW, mrEnt T P G L k 0 nW tSize wE W y (eWin wE e k) j) % N =
        factorSN N g gInv wE nA nE k (eWin wE e k) * decN P G L y % N) ∧
    (∀ y, ∀ j < nW, mrEnt T P G L k 0 nW tSize wE W y (eWin wE e k) j < N) ∧
    (∀ y, (∑ j ∈ Finset.range nW, mrEnt T P G L k 1 nW tSize wE W y (eWin wE e k) j +
        factorSN N gInv g wE nA nE k (eWin wE e k) * decN P G L y) % N = 0) ∧
    (∀ y, ∀ j < nW, mrEnt T P G L k 1 nW tSize wE W y (eWin wE e k) j < N) := by
  have he : eWin wE e k < 2 ^ wE := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hsum := fun (pass : Nat) (hp : pass < 2) (y : Nat) ↦
    (Finset.sum_congr rfl (fun j hj ↦ mrEnt_table hT hk hp (Finset.mem_range.mp hj) y)).trans
      (rfl : _ = ∑ j ∈ Finset.range nW, tableRwN P N g gInv wE W G L nA nE k pass j
        (eWin wE e k + 2 ^ wE * ((vwWordN P G L y >>> (j * W)) % 2 ^ W)))
  refine ⟨fun y ↦ ?_, fun y j hj ↦ ?_, fun y ↦ ?_, fun y j hj ↦ ?_⟩
  · rw [hsum 0 (by omega) y, table_sum_rw hP hG hGL hL2 hcover he y, ite_eq_left rfl]
  · rw [mrEnt_table hT hk (by omega) hj y]; exact Nat.mod_lt _ hN
  · have h := table_sum_rw (pass := 1) (N := N) (g := g) (gInv := gInv) (nA := nA) (nE := nE)
      (m := k) hP hG hGL hL2 hcover he y
    rw [ite_eq_right (by omega)] at h
    rw [Nat.add_mod, hsum 1 (by omega) y, h, Nat.mod_add_mod, Nat.add_mod_mod, ← Nat.add_mul,
      Nat.sub_add_cancel (factorS_lt _ _ _ _ _ _ _ _ hN).le, Nat.mul_mod_right]
  · rw [mrEnt_table hT hk (by omega) hj y]; exact Nat.mod_lt _ hN

theorem rres_succ (N g gInv wE nA nE k e : Nat) :
    rresN N g gInv wE nA nE (k + 1) e =
      factorSN N g gInv wE nA nE k (eWin wE e k) * rresN N g gInv wE nA nE k e % N := by
  unfold rresN
  rw [Finset.prod_range_succ, Nat.mul_mod_mod, Nat.mul_comm]

end Table

end FormalRV.Audit.SharedGadgets.Runway
