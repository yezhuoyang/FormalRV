import FormalRV.Audit.SharedGadgets.Semantic.Lookup.HoareStraddledExponent
import FormalRV.Audit.Semantic.Shared.FullState.Runway.RwCount
import FormalRV.Audit.Semantic.Shared.FullState.Runway.RwWords
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Runway.RwVirtual
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Runway.RwWindow

/-!
# The pass tables sum to the factor times the decoded source

Window `k`'s table entry adds the factor times the source define `geSourceWindow`, the window's
virtual bits at their virtual weights (`srcWinN`, with `tableRwN` for `geTableValue`). Over a pass's
windows these weights are the decode identity's (`src_windows_sum`), so this module proves that the
entries sum to the factor, or the inverse's negation, times the decoded source modulo `N`
(`table_sum_rw`).
-/

set_option autoImplicit false

/-! ## The pass tables sum to the factor times the decoded source

Window `k`'s entry adds the factor times `geSourceWindow`: the window's virtual bits at their
virtual weights. Over the pass's windows these weights are the decode identity's, so the entries
sum to the factor times `decN` of the source, modulo `N`. -/

namespace FormalRV.Audit.SharedGadgets.Runway

open FormalRV.Audit.Shared.Runway
open scoped BigOperators
open FormalRV.QParamSpec.BasisRail (bitN bitN_lt_two)
open FormalRV.Audit.SharedGadgets.WordContract
open FormalRV.Audit.SharedGadgets.HoareStraddledExponent (factorSN factorS_lt factorS_inverse)

/-- the source define `geSourceWindow`: window `k`'s bits at their virtual weights -/
def srcWinN (P G L W k y : Nat) : Nat :=
  ∑ i ∈ Finset.range W,
    if k * W + i < vwWidthN P G L then bitN y i * 2 ^ (vwWeightN P G L (k * W + i)) else 0

/-- the source define `geTableValue` -/
def tableRwN (P N g gInv wE W G L nA nE m pass k a : Nat) : Nat :=
  ((if pass = 0 then factorSN N g gInv wE nA nE m (a % 2 ^ wE)
    else N - factorSN N gInv g wE nA nE m (a % 2 ^ wE)) * srcWinN P G L W k (a / 2 ^ wE)) % N

theorem bitN_window (z k W i : Nat) (hi : i < W) :
    bitN ((z >>> (k * W)) % 2 ^ W) i = bitN z (k * W + i) := by
  apply bitN_congr
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, decide_eq_true hi, Bool.true_and]

/-- the pass's windows of the virtual word, at the virtual weights, decode the source -/
theorem src_windows_sum {P G L W nW : Nat} (hP : 0 < P) (hG : 0 < G) (hGL : G < L)
    (hL2 : L < 2 * G) (hcover : vwWidthN P G L ≤ nW * W) (y : Nat) :
    ∑ k ∈ Finset.range nW, srcWinN P G L W k ((vwWordN P G L y >>> (k * W)) % 2 ^ W) =
      decN P G L y := by
  set F : Nat → Nat := fun v ↦ if v < vwWidthN P G L then
    bitN (vwWordN P G L y) v * 2 ^ (vwWeightN P G L v) else 0 with hF
  have h1 : ∀ k, srcWinN P G L W k ((vwWordN P G L y >>> (k * W)) % 2 ^ W) =
      ∑ i ∈ Finset.range W, F (i + W * k) := by
    intro k
    unfold srcWinN
    refine Finset.sum_congr rfl (fun i hi ↦ ?_)
    rw [Finset.mem_range] at hi
    rw [bitN_window _ _ _ _ hi, hF]
    simp only [show i + W * k = k * W + i by ring]
  rw [Finset.sum_congr rfl (fun k _ ↦ h1 k), Finset.sum_comm, sum_mixed F W nW]
  obtain ⟨r, hr⟩ : ∃ r, W * nW = vwWidthN P G L + r := ⟨W * nW - vwWidthN P G L, by
    have := Nat.mul_comm nW W; omega⟩
  rw [hr, Finset.sum_range_add]
  have h0 : ∑ x ∈ Finset.range r, F (vwWidthN P G L + x) = 0 :=
    Finset.sum_eq_zero (fun x _ ↦ by rw [hF]; simp)
  rw [h0, Nat.add_zero, ← vw_decode (y := y) hP hG hGL hL2]
  refine Finset.sum_congr rfl (fun v hv ↦ ?_)
  rw [hF]
  simp only [ite_eq_left (Finset.mem_range.mp hv)]

/-- a pass's entries sum to the factor (or the inverse's negation) times the decoded
source, modulo `N` -/
theorem table_sum_rw {P G L W nW N g gInv wE nA nE m pass e : Nat} (hP : 0 < P) (hG : 0 < G)
    (hGL : G < L) (hL2 : L < 2 * G) (hcover : vwWidthN P G L ≤ nW * W) (he : e < 2 ^ wE)
    (y : Nat) :
    (∑ k ∈ Finset.range nW, tableRwN P N g gInv wE W G L nA nE m pass k
      (e + 2 ^ wE * ((vwWordN P G L y >>> (k * W)) % 2 ^ W))) % N =
      (if pass = 0 then factorSN N g gInv wE nA nE m e
        else N - factorSN N gInv g wE nA nE m e) * decN P G L y % N := by
  have ha : ∀ w, (e + 2 ^ wE * w) % 2 ^ wE = e ∧ (e + 2 ^ wE * w) / 2 ^ wE = w := fun w ↦
    ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he],
     by rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt he, Nat.zero_add]⟩
  unfold tableRwN
  simp only [(ha _).1, (ha _).2]
  rw [← src_windows_sum (W := W) (nW := nW) hP hG hGL hL2 hcover y, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_nat_mod]

end FormalRV.Audit.SharedGadgets.Runway

#verify_clean FormalRV.Audit.SharedGadgets.Runway.src_windows_sum
#verify_clean FormalRV.Audit.SharedGadgets.Runway.table_sum_rw
