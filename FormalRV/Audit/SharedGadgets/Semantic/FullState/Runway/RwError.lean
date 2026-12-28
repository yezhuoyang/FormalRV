import FormalRV.Audit.Semantic.Shared.FullState.Runway.RwSupport
import FormalRV.Audit.Semantic.Shared.FullState.Runway.RwWords
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Runway.RwTable

/-!
# The runway modular exponentiation stays near the ideal coset family: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Runway.RwError` that read no
program: `eWin`, `stepT`, `idealT`, `ideal_step_good`. Beverland2022 and GidneyEkera2021 use them.
`FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Runway.RwError` keeps the rest.
-/

set_option autoImplicit false

/-! ## The runway modular exponentiation stays near the ideal coset family

Register contents are tracked as triples `(e, X, Y)`: the exponent, `pBase`'s pieces and
`wBase`'s pieces. The ideal stage `k` holds the coset encodings of the running residue and of `0`
in the two registers (their roles alternating with `k`), every index present. A multiplication
maps an ideal triple with good indices to the next ideal stage (`mult_coset`); the steps are
injective on the registers' range, so the actual and ideal supports differ by at most twice the
bad indices per step (`steps_symmDiff`), and the bad indices are few (`count_bad`). -/

namespace FormalRV.Audit.SharedGadgets.Runway

open FormalRV.Audit.Shared.Runway
open scoped BigOperators symmDiff
open FormalRV.QParamSpec.BasisRail (bitN bitN_lt_two)
open FormalRV.Audit.SharedGadgets.WordContract

/-! ### Injective steps -/

theorem mrAcc_addPN (T : Nat → Nat) (P g L m pass nW tSize wE wM x y e : Nat) :
    mrAccN T P g L m pass nW tSize wE wM x y e nW =
      addPN P L x (tabA g nW (fun j ↦ mrEnt T P g L m pass nW tSize wE wM y e j)) := rfl

/-! ### The stages on register triples `(e, X, Y)` -/

/-- exponent window `k` -/
def eWin (wE e k : Nat) : Nat := (e >>> (k * wE)) % 2 ^ wE

/-- multiplication `k` on the register contents -/
def stepT (T : Nat → Nat) (P G L wE W nW tSize k : Nat) (t : Nat × Nat × Nat) :
    Nat × Nat × Nat :=
  (t.1, rmPN T P G L wE W t.2.1 t.2.2 (eWin wE t.1 k) k nW tSize,
    rmWN T P G L wE W t.2.1 t.2.2 (eWin wE t.1 k) k nW tSize)

/-- the ideal stage `k`: the running residue's coset in the active register, `0`'s in the other -/
def idealT (G cm P N : Nat) (r : Nat → Nat → Nat) (k : Nat) (x : (Nat × Nat) × Nat) :
    Nat × Nat × Nat :=
  (x.2, cosetEnc G cm P N (if k % 2 = 0 then r k x.2 else 0) x.1.1,
    cosetEnc G cm P N (if k % 2 = 0 then 0 else r k x.2) x.1.2)

/-! ### One multiplication on an ideal stage -/

section Step

variable (T : Nat → Nat) {P G L cm N nW tSize wE W : Nat}

/-- multiplication `k` maps an ideal triple with good indices (coset parts at least `J0`) into
the next ideal stage -/
theorem ideal_step_goodJ (r F Fi : Nat → Nat → Nat) {k e n J0 : Nat} (hL : L = G + cm) (hP : 0 < P)
    (hG : 0 < G) (hN : 0 < N) (hcap : N ≤ 2 ^ (P * G))
    (hwrap : P = 1 ∨ 2 ^ ((P - 1) * G + cm + 1) ≤ J0 * N) (hr : ∀ k e, r k e < N)
    (hres : r (k + 1) e = F k e * r k e % N) (hFF : F k e * Fi k e % N = 1 % N)
    (h0 : ∀ y, (∑ j ∈ Finset.range nW, mrEnt T P G L k 0 nW tSize wE W y (eWin wE e k) j) % N =
      F k e * decN P G L y % N)
    (h0lt : ∀ y, ∀ j < nW, mrEnt T P G L k 0 nW tSize wE W y (eWin wE e k) j < N)
    (h1 : ∀ y, (∑ j ∈ Finset.range nW, mrEnt T P G L k 1 nW tSize wE W y (eWin wE e k) j +
      Fi k e * decN P G L y) % N = 0)
    (h1lt : ∀ y, ∀ j < nW, mrEnt T P G L k 1 nW tSize wE W y (eWin wE e k) j < N)
    {a1 a2 : Nat} (ha1 : a1 < 2 ^ (P * cm)) (ha2 : a2 < 2 ^ (P * cm)) (he : e < 2 ^ n)
    (g1 : GoodIxJ J0 P cm nW a1) (g2 : GoodIxJ J0 P cm nW a2) :
    stepT T P G L wE W nW tSize k (idealT G cm P N r k ((a1, a2), e)) ∈
      (ixSet (P * cm) n).image (idealT G cm P N r (k + 1)) := by
  subst hL
  set T0 : Nat → Nat → Nat := fun y j ↦ mrEnt T P G (G + cm) k 0 nW tSize wE W y (eWin wE e k) j
    with hT0
  set T1 : Nat → Nat → Nat := fun y j ↦ mrEnt T P G (G + cm) k 1 nW tSize wE W y (eWin wE e k) j
    with hT1
  by_cases hk : k % 2 = 0
  · have hk1 : ¬ (k + 1) % 2 = 0 := by omega
    have hmc := mult_cosetJ (n := nW) (F := F k e) (Fi := Fi k e) (r := r k e) (au := a1)
      (av := a2) T0 T1 hP hG hN hcap hwrap (hr k e) hFF ha1 ha2 g1 g2 h0 h0lt h1 h1lt
    dsimp only at hmc
    obtain ⟨au', av', hau', hav', hv', hu'⟩ := hmc
    refine Finset.mem_image.mpr ⟨((au', av'), e), ?_, ?_⟩
    · simp only [ixSet, Finset.mem_product, Finset.mem_range]; exact ⟨⟨hau', hav'⟩, he⟩
    · unfold idealT stepT rmPN rmWN
      simp only [ite_eq_left hk, ite_eq_right hk1, mrAcc_addPN, hres]
      rw [hu', hv']
  · have hk1 : (k + 1) % 2 = 0 := by omega
    have hmc := mult_cosetJ (n := nW) (F := F k e) (Fi := Fi k e) (r := r k e) (au := a2)
      (av := a1) T0 T1 hP hG hN hcap hwrap (hr k e) hFF ha2 ha1 g2 g1 h0 h0lt h1 h1lt
    dsimp only at hmc
    obtain ⟨au', av', hau', hav', hv', hu'⟩ := hmc
    refine Finset.mem_image.mpr ⟨((av', au'), e), ?_, ?_⟩
    · simp only [ixSet, Finset.mem_product, Finset.mem_range]; exact ⟨⟨hav', hau'⟩, he⟩
    · unfold idealT stepT rmPN rmWN
      simp only [ite_eq_left hk1, ite_eq_right hk, mrAcc_addPN, hres]
      rw [hu', hv']

/-- multiplication `k` maps an ideal triple with good indices into the next ideal stage -/
theorem ideal_step_good (r F Fi : Nat → Nat → Nat) {k e n : Nat} (hL : L = G + cm) (hP : 0 < P)
    (hG : 0 < G) (hN : 0 < N) (hcap : N ≤ 2 ^ (P * G))
    (hwrap : P = 1 ∨ 2 ^ ((P - 1) * G + cm + 1) ≤ N) (hr : ∀ k e, r k e < N)
    (hres : r (k + 1) e = F k e * r k e % N) (hFF : F k e * Fi k e % N = 1 % N)
    (h0 : ∀ y, (∑ j ∈ Finset.range nW, mrEnt T P G L k 0 nW tSize wE W y (eWin wE e k) j) % N =
      F k e * decN P G L y % N)
    (h0lt : ∀ y, ∀ j < nW, mrEnt T P G L k 0 nW tSize wE W y (eWin wE e k) j < N)
    (h1 : ∀ y, (∑ j ∈ Finset.range nW, mrEnt T P G L k 1 nW tSize wE W y (eWin wE e k) j +
      Fi k e * decN P G L y) % N = 0)
    (h1lt : ∀ y, ∀ j < nW, mrEnt T P G L k 1 nW tSize wE W y (eWin wE e k) j < N)
    {a1 a2 : Nat} (ha1 : a1 < 2 ^ (P * cm)) (ha2 : a2 < 2 ^ (P * cm)) (he : e < 2 ^ n)
    (g1 : GoodIx P cm nW a1) (g2 : GoodIx P cm nW a2) :
    stepT T P G L wE W nW tSize k (idealT G cm P N r k ((a1, a2), e)) ∈
      (ixSet (P * cm) n).image (idealT G cm P N r (k + 1)) :=
  ideal_step_goodJ T r F Fi hL hP hG hN hcap (by rwa [Nat.one_mul]) hr hres hFF h0 h0lt h1 h1lt
    ha1 ha2 he g1 g2

end Step

end FormalRV.Audit.SharedGadgets.Runway
