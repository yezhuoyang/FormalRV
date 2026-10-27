import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Runway.RwError
import FormalRV.QParamSpec.Basis.Probability.PermutationOverlap
import FormalRV.QParamSpec.Basis.Probability.UniformSupport

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## The runway modular exponentiation's vector error

The pass tables give `mult_coset` its sums (`table_sum_rw`). The machine words of the register
triples are distinct, so the actual and ideal uniform vectors differ by the support difference
times one amplitude's weight: at most `4·nM·(P·nW + 1) / 2^cm`. -/

namespace GERunway

open scoped BigOperators symmDiff
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail (bitN bitN_lt_two)
open GEFullStatePilot GEWordContract
open FormalRV.Audit.GidneyEkera2021.HoareStraddledExponent (factorSN factorS_lt
  factorS_inverse)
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

/-- ★ the table facts `mult_coset` consumes, from the top table law -/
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
  · rw [hsum 0 (by omega) y, table_sum_rw hP hG hGL hL2 hcover he y, if_pos rfl]
  · rw [mrEnt_table hT hk (by omega) hj y]; exact Nat.mod_lt _ hN
  · have h := table_sum_rw (pass := 1) (N := N) (g := g) (gInv := gInv) (nA := nA) (nE := nE)
      (m := k) hP hG hGL hL2 hcover he y
    rw [if_neg (by omega)] at h
    rw [Nat.add_mod, hsum 1 (by omega) y, h, Nat.mod_add_mod, Nat.add_mod_mod, ← Nat.add_mul,
      Nat.sub_add_cancel (factorS_lt _ _ _ _ _ _ _ _ hN).le, Nat.mul_mod_right]
  · rw [mrEnt_table hT hk (by omega) hj y]; exact Nat.mod_lt _ hN

theorem rres_succ (N g gInv wE nA nE k e : Nat) :
    rresN N g gInv wE nA nE (k + 1) e =
      factorSN N g gInv wE nA nE k (eWin wE e k) * rresN N g gInv wE nA nE k e % N := by
  unfold rresN
  rw [Finset.prod_range_succ, Nat.mul_mod_mod, Nat.mul_comm]

end Table

/-! ### Machine words of register triples -/

/-- the machine word with the two registers, the exponent and the control -/
def rtwN (pb wb xw n ctrl PL : Nat) (t : Nat × Nat × Nat) : Nat :=
  setRegN (setRegN (setRegN (setRegN 0 pb PL t.2.1) wb PL t.2.2) xw n t.1) ctrl 1 1

section Words

variable {pb wb xw n ctrl PL : Nat}

theorem rtw_get (hpw : pb + PL ≤ wb) (hwx : wb + PL ≤ xw) (hxc : xw + n ≤ ctrl)
    (t : Nat × Nat × Nat) :
    getRegN (rtwN pb wb xw n ctrl PL t) pb PL = t.2.1 % 2 ^ PL ∧
      getRegN (rtwN pb wb xw n ctrl PL t) wb PL = t.2.2 % 2 ^ PL ∧
      getRegN (rtwN pb wb xw n ctrl PL t) xw n = t.1 % 2 ^ n := by
  unfold rtwN
  refine ⟨?_, ?_, ?_⟩
  · rw [getRegN_setRegN_off (by omega), getRegN_setRegN_off (by omega),
      getRegN_setRegN_off (by omega), getRegN_setRegN_same]
  · rw [getRegN_setRegN_off (by omega), getRegN_setRegN_off (by omega), getRegN_setRegN_same]
  · rw [getRegN_setRegN_off (by omega), getRegN_setRegN_same]

theorem rtw_lt {dim : Nat} (hpw : pb + PL ≤ wb) (hwx : wb + PL ≤ xw) (hxc : xw + n ≤ ctrl)
    (hcd : ctrl < dim) (t : Nat × Nat × Nat) : rtwN pb wb xw n ctrl PL t < 2 ^ dim := by
  unfold rtwN
  exact setRegN_lt (setRegN_lt (setRegN_lt (setRegN_lt (Nat.two_pow_pos dim) (by omega))
    (by omega)) (by omega)) (by omega)

theorem rtw_inj (hpw : pb + PL ≤ wb) (hwx : wb + PL ≤ xw) (hxc : xw + n ≤ ctrl)
    {s t : Nat × Nat × Nat} (hs : regD PL s) (ht : regD PL t) (hs1 : s.1 < 2 ^ n)
    (ht1 : t.1 < 2 ^ n) (h : rtwN pb wb xw n ctrl PL s = rtwN pb wb xw n ctrl PL t) : s = t := by
  have gs := rtw_get hpw hwx hxc s
  have gt := rtw_get hpw hwx hxc t
  rw [h] at gs
  obtain ⟨e1, x1, y1⟩ := s
  obtain ⟨e2, x2, y2⟩ := t
  obtain ⟨hx1, hy1⟩ := hs
  obtain ⟨hx2, hy2⟩ := ht
  dsimp only at hx1 hy1 hx2 hy2 hs1 ht1 gs gt
  rw [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hy1, Nat.mod_eq_of_lt hs1] at gs
  rw [Nat.mod_eq_of_lt hx2, Nat.mod_eq_of_lt hy2, Nat.mod_eq_of_lt ht1] at gt
  rw [gs.1.symm.trans gt.1, gs.2.1.symm.trans gt.2.1, gs.2.2.symm.trans gt.2.2]

/-- the basis index of a word -/
def idxOf (dim w : Nat) : Fin (2 ^ dim) := ⟨funbool_to_nat dim (Nat.testBit w), funbool_to_nat_lt
    dim _⟩

theorem idxOf_inj {dim a b : Nat} (ha : a < 2 ^ dim) (hb : b < 2 ^ dim)
    (h : idxOf dim a = idxOf dim b) : a = b := by
  have he := FormalRV.QParam.Ex1.funbool_to_nat_inj_lt dim _ _ (congrArg Fin.val h)
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < dim
  · exact he i hi
  · have h2 : 2 ^ dim ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega : a < 2 ^ i), Nat.testBit_lt_two_pow (by omega : b < 2 ^
        i)]

end Words

/-- images of two sets under a map injective on their union differ by the image of the
difference -/
theorem card_image_symmDiff {α β : Type*} [DecidableEq α] [DecidableEq β] (A B : Finset α)
    (f : α → β) (hf : Set.InjOn f ((A ∪ B : Finset α) : Set α)) :
    (A.image f ∆ B.image f).card = (A ∆ B).card := by
  have hs : A.image f ∆ B.image f = (A ∆ B).image f := by
    ext y
    simp only [Finset.mem_symmDiff, Finset.mem_image]
    constructor
    · rintro (⟨⟨a, ha, rfl⟩, hn⟩ | ⟨⟨b, hb, rfl⟩, hn⟩)
      · exact ⟨a, Or.inl ⟨ha, fun hb ↦ hn ⟨a, hb, rfl⟩⟩, rfl⟩
      · exact ⟨b, Or.inr ⟨hb, fun ha ↦ hn ⟨b, ha, rfl⟩⟩, rfl⟩
    · rintro ⟨a, (⟨ha, hnb⟩ | ⟨hb, hna⟩), rfl⟩
      · refine Or.inl ⟨⟨a, ha, rfl⟩, ?_⟩
        rintro ⟨b, hb, hfb⟩
        exact hnb (hf (by simp [hb]) (by simp [ha]) hfb ▸ hb)
      · refine Or.inr ⟨⟨a, hb, rfl⟩, ?_⟩
        rintro ⟨b, ha, hfb⟩
        exact hna (hf (by simp [ha]) (by simp [hb]) hfb ▸ ha)
  rw [hs, Finset.card_image_of_injOn]
  intro a ha b hb hab
  exact hf (by
    simp only [Finset.coe_symmDiff, Set.mem_symmDiff, Finset.mem_coe] at ha
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe]; tauto) (by
    simp only [Finset.coe_symmDiff, Set.mem_symmDiff, Finset.mem_coe] at hb
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe]; tauto) hab

/-! ### The actual stages are injective -/

theorem physT_succ (T : Nat → Nat) (P G L cm N wE W nW tSize k : Nat) (x : (Nat × Nat) × Nat) :
    physT T P G L cm N wE W nW tSize (k + 1) x =
      stepT T P G L wE W nW tSize k (physT T P G L cm N wE W nW tSize k x) := by
  obtain ⟨hs1, hs2⟩ := rs_step_words T P G L wE W
    (rsStateN T P G L wE W (cosetEnc G cm P N 1 x.1.1) (cosetEnc G cm P N 0 x.1.2) x.2 nW tSize k)
    x.2 k nW tSize
  simp only [physT, stepT, rsStateN, hs1, hs2, eWin]

theorem physT_regD (T : Nat → Nat) {P G L cm N wE W nW tSize : Nat} (hL : L = G + cm) (k : Nat)
    (x : (Nat × Nat) × Nat) : regD (P * L) (physT T P G L cm N wE W nW tSize k x) := by
  have hcl : ∀ s a, cosetEnc G cm P N s a < 2 ^ (P * L) := fun s a ↦ by
    rw [hL]; exact cosetEnc_lt _ _ _ _ _ _
  refine ⟨Nat.mod_lt _ (Nat.two_pow_pos _), ?_⟩
  unfold physT
  dsimp only
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
  exact rs_bound T P G L wE W _ _ _ nW tSize k (hcl _ _) (hcl _ _)

theorem physT_injOn (T : Nat → Nat) {P G L cm N wE W nW tSize n : Nat} (hL : L = G + cm)
    (hP : 0 < P) (hN : 1 < N) (hcap : N ≤ 2 ^ (P * G)) :
    ∀ k, Set.InjOn (physT T P G L cm N wE W nW tSize k) (ixSet (P * cm) n : Set ((Nat × Nat) ×
        Nat)) := by
  intro k
  induction k with
  | zero =>
    intro x hx y hy h
    simp only [ixSet, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hx hy
    have hcl : ∀ s a, cosetEnc G cm P N s a < 2 ^ (P * L) := fun s a ↦ by
      rw [hL]; exact cosetEnc_lt _ _ _ _ _ _
    obtain ⟨⟨a1, a2⟩, e⟩ := x
    obtain ⟨⟨b1, b2⟩, f⟩ := y
    have z1 := rs_zero_words T P G L wE W (cosetEnc G cm P N 1 a1) (cosetEnc G cm P N 0 a2) e nW
      tSize (hcl _ _)
    have z2 := rs_zero_words T P G L wE W (cosetEnc G cm P N 1 b1) (cosetEnc G cm P N 0 b2) f nW
      tSize (hcl _ _)
    unfold physT at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h1, h2⟩ := h
    rw [z1.1, z2.1] at h1
    rw [z1.2, z2.2] at h2
    obtain ⟨-, rfl⟩ := (cosetEnc_inj hP hcap hN hN hx.1.1 hy.1.1).mp h1
    obtain ⟨-, rfl⟩ := (cosetEnc_inj hP hcap (by omega) (by omega) hx.1.2 hy.1.2).mp h2
    rfl
  | succ k ih =>
    intro x hx y hy h
    rw [physT_succ, physT_succ] at h
    exact ih hx hy (stepT_inj T P G L wE W nW tSize k _ _ (physT_regD T hL k x)
      (physT_regD T hL k y) h)

/-! ### The vector error -/

/-- ★★ the actual runway family after the modular exponentiation and the ideal coset family are
normalised and at most `2·(2·nM·(P·nW + J0 + 1)) / 2^cm` apart in squared norm, when the coset
indices start at `J0` and `J0` copies of `N` exceed every runway weight -/
theorem rw_vector_errorJ (T : Nat → Nat)
    {dim P G L cm N g gInv wE W nA nE nM nW tSize n pb wb xw ctrl J0 : Nat}
    (hL : L = G + cm) (hP : 0 < P) (hG : 0 < G) (hGL : G < L) (hL2 : L < 2 * G) (hN : 1 < N)
    (hcap : N ≤ 2 ^ (P * G)) (hwrap : P = 1 ∨ 2 ^ ((P - 1) * G + cm + 1) ≤ J0 * N)
    (hInv : g * gInv % N = 1 % N) (hcover : vwWidthN P G L ≤ nW * W)
    (hT : ∀ m < nM, ∀ pass < 2, ∀ k < nW, ∀ a < 2 ^ (wE + W),
      T (((2 * m + pass) * nW + k) * tSize + a) = tableRwN P N g gInv wE W G L nA nE m pass k a)
    (hpw : pb + P * L ≤ wb) (hwx : wb + P * L ≤ xw) (hxc : xw + n ≤ ctrl) (hcd : ctrl < dim)
    (c : ℂ) (hc : Complex.normSq c = 1 / ((2 ^ (P * cm) * 2 ^ (P * cm) * 2 ^ n : Nat) : ℝ)) :
    let act := ∑ x ∈ ixSet (P * cm) n,
      c • word dim (rtwN pb wb xw n ctrl (P * L) (physT T P G L cm N wE W nW tSize nM x))
    let idl := ∑ x ∈ ixSet (P * cm) n,
      c • word dim (rtwN pb wb xw n ctrl (P * L) (idealT G cm P N (rresN N g gInv wE nA nE) nM x))
    (∑ i, Complex.normSq (act i 0 - idl i 0)) ≤
        2 * (((2 * nM * (P * nW + J0 + 1) : Nat) : ℝ) / (2 : ℝ) ^ cm) ∧
      (∑ i, Complex.normSq (act i 0)) = 1 ∧ (∑ i, Complex.normSq (idl i 0)) = 1 := by
  intro act idl
  have hN0 : 0 < N := by omega
  set S := ixSet (P * cm) n with hS
  set r := rresN N g gInv wE nA nE with hrd
  have hr : ∀ k e, r k e < N := fun k e ↦ Nat.mod_lt _ hN0
  have hmem : ∀ x ∈ S, x.2 < 2 ^ n := by
    intro x hx
    simp only [hS, ixSet, Finset.mem_product, Finset.mem_range] at hx
    exact hx.2
  -- the support bound
  have hfacts := fun (k : Nat) (hk : k < nM) (e : Nat) ↦
    table_facts (T := T) (nA := nA) hP hG hGL hL2 hcover hN0 hInv hT hk e
  have hsupp := support_symmDiffJ (J0 := J0) T r (fun k e ↦ factorSN N g gInv wE nA nE k (eWin wE e k))
    (fun k e ↦ factorSN N gInv g wE nA nE k (eWin wE e k)) (n := n) hL hP hG hcap hwrap hr
    (fun e ↦ by simp only [hrd, rresN, Finset.range_zero, Finset.prod_empty, Nat.mod_eq_of_lt hN])
    (fun k e _ ↦ rres_succ N g gInv wE nA nE k e)
    (fun k e _ ↦ factorS_inverse N g gInv wE nA nE k (eWin wE e k) hInv)
    (fun k e hk ↦ (hfacts k hk e).1) (fun k e hk ↦ (hfacts k hk e).2.1)
    (fun k e hk ↦ (hfacts k hk e).2.2.1) (fun k e hk ↦ (hfacts k hk e).2.2.2)
  have hbad := badSet_cardJ J0 P cm nW n hP
  -- the words' basis indices
  set ix : Nat × Nat × Nat → Fin (2 ^ dim) := fun t ↦ idxOf dim (rtwN pb wb xw n ctrl (P * L) t)
    with hix
  have hixInj : ∀ s t : Nat × Nat × Nat, regD (P * L) s → regD (P * L) t → s.1 < 2 ^ n →
      t.1 < 2 ^ n → ix s = ix t → s = t := fun s t hs ht hs1 ht1 h ↦
    rtw_inj hpw hwx hxc hs ht hs1 ht1 (idxOf_inj (rtw_lt hpw hwx hxc hcd s)
      (rtw_lt hpw hwx hxc hcd t) h)
  have hcl : ∀ s a, cosetEnc G cm P N s a < 2 ^ (P * L) := fun s a ↦ by
    rw [hL]; exact cosetEnc_lt _ _ _ _ _ _
  have hidD : ∀ k x, regD (P * L) (idealT G cm P N r k x) := fun k x ↦ ⟨hcl _ _, hcl _ _⟩
  have injA : Set.InjOn (fun x ↦ funbool_to_nat dim (Nat.testBit (rtwN pb wb xw n ctrl (P * L)
      (physT T P G L cm N wE W nW tSize nM x)))) (S : Set ((Nat × Nat) × Nat)) := by
    intro x hx y hy h
    exact physT_injOn T hL hP hN hcap nM hx hy (hixInj _ _ (physT_regD T hL nM x)
      (physT_regD T hL nM y) (hmem x hx) (hmem y hy) (Fin.ext h))
  have injI : Set.InjOn (fun x ↦ funbool_to_nat dim (Nat.testBit (rtwN pb wb xw n ctrl (P * L)
      (idealT G cm P N r nM x)))) (S : Set ((Nat × Nat) × Nat)) := by
    intro x hx y hy h
    exact idealT_injOn hP hcap hr nM hx hy (hixInj _ _ (hidD nM x) (hidD nM y) (hmem x hx)
      (hmem y hy) (Fin.ext h))
  have hcA := family_coeff dim S (fun x ↦ Nat.testBit (rtwN pb wb xw n ctrl (P * L)
    (physT T P G L cm N wE W nW tSize nM x))) c injA
  have hcI := family_coeff dim S (fun x ↦ Nat.testBit (rtwN pb wb xw n ctrl (P * L)
    (idealT G cm P N r nM x))) c injI
  have hcard : 0 < S.card := by
    simp only [hS, ixSet, Finset.card_product, Finset.card_range]; positivity
  have hScard : (S.card : ℝ) = ((2 ^ (P * cm) * 2 ^ (P * cm) * 2 ^ n : Nat) : ℝ) := by
    simp only [hS, ixSet, Finset.card_product, Finset.card_range]
  have hc' : Complex.normSq c = 1 / (S.card : ℝ) := by rw [hScard]; exact hc
  refine ⟨?_, family_normalized dim S _ c hcard injA hc', family_normalized dim S _ c hcard injI
      hc'⟩
  rw [sum_normSq_sub_eq_card_symmDiff _ _ act idl c hcA hcI]
  -- the index images are the triple images under `ix`
  have himg : ∀ (f : (Nat × Nat) × Nat → Nat × Nat × Nat),
      S.image (fun a ↦ (⟨funbool_to_nat dim (Nat.testBit (rtwN pb wb xw n ctrl (P * L) (f a))),
        funbool_to_nat_lt dim _⟩ : Fin (2 ^ dim))) = (S.image f).image ix := by
    intro f
    rw [Finset.image_image]
    rfl
  rw [himg, himg, card_image_symmDiff _ _ ix (fun s hs t ht h ↦ by
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_image] at hs ht
    have hD : ∀ u, (∃ a ∈ S, physT T P G L cm N wE W nW tSize nM a = u) ∨
        (∃ a ∈ S, idealT G cm P N r nM a = u) → regD (P * L) u ∧ u.1 < 2 ^ n := by
      rintro u (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
      · exact ⟨physT_regD T hL nM a, hmem a ha⟩
      · exact ⟨hidD nM a, hmem a ha⟩
    exact hixInj s t (hD s hs).1 (hD t ht).1 (hD s hs).2 (hD t ht).2 h)]
  -- the count
  have hK := hsupp.trans (Nat.mul_le_mul_left nM (Nat.mul_le_mul_left 2 hbad))
  have hpow : 2 ^ (P * cm) = 2 ^ cm * 2 ^ ((P - 1) * cm) := by
    rw [← pow_add]; congr 1; have := pred_mul_add (G := cm) hP; omega
  rw [hc]
  have hK' : ((((S.image (physT T P G L cm N wE W nW tSize nM)) ∆
      (S.image (idealT G cm P N r nM))).card : Nat) : ℝ) ≤
      ((nM * (2 * (2 * ((P * nW + J0) * 2 ^ ((P - 1) * cm)) * 2 ^ (P * cm) * 2 ^ n)) : Nat) : ℝ) :=
          by
    exact_mod_cast hK
  have hpos : (0 : ℝ) < ((2 ^ (P * cm) * 2 ^ (P * cm) * 2 ^ n : Nat) : ℝ) := by positivity
  calc (((S.image (physT T P G L cm N wE W nW tSize nM)) ∆
        (S.image (idealT G cm P N r nM))).card : ℝ) *
        (1 / ((2 ^ (P * cm) * 2 ^ (P * cm) * 2 ^ n : Nat) : ℝ))
      ≤ ((nM * (2 * (2 * ((P * nW + J0) * 2 ^ ((P - 1) * cm)) * 2 ^ (P * cm) * 2 ^ n)) : Nat) : ℝ) *
          (1 / ((2 ^ (P * cm) * 2 ^ (P * cm) * 2 ^ n : Nat) : ℝ)) :=
        mul_le_mul_of_nonneg_right hK' (by positivity)
    _ = 4 * nM * (P * nW + J0) / (2 : ℝ) ^ cm := by
        rw [hpow]
        push_cast
        field_simp
        ring
    _ ≤ 2 * (((2 * nM * (P * nW + J0 + 1) : Nat) : ℝ) / (2 : ℝ) ^ cm) := by
        push_cast
        rw [mul_div_assoc']
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith [Nat.cast_nonneg (α := ℝ) nM, Nat.cast_nonneg (α := ℝ) (P * nW),
          Nat.cast_nonneg (α := ℝ) J0]

/-- ★★ the actual runway family after the modular exponentiation and the ideal coset family are
normalised and at most `2·(2·nM·(P·nW + 2)) / 2^cm` apart in squared norm: `rw_vector_errorJ` at
`J0 = 1` -/
theorem rw_vector_error (T : Nat → Nat)
    {dim P G L cm N g gInv wE W nA nE nM nW tSize n pb wb xw ctrl : Nat}
    (hL : L = G + cm) (hP : 0 < P) (hG : 0 < G) (hGL : G < L) (hL2 : L < 2 * G) (hN : 1 < N)
    (hcap : N ≤ 2 ^ (P * G)) (hwrap : P = 1 ∨ 2 ^ ((P - 1) * G + cm + 1) ≤ N)
    (hInv : g * gInv % N = 1 % N) (hcover : vwWidthN P G L ≤ nW * W)
    (hT : ∀ m < nM, ∀ pass < 2, ∀ k < nW, ∀ a < 2 ^ (wE + W),
      T (((2 * m + pass) * nW + k) * tSize + a) = tableRwN P N g gInv wE W G L nA nE m pass k a)
    (hpw : pb + P * L ≤ wb) (hwx : wb + P * L ≤ xw) (hxc : xw + n ≤ ctrl) (hcd : ctrl < dim)
    (c : ℂ) (hc : Complex.normSq c = 1 / ((2 ^ (P * cm) * 2 ^ (P * cm) * 2 ^ n : Nat) : ℝ)) :
    let act := ∑ x ∈ ixSet (P * cm) n,
      c • word dim (rtwN pb wb xw n ctrl (P * L) (physT T P G L cm N wE W nW tSize nM x))
    let idl := ∑ x ∈ ixSet (P * cm) n,
      c • word dim (rtwN pb wb xw n ctrl (P * L) (idealT G cm P N (rresN N g gInv wE nA nE) nM x))
    (∑ i, Complex.normSq (act i 0 - idl i 0)) ≤
        2 * (((2 * nM * (P * nW + 2) : Nat) : ℝ) / (2 : ℝ) ^ cm) ∧
      (∑ i, Complex.normSq (act i 0)) = 1 ∧ (∑ i, Complex.normSq (idl i 0)) = 1 :=
  rw_vector_errorJ (J0 := 1) T hL hP hG hGL hL2 hN hcap (by rwa [Nat.one_mul]) hInv hcover hT hpw hwx
    hxc hcd c hc

end GERunway

#verify_clean GERunway.table_facts
#verify_clean GERunway.rw_vector_errorJ
#verify_clean GERunway.rw_vector_error
