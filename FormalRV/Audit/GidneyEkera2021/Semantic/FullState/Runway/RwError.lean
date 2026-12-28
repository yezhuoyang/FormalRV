import FormalRV.Audit.SharedGadgets.Semantic.FullState.Runway.RwTable
import FormalRV.Audit.Semantic.Shared.FullState.Runway.RwSupport
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.ModExp.ModExpRwWords
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Runway.RwIdeal
import FormalRV.Audit.Semantic.Shared.FullState.Runway.RwWords
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Runway.RwError

/-!
# The runway modular exponentiation stays near the ideal coset family

This module tracks register contents as triples `(e, X, Y)`: the exponent, `pBase`'s pieces and
`wBase`'s pieces. The ideal stage `k` (`idealT`) holds the coset encodings of the running residue
and of `0` in the two registers, their roles alternating with `k`, with every index present. A
multiplication maps an ideal triple with good indices to the next ideal stage (`ideal_step_goodJ`);
the steps are injective on the registers' range (`stepT_inj`), so after `nM` multiplications the
actual and ideal supports differ by at most `2·nM` times the bad indices (`support_symmDiffJ`), and
the bad indices are few (`badSet_cardJ`). The `J` forms take a floor `J0` on the coset index; the
plain forms are GE2021's instances.

Its declarations that read no program are in
`FormalRV.Audit.SharedGadgets.Semantic.FullState.Runway.RwError`.
-/

set_option autoImplicit false

/-! ## The runway modular exponentiation stays near the ideal coset family

Register contents are tracked as triples `(e, X, Y)`: the exponent, `pBase`'s pieces and
`wBase`'s pieces. The ideal stage `k` holds the coset encodings of the running residue and of `0`
in the two registers (their roles alternating with `k`), every index present. A multiplication
maps an ideal triple with good indices to the next ideal stage (`mult_coset`); the steps are
injective on the registers' range, so the actual and ideal supports differ by at most twice the
bad indices per step (`steps_symmDiff`), and the bad indices are few (`count_bad`). -/

namespace FormalRV.Audit.GidneyEkera2021.Runway

open FormalRV.Audit.Shared.Runway FormalRV.Audit.SharedGadgets.Runway
open scoped BigOperators symmDiff
open FormalRV.QParamSpec.BasisRail (bitN bitN_lt_two)
open FormalRV.Audit.SharedGadgets.WordContract

/-! ### Injective steps -/

/-- a map extended by the identity off a domain it preserves -/
def extendId {α : Type*} (D : α → Prop) [DecidablePred D] (f : α → α) : α → α :=
  fun t ↦ if D t then f t else t

theorem extendId_injective {α : Type*} (D : α → Prop) [DecidablePred D] (f : α → α)
    (hmaps : ∀ t, D t → D (f t)) (hinj : ∀ s t, D s → D t → f s = f t → s = t) :
    Function.Injective (extendId D f) := by
  intro s t h
  unfold extendId at h
  by_cases hs : D s <;> by_cases ht : D t
  · rw [ite_eq_left hs, ite_eq_left ht] at h; exact hinj s t hs ht h
  · rw [ite_eq_left hs, ite_eq_right ht] at h; exact absurd (h ▸ hmaps s hs) ht
  · rw [ite_eq_right hs, ite_eq_left ht] at h; exact absurd (h.symm ▸ hmaps t ht) hs
  · rw [ite_eq_right hs, ite_eq_right ht] at h; exact h

/-- adding fixed amounts to the pieces is injective on registers -/
theorem addPN_inj {P L x x' : Nat} {A : Nat → Nat} (hx : x < 2 ^ (P * L)) (hx' : x' < 2 ^ (P * L))
    (h : addPN P L x A = addPN P L x' A) : x = x' := by
  have hp : ∀ p < P, pcN L x p = pcN L x' p := by
    intro p hp
    have e := congrArg (fun z ↦ pcN L z p) h
    simp only [pcN_addPN hp] at e
    have h1 : pcN L x p < 2 ^ L := Nat.mod_lt _ (Nat.two_pow_pos _)
    have h2 : pcN L x' p < 2 ^ L := Nat.mod_lt _ (Nat.two_pow_pos _)
    have e2 := Nat.ModEq.add_right_cancel' (A p) e
    unfold Nat.ModEq at e2
    rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at e2
  rw [← Nat.mod_eq_of_lt hx, ← Nat.mod_eq_of_lt hx', ← digits_mod L x P,
    ← digits_mod L x' P]
  exact Finset.sum_congr rfl (fun p hp' ↦ by
    have := hp p (Finset.mem_range.mp hp')
    unfold pcN at this
    rw [this])

/-! ### The stages on register triples `(e, X, Y)` -/

/-- both registers in range -/
def regD (PL : Nat) (t : Nat × Nat × Nat) : Prop := t.2.1 < 2 ^ PL ∧ t.2.2 < 2 ^ PL

instance (PL : Nat) : DecidablePred (regD PL) := fun t ↦ by unfold regD; infer_instance

section Stages

variable (T : Nat → Nat) (P G L wE W nW tSize : Nat)

theorem stepT_maps (k : Nat) (t : Nat × Nat × Nat) : regD (P * L) (stepT T P G L wE W nW tSize k
    t) :=
  rm_bounds T P G L wE W _ _ _ _ _ _

theorem stepT_inj (k : Nat) (s t : Nat × Nat × Nat) (hs : regD (P * L) s) (ht : regD (P * L) t)
    (h : stepT T P G L wE W nW tSize k s = stepT T P G L wE W nW tSize k t) : s = t := by
  obtain ⟨e1, x1, y1⟩ := s
  obtain ⟨e2, x2, y2⟩ := t
  unfold stepT at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, hp, hw⟩ := h
  obtain ⟨hx1, hy1⟩ := hs
  obtain ⟨hx2, hy2⟩ := ht
  dsimp only at hx1 hy1 hx2 hy2
  unfold rmPN at hp
  unfold rmWN at hw
  by_cases hk : k % 2 = 0
  · simp only [ite_eq_left hk, mrAcc_addPN] at hp hw
    rw [hw] at hp
    obtain rfl := addPN_inj hx1 hx2 hp
    obtain rfl := addPN_inj hy1 hy2 hw
    rfl
  · simp only [ite_eq_right hk, mrAcc_addPN] at hp hw
    rw [hp] at hw
    obtain rfl := addPN_inj hy1 hy2 hw
    obtain rfl := addPN_inj hx1 hx2 hp
    rfl

theorem stepE_injective (k : Nat) :
    Function.Injective (extendId (regD (P * L)) (stepT T P G L wE W nW tSize k)) :=
  extendId_injective _ _ (fun t _ ↦ stepT_maps T P G L wE W nW tSize k t)
    (stepT_inj T P G L wE W nW tSize k)

end Stages

theorem idealT_injOn {G cm P N n : Nat} {r : Nat → Nat → Nat} (hP : 0 < P)
    (hcap : N ≤ 2 ^ (P * G)) (hr : ∀ k e, r k e < N) (k : Nat) :
    Set.InjOn (idealT G cm P N r k) (ixSet (P * cm) n : Set ((Nat × Nat) × Nat)) := by
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) (hr 0 0)
  intro x hx y hy h
  simp only [ixSet, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hx hy
  obtain ⟨⟨a1, a2⟩, e⟩ := x
  obtain ⟨⟨b1, b2⟩, f⟩ := y
  dsimp only at hx hy
  unfold idealT at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, h1, h2⟩ := h
  have hri : ∀ c : Bool, (if c then r k e else 0) < N := fun c ↦ by split <;> simp [hr, hN]
  have hri' : ∀ c : Bool, (if c then 0 else r k e) < N := fun c ↦ by split <;> simp [hr, hN]
  obtain ⟨-, rfl⟩ := (cosetEnc_inj hP hcap (hri (decide (k % 2 = 0))) (hri (decide (k % 2 = 0)))
    hx.1.1 hy.1.1).mp (by simpa using h1)
  obtain ⟨-, rfl⟩ := (cosetEnc_inj hP hcap (hri' (decide (k % 2 = 0)))
    (hri' (decide (k % 2 = 0))) hx.1.2 hy.1.2).mp (by simpa using h2)
  rfl

/-! ### The actual stages and the support bound -/

open Classical in
/-- the indices with a bad register, for the coset floor `J0` -/
noncomputable def badSetJ (J0 P cm nW n : Nat) : Finset ((Nat × Nat) × Nat) :=
  (ixSet (P * cm) n).filter (fun x ↦ ¬(GoodIxJ J0 P cm nW x.1.1 ∧ GoodIxJ J0 P cm nW x.1.2))

/-- the indices with a bad register -/
noncomputable def badSet (P cm nW n : Nat) : Finset ((Nat × Nat) × Nat) := badSetJ 1 P cm nW n

open Classical in
/-- after `nM` multiplications the actual and ideal supports differ by at most `2·nM` times
the bad indices, for the coset floor `J0` -/
theorem support_symmDiffJ (T : Nat → Nat) {P G L cm N nW tSize wE W nM n J0 : Nat}
    (r F Fi : Nat → Nat → Nat) (hL : L = G + cm) (hP : 0 < P) (hG : 0 < G)
    (hcap : N ≤ 2 ^ (P * G)) (hwrap : P = 1 ∨ 2 ^ ((P - 1) * G + cm + 1) ≤ J0 * N)
    (hr : ∀ k e, r k e < N) (hr0 : ∀ e, r 0 e = 1)
    (hres : ∀ k e, k < nM → r (k + 1) e = F k e * r k e % N)
    (hFF : ∀ k e, k < nM → F k e * Fi k e % N = 1 % N)
    (h0 : ∀ k e, k < nM → ∀ y,
      (∑ j ∈ Finset.range nW, mrEnt T P G L k 0 nW tSize wE W y (eWin wE e k) j) % N =
        F k e * decN P G L y % N)
    (h0lt : ∀ k e, k < nM → ∀ y, ∀ j < nW, mrEnt T P G L k 0 nW tSize wE W y (eWin wE e k) j < N)
    (h1 : ∀ k e, k < nM → ∀ y,
      (∑ j ∈ Finset.range nW, mrEnt T P G L k 1 nW tSize wE W y (eWin wE e k) j +
        Fi k e * decN P G L y) % N = 0)
    (h1lt : ∀ k e, k < nM → ∀ y, ∀ j < nW, mrEnt T P G L k 1 nW tSize wE W y (eWin wE e k) j < N) :
    ((ixSet (P * cm) n).image (physT T P G L cm N wE W nW tSize nM) ∆
      (ixSet (P * cm) n).image (idealT G cm P N r nM)).card ≤
      nM * (2 * (badSetJ J0 P cm nW n).card) :=
          by
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) (hr 0 0)
  set S := ixSet (P * cm) n with hS
  have hPL : P * (G + cm) = P * L := by rw [hL]
  have hmem : ∀ x ∈ S, x.1.1 < 2 ^ (P * cm) ∧ x.1.2 < 2 ^ (P * cm) ∧ x.2 < 2 ^ n := by
    intro x hx
    simp only [hS, ixSet, Finset.mem_product, Finset.mem_range] at hx
    exact ⟨hx.1.1, hx.1.2, hx.2⟩
  have hcl : ∀ s a, cosetEnc G cm P N s a < 2 ^ (P * L) := fun s a ↦ hPL ▸ cosetEnc_lt _ _ _ _ _ _
  have hphysD : ∀ k x, regD (P * L) (physT T P G L cm N wE W nW tSize k x) := by
    intro k x
    refine ⟨Nat.mod_lt _ (Nat.two_pow_pos _), ?_⟩
    unfold physT
    dsimp only
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    exact rs_bound T P G L wE W _ _ _ nW tSize k (hcl _ _) (hcl _ _)
  have hidealD : ∀ k x, regD (P * L) (idealT G cm P N r k x) := fun k x ↦ ⟨hcl _ _, hcl _ _⟩
  have hsteps := steps_symmDiff (fun k ↦ S.image (physT T P G L cm N wE W nW tSize k))
    (fun k ↦ S.image (idealT G cm P N r k))
    (fun k ↦ extendId (regD (P * L)) (stepT T P G L wE W nW tSize k))
    (fun k ↦ stepE_injective T P G L wE W nW tSize k)
    (fun k ↦ if k < nM then 2 * (badSetJ J0 P cm nW n).card else 2 * S.card)
    (Finset.image_congr (fun x hx ↦ by
      obtain ⟨_, _, _⟩ := hmem x hx
      obtain ⟨h1', h2'⟩ := rs_zero_words T P G L wE W (cosetEnc G cm P N 1 x.1.1)
        (cosetEnc G cm P N 0 x.1.2) x.2 nW tSize (hcl _ _)
      simp only [physT, idealT, h1', h2', Nat.zero_mod, ite_eq_left, hr0]))
    (fun k ↦ by
      rw [Finset.image_image]
      exact Finset.image_congr (fun x _ ↦ by
        show physT T P G L cm N wE W nW tSize (k + 1) x =
          extendId (regD (P * L)) (stepT T P G L wE W nW tSize k) (physT T P G L cm N wE W nW tSize
              k x)
        unfold extendId
        rw [ite_eq_left (hphysD k x)]
        obtain ⟨hs1, hs2⟩ := rs_step_words T P G L wE W
          (rsStateN T P G L wE W (cosetEnc G cm P N 1 x.1.1) (cosetEnc G cm P N 0 x.1.2) x.2 nW
              tSize
            k) x.2 k nW tSize
        simp only [physT, stepT, rsStateN, hs1, hs2, eWin]))
    (fun k ↦ by
      by_cases hk : k < nM
      · rw [ite_eq_left hk]
        refine step_symmDiff S (idealT G cm P N r k) (idealT G cm P N r (k + 1))
          (idealT_injOn hP hcap hr k) (idealT_injOn hP hcap hr (k + 1)) _
          (stepE_injective T P G L wE W nW tSize k)
          (fun x ↦ GoodIxJ J0 P cm nW x.1.1 ∧ GoodIxJ J0 P cm nW x.1.2) (fun x hx hg ↦ ?_)
        obtain ⟨ha1, ha2, he⟩ := hmem x hx
        unfold extendId
        rw [ite_eq_left (hidealD k x)]
        obtain ⟨⟨a1, a2⟩, e⟩ := x
        exact ideal_step_goodJ T r F Fi hL hP hG hN hcap hwrap hr (hres k e hk) (hFF k e hk)
          (h0 k e hk) (h0lt k e hk) (h1 k e hk) (h1lt k e hk) ha1 ha2 he hg.1 hg.2
      · rw [ite_eq_right hk]
        refine le_trans (Finset.card_le_card Finset.symmDiff_subset_union) ?_
        refine le_trans (Finset.card_union_le _ _) ?_
        have := Finset.card_image_le (s := S.image (idealT G cm P N r k))
          (f := extendId (regD (P * L)) (stepT T P G L wE W nW tSize k))
        have := Finset.card_image_le (s := S) (f := idealT G cm P N r k)
        have := Finset.card_image_le (s := S) (f := idealT G cm P N r (k + 1))
        omega)
    nM
  refine hsteps.trans (le_of_eq ?_)
  rw [Finset.sum_congr rfl (fun i hi ↦ ite_eq_left (Finset.mem_range.mp hi)), Finset.sum_const,
    Finset.card_range, smul_eq_mul]

open Classical in
/-- after `nM` multiplications the actual and ideal supports differ by at most `2·nM` times
the bad indices -/
theorem support_symmDiff (T : Nat → Nat) {P G L cm N nW tSize wE W nM n : Nat}
    (r F Fi : Nat → Nat → Nat) (hL : L = G + cm) (hP : 0 < P) (hG : 0 < G)
    (hcap : N ≤ 2 ^ (P * G)) (hwrap : P = 1 ∨ 2 ^ ((P - 1) * G + cm + 1) ≤ N)
    (hr : ∀ k e, r k e < N) (hr0 : ∀ e, r 0 e = 1)
    (hres : ∀ k e, k < nM → r (k + 1) e = F k e * r k e % N)
    (hFF : ∀ k e, k < nM → F k e * Fi k e % N = 1 % N)
    (h0 : ∀ k e, k < nM → ∀ y,
      (∑ j ∈ Finset.range nW, mrEnt T P G L k 0 nW tSize wE W y (eWin wE e k) j) % N =
        F k e * decN P G L y % N)
    (h0lt : ∀ k e, k < nM → ∀ y, ∀ j < nW, mrEnt T P G L k 0 nW tSize wE W y (eWin wE e k) j < N)
    (h1 : ∀ k e, k < nM → ∀ y,
      (∑ j ∈ Finset.range nW, mrEnt T P G L k 1 nW tSize wE W y (eWin wE e k) j +
        Fi k e * decN P G L y) % N = 0)
    (h1lt : ∀ k e, k < nM → ∀ y, ∀ j < nW, mrEnt T P G L k 1 nW tSize wE W y (eWin wE e k) j < N) :
    ((ixSet (P * cm) n).image (physT T P G L cm N wE W nW tSize nM) ∆
      (ixSet (P * cm) n).image (idealT G cm P N r nM)).card ≤ nM * (2 * (badSet P cm nW n).card) :=
  support_symmDiffJ T r F Fi hL hP hG hcap (by rwa [Nat.one_mul]) hr hr0 hres hFF h0 h0lt h1 h1lt

open Classical in
/-- the bad indices are few, for the coset floor `J0` -/
theorem badSet_cardJ (J0 P cm nW n : Nat) (hP : 0 < P) :
    (badSetJ J0 P cm nW n).card ≤ 2 * ((P * nW + J0) * 2 ^ ((P - 1) * cm)) * 2 ^ (P * cm) *
    2 ^ n := by
  have hb : ((Finset.range (2 ^ (P * cm))).filter (fun a ↦ ¬ GoodIxJ J0 P cm nW a)).card ≤
      (P * nW + J0) * 2 ^ ((P - 1) * cm) := by
    rw [Finset.card_filter]
    refine le_trans (le_of_eq (Finset.sum_congr rfl (fun a _ ↦ ?_))) (count_badJ P cm nW J0 hP)
    by_cases h : GoodIxJ J0 P cm nW a <;> simp [h]
  set Bd := (Finset.range (2 ^ (P * cm))).filter (fun a ↦ ¬ GoodIxJ J0 P cm nW a) with hBd
  have hsub : badSetJ J0 P cm nW n ⊆ ((Bd ×ˢ Finset.range (2 ^ (P * cm))) ×ˢ Finset.range (2 ^ n)) ∪
      ((Finset.range (2 ^ (P * cm)) ×ˢ Bd) ×ˢ Finset.range (2 ^ n)) := by
    intro x hx
    simp only [badSetJ, ixSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
    simp only [hBd, Finset.mem_union, Finset.mem_product, Finset.mem_filter, Finset.mem_range]
    tauto
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  simp only [Finset.card_product, Finset.card_range]
  have := Nat.mul_le_mul_right (2 ^ (P * cm) * 2 ^ n) hb
  have e1 : Bd.card * 2 ^ (P * cm) * 2 ^ n = Bd.card * (2 ^ (P * cm) * 2 ^ n) := by ring
  have e2 : 2 ^ (P * cm) * Bd.card * 2 ^ n = Bd.card * (2 ^ (P * cm) * 2 ^ n) := by ring
  have e3 : 2 * ((P * nW + J0) * 2 ^ ((P - 1) * cm)) * 2 ^ (P * cm) * 2 ^ n =
      2 * ((P * nW + J0) * 2 ^ ((P - 1) * cm) * (2 ^ (P * cm) * 2 ^ n)) := by ring
  omega

open Classical in
/-- the bad indices are few -/
theorem badSet_card (P cm nW n : Nat) (hP : 0 < P) :
    (badSet P cm nW n).card ≤ 2 * ((P * nW + 1) * 2 ^ ((P - 1) * cm)) * 2 ^ (P * cm) * 2 ^ n :=
  badSet_cardJ 1 P cm nW n hP

end FormalRV.Audit.GidneyEkera2021.Runway

#verify_clean FormalRV.Audit.SharedGadgets.Runway.ideal_step_goodJ
#verify_clean FormalRV.Audit.SharedGadgets.Runway.ideal_step_good
#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.support_symmDiffJ
#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.support_symmDiff
#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.badSet_cardJ
#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.badSet_card
