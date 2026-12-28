import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.LoadedChainRw

/-!
# A pair action on an image after a measured row

The spec of `geUnfoldRunways` admits the folded images `f y` and returns `g y`; its admitted words
are not fixed points of a map, so the sequencing step `MargAction.afterS` is read through a choice
of preimage. This module proves that the row makes the output independent of that choice
(`PairAction.inj`) and gives the sequencing step for a pair action on the images `f y`, with neither
`f` nor `g` touching the forgotten band (`PairAction.afterImg`).
-/

set_option autoImplicit false

/-! ## A pair action on an image, after a measured row

`geUnfoldRunways`'s spec admits the folded images `f y` and returns `g y`. Its admitted words are
not fixed points of a map, so the sequencing step `MargAction.afterS` is read through a choice of
preimage; the row itself makes the output independent of that choice. -/

namespace FormalRV.Audit.GidneyEkera2021.Runway

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.SharedGadgets.FullState FormalRV.Audit.Shared.WordContract
open Matrix
open scoped ComplexOrder

/-- two words with the same projector are equal -/
theorem word_eq_of_outer {dim a b : Nat} (ha : a < 2 ^ dim) (hb : b < 2 ^ dim)
    (h : word dim a * (word dim a)ᴴ = word dim b * (word dim b)ᴴ) : a = b := by
  by_contra hab
  have e : (word dim a)ᴴ * (word dim a * (word dim a)ᴴ) * word dim a =
      (word dim a)ᴴ * (word dim b * (word dim b)ᴴ) * word dim a := by rw [h]
  rw [show (word dim a)ᴴ * (word dim a * (word dim a)ᴴ) * word dim a =
      ((word dim a)ᴴ * word dim a) * ((word dim a)ᴴ * word dim a) by simp only [Matrix.mul_assoc],
    show (word dim a)ᴴ * (word dim b * (word dim b)ᴴ) * word dim a =
      ((word dim a)ᴴ * word dim b) * ((word dim b)ᴴ * word dim a) by simp only [Matrix.mul_assoc],
    word_inner dim ha ha, word_inner dim ha hb, word_inner dim hb ha, ite_eq_left rfl,
      ite_eq_right hab,
    ite_eq_right (Ne.symm hab)] at e
  have := congrFun (congrFun e 0) 0
  simp at this

/-- a pair action's outputs depend only on its admitted words -/
theorem PairAction.inj {dim : Nat} {C : BaseCom dim} {f g : Nat → Nat}
    (h : PairAction C f (fun y ↦ word dim (g y))) (hg : ∀ y, y < 2 ^ dim → g y < 2 ^ dim)
    {y y' : Nat} (hy : y < 2 ^ dim) (hy' : y' < 2 ^ dim) (he : f y = f y') : g y = g y' := by
  have h1 := h y y hy hy
  have h2 := h y' y' hy' hy'
  rw [he] at h1
  exact word_eq_of_outer (hg y hy) (hg y' hy') (h1.symm.trans h2)

open Classical in
/-- the sequencing step for a pair action on the images `f y`, neither `f` nor `g` touching
the forgotten band -/
theorem PairAction.afterImg {dim : Nat} {C : BaseCom dim} {f g : Nat → Nat} {B : List Nat}
    {lo hi : Nat} (h : PairAction C f (fun y ↦ word dim (g y)))
    (hB : ∀ v ∈ B, v < dim) (hBl : ∀ v ∈ B, lo ≤ v ∧ v < hi)
    (hf : BandFrame f lo hi) (hg : BandFrame g lo hi)
    (hfl : ∀ y, y < 2 ^ dim → f y < 2 ^ dim) (hgl : ∀ y, y < 2 ^ dim → g y < 2 ^ dim)
    (ρ : DensityMat dim) (hρ : ρ.PosSemidef) (β : Nat → ℂ) (w : Nat → Nat)
    (hw : ∀ z, z < 2 ^ dim → w z < 2 ^ dim)
    (hret : forgetRest dim B ρ =
      wordKet dim (fun z ↦ f (w z)) β * (wordKet dim (fun z ↦ f (w z)) β)ᴴ) :
    forgetRest dim B (c_eval C ρ) =
      wordKet dim (fun z ↦ g (w z)) β * (wordKet dim (fun z ↦ g (w z)) β)ᴴ := by
  let adm : Nat → Prop := fun x ↦ ∃ y, y < 2 ^ dim ∧ f y = x
  let ψ : Nat → Nat := fun x ↦ if hx : adm x then Classical.choose hx else x
  have hψ : ∀ x, adm x → ψ x < 2 ^ dim ∧ f (ψ x) = x := fun x hx ↦ by
    simp only [ψ, dite_eq_left hx]; exact Classical.choose_spec hx
  have hψl : ∀ x, x < 2 ^ dim → ψ x < 2 ^ dim := fun x hx ↦ by
    by_cases ha : adm x
    · exact (hψ x ha).1
    · simp only [ψ, dite_eq_right ha]; exact hx
  have hM : MargAction C (fun x ↦ f (ψ x)) [] (fun x ↦ g (ψ x)) :=
    MargAction.of_pair (h.precomp ψ hψl)
  -- the images ignore the forgotten wires
  have key : ∀ v ∈ B, ∀ x x', (∀ q, q ≠ v → x.testBit q = x'.testBit q) → adm x → adm x' := by
    rintro v hv x x' hxx' ⟨y, hy, rfl⟩
    have hvb := hBl v hv
    refine ⟨setRegN y v 1 (if x'.testBit v then 1 else 0),
      setRegN_lt hy (by have := hB v hv; omega), ?_⟩
    apply Nat.eq_of_testBit_eq
    intro q
    by_cases hq : q = v
    · subst hq
      rw [hf.1 _ q hvb.1 hvb.2, testBit_setRegN, ite_eq_left ⟨le_rfl, by omega⟩, Nat.sub_self]
      cases x'.testBit q <;> simp
    · rw [← hxx' q hq]
      by_cases hb : lo ≤ q ∧ q < hi
      · rw [hf.1 _ q hb.1 hb.2, hf.1 y q hb.1 hb.2, testBit_setRegN, ite_eq_right (by omega)]
      · exact hf.2 _ _ (fun q' hq' ↦ by rw [testBit_setRegN, ite_eq_right (by omega)]) q (by omega)
  have hsB : ∀ v ∈ B, SetFrame adm v := fun v hv x x' hxx' ↦
    ⟨key v hv x x' hxx', key v hv x' x (fun q hq ↦ (hxx' q hq).symm)⟩
  have hgB : ∀ x, x < 2 ^ dim → adm x → ∀ v ∈ B, (g (ψ x)).testBit v = x.testBit v :=
    fun x _ hx v hv ↦ by
      rw [hg.1 _ v (hBl v hv).1 (hBl v hv).2]
      conv_rhs => rw [← (hψ x hx).2]
      rw [hf.1 _ v (hBl v hv).1 (hBl v hv).2]
  have hgclr : ∀ x, x < 2 ^ dim → adm x → g (ψ (clrN B x)) = clrN B (g (ψ x)) := fun x _ hx ↦ by
    obtain ⟨hl, he⟩ := hψ x hx
    have hc : f (clrN B (ψ x)) = clrN B x := by rw [hf.clr B hBl, he]
    obtain ⟨hl2, he2⟩ := hψ _ ⟨clrN B (ψ x), clrN_lt B hl, hc⟩
    rw [PairAction.inj h hgl hl2 (clrN_lt B hl) (he2.trans hc.symm), hg.clr B hBl]
  have s := hM.afterS adm (by simp) hB hsB (fun x _ hx ↦ (hψ x hx).2) hgB hgclr (by simp) ρ hρ β
    (fun z ↦ f (w z)) (fun z hz ↦ ⟨hfl _ (hw z hz), w z, hw z hz, rfl⟩) hret
  rw [List.nil_append] at s
  have hk : wordKet dim (fun z ↦ g (ψ (f (w z)))) β = wordKet dim (fun z ↦ g (w z)) β := by
    show ∑ z ∈ Finset.range (2 ^ dim), β z • word dim (g (ψ (f (w z)))) =
      ∑ z ∈ Finset.range (2 ^ dim), β z • word dim (g (w z))
    refine Finset.sum_congr rfl (fun z hz ↦ ?_)
    have hz' := Finset.mem_range.mp hz
    obtain ⟨hl, he⟩ := hψ (f (w z)) ⟨w z, hw z hz', rfl⟩
    rw [PairAction.inj h hgl hl (hw z hz') he]
  rw [s, hk]

end FormalRV.Audit.GidneyEkera2021.Runway

#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.PairAction.afterImg
