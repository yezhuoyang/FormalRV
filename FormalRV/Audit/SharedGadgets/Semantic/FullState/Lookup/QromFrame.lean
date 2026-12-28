import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.QromWords
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Core.WordContract

/-!
# Maps that neither read nor write a record band

A later row runs while earlier records are still to be forgotten; its maps must leave the record
band alone and must not read it, so that forgetting the band commutes with the row. This module
defines that condition, `BandFrame`, and proves its closure rules (`BandFrame.setFrame`,
`BandFrame.clr`, `BandFrame.comp`) and its instances for register writes, `CX` words and position
XORs (`bandFrame_setRegN`, `bandFrame_cxN`, `bandFrame_posXor`).
-/

set_option autoImplicit false

/-! ### Maps that neither read nor write a band

A later row runs while earlier records are still to be forgotten. Its maps must leave the record
band alone and must not read it; then forgetting the band commutes with the row and the row's
admitted words ignore the band. -/

namespace FormalRV.Audit.SharedGadgets.FullState

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract

section UQFrame

/-- `f` neither reads nor writes the wires of `[lo, hi)` -/
def BandFrame (f : Nat → Nat) (lo hi : Nat) : Prop :=
  (∀ x w, lo ≤ w → w < hi → (f x).testBit w = x.testBit w) ∧
  (∀ x y, (∀ q, (q < lo ∨ hi ≤ q) → x.testBit q = y.testBit q) →
    ∀ q, (q < lo ∨ hi ≤ q) → (f x).testBit q = (f y).testBit q)

theorem BandFrame.setFrame {f : Nat → Nat} {lo hi w : Nat} (h : BandFrame f lo hi)
    (h1 : lo ≤ w) (h2 : w < hi) : SetFrame (fun x ↦ f x = x) w :=
  setFrame_fix (fun x ↦ h.1 x w h1 h2) (fun x y hxy q hq ↦ by
    by_cases hb : lo ≤ q ∧ q < hi
    · rw [h.1 x q hb.1 hb.2, h.1 y q hb.1 hb.2, hxy q hq]
    · exact h.2 x y (fun q' hq' ↦ hxy q' (by omega)) q (by omega))

theorem BandFrame.clr {f : Nat → Nat} {lo hi : Nat} (h : BandFrame f lo hi) (B : List Nat)
    (hB : ∀ w ∈ B, lo ≤ w ∧ w < hi) (x : Nat) : f (clrN B x) = clrN B (f x) := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [testBit_clrN B (f x) q]
  by_cases hq : q ∈ B
  · rw [ite_eq_left hq, h.1 _ q (hB q hq).1 (hB q hq).2, testBit_clrN, ite_eq_left hq]
  · rw [ite_eq_right hq]
    by_cases hb : lo ≤ q ∧ q < hi
    · rw [h.1 _ q hb.1 hb.2, h.1 x q hb.1 hb.2, testBit_clrN, ite_eq_right hq]
    · exact h.2 _ _ (fun q' hq' ↦ by
        rw [testBit_clrN, ite_eq_right (fun hm ↦ by have := hB q' hm; omega)]) q (by omega)

theorem BandFrame.comp {f g : Nat → Nat} {lo hi : Nat} (hf : BandFrame f lo hi)
    (hg : BandFrame g lo hi) : BandFrame (fun x ↦ g (f x)) lo hi :=
  ⟨fun x w h1 h2 ↦ by rw [hg.1 _ w h1 h2, hf.1 x w h1 h2],
   fun x y hxy q hq ↦ hg.2 _ _ (fun q' hq' ↦ hf.2 x y hxy q' hq') q hq⟩

theorem bandFrame_setRegN (b n v lo hi : Nat) (h : b + n ≤ lo ∨ hi ≤ b) :
    BandFrame (fun x ↦ setRegN x b n v) lo hi := by
  refine ⟨fun x w h1 h2 ↦ testBit_setRegN_out (by omega), fun x y hxy q hq ↦ ?_⟩
  rw [testBit_setRegN, testBit_setRegN]
  split_ifs
  · rfl
  · exact hxy q hq

theorem bandFrame_cxN (a t lo hi : Nat) (ha : a < lo ∨ hi ≤ a) (ht : t < lo ∨ hi ≤ t) :
    BandFrame (cxN a t) lo hi := by
  refine ⟨fun x w h1 h2 ↦ cxN_ne (by omega), fun x y hxy q hq ↦ ?_⟩
  by_cases hqt : q = t
  · rw [hqt, cxN_at, cxN_at, hxy t ht, hxy a ha]
  · rw [cxN_ne hqt, cxN_ne hqt, hxy q hq]

theorem bandFrame_cellPre (q ct ad r lo hi : Nat) (hq : q < lo ∨ hi ≤ q) (hct : ct < lo ∨ hi ≤ ct)
    (had : ad < lo ∨ hi ≤ ad) (hr : r < lo ∨ hi ≤ r) : BandFrame (cellPreN q ct ad r) lo hi := by
  refine ⟨fun x w h1 h2 ↦ ?_, fun x y hxy w hw ↦ ?_⟩
  · unfold cellPreN
    rw [testBit_setRegN_out (by omega), testBit_setRegN_out (by omega)]
  · have hb : bitN x ct * bitN x ad = bitN y ct * bitN y ad := by
      unfold bitN; rw [hxy ct hct, hxy ad had]
    unfold cellPreN
    rw [testBit_setRegN, testBit_setRegN, testBit_setRegN, testBit_setRegN, hb, hxy w hw]

/-- a position XOR adds a fixed mask -/
theorem posXorN_xor_bit {pb ps sl ss v n : Nat} (hinj : PosInj pb ps sl ss n) (z q : Nat) :
    (posXorN pb ps sl ss z v n).testBit q =
      xor (z.testBit q) ((posXorN pb ps sl ss 0 v n).testBit q) := by
  by_cases hq : ∃ i, i < n ∧ q = posWireN pb ps sl ss i
  · obtain ⟨i, hi, rfl⟩ := hq
    rw [testBit_posXorN_at _ _ _ _ _ _ n i hinj hi, testBit_posXorN_at _ _ _ _ _ _ n i hinj hi,
      Nat.zero_testBit, Bool.false_xor]
  · push Not at hq
    rw [testBit_posXorN_off _ _ _ _ _ _ n q hq, testBit_posXorN_off _ _ _ _ _ _ n q hq,
      Nat.zero_testBit, Bool.xor_false]

/-- a position XOR whose value is read off the band's outside -/
theorem bandFrame_posXor {pb ps sl ss n lo hi : Nat} (hinj : PosInj pb ps sl ss n)
    (hpos : ∀ i, i < n → posWireN pb ps sl ss i < lo ∨ hi ≤ posWireN pb ps sl ss i)
    (h : Nat → Nat) (hh : BandFrame h lo hi) (v : Nat → Nat)
    (hv : ∀ x y, (∀ q, (q < lo ∨ hi ≤ q) → x.testBit q = y.testBit q) → v x = v y) :
    BandFrame (fun x ↦ posXorN pb ps sl ss (h x) (v x) n) lo hi := by
  refine ⟨fun x w h1 h2 ↦ ?_, fun x y hxy q hq ↦ ?_⟩
  · rw [testBit_posXorN_off _ _ _ _ _ _ n w (fun i hi he ↦ by have := hpos i hi; omega),
      hh.1 x w h1 h2]
  · show (posXorN pb ps sl ss (h x) (v x) n).testBit q =
      (posXorN pb ps sl ss (h y) (v y) n).testBit q
    rw [posXorN_xor_bit hinj (h x), posXorN_xor_bit hinj (h y), hh.2 x y hxy q hq, hv x y hxy]

#verify_clean BandFrame.setFrame
#verify_clean BandFrame.clr
#verify_clean bandFrame_posXor

end UQFrame

end FormalRV.Audit.SharedGadgets.FullState
