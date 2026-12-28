import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.QromFrame
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Core.WordContract

/-!
# A leaf's gate tree as a word map among measuring rows

This module reads a leaf's own gate tree as a word map on every word (`gateWordN`,
`gate_pairActionW`) and proves that it neither reads nor writes a record band it does not touch
(`bandFrame_gateWord`). So the gate tree can follow rows whose records were already forgotten:
`gate_afterS` is `MargAction.afterS` for a gate tree, with the superposition before and after named
by their words and the gates checked bit by bit on the words before.
-/

set_option autoImplicit false

/-! ### A gate tree among measuring rows

A leaf's own gate tree, read as a word map on every word (`gateWordN`), neither reads nor writes
a record band it does not touch (`bandFrame_gateWord`). So it can follow rows whose records were
already forgotten: `gate_afterS` is `MargAction.afterS` for a gate tree, the superposition before
and after named by their words and the gates checked bit by bit on the words before. -/

namespace FormalRV.Audit.SharedGadgets.FullState

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.CallFrame (gIn WindowLocal)
open FormalRV.QParam.GateLang FormalRV.Arithmetic
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
open Matrix
open scoped ComplexOrder

/-- the word a gate tree computes on `[0, dim)` -/
def gateWordN (dim : Nat) (g : Gate) (x : Nat) : Nat :=
  bitWord (Gate.applyNat g (Nat.testBit x)) dim

theorem gateWordN_lt (dim : Nat) (g : Gate) (x : Nat) : gateWordN dim g x < 2 ^ dim :=
  bitWord_lt _ dim

/-- a well-typed gate tree carries every word to its `gateWordN` -/
theorem gate_pairActionW (dim : Nat) (g : Gate) (hwt : Gate.WellTyped dim g) :
    PairAction (gateCom dim g) id (fun z ↦ word dim (gateWordN dim g z)) :=
  gate_pairAction dim g hwt (gateWordN dim g) (fun _z q hq ↦ (testBit_bitWord _ dim q hq).symm)

/-- a gate tree that touches no wire of `[lo, hi)` neither reads nor writes that band -/
theorem bandFrame_gateWord {dim lo hi : Nat} {g : Gate} (hhi : hi ≤ dim)
    (hin : gIn (fun q ↦ q < lo ∨ hi ≤ q) g) : BandFrame (gateWordN dim g) lo hi := by
  have hloc := WindowLocal.ofGIn _ g hin
  refine ⟨fun x w h1 h2 ↦ ?_, fun x y hxy q hq ↦ ?_⟩
  · unfold gateWordN
    rw [testBit_bitWord _ dim w (by omega)]
    exact hloc.2 _ w (show ¬ (w < lo ∨ hi ≤ w) by omega)
  · unfold gateWordN
    by_cases hqd : q < dim
    · rw [testBit_bitWord _ dim q hqd, testBit_bitWord _ dim q hqd]
      exact hloc.1 _ _ hxy q hq
    · rw [testBit_bitWord_high _ dim q (by omega), testBit_bitWord_high _ dim q (by omega)]

/-- two words below `2^dim` with the same bits below `dim` -/
theorem eq_of_bits_below {dim x y : Nat} (hx : x < 2 ^ dim) (hy : y < 2 ^ dim)
    (h : ∀ q, q < dim → x.testBit q = y.testBit q) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro q
  by_cases hq : q < dim
  · exact h q hq
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) (by omega)))]

/-- a superposition of words reads its word map only below `2^dim` -/
theorem wordKet_congr {dim : Nat} {u v : Nat → Nat} (h : ∀ z, z < 2 ^ dim → u z = v z)
    (β : Nat → ℂ) : wordKet dim u β = wordKet dim v β := by
  show ∑ z ∈ Finset.range (2 ^ dim), β z • word dim (u z) =
    ∑ z ∈ Finset.range (2 ^ dim), β z • word dim (v z)
  exact Finset.sum_congr rfl (fun z hz ↦ by rw [h z (Finset.mem_range.mp hz)])

/-- **A gate tree after forgotten records.** A positive state whose retained part (the
records `B` forgotten) is the superposition of the words `u z`; the gates touch no record wire
and carry each `u z` to `u' z`, bit by bit. Then the retained part after the gates is the
superposition of the words `u' z`. -/
theorem gate_afterS {dim lo hi : Nat} (g : Gate) (hwt : Gate.WellTyped dim g) (hhi : hi ≤ dim)
    (hin : gIn (fun q ↦ q < lo ∨ hi ≤ q) g) (B : List Nat) (hB : ∀ w ∈ B, lo ≤ w ∧ w < hi)
    (ρ : DensityMat dim) (hρ : ρ.PosSemidef) (β : Nat → ℂ) (u u' : Nat → Nat)
    (hu : ∀ z, z < 2 ^ dim → u z < 2 ^ dim) (hu' : ∀ z, z < 2 ^ dim → u' z < 2 ^ dim)
    (he : ∀ z, z < 2 ^ dim → Gate.applyNat g (Nat.testBit (u z)) = Nat.testBit (u' z))
    (hret : forgetRest dim B ρ = wordKet dim u β * (wordKet dim u β)ᴴ) :
    forgetRest dim B (c_eval (gateCom dim g) ρ) =
      wordKet dim u' β * (wordKet dim u' β)ᴴ := by
  have F := bandFrame_gateWord (dim := dim) hhi hin
  have s := (MargAction.of_pair (gate_pairActionW dim g hwt)).afterS (fun _ ↦ True) (by simp)
    (fun w hw ↦ by have := hB w hw; omega) (fun _ _ _ _ _ ↦ Iff.rfl) (fun _ _ _ ↦ rfl)
    (fun x _ _ w hw ↦ F.1 x w (hB w hw).1 (hB w hw).2) (fun x _ _ ↦ F.clr _ hB x)
    (fun _ _ _ w hw ↦ by simp at hw) ρ hρ β u (fun z hz ↦ ⟨hu z hz, trivial⟩) hret
  rw [List.nil_append] at s
  rw [s, wordKet_congr (u := fun z ↦ gateWordN dim g (u z)) (v := u')
    (fun z hz ↦ eq_of_bits_below (gateWordN_lt dim g (u z)) (hu' z hz)
      (fun q hq ↦ by
        unfold gateWordN
        rw [testBit_bitWord _ dim q hq, he z hz])) β]

#verify_clean bandFrame_gateWord
#verify_clean gate_afterS

end FormalRV.Audit.SharedGadgets.FullState
