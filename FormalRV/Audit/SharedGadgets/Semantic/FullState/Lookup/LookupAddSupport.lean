import FormalRV.Audit.SharedGadgets.Semantic.FullState.Core.WordContract
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.QromFrame
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.QromRow

/-!
# What the three rows of `gLaRunwayAt` need: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.LookupAddSupport` that
read no program: `maskN_congr`, `posGetN_congr`, `bandFrame_setRegN_on`, `bandFrame_setRegN_dep`,
`bandFrame_setRegSN0`, `gapRest_split2`. GidneyEkera2021 use them.
`FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.LookupAddSupport` keeps the rows that read
`GE2021.prog`.
-/

set_option autoImplicit false

/-! ## `gLaRunwayAt`: what its three rows need

The runway add's row as a pair action, the unlookup's `requires` from its geometry and table law,
and frames for the maps that run while the lookup's records wait to be forgotten. -/

namespace FormalRV.Audit.SharedGadgets.FullState

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.DefCongr (holds_defEnv_congr)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
open Matrix

section LASupport

theorem maskN_congr {m ta ts : Nat} {b b' : Nat → Nat} (h : ∀ k, k < m → b k = b' k) :
    maskN m ta ts b = maskN m ta ts b' := by
  unfold maskN
  congr 1
  exact List.map_congr_left (fun k hk ↦ by rw [h k (List.mem_range.mp hk)])

theorem posGetN_congr {pb ps sl ss x y n : Nat}
    (h : ∀ i, i < n → x.testBit (posWireN pb ps sl ss i) = y.testBit (posWireN pb ps sl ss i)) :
    posGetN pb ps sl ss x n = posGetN pb ps sl ss y n := by
  unfold posGetN
  exact maskN_congr (fun k hk ↦ by unfold bitN; rw [h k hk])

/-- a register written after a framed map, with a value read outside the band -/
theorem bandFrame_setRegN_on {f : Nat → Nat} {lo hi : Nat} (hf : BandFrame f lo hi)
    (b n : Nat) (v : Nat → Nat) (hb : b + n ≤ lo ∨ hi ≤ b)
    (hv : ∀ x y, (∀ q, (q < lo ∨ hi ≤ q) → x.testBit q = y.testBit q) → v x = v y) :
    BandFrame (fun x ↦ setRegN (f x) b n (v x)) lo hi := by
  refine ⟨fun x w h1 h2 ↦ ?_, fun x y hxy q hq ↦ ?_⟩
  · show (setRegN (f x) b n (v x)).testBit w = x.testBit w
    rw [testBit_setRegN_out (by omega), hf.1 x w h1 h2]
  · show (setRegN (f x) b n (v x)).testBit q = (setRegN (f y) b n (v y)).testBit q
    rw [testBit_setRegN, testBit_setRegN, hv x y hxy]
    split_ifs
    · rfl
    · exact hf.2 x y hxy q hq

theorem bandFrame_setRegN_dep (b n lo hi : Nat) (v : Nat → Nat) (hb : b + n ≤ lo ∨ hi ≤ b)
    (hv : ∀ x y, (∀ q, (q < lo ∨ hi ≤ q) → x.testBit q = y.testBit q) → v x = v y) :
    BandFrame (fun x ↦ setRegN x b n (v x)) lo hi :=
  bandFrame_setRegN_on (f := id) ⟨fun _ _ _ _ ↦ rfl, fun _ _ hxy q hq ↦ hxy q hq⟩ b n v hb hv

theorem bandFrame_setRegSN0 (b s n lo hi : Nat) (hs : 0 < s)
    (h : ∀ i, i < n → b + s * i < lo ∨ hi ≤ b + s * i) :
    BandFrame (fun x ↦ setRegSN x b s n 0) lo hi := by
  refine ⟨fun x w h1 h2 ↦ setRegSN_off hs (fun i hi he ↦ by have := h i hi; omega),
    fun x y hxy q hq ↦ ?_⟩
  show (setRegSN x b s n 0).testBit q = (setRegSN y b s n 0).testBit q
  by_cases hq' : ∃ i, i < n ∧ q = b + s * i
  · obtain ⟨i, hi, rfl⟩ := hq'
    rw [setRegSN_at hs hi, setRegSN_at hs hi]
  · push Not at hq'
    rw [setRegSN_off hs hq', setRegSN_off hs hq', hxy q hq]

theorem gapRest_split2 {dim a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ dim) :
    (restWires dim (gapWires dim a c)).Perm
      (restWires dim (gapWires dim b c) ++ restWires dim (gapWires dim a b)) := by
  have hb : b ≤ dim := by omega
  have n2 := List.nodup_append.mpr ⟨gapRest_nodup dim b c, gapRest_nodup dim a b,
    fun x hx y hy hxy ↦ by
      rw [mem_gapRest hc] at hx
      rw [mem_gapRest hb] at hy
      omega⟩
  rw [List.perm_ext_iff_of_nodup (gapRest_nodup dim a c) n2]
  intro x
  rw [List.mem_append, mem_gapRest hc, mem_gapRest hc, mem_gapRest hb]
  omega

end LASupport

end FormalRV.Audit.SharedGadgets.FullState
