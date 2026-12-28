import FormalRV.Audit.Semantic.Shared.FullState.Runway.CxList
import FormalRV.Audit.Semantic.Shared.FullState.Runway.RwDecode
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Core.WordContract
import FormalRV.Audit.Semantic.Shared.FullState.Runway.RwWords
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.Adders.HoareSharedRelocChains
import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.HoareLookupAddWriters
import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.HoarePhaseTableSource
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedStateValue
import FormalRV.Audit.GidneyEkera2021.Semantic.Preparation.HoareCoherentPrepRows

/-!
# The folded register's virtual word and the window copy's gates

This module defines window `k` of a folded register's virtual word (`vwWindowN`) and the gates that
copy it (`cfGates`). Virtual bit `v` sits on one wire: a non-top piece's low `G` wires, the top
piece, or a fold carry; three CX loops copy window `k` into the address band. It proves that every
gate is `(vwPosN v, addr + (v - kW))` for one virtual bit of the window (`mem_cfGates`), that every
target is hit once (`cfGates_nodup`), and that the gates add the window to the address band
(`cf_word`).
-/

set_option autoImplicit false

/-! ## The folded register's virtual word, and the window copy's gates

Virtual bit `v` of a folded register sits on one wire: a non-top piece's low `G` wires, the top
piece, or a fold carry. Window `k` of the virtual word is copied into the address band by three
CX loops; every target is hit once and no source is a target. -/

namespace FormalRV.Audit.GidneyEkera2021.Runway

open FormalRV.Audit.Shared.Runway
open scoped BigOperators
open FormalRV.QParamSpec.BasisRail (bitN bitN_lt_two)
open FormalRV.Audit.SharedGadgets.WordContract

/-- window `k` of the virtual word -/
def vwWindowN (P G L R W k z : Nat) : Nat :=
  ∑ i ∈ Finset.range W,
    (if k * W + i < vwWidthN P G L then bitN z (vwPosN P G L R (k * W + i)) else 0) * 2 ^ i

/-- the three loops' gates, in program order: `(source, target)` -/
def cfGates (P G L R W k addr : Nat) : List (Nat × Nat) :=
  (List.range (min ((k + 1) * W) ((P - 1) * G) - k * W)).map
      (fun s ↦ (R + (k * W + s) / G * L + (k * W + s) % G, addr + (k * W + s) - k * W)) ++
    (List.range (min ((k + 1) * W) ((P - 1) * G + L) - max (k * W) ((P - 1) * G))).map
      (fun s ↦ (R + (P - 1) * L + (max (k * W) ((P - 1) * G) + s) - (P - 1) * G,
        addr + (max (k * W) ((P - 1) * G) + s) - k * W)) ++
    (List.range (min ((k + 1) * W) ((P - 1) * (G + 1) + L) - max (k * W) ((P - 1) * G + L))).map
      (fun s ↦ (R + P * L + (max (k * W) ((P - 1) * G + L) + s - (P - 1) * G - L),
        addr + (max (k * W) ((P - 1) * G + L) + s) - k * W))

/-- every gate is `(vwPosN v, addr + (v - kW))` for one virtual bit `v` of window `k` -/
theorem mem_cfGates {P G L R W k addr : Nat} (g : Nat × Nat) :
    g ∈ cfGates P G L R W k addr ↔
      ∃ i, i < W ∧ k * W + i < vwWidthN P G L ∧
        g = (vwPosN P G L R (k * W + i), addr + i) := by
  have hkW : (k + 1) * W = k * W + W := by ring
  have hPG : (P - 1) * (G + 1) = (P - 1) * G + (P - 1) := by ring
  unfold cfGates vwWidthN
  simp only [List.mem_append, List.mem_map, List.mem_range]
  constructor
  · rintro ((⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩)
    · refine ⟨s, by omega, by omega, ?_⟩
      unfold vwPosN; rw [ite_eq_left (by omega)]
      congr 1; omega
    · refine ⟨max (k * W) ((P - 1) * G) + s - k * W, by omega, by omega, ?_⟩
      unfold vwPosN
      rw [show k * W + (max (k * W) ((P - 1) * G) + s - k * W) =
        max (k * W) ((P - 1) * G) + s by omega, ite_eq_right (by omega), ite_eq_left (by omega)]
      congr 1; omega
    · refine ⟨max (k * W) ((P - 1) * G + L) + s - k * W, by omega, by omega, ?_⟩
      unfold vwPosN
      rw [show k * W + (max (k * W) ((P - 1) * G + L) + s - k * W) =
        max (k * W) ((P - 1) * G + L) + s by
        omega, ite_eq_right (by omega), ite_eq_right (by omega)]
      congr 1; omega
  · rintro ⟨i, hi, hv, rfl⟩
    by_cases h1 : k * W + i < (P - 1) * G
    · left; left
      refine ⟨i, by omega, ?_⟩
      unfold vwPosN; rw [ite_eq_left h1]
      congr 1; omega
    · by_cases h2 : k * W + i < (P - 1) * G + L
      · left; right
        refine ⟨k * W + i - max (k * W) ((P - 1) * G), by omega, ?_⟩
        unfold vwPosN; rw [ite_eq_right h1, ite_eq_left h2]
        rw [show max (k * W) ((P - 1) * G) + (k * W + i - max (k * W) ((P - 1) * G)) =
          k * W + i by omega]
        congr 1; omega
      · right
        refine ⟨k * W + i - max (k * W) ((P - 1) * G + L), by omega, ?_⟩
        unfold vwPosN; rw [ite_eq_right h1, ite_eq_right h2]
        rw [show max (k * W) ((P - 1) * G + L) + (k * W + i - max (k * W) ((P - 1) * G + L)) =
          k * W + i by omega]
        congr 1; omega

/-- every virtual bit's wire lies in the folded register -/
theorem vwPos_lt {P G L R v : Nat} (hP0 : 0 < P) (hG : 0 < G) (hGL : G ≤ L)
    (hv : v < vwWidthN P G L) : vwPosN P G L R v < R + P * (L + 1) := by
  unfold vwWidthN at hv
  have hP : 0 < P ∨ P = 0 := Or.inl hP0
  unfold vwPosN
  split_ifs with h1 h2
  · have hq : v / G < P - 1 := by
      rw [Nat.div_lt_iff_lt_mul hG]; exact h1
    have e1 : v / G * L + L ≤ (P - 1) * L := by
      have := Nat.mul_le_mul_right L (show v / G + 1 ≤ P - 1 by omega)
      rw [Nat.succ_mul] at this; exact this
    have e2 : v % G < G := Nat.mod_lt _ hG
    have e3 : (P - 1) * L ≤ P * (L + 1) := by
      have := Nat.mul_le_mul_right L (show P - 1 ≤ P by omega)
      have : P * L ≤ P * (L + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    omega
  · have e1 : (P - 1) * G ≤ (P - 1) * L := Nat.mul_le_mul_left _ hGL
    have e3 : (P - 1) * L + L ≤ P * (L + 1) := by
      rcases hP with hP | hP
      · have : (P - 1) * L + L = P * L := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hP]
        have : P * L ≤ P * (L + 1) := Nat.mul_le_mul_left _ (by omega)
        omega
      · omega
    omega
  · have hp : v - (P - 1) * G - L < P - 1 := by
      have : (P - 1) * (G + 1) = (P - 1) * G + (P - 1) := by ring
      omega
    have e3 : P * (L + 1) = P * L + P := by ring
    omega

/-- the window's bit `i` is the virtual bit `kW + i` -/
theorem testBit_vwWindow {P G L R W k z i : Nat} (hi : i < W) :
    (vwWindowN P G L R W k z).testBit i =
      (decide (k * W + i < vwWidthN P G L) && z.testBit (vwPosN P G L R (k * W + i))) := by
  have hlt : ∀ j < W, (if k * W + j < vwWidthN P G L then bitN z (vwPosN P G L R (k * W + j))
      else 0) < 2 ^ 1 := fun j _ ↦ by
    split_ifs
    · exact bitN_lt_two _ _
    · norm_num
  have h := pcN_digits (L := 1) (n := W) (a := fun j ↦ if k * W + j < vwWidthN P G L then
    bitN z (vwPosN P G L R (k * W + j)) else 0) hlt hi
  simp only [Nat.mul_one] at h
  unfold vwWindowN
  rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
  unfold pcN at h
  simp only [Nat.mul_one, pow_one] at h
  rw [h]
  unfold bitN
  by_cases hv : k * W + i < vwWidthN P G L <;> by_cases hb : z.testBit (vwPosN P G L R (k * W + i))
    <;> simp [hv, hb]

/-- the gates' word: the address band gains the window of the virtual word -/
theorem cf_word {P G L R W k addr z : Nat} (hP : 0 < P) (hG : 0 < G) (hGL : G ≤ L)
    (hsep : R + P * (L + 1) ≤ addr) (hnd : (List.map Prod.snd (cfGates P G L R W k
        addr)).Nodup) :
    cxList (cfGates P G L R W k addr) z = xorRegN z addr W (vwWindowN P G L R W k z) := by
  have hs : ∀ g ∈ cfGates P G L R W k addr, ∀ g' ∈ cfGates P G L R W k addr, g.1 ≠ g'.2 := by
    intro g hg g' hg'
    obtain ⟨i, hi, hv, rfl⟩ := (mem_cfGates g).mp hg
    obtain ⟨i', hi', hv', rfl⟩ := (mem_cfGates g').mp hg'
    have := vwPos_lt (R := R) hP hG hGL hv
    simp only
    omega
  apply Nat.eq_of_testBit_eq; intro q
  rw [testBit_cxList _ z hs hnd q, testBit_xorRegN]
  by_cases hq : addr ≤ q ∧ q < addr + W
  · rw [ite_eq_left hq, testBit_vwWindow (by omega)]
    congr 1
    rw [Bool.eq_iff_iff, decide_eq_true_iff, Bool.and_eq_true, decide_eq_true_iff]
    constructor
    · rintro ⟨g, hg, hqg, hb⟩
      obtain ⟨i, hi, hv, rfl⟩ := (mem_cfGates g).mp hg
      simp only at hqg hb
      obtain rfl : i = q - addr := by omega
      exact ⟨hv, hb⟩
    · rintro ⟨hv, hb⟩
      exact ⟨_, (mem_cfGates _).mpr ⟨q - addr, by omega, hv, rfl⟩, by simp; omega, hb⟩
  · rw [ite_eq_right hq]
    have : ¬ ∃ g ∈ cfGates P G L R W k addr, q = g.2 ∧ z.testBit g.1 = true := by
      rintro ⟨g, hg, hqg, -⟩
      obtain ⟨i, hi, -, rfl⟩ := (mem_cfGates g).mp hg
      simp only at hqg
      omega
    rw [decide_eq_false this, Bool.xor_false]

/-- the gates' targets are distinct: the three loops cover disjoint ranges of virtual bits -/
theorem cfGates_nodup (P G L R W k addr : Nat) :
    (List.map Prod.snd (cfGates P G L R W k addr)).Nodup := by
  have hkW : (k + 1) * W = k * W + W := by ring
  unfold cfGates
  simp only [List.map_append, List.map_map]
  refine List.Nodup.append (List.Nodup.append ?_ ?_ ?_) ?_ ?_
  · exact List.Nodup.map_on (fun a _ b _ h ↦ by simp only [Function.comp] at h; omega)
      List.nodup_range
  · exact List.Nodup.map_on (fun a _ b _ h ↦ by simp only [Function.comp] at h; omega)
      List.nodup_range
  · intro x hx hy
    simp only [List.mem_map, List.mem_range, Function.comp] at hx hy
    obtain ⟨s, hs, rfl⟩ := hx
    obtain ⟨t, ht, hxy⟩ := hy
    omega
  · exact List.Nodup.map_on (fun a _ b _ h ↦ by simp only [Function.comp] at h; omega)
      List.nodup_range
  · intro x hx hy
    simp only [List.mem_append, List.mem_map, List.mem_range, Function.comp] at hx hy
    obtain ⟨t, ht, rfl⟩ := hy
    rcases hx with ⟨s, hs, hxy⟩ | ⟨s, hs, hxy⟩ <;> omega

end FormalRV.Audit.GidneyEkera2021.Runway

#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.cf_word
