import Mathlib.Data.List.Nodup
import Mathlib.Tactic
import FormalRV.Verifier.ProofGate

/-!
# Arithmetic layout of the third loop's saved records

This module gives the arithmetic layout of exactly the wrap records and the final readout band of each trip.
`wire` places each record under the geometry `Geometry`; `wire_of_wrap`, `wire_of_swap` and `swap_below_wrap`
locate the two kinds, and `wire_fit`, `wire_injective_on` and `wires_nodup` give bounds and distinctness.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.Loop3SavedRecordLayout

def wire (wrap width pitch origin rec k : Nat) : Nat :=
  if k < wrap then rec + k
  else origin + (k - wrap) / width * pitch + (pitch - width) + (k - wrap) % width

structure Geometry (trips wrap width pitch origin rec dim : Nat) : Prop where
  width_pos : 0 < width
  width_le_pitch : width ≤ pitch
  trips_before_wrap : origin + trips * pitch ≤ rec
  wrap_fit : rec + wrap ≤ dim

theorem wire_of_wrap (wrap width pitch origin rec k : Nat) (hk : k < wrap) :
    wire wrap width pitch origin rec k = rec + k := by simp [wire, hk]

theorem wire_of_swap (wrap width pitch origin rec u b : Nat)
    (hw : 0 < width) (hb : b < width) :
    wire wrap width pitch origin rec (wrap + u * width + b) =
      origin + u * pitch + (pitch - width) + b := by
  have hs : wrap + u * width + b - wrap = u * width + b := by omega
  have hd : (u * width + b) / width = u := by
    rw [Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt hb, Nat.add_zero]
  have hm : (u * width + b) % width = b := by
    simp [Nat.add_mod, Nat.mod_eq_of_lt hb]
  simp only [wire, ite_eq_right (show ¬ wrap + u * width + b < wrap by omega), hs, hd, hm]

theorem swap_below_wrap (trips wrap width pitch origin rec dim k : Nat)
    (h : Geometry trips wrap width pitch origin rec dim)
    (hk0 : wrap ≤ k) (hk : k < wrap + trips * width) :
    wire wrap width pitch origin rec k < rec := by
  have hu : (k - wrap) / width < trips :=
    (Nat.div_lt_iff_lt_mul h.width_pos).mpr (by omega)
  have hr := Nat.mod_lt (k - wrap) h.width_pos
  have hm := Nat.mul_le_mul_right pitch (Nat.succ_le_of_lt hu)
  rw [Nat.succ_mul] at hm
  have he := h.width_le_pitch
  have hb := h.trips_before_wrap
  simp only [wire, ite_eq_right (show ¬ k < wrap by omega)]
  omega

theorem wire_fit (trips wrap width pitch origin rec dim k : Nat)
    (h : Geometry trips wrap width pitch origin rec dim)
    (hk : k < wrap + trips * width) : wire wrap width pitch origin rec k < dim := by
  by_cases hw : k < wrap
  · rw [wire_of_wrap _ _ _ _ _ _ hw]
    have hf := h.wrap_fit
    omega
  · have hs := swap_below_wrap trips wrap width pitch origin rec dim k h (by omega) hk
    have hf := h.wrap_fit
    omega

theorem wire_injective_on (trips wrap width pitch origin rec dim i j : Nat)
    (h : Geometry trips wrap width pitch origin rec dim)
    (hi : i < wrap + trips * width) (hj : j < wrap + trips * width)
    (he : wire wrap width pitch origin rec i = wire wrap width pitch origin rec j) : i = j := by
  by_cases hwi : i < wrap <;> by_cases hwj : j < wrap
  · simpa only [wire_of_wrap _ _ _ _ _ _ hwi, wire_of_wrap _ _ _ _ _ _ hwj,
      Nat.add_left_cancel_iff] using! he
  · have hs := swap_below_wrap trips wrap width pitch origin rec dim j h (by omega) hj
    rw [wire_of_wrap _ _ _ _ _ _ hwi] at he
    omega
  · have hs := swap_below_wrap trips wrap width pitch origin rec dim i h (by omega) hi
    rw [wire_of_wrap _ _ _ _ _ _ hwj] at he
    omega
  · have hp : 0 < pitch := h.width_pos.trans_le h.width_le_pitch
    have hd (k : Nat) : ((k - wrap) / width * pitch + (k - wrap) % width) / pitch =
        (k - wrap) / width := by
      rw [Nat.mul_comm, Nat.mul_add_div hp,
        Nat.div_eq_of_lt ((Nat.mod_lt (k - wrap) h.width_pos).trans_le h.width_le_pitch),
        Nat.add_zero]
    simp only [wire, ite_eq_right hwi, ite_eq_right hwj] at he
    have he' : (i - wrap) / width * pitch + (i - wrap) % width =
        (j - wrap) / width * pitch + (j - wrap) % width := by omega
    have hq := congrArg (fun k ↦ k / pitch) he'
    dsimp only at hq
    rw [hd, hd] at hq
    have hr : (i - wrap) % width = (j - wrap) % width := by rw [hq] at he'; omega
    have hd_i := Nat.div_add_mod' (i - wrap) width
    have hd_j := Nat.div_add_mod' (j - wrap) width
    rw [hq, hr] at hd_i
    omega

theorem wires_nodup (trips wrap width pitch origin rec dim : Nat)
    (h : Geometry trips wrap width pitch origin rec dim) :
    ((List.range (wrap + trips * width)).map (wire wrap width pitch origin rec)).Nodup := by
  apply List.Nodup.map_on _ List.nodup_range
  intro i hi j hj he
  exact wire_injective_on trips wrap width pitch origin rec dim i j h
    (List.mem_range.mp hi) (List.mem_range.mp hj) he

#verify_clean wire_of_wrap
#verify_clean wire_of_swap
#verify_clean swap_below_wrap
#verify_clean wire_fit
#verify_clean wire_injective_on
#verify_clean wires_nodup

end FormalRV.Audit.Gidney2025.Loop3SavedRecordLayout
