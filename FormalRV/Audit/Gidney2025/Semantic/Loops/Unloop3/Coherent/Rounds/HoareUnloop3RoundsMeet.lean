import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Rounds.HoareUnloop3RoundsLabels

/-!
# Where the rounds' labels meet each trip's round labels

This module shows where the rounds' labels meet each trip's round labels. The forward records sit below the
rounds' base or on the saved band (`rec_where`); after `u` trips the running label (the `assumes` label with
residue `l3Old(W3a-2-u)`) is trip `u`'s round `assumes` label at `z` with the rounds' region cleared
(`meet_in`, with `zClr` the cleared word); after the last trip it is the rounds' `ensures` label (`meet_out`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025.HoareUnloop3Coherent

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.BasisRail
open HoareDlogTables (Tables)
open HoareUnloop3StepCells (bandWidth)
open HoareUnloop3StepLowering (flag)
open HoareLookupWriters (clearBand)
open HoareUnloop3RoundsLowering (trip)
open HoareUnloop3RoundsCells (withU2)

/-- A forward record never sits at or above the round's own base. -/
theorem mx_below (w : String → Nat) (g : RdGeo w) (t : Nat) (ht : t < recNN w)
    (h2 : (w "W3a" - 2) * w "W3b" ≤ t) :
    recPosW w t + w "u2" * (2 * w "W3b" * bandWidth w) < w "cb" := by
  have hh := g.hl.all
  have htop := g.top_ok
  have hlk : 2 * w "w3" + 1 ≤ 2 ^ (2 * w "w3") := Nat.lt_two_pow_self
  have hsN : (w "W3a" - 2) * (w "W3b" + w "ell" + 1) =
      (w "W3a" - 2) * w "W3b" + (w "W3a" - 2) * (w "ell" + 1) := by ring
  unfold recNN at ht
  unfold recPosW recPosN
  rw [ite_eq_right (by omega)]
  generalize hs : t - (w "W3a" - 2) * w "W3b" = s
  have hsl : s < (w "ell" + 1) * (w "W3a" - 2) := by
    rw [Nat.mul_comm]; omega
  have hq : s / (w "ell" + 1) < w "W3a" - 2 :=
    (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm]; exact hsl)
  have hr : s % (w "ell" + 1) < w "ell" + 1 := Nat.mod_lt _ (by omega)
  have hmul : s / (w "ell" + 1) * owN w ≤ (w "W3a" - 3) * owN w :=
    Nat.mul_le_mul_right _ (by omega)
  have hsplit : (w "W3a" - 2) * owN w = (w "W3a" - 3) * owN w + owN w := by
    rw [show w "W3a" - 2 = (w "W3a" - 3) + 1 by omega, Nat.add_mul, one_mul]
  unfold cbFN CWFN HoareUnloop3RecordSource.fourthWidth lkN owN swN at *
  omega

#verify_clean mx_below

/-! ### The rounds' region cleared -/

/-- `z` with the rounds' record region cleared. -/
def zClr (v : String → Nat) (z : Nat) : Nat :=
  natOf (v "dim") (fun q ↦ if v "cb" ≤ q ∧ q < v "cb" + allW v then false else z.testBit q)

theorem zClr_testBit (v : String → Nat) (z q : Nat) (hq : q < v "dim") :
    (zClr v z).testBit q = if v "cb" ≤ q ∧ q < v "cb" + allW v then false else z.testBit q :=
  natOf_testBit _ _ _ hq

theorem zClr_lt (v : String → Nat) (z : Nat) : zClr v z < 2 ^ v "dim" := natOf_lt _ _

/-! ### Trip geometry in the rounds' values -/

section geo
variable (v : String → Nat) (u : Nat) (g : RdGeo (trip v u))
include g

/-- Every geometry fact of trip `u`, in the rounds' values. -/
theorem trip_all :
    2 ≤ v "ell" ∧ 0 < v "w3" ∧ 0 < v "W3b" ∧ 2 ≤ v "W3a" - 1 - u ∧
    v "dlogBase" + 3 * ((v "W3a" - 1 - u) * v "w3") + 1 + 3 * v "w3" ≤ v "resBase" + 1 ∧
    v "resBase" + 3 * (v "W3b" * v "w3") ≤ v "helpBase" ∧
    v "helpBase" + 3 * (v "ell" + 2) ≤ v "addrBase" ∧
    v "addrBase" + 2 * v "w3" ≤ v "ppBase" ∧ v "ppBase" + 2 ^ (2 * v "w3") ≤ v "top" ∧
    v "top" ≤ v "cb" ∧
    v "cb" + u * (2 * v "W3b" * bandWidth v) + v "W3b" * bandWidth v ≤ slotA v ∧
    slotA v < v "recTop" ∧ v "recTop" ≤ v "dim" ∧ 2 * v "w3" < 2 ^ (2 * v "w3") ∧
    flag v = v "helpBase" + 3 * (v "ell" + 1) + 2 ∧
    slotA v = v "recBase" + (v "W3a" - 2) * v "W3b" ∧
    v "resBase" + 3 * (v "ell" + 2) ≤ v "helpBase" ∧
    v "top" + u * (2 * v "W3b" * bandWidth v) + CWFN v + HoareUnloop3RecordSource.fourthWidth v ≤
      v "cb" + u * (2 * v "W3b" * bandWidth v) ∧
    v "cb" + u * (2 * v "W3b" * bandWidth v) + 2 * v "W3b" * bandWidth v ≤ v "recBase" ∧
    v "dlogBase" + 3 * (v "W3a" * v "w3") ≤ v "resBase" ∧
    v "resBase" + 3 * RWn v ≤ v "helpBase" := by
  obtain ⟨h1, h2, h3, -, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ :=
    g.hl.all
  have hrh := g.res_help2
  have htop := g.top_ok
  have hbr := g.band_rec
  have hdo := g.dlog_ok
  have hRc := RWn_cases (trip v u)
  rw [h18] at h6
  rw [h17] at h12
  refine ⟨h1, h2, h3, h5, h6, h7, h8, h9, h10, ?_, ?_, h13, h14, h15, h16, rfl, hrh, htop, hbr,
    hdo, ?_⟩
  · have ht' : v "top" + u * (2 * v "W3b" * bandWidth v) + CWFN v + HoareUnloop3RecordSource.fourthWidth v ≤
        v "cb" + u * (2 * v "W3b" * bandWidth v) := htop
    omega
  · exact h12
  · have : RWn v = v "W3b" * v "w3" ∨ RWn v = v "ell" + 1 := hRc
    have h7' : v "resBase" + 3 * (v "W3b" * v "w3") ≤ v "helpBase" := h7
    have hrh' : v "resBase" + 3 * (v "ell" + 2) ≤ v "helpBase" := hrh
    rcases this with h | h <;> rw [h] <;> omega

/-- The rounds' forward records: on the saved band, or between `top` and the rounds' base. -/
theorem rec_where (t : Nat) (ht : t < recNN v) :
    (v "recBase" ≤ recPosW (withU2 v 0) t ∧
        recPosW (withU2 v 0) t < v "recBase" + (v "W3a" - 2) * v "W3b") ∨
      (v "top" ≤ recPosW (withU2 v 0) t ∧ recPosW (withU2 v 0) t < v "cb") := by
  rw [← rt_recPosW v u]
  rcases rec_bound (trip v u) g t ht with h | h
  · left; exact h
  · right
    refine ⟨h.1, ?_⟩
    by_cases h2 : (v "W3a" - 2) * v "W3b" ≤ t
    · have := mx_below (trip v u) g t ht h2
      change recPosW (trip v u) t + u * (2 * v "W3b" * bandWidth v) <
        v "cb" + u * (2 * v "W3b" * bandWidth v) at this
      omega
    · exfalso
      have := rec_saved (trip v u) g t (by change t < (v "W3a" - 2) * v "W3b"; omega)
      have hbr := g.band_rec
      change v "cb" + u * (2 * v "W3b" * bandWidth v) + 2 * v "W3b" * bandWidth v ≤
        v "recBase" at hbr
      change recPosW (trip v u) t = v "recBase" + t at this
      have := h.2
      change recPosW (trip v u) t < v "cb" + u * (2 * v "W3b" * bandWidth v) at this
      omega

theorem rec_inj0 (s t : Nat) (hs : s < recNN v) (ht : t < recNN v)
    (he : recPosW (withU2 v 0) s = recPosW (withU2 v 0) t) : s = t := by
  rw [← rt_recPosW v u] at he
  exact rec_inj (trip v u) g s t hs ht he

theorem lab_rec0 (f : Nat → Bool) (t : Nat) (ht : t < recNN v) :
    writeBits (recWires (withU2 v 0)) (v "rec") f (recPosW (withU2 v 0) t) =
      (v "rec").testBit t := by
  unfold recWires
  have hn : recNN (withU2 v 0) = recNN v := rfl
  rw [hn]
  exact writeBits_map_at _ _ _ (fun s t hs ht he ↦ rec_inj0 v u g s t hs ht he) f t ht

theorem lab_off0 (f : Nat → Bool) (q : Nat) (hq : ∀ t, t < recNN v → recPosW (withU2 v 0) t ≠ q) :
    writeBits (recWires (withU2 v 0)) (v "rec") f q = f q := by
  unfold recWires
  have hn : recNN (withU2 v 0) = recNN v := rfl
  rw [hn]
  exact writeBits_map_off _ _ _ _ _ hq

end geo

#verify_clean trip_all
#verify_clean rec_where

/-! ### The labels meet -/

/-- Trip `u`'s round `assumes` label below its records, wire by wire, in the rounds' values. -/
theorem inIn_trip_ite (T : Tables) (v : String → Nat) (u z d q : Nat) :
    inIn T (trip v u) z d q =
      if q = slotA v then false
      else if v "cb" + u * (2 * v "W3b" * bandWidth v) ≤ q ∧
          q < v "cb" + u * (2 * v "W3b" * bandWidth v) + 2 * v "W3b" * bandWidth v then false
      else if q = flag v then false
      else if v "helpBase" + 2 ≤ q ∧ q < v "helpBase" + 2 + 3 * (v "ell" + 1) ∧
          (q - (v "helpBase" + 2)) % 3 = 0 then false
      else if v "helpBase" + 1 ≤ q ∧ q < v "helpBase" + 1 + 3 * (v "ell" + 1) ∧
          (q - (v "helpBase" + 1)) % 3 = 0 then false
      else if v "helpBase" ≤ q ∧ q < v "helpBase" + 3 * (v "ell" + 1) ∧
          (q - v "helpBase") % 3 = 0 then false
      else if v "ppBase" ≤ q ∧ q < v "ppBase" + 2 ^ (2 * v "w3") then false
      else if v "addrBase" ≤ q ∧ q < v "addrBase" + 2 * v "w3" then false
      else if v "resBase" + 1 ≤ q ∧ q < v "resBase" + 1 + 3 * RWn v ∧
          (q - (v "resBase" + 1)) % 3 = 0 then
        (oldN T (v "w3") (v "i") d (v "W3a" - 2 - u)).testBit ((q - (v "resBase" + 1)) / 3)
      else if v "dlogBase" + 1 ≤ q ∧ q < v "dlogBase" + 1 + 3 * (v "W3a" * v "w3") ∧
          (q - (v "dlogBase" + 1)) % 3 = 0 then d.testBit ((q - (v "dlogBase" + 1)) / 3)
      else if 0 ≤ q ∧ q < 0 + v "dim" then z.testBit (q - 0) else false :=
  inIn_ite T (trip v u) z d q

section meet
variable (T : Tables) (v : String → Nat) (u : Nat) (g : RdGeo (trip v u))
  (hun : u < v "W3a" - 2) (hreg : v "cb" + allW v ≤ v "recBase")
include g hun hreg

/-- After `u` trips the running label is trip `u`'s round `assumes` label at `z` with the
rounds' region cleared. -/
theorem meet_in (z d q : Nat) (hq : q < v "dim") :
    updRes v (rsIn T v z d) (oldN T (v "w3") (v "i") d (v "W3a" - 2 - u)) q =
      inLab T (trip v u) (zClr v z) d q := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
    a20, a21⟩ := trip_all v u g
  have hband : u * (2 * v "W3b" * bandWidth v) + 2 * v "W3b" * bandWidth v ≤ allW v := by
    unfold allW
    have := Nat.mul_le_mul_right (2 * v "W3b" * bandWidth v) (show u + 1 ≤ v "W3a" - 2 by omega)
    rw [Nat.add_mul, one_mul] at this; exact this
  have hRW := RWn_ge v
  unfold updRes isRes
  by_cases hrec : ∃ t, t < recNN v ∧ recPosW (withU2 v 0) t = q
  · obtain ⟨t, ht, rfl⟩ := hrec
    have hw := rec_where v u g t ht
    rw [ite_eq_right (by omega), rsIn, lab_rec0 v u g _ t ht]
    show _ = writeBits (recWires (trip v u)) (v "rec") (inIn T (trip v u) (zClr v z) d)
      (recPosW (withU2 v 0) t)
    rw [rt_recWires, lab_rec0 v u g _ t ht]
  push Not at hrec
  rw [rsIn, lab_off0 v u g _ q hrec]
  show _ = writeBits (recWires (trip v u)) (v "rec") (inIn T (trip v u) (zClr v z) d) q
  rw [rt_recWires, lab_off0 v u g _ q hrec, inIn_trip_ite, rsInIn_ite, Nat.sub_zero,
    zClr_testBit v z q hq]
  by_cases hr : v "resBase" + 1 ≤ q ∧ q < v "resBase" + 1 + 3 * RWn v ∧
      (q - (v "resBase" + 1)) % 3 = 0
  · rw [ite_eq_left hr]
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false, ite_self]
  rw [ite_eq_right hr]
  by_cases c1 : q = slotA v
  · rw [ite_eq_left c1, ite_eq_left c1]
  rw [ite_eq_right c1, ite_eq_right c1]
  by_cases creg : v "cb" ≤ q ∧ q < v "cb" + allW v
  · rw [ite_eq_left creg]
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false, ite_self]
  rw [ite_eq_right creg, ite_eq_right (show ¬ (v "cb" + u * (2 * v "W3b" * bandWidth v) ≤ q ∧
    q < v "cb" + u * (2 * v "W3b" * bandWidth v) + 2 * v "W3b" * bandWidth v) by omega)]
  simp only [ite_eq_right hr, ite_eq_right creg]

/-- After the last trip the running label is the rounds' `ensures` label. -/
theorem meet_out (z d q : Nat) (hq : q < v "dim") :
    updRes v (rsIn T v z d) (oldN T (v "w3") (v "i") d 0) q = rsOut T v z d q := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
    a20, a21⟩ := trip_all v u g
  have hRW := RWn_ge v
  unfold updRes isRes
  by_cases hrec : ∃ t, t < recNN v ∧ recPosW (withU2 v 0) t = q
  · obtain ⟨t, ht, rfl⟩ := hrec
    have hw := rec_where v u g t ht
    rw [ite_eq_right (by omega), rsIn, rsOut, lab_rec0 v u g _ t ht, lab_rec0 v u g _ t ht]
  push Not at hrec
  rw [rsIn, rsOut, lab_off0 v u g _ q hrec, lab_off0 v u g _ q hrec, rsInIn_ite, rsOutIn_ite]
  by_cases hr : v "resBase" + 1 ≤ q ∧ q < v "resBase" + 1 + 3 * RWn v ∧
      (q - (v "resBase" + 1)) % 3 = 0
  · rw [ite_eq_left hr]
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false, ite_self]
  rw [ite_eq_right hr]
  by_cases c1 : q = slotA v
  · rw [ite_eq_left c1, ite_eq_left c1]
  rw [ite_eq_right c1, ite_eq_right c1]
  by_cases creg : v "cb" ≤ q ∧ q < v "cb" + allW v
  · rw [ite_eq_left creg]
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false, ite_self]
  rw [ite_eq_right creg]
  have e : (if v "cb" + allW v ≤ q ∧ q < v "cb" + allW v + (v "dim" - (v "cb" + allW v)) then
      (z >>> (v "cb" + allW v)).testBit (q - (v "cb" + allW v))
      else if 0 ≤ q ∧ q < 0 + v "cb" then z.testBit (q - 0) else false) =
      (if 0 ≤ q ∧ q < 0 + v "dim" then z.testBit (q - 0) else false) := by
    by_cases hi : v "cb" + allW v ≤ q
    · rw [ite_eq_left ⟨hi, by omega⟩, ite_eq_left ⟨Nat.zero_le _, by omega⟩, Nat.testBit_shiftRight]
      congr 1; omega
    · rw [ite_eq_right (by omega), ite_eq_left ⟨Nat.zero_le _, by omega⟩, ite_eq_left ⟨Nat.zero_le _, by omega⟩]
  rw [e]
  simp only [ite_eq_right hr]

/-- The running label before the first trip is the `assumes` label. -/
theorem meet_base (z d q : Nat) (hq : q < v "dim") :
    updRes v (rsIn T v z d) (oldN T (v "w3") (v "i") d (v "W3a" - 2)) q = rsIn T v z d q := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
    a20, a21⟩ := trip_all v u g
  have hRW := RWn_ge v
  unfold updRes isRes
  by_cases hr : v "resBase" + 1 ≤ q ∧ q < v "resBase" + 1 + 3 * RWn v ∧
      (q - (v "resBase" + 1)) % 3 = 0
  · rw [ite_eq_left hr]
    have hrec : ∀ t, t < recNN v → recPosW (withU2 v 0) t ≠ q := by
      intro t ht he
      have := rec_where v u g t ht
      rw [he] at this
      omega
    rw [rsIn, lab_off0 v u g _ q hrec, rsInIn_ite]
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false, ite_self]
  · rw [ite_eq_right hr]

end meet

#verify_clean meet_in
#verify_clean meet_out
#verify_clean meet_base

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
