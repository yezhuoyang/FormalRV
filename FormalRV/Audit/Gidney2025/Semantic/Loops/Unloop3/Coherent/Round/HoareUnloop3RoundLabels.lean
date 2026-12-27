import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Round.HoareUnloop3RoundBands
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Round.HoareUnloop3RoundSign

/-!
# Round row's member labels

This module gives the round row's member labels `inLab` and `outLab`, as its parsed `assumes` and `ensures`
writers write them at a member `(z, dlog)`; the forward records' positions (inside `[top, cb)` or on the saved
band, pairwise distinct; `rec_inj`); that a member is a round `Member` (`inLab_member`); and that the round's
output label on a member is the `ensures` label (`updRes_eq`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025.HoareUnloop3Coherent

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.BasisRail
open HoareDlogTables (Tables)
open HoareUnloop3StepCells (bandWidth)
open HoareUnloop3StepLowering (flag)
open HoareUnloop3RoundLowering (ventBase)
open HoareLookupWriters (clearBand)
open HoareConstAddCoherent (writeBits_ite1 writeBits_ite3)
open ReadoutGraphSupport (Meets)

/-! ### The round's geometry -/

structure RdGeo (w : String → Nat) : Prop where
  hl : HLay w
  res_help2 : w "resBase" + 3 * (w "ell" + 2) ≤ w "helpBase"
  top_ok : w "top" + w "u2" * (2 * w "W3b" * bandWidth w) + CWFN w + HoareUnloop3RecordSource.fourthWidth w ≤ w "cb"
  band_rec : w "cb" + 2 * w "W3b" * bandWidth w ≤ w "recBase"
  dlog_ok : w "dlogBase" + 3 * (w "W3a" * w "w3") ≤ w "resBase"

/-- The forward round this reverse round undoes. -/
def uR (w : String → Nat) : Nat := w "W3a" - 3 - w "u2"

/-! ### Record positions -/

section rec
variable (w : String → Nat) (g : RdGeo w)
include g

theorem rec_saved (t : Nat) (ht : t < (w "W3a" - 2) * w "W3b") :
    recPosW w t = w "recBase" + t := by
  unfold recPosW recPosN; rw [ite_eq_left ht]

theorem mx_bound (t : Nat) (ht : t < recNN w) (h2 : (w "W3a" - 2) * w "W3b" ≤ t) :
    w "top" ≤ recPosW w t ∧ recPosW w t < w "cb" := by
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
  constructor <;> omega

theorem rec_bound (t : Nat) (ht : t < recNN w) :
    (w "recBase" ≤ recPosW w t ∧ recPosW w t < w "recBase" + (w "W3a" - 2) * w "W3b") ∨
      (w "top" ≤ recPosW w t ∧ recPosW w t < w "cb") := by
  by_cases h2 : t < (w "W3a" - 2) * w "W3b"
  · left; rw [rec_saved w g t h2]; omega
  · right; exact mx_bound w g t ht (by omega)

end rec

#verify_clean mx_bound
#verify_clean rec_bound

theorem mx_inj_aux (base ow E P qs qt rs rt : Nat) (hP : ow = P + E + 1) (h1 : rs < E + 1)
    (h2 : rt < E + 1) (he : base + qs * ow + P + rs = base + qt * ow + P + rt) :
    qs = qt ∧ rs = rt := by
  have hq : qs = qt := by
    rcases lt_trichotomy qs qt with h | h | h
    · have := Nat.mul_le_mul_right ow (show qs + 1 ≤ qt by omega)
      rw [Nat.add_mul, one_mul] at this
      omega
    · exact h
    · have := Nat.mul_le_mul_right ow (show qt + 1 ≤ qs by omega)
      rw [Nat.add_mul, one_mul] at this
      omega
  subst hq
  exact ⟨rfl, by omega⟩

section rec2
variable (w : String → Nat) (g : RdGeo w)
include g

theorem mx_repr (t : Nat) (h2 : (w "W3a" - 2) * w "W3b" ≤ t) :
    recPosW w t = cbFN w + lkN w + ((t - (w "W3a" - 2) * w "W3b") / (w "ell" + 1)) * owN w +
      w "W3b" * swN w + (t - (w "W3a" - 2) * w "W3b") % (w "ell" + 1) := by
  have hlk : 2 * w "w3" + 1 ≤ 2 ^ (2 * w "w3") := Nat.lt_two_pow_self
  unfold recPosW recPosN
  rw [ite_eq_right (by omega)]
  unfold lkN owN swN
  omega

/-- The forward record positions are pairwise distinct. -/
theorem rec_inj (s t : Nat) (hs : s < recNN w) (ht : t < recNN w)
    (he : recPosW w s = recPosW w t) : s = t := by
  have hh := g.hl.all
  have hbr := g.band_rec
  by_cases c1 : s < (w "W3a" - 2) * w "W3b" <;> by_cases c2 : t < (w "W3a" - 2) * w "W3b"
  · rw [rec_saved w g s c1, rec_saved w g t c2] at he; omega
  · have := mx_bound w g t ht (by omega); rw [rec_saved w g s c1] at he; omega
  · have := mx_bound w g s hs (by omega); rw [rec_saved w g t c2] at he; omega
  · rw [mx_repr w g s (by omega), mx_repr w g t (by omega)] at he
    have hs' := Nat.div_add_mod (s - (w "W3a" - 2) * w "W3b") (w "ell" + 1)
    have ht' := Nat.div_add_mod (t - (w "W3a" - 2) * w "W3b") (w "ell" + 1)
    obtain ⟨hq, hr⟩ := mx_inj_aux _ (owN w) (w "ell") (w "W3b" * swN w) _ _ _ _ rfl
      (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) he
    rw [hq, hr] at hs'
    omega

/-- The vent's record wires are the forward helper readouts of round `uR`. -/
theorem vent_pos (b : Nat) (hb : b < w "ell" + 1) :
    recPosW w ((w "W3a" - 2) * w "W3b" + uR w * (w "ell" + 1) + b) = ventBase w + b := by
  have hh := g.hl.all
  have htop := g.top_ok
  have hlk : 2 * w "w3" + 1 ≤ 2 ^ (2 * w "w3") := Nat.lt_two_pow_self
  rw [mx_repr w g _ (by omega)]
  rw [show (w "W3a" - 2) * w "W3b" + uR w * (w "ell" + 1) + b - (w "W3a" - 2) * w "W3b" =
    b + (w "ell" + 1) * uR w by ring_nf; omega]
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hb, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  unfold ventBase uR cbFN CWFN HoareUnloop3RecordSource.fourthWidth lkN owN swN at *
  omega

/-- HalfB's saved slots are the saved records of round `uR`. -/
theorem saved_pos (t : Nat) (ht : t < w "W3b") :
    recPosW w (uR w * w "W3b" + t) = slotB0 w + t := by
  have hh := g.hl.all
  have hm := Nat.mul_le_mul_right (w "W3b") (show uR w + 1 ≤ w "W3a" - 2 by unfold uR; omega)
  rw [Nat.add_mul, one_mul] at hm
  rw [rec_saved w g _ (by omega)]
  unfold slotB0 uR
  omega

end rec2

/-! ### The round's member labels -/

/-- The `assumes` label below the record band's writer. -/
noncomputable def inIn (T : Tables) (w : String → Nat) (z d : Nat) : Nat → Bool :=
  clearBand [slotA w] <| clearBand (strideWires (w "cb") 1 (2 * w "W3b" * bandWidth w)) <|
  clearBand [flag w] <| clearBand (strideWires (w "helpBase" + 2) 3 (w "ell" + 1)) <|
  clearBand (strideWires (w "helpBase" + 1) 3 (w "ell" + 1)) <|
  clearBand (strideWires (w "helpBase") 3 (w "ell" + 1)) <|
  clearBand (strideWires (w "ppBase") 1 (2 ^ (2 * w "w3"))) <|
  clearBand (strideWires (w "addrBase") 1 (2 * w "w3")) <|
  writeBits (strideWires (w "resBase" + 1) 3 (RWn w))
    (oldN T (w "w3") (w "i") d (w "W3a" - 2 - w "u2")) <|
  writeBits (strideWires (w "dlogBase" + 1) 3 (w "W3a" * w "w3")) d <|
  writeBits (strideWires 0 1 (w "dim")) z (fun _ ↦ false)

/-- The round's `assumes` label at member `(z, dlog)`. -/
noncomputable def inLab (T : Tables) (w : String → Nat) (z d : Nat) : Nat → Bool :=
  writeBits (recWires w) (w "rec") (inIn T w z d)

/-- The `ensures` label below the record band's writer. -/
noncomputable def outIn (T : Tables) (w : String → Nat) (z d : Nat) : Nat → Bool :=
  clearBand [slotA w] <| clearBand [flag w] <|
  clearBand (strideWires (w "helpBase" + 2) 3 (w "ell" + 1)) <|
  clearBand (strideWires (w "helpBase" + 1) 3 (w "ell" + 1)) <|
  clearBand (strideWires (w "helpBase") 3 (w "ell" + 1)) <|
  clearBand (strideWires (w "ppBase") 1 (2 ^ (2 * w "w3"))) <|
  clearBand (strideWires (w "addrBase") 1 (2 * w "w3")) <|
  writeBits (strideWires (w "resBase" + 1) 3 (RWn w))
    (oldN T (w "w3") (w "i") d (w "W3a" - 3 - w "u2")) <|
  writeBits (strideWires (w "dlogBase" + 1) 3 (w "W3a" * w "w3")) d <|
  writeBits (strideWires (w "cb" + 2 * w "W3b" * bandWidth w) 1
    (w "dim" - (w "cb" + 2 * w "W3b" * bandWidth w)))
    (z >>> (w "cb" + 2 * w "W3b" * bandWidth w)) <|
  writeBits (strideWires 0 1 (w "cb")) z (fun _ ↦ false)

/-- The round's `ensures` label at member `(z, dlog)`. -/
noncomputable def outLab (T : Tables) (w : String → Nat) (z d : Nat) : Nat → Bool :=
  writeBits (recWires w) (w "rec") (outIn T w z d)

theorem inIn_ite (T : Tables) (w : String → Nat) (z d q : Nat) :
    inIn T w z d q =
      if q = slotA w then false
      else if w "cb" ≤ q ∧ q < w "cb" + 2 * w "W3b" * bandWidth w then false
      else if q = flag w then false
      else if w "helpBase" + 2 ≤ q ∧ q < w "helpBase" + 2 + 3 * (w "ell" + 1) ∧
          (q - (w "helpBase" + 2)) % 3 = 0 then false
      else if w "helpBase" + 1 ≤ q ∧ q < w "helpBase" + 1 + 3 * (w "ell" + 1) ∧
          (q - (w "helpBase" + 1)) % 3 = 0 then false
      else if w "helpBase" ≤ q ∧ q < w "helpBase" + 3 * (w "ell" + 1) ∧
          (q - w "helpBase") % 3 = 0 then false
      else if w "ppBase" ≤ q ∧ q < w "ppBase" + 2 ^ (2 * w "w3") then false
      else if w "addrBase" ≤ q ∧ q < w "addrBase" + 2 * w "w3" then false
      else if w "resBase" + 1 ≤ q ∧ q < w "resBase" + 1 + 3 * RWn w ∧
          (q - (w "resBase" + 1)) % 3 = 0 then
        (oldN T (w "w3") (w "i") d (w "W3a" - 2 - w "u2")).testBit ((q - (w "resBase" + 1)) / 3)
      else if w "dlogBase" + 1 ≤ q ∧ q < w "dlogBase" + 1 + 3 * (w "W3a" * w "w3") ∧
          (q - (w "dlogBase" + 1)) % 3 = 0 then d.testBit ((q - (w "dlogBase" + 1)) / 3)
      else if 0 ≤ q ∧ q < 0 + w "dim" then z.testBit (q - 0) else false := by
  simp only [inIn, clearBand_one_ite, clearBand_ite1, clearBand_ite3, writeBits_ite1,
    writeBits_ite3]

theorem outIn_ite (T : Tables) (w : String → Nat) (z d q : Nat) :
    outIn T w z d q =
      if q = slotA w then false
      else if q = flag w then false
      else if w "helpBase" + 2 ≤ q ∧ q < w "helpBase" + 2 + 3 * (w "ell" + 1) ∧
          (q - (w "helpBase" + 2)) % 3 = 0 then false
      else if w "helpBase" + 1 ≤ q ∧ q < w "helpBase" + 1 + 3 * (w "ell" + 1) ∧
          (q - (w "helpBase" + 1)) % 3 = 0 then false
      else if w "helpBase" ≤ q ∧ q < w "helpBase" + 3 * (w "ell" + 1) ∧
          (q - w "helpBase") % 3 = 0 then false
      else if w "ppBase" ≤ q ∧ q < w "ppBase" + 2 ^ (2 * w "w3") then false
      else if w "addrBase" ≤ q ∧ q < w "addrBase" + 2 * w "w3" then false
      else if w "resBase" + 1 ≤ q ∧ q < w "resBase" + 1 + 3 * RWn w ∧
          (q - (w "resBase" + 1)) % 3 = 0 then
        (oldN T (w "w3") (w "i") d (w "W3a" - 3 - w "u2")).testBit ((q - (w "resBase" + 1)) / 3)
      else if w "dlogBase" + 1 ≤ q ∧ q < w "dlogBase" + 1 + 3 * (w "W3a" * w "w3") ∧
          (q - (w "dlogBase" + 1)) % 3 = 0 then d.testBit ((q - (w "dlogBase" + 1)) / 3)
      else if w "cb" + 2 * w "W3b" * bandWidth w ≤ q ∧ q < w "cb" + 2 * w "W3b" * bandWidth w +
          (w "dim" - (w "cb" + 2 * w "W3b" * bandWidth w)) then
        (z >>> (w "cb" + 2 * w "W3b" * bandWidth w)).testBit
          (q - (w "cb" + 2 * w "W3b" * bandWidth w))
      else if 0 ≤ q ∧ q < 0 + w "cb" then z.testBit (q - 0) else false := by
  simp only [outIn, clearBand_one_ite, clearBand_ite1, clearBand_ite3, writeBits_ite1,
    writeBits_ite3]

#verify_clean rec_inj
#verify_clean vent_pos
#verify_clean saved_pos
#verify_clean inIn_ite
#verify_clean outIn_ite

/-- The forward round on `l3Old(u)` at window `u+2` is `l3Old(u+1)`. -/
theorem new_eq (T : Tables) (w : String → Nat) (u d : Nat) (hj : jR w = u + 2)
    (hp : 0 < T.pr (w "i")) (hcap : T.pr (w "i") ≤ 2 ^ (w "W3b" * w "w3")) :
    newN T w (d / 2 ^ ((u + 2) * w "w3") % 2 ^ w "w3") (oldN T (w "w3") (w "i") d u) =
      oldN T (w "w3") (w "i") d (u + 1) := by
  have ho : oldN T (w "w3") (w "i") d u < T.pr (w "i") := Nat.mod_lt _ hp
  unfold newN
  rw [fsum_closed _ _ _ _ _ hp, hj,
    Nat.mod_eq_of_lt (show oldN T (w "w3") (w "i") d u < 2 ^ (w "W3b" * w "w3") by omega)]
  unfold cN oldN
  rw [← Nat.mul_mod, ← pow_add, ← HoareLoop3Values.window_succ,
    show u + 1 + 2 = (u + 2) + 1 by omega]

theorem testBit_window (r a n t : Nat) (ht : t < n) :
    (r / 2 ^ a % 2 ^ n).testBit t = r.testBit (a + t) := by
  rw [Nat.testBit_mod_two_pow, decide_eq_true ht, Bool.true_and, ← Nat.shiftRight_eq_div_pow,
    Nat.testBit_shiftRight]

section member
variable (T : Tables) (w : String → Nat) (g : RdGeo w) (z d : Nat)
include g

theorem off_rec (q : Nat)
    (h : q < w "top" ∨ (w "cb" ≤ q ∧ q < w "recBase") ∨
      w "recBase" + (w "W3a" - 2) * w "W3b" ≤ q) :
    ∀ t, t < recNN w → recPosW w t ≠ q := by
  intro t ht he
  have := rec_bound w g t ht
  have hbr := g.band_rec
  have htop := g.top_ok
  rw [he] at this
  omega

theorem inLab_off (q : Nat) (hq : ∀ t, t < recNN w → recPosW w t ≠ q) :
    inLab T w z d q = inIn T w z d q := writeBits_map_off _ _ _ _ _ hq

theorem outLab_off (q : Nat) (hq : ∀ t, t < recNN w → recPosW w t ≠ q) :
    outLab T w z d q = outIn T w z d q := writeBits_map_off _ _ _ _ _ hq

theorem lab_rec (f : Nat → Bool) (t : Nat) (ht : t < recNN w) :
    writeBits (recWires w) (w "rec") f (recPosW w t) = (w "rec").testBit t :=
  writeBits_map_at _ _ _ (fun s t hs ht he ↦ rec_inj w g s t hs ht he) f t ht

/-- A member of the round's `assumes` is a round `Member`. -/
theorem inLab_member (hp : 0 < T.pr (w "i")) (hcap : T.pr (w "i") ≤ 2 ^ (w "W3b" * w "w3")) :
    Member T w (w "rec" / 2 ^ (uR w * w "W3b") % 2 ^ w "W3b")
      (w "rec" / 2 ^ ((w "W3a" - 2) * w "W3b" + uR w * (w "ell" + 1)) % 2 ^ (w "ell" + 1))
      (inLab T w z d) (d / 2 ^ ((w "W3a" - 1 - w "u2") * w "w3") % 2 ^ w "w3")
      (oldN T (w "w3") (w "i") d (uR w)) := by
  have hh := g.hl.all
  have hrh := g.res_help2
  have htop := g.top_ok
  have hbr := g.band_rec
  have hdo := g.dlog_ok
  have hRW := RWn_ge w
  have hRc := RWn_cases w
  have hj : jR w = uR w + 2 := by unfold jR uR; omega
  have hpw : (w "W3a" - 1 - w "u2" + 1) * w "w3" ≤ w "W3a" * w "w3" :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, one_mul] at hpw
  have hRWb : w "resBase" + 3 * RWn w ≤ w "helpBase" := by rcases hRc with h | h <;> omega
  have low (q : Nat) (hq : q < w "top") : inLab T w z d q = inIn T w z d q :=
    inLab_off T w g z d q (off_rec w g q (Or.inl hq))
  refine ⟨(meetsA_iff w _).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    (meetsB_iff (vbOf w (w "rec" / 2 ^ (uR w * w "W3b") % 2 ^ w "W3b")) _).mpr
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, (meets_wc _ _ _ _).mpr ?_, Nat.mod_lt _ (Nat.two_pow_pos _),
    Nat.mod_lt _ hp, ?_, ?_⟩
  -- HalfA's clear cells
  · rw [inLab_off T w g z d _ (off_rec w g _ (Or.inr (Or.inr (by unfold slotA; omega)))),
      inIn_ite, ite_eq_left rfl]
  · rw [low _ (by omega), inIn_ite]
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false,
      ite_self]
  · intro i hi; rw [low _ (by omega), inIn_ite]
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false, ite_self]
  · intro i hi; rw [low _ (by omega), inIn_ite]
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false, ite_self]
  · intro i hi; rw [low _ (by omega), inIn_ite]
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false, ite_self]
  · intro t ht; rw [low _ (by omega), inIn_ite]
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false, ite_self]
  · intro t ht; rw [low _ (by omega), inIn_ite]
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false, ite_self]
  · intro t ht
    have hle : t < 2 * w "W3b" * bandWidth w := by
      have : w "W3b" * bandWidth w ≤ 2 * w "W3b" * bandWidth w := by
        rw [Nat.mul_assoc]; omega
      omega
    rw [inLab_off T w g z d _ (off_rec w g _ (Or.inr (Or.inl (by omega)))), inIn_ite]
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false,
      ite_self]
  -- HalfB's cells
  · obtain ⟨-, -, -, -, -, -, -, e8, -, -, -, e12, -, -⟩ :=
      vb_eqs w (w "rec" / 2 ^ (uR w * w "W3b") % 2 ^ w "W3b")
    intro t ht
    rw [e8] at ht
    rw [e12, vb_ms, ← saved_pos w g t ht, inLab, lab_rec w g _ _ (by
      unfold recNN uR
      have := Nat.mul_le_mul_right (w "W3b") (show uR w + 1 ≤ w "W3a" - 2 by unfold uR; omega)
      rw [Nat.add_mul, one_mul] at this
      have : (w "W3a" - 2) * w "W3b" ≤ (w "W3a" - 2) * (w "W3b" + w "ell" + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      unfold uR at *; omega), testBit_window _ _ _ _ ht]
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, e11, -, -, -⟩ :=
      vb_eqs w (w "rec" / 2 ^ (uR w * w "W3b") % 2 ^ w "W3b")
    rw [e11, low _ (by omega), inIn_ite]
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false, ite_self]
  · obtain ⟨e1, -, -, -, -, e6, -⟩ := vb_eqs w (w "rec" / 2 ^ (uR w * w "W3b") % 2 ^ w "W3b")
    intro i hi; rw [e6] at hi; rw [e1, low _ (by omega), inIn_ite]
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false,
      ite_self]
  · obtain ⟨e1, -, -, -, -, e6, -⟩ := vb_eqs w (w "rec" / 2 ^ (uR w * w "W3b") % 2 ^ w "W3b")
    intro i hi; rw [e6] at hi; rw [e1, low _ (by omega), inIn_ite]
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false,
      ite_self]
  · obtain ⟨-, -, e3, -, e5, -⟩ := vb_eqs w (w "rec" / 2 ^ (uR w * w "W3b") % 2 ^ w "W3b")
    intro t ht; rw [e5] at ht; rw [e3, low _ (by omega), inIn_ite]
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false,
      ite_self]
  · obtain ⟨-, -, -, e4, e5, -⟩ := vb_eqs w (w "rec" / 2 ^ (uR w * w "W3b") % 2 ^ w "W3b")
    intro t ht; rw [e5] at ht; rw [e4, low _ (by omega), inIn_ite]
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false,
      ite_self]
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, e13, e14⟩ :=
      vb_eqs w (w "rec" / 2 ^ (uR w * w "W3b") % 2 ^ w "W3b")
    have e8 := vb_ne w (w "rec" / 2 ^ (uR w * w "W3b") % 2 ^ w "W3b") "W3b" (by decide)
      (by decide)
    intro t ht
    rw [e8, e14] at ht
    rw [e13]
    have hle : w "W3b" * bandWidth w + t < 2 * w "W3b" * bandWidth w := by
      have : 2 * w "W3b" * bandWidth w = w "W3b" * bandWidth w + w "W3b" * bandWidth w := by
        ring
      omega
    rw [inLab_off T w g z d _ (off_rec w g _ (Or.inr (Or.inl (by omega)))), inIn_ite]
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false,
      ite_self]
  -- the vent's record word
  · intro b hb
    rw [← vent_pos w g b hb, inLab, lab_rec w g _ _ (by
      unfold recNN uR
      have := Nat.mul_le_mul_right (w "ell" + 1) (show uR w + 1 ≤ w "W3a" - 2 by unfold uR; omega)
      rw [Nat.add_mul, one_mul] at this
      have e : (w "W3a" - 2) * (w "W3b" + w "ell" + 1) =
          (w "W3a" - 2) * w "W3b" + (w "W3a" - 2) * (w "ell" + 1) := by ring
      unfold uR at *; omega), testBit_window _ _ _ _ hb]
  -- the window
  · intro t ht
    rw [low _ (by unfold dlogLo; omega), inIn_ite]
    simp (disch := (unfold dlogLo; omega)) only [ite_eq_left, ite_eq_right, ite_true, ite_false, ite_self]
    rw [testBit_window _ _ _ _ ht]
    congr 1; unfold dlogLo; omega
  -- the residue
  · intro t ht
    rw [low _ (by omega), inIn_ite]
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false,
      ite_self]
    have hx : w "W3a" - 1 - w "u2" = uR w + 2 := by unfold uR; omega
    rw [hx, new_eq T w (uR w) d hj hp hcap]
    have hu : uR w + 1 = w "W3a" - 2 - w "u2" := by unfold uR; omega
    rw [hu]
    congr 1; omega

/-- The round's output on a member is the member's `ensures` label. -/
theorem updRes_eq (q : Nat) (hq : q < w "dim") :
    updRes w (inLab T w z d) (oldN T (w "w3") (w "i") d (uR w)) q = outLab T w z d q := by
  have hh := g.hl.all
  have hrh := g.res_help2
  have htop := g.top_ok
  have hbr := g.band_rec
  have hdo := g.dlog_ok
  have hRc := RWn_cases w
  have hRWb : w "resBase" + 3 * RWn w ≤ w "helpBase" := by rcases hRc with h | h <;> omega
  unfold updRes isRes
  by_cases hr : w "resBase" + 1 ≤ q ∧ q < w "resBase" + 1 + 3 * RWn w ∧
      (q - (w "resBase" + 1)) % 3 = 0
  · rw [ite_eq_left hr, outLab_off T w g z d q (off_rec w g q (Or.inl (by omega))), outIn_ite]
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false, ite_self, uR]
  rw [ite_eq_right hr]
  by_cases hrec : ∃ t, t < recNN w ∧ recPosW w t = q
  · obtain ⟨t, ht, rfl⟩ := hrec
    rw [inLab, outLab, lab_rec w g _ _ ht, lab_rec w g _ _ ht]
  push Not at hrec
  rw [inLab_off T w g z d q hrec, outLab_off T w g z d q hrec, inIn_ite, outIn_ite]
  by_cases c1 : q = slotA w
  · rw [ite_eq_left c1, ite_eq_left c1]
  rw [ite_eq_right c1, ite_eq_right c1]
  by_cases cb : w "cb" ≤ q ∧ q < w "cb" + 2 * w "W3b" * bandWidth w
  · rw [ite_eq_left cb]
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false,
      ite_self]
  rw [ite_eq_right cb]
  by_cases c2 : q = flag w
  · rw [ite_eq_left c2, ite_eq_left c2]
  rw [ite_eq_right c2, ite_eq_right c2]
  by_cases c3 : w "helpBase" + 2 ≤ q ∧ q < w "helpBase" + 2 + 3 * (w "ell" + 1) ∧
      (q - (w "helpBase" + 2)) % 3 = 0
  · rw [ite_eq_left c3, ite_eq_left c3]
  rw [ite_eq_right c3, ite_eq_right c3]
  by_cases c4 : w "helpBase" + 1 ≤ q ∧ q < w "helpBase" + 1 + 3 * (w "ell" + 1) ∧
      (q - (w "helpBase" + 1)) % 3 = 0
  · rw [ite_eq_left c4, ite_eq_left c4]
  rw [ite_eq_right c4, ite_eq_right c4]
  by_cases c5 : w "helpBase" ≤ q ∧ q < w "helpBase" + 3 * (w "ell" + 1) ∧
      (q - w "helpBase") % 3 = 0
  · rw [ite_eq_left c5, ite_eq_left c5]
  rw [ite_eq_right c5, ite_eq_right c5]
  by_cases c6 : w "ppBase" ≤ q ∧ q < w "ppBase" + 2 ^ (2 * w "w3")
  · rw [ite_eq_left c6, ite_eq_left c6]
  rw [ite_eq_right c6, ite_eq_right c6]
  by_cases c7 : w "addrBase" ≤ q ∧ q < w "addrBase" + 2 * w "w3"
  · rw [ite_eq_left c7, ite_eq_left c7]
  rw [ite_eq_right c7, ite_eq_right c7, ite_eq_right hr, ite_eq_right hr]
  by_cases c9 : w "dlogBase" + 1 ≤ q ∧ q < w "dlogBase" + 1 + 3 * (w "W3a" * w "w3") ∧
      (q - (w "dlogBase" + 1)) % 3 = 0
  · rw [ite_eq_left c9, ite_eq_left c9]
  rw [ite_eq_right c9, ite_eq_right c9]
  by_cases chi : w "cb" + 2 * w "W3b" * bandWidth w ≤ q ∧
      q < w "cb" + 2 * w "W3b" * bandWidth w + (w "dim" - (w "cb" + 2 * w "W3b" * bandWidth w))
  · rw [ite_eq_left chi, ite_eq_left (by omega), Nat.testBit_shiftRight, Nat.sub_zero]
    congr 1; omega
  rw [ite_eq_right chi]
  by_cases clo : 0 ≤ q ∧ q < 0 + w "cb"
  · rw [ite_eq_left clo, ite_eq_left (by omega)]
  exfalso; omega

end member

#verify_clean new_eq
#verify_clean inLab_member
#verify_clean updRes_eq

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
