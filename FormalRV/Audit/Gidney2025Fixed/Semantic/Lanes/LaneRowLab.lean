import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneConcrete
import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneRow

/-!
# The prime loop's row labels as master labels

The lane prime loop's `assumes` and `ensures` writers write, at a member `(z, y, s)` of their
family, the label `labL`: the exponent word, the main dlog register's word on rail 1, the
accumulator word, clean lane registers, buffer, rest blocks and records, `z` elsewhere. Before the
loop it is the first trip's master label with every lane at a fresh register (`labL_in`); after it,
the tail's master label with the last lane's word (`labL_out`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FormalRV.Audit.Gidney2025Fixed.Lanes

open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.HoareLoop1Coherent
open FormalRV.Audit.Gidney2025.OnePrimeFramed (pW)
open HoareLoop1LookupContract (recordStride)

namespace Concrete

variable (u : String → Nat)

/-- the prime loop's row label: the exponent word `y`, the main dlog register's word `d` on rail 1,
the accumulator word `e` on rail 1 of its first `f + 1` cells, the lanes' extra registers, the
buffer, the rest blocks and both record bands clean, `z` elsewhere -/
def labL (z y d e : Nat) (q : Nat) : Bool :=
  if u "expBase" ≤ q ∧ q < u "expBase" + u "m" then y.testBit (q - u "expBase")
  else if u "dlogBase" ≤ q ∧ q < u "dlogBase" + 3 * (u "D" + 2) then
    (if (q - u "dlogBase") % 3 = 1 then d.testBit ((q - u "dlogBase") / 3) else false)
  else if u "dlogBase" + 3 * (u "D" + 2) ≤ q ∧ q < u "accBase" then false
  else if u "accBase" ≤ q ∧ q < u "accBase" + 3 * (u "f" + 2) then
    (if (q - u "accBase") % 3 = 1 ∧ (q - u "accBase") / 3 < u "f" + 1 then
      e.testBit ((q - u "accBase") / 3) else false)
  else if u "accBase" + 3 * (u "f" + 2) ≤ q ∧ q < u "top" then false
  else if u "cb" ≤ q ∧ q < u "cb" + u "P" * pW u then false
  else if u "recBase" ≤ q ∧ q < u "recTop" then false
  else z.testBit q

variable {u} (hu : LaneFacts u)
include hu

theorem Lp_pos : 0 < u "P" / u "K" := by
  have := hu.P_pos; have := hu.KP
  rcases Nat.eq_zero_or_pos (u "P" / u "K") with h | h
  · rw [h, Nat.mul_zero] at this; omega
  · exact h

omit hu in
/-- the spectator word of the lanes, wire by wire, in the values `u` -/
theorem lanes_spE (z e q : Nat) :
    (lanes u).spE z e q =
      if u "accBase" ≤ q ∧ q < u "accBase" + 3 * (u "f" + 2) then
        (if (q - u "accBase") % 3 = 1 ∧ (q - u "accBase") / 3 < u "f" + 1 then
          e.testBit ((q - u "accBase") / 3) else false)
      else if (u "dlogBase" ≤ q ∧ q < u "accBase") ∨
          (u "accBase" + 3 * (u "f" + 2) ≤ q ∧ q < u "top") ∨
          (u "cb" ≤ q ∧ q < u "cb" + u "P" * pW u) ∨
          (u "recBase" ≤ q ∧ q < u "recTop") then false
      else z.testBit q := rfl

omit hu in
/-- off the exponent, the row label with a clean main dlog register is the spectator word -/
theorem labL_spE (z y e q : Nat) (he : ¬ (u "expBase" ≤ q ∧ q < u "expBase" + u "m"))
    (hd : u "dlogBase" + 3 * (u "D" + 2) ≤ u "accBase") :
    labL u z y 0 e q = (lanes u).spE z e q := by
  rw [lanes_spE, labL, ite_eq_right he]
  by_cases h1 : u "dlogBase" ≤ q ∧ q < u "dlogBase" + 3 * (u "D" + 2)
  · rw [ite_eq_left h1, ite_eq_right (show ¬ (u "accBase" ≤ q ∧ q < u "accBase" + 3 * (u "f" + 2)) by omega), ite_eq_left (Or.inl ⟨h1.1, by omega⟩)]
    split_ifs <;> simp
  rw [ite_eq_right h1]
  by_cases h2 : u "dlogBase" + 3 * (u "D" + 2) ≤ q ∧ q < u "accBase"
  · rw [ite_eq_left h2, ite_eq_right (show ¬ (u "accBase" ≤ q ∧ q < u "accBase" + 3 * (u "f" + 2)) by omega), ite_eq_left (Or.inl ⟨by omega, h2.2⟩)]
  rw [ite_eq_right h2]
  by_cases h3 : u "accBase" ≤ q ∧ q < u "accBase" + 3 * (u "f" + 2)
  · rw [ite_eq_left h3, ite_eq_left h3]
  rw [ite_eq_right h3, ite_eq_right h3]
  by_cases h4 : u "accBase" + 3 * (u "f" + 2) ≤ q ∧ q < u "top"
  · rw [ite_eq_left h4, ite_eq_left (Or.inr (Or.inl h4))]
  rw [ite_eq_right h4]
  by_cases h5 : u "cb" ≤ q ∧ q < u "cb" + u "P" * pW u
  · rw [ite_eq_left h5, ite_eq_left (Or.inr (Or.inr (Or.inl h5)))]
  rw [ite_eq_right h5]
  by_cases h6 : u "recBase" ≤ q ∧ q < u "recTop"
  · rw [ite_eq_left h6, ite_eq_left (Or.inr (Or.inr (Or.inr h6)))]
  rw [ite_eq_right h6, ite_eq_right (show ¬ ((u "dlogBase" ≤ q ∧ q < u "accBase") ∨
    (u "accBase" + 3 * (u "f" + 2) ≤ q ∧ q < u "top") ∨
    (u "cb" ≤ q ∧ q < u "cb" + u "P" * pW u) ∨ (u "recBase" ≤ q ∧ q < u "recTop")) by omega)]

/-- the spectator word is clean on a wire some lane of trip `t` owns -/
theorem spE_owned (t : Nat) (ht : t < u "P" / u "K") (z e q k : Nat)
    (ho : ((trips u).trip (rest u) t).own q = some k) : (lanes u).spE z e q = false := by
  have RG := trip_rest hu t ht
  have := hu.exp_dlog; have := hu.dlog_acc; have := hu.acc_buf; have := hu.buf_res
  have := hu.blocks_top; have := hu.top_cb; have := hu.cb_rec
  obtain ⟨hk, -⟩ := ((trip_geo hu t ht).own_some q k).mp ho
  have hk : k < u "K" := hk
  have hdl := RG.dl_in k hk
  simp only [LaneTrips.trip_v, LaneTrips.trip_dl] at hdl
  have hat := RG.own_at q k ho
  simp only [LaneTrips.trip_v, LaneTrips.trip_dl] at hat
  simp only [trips, lanes] at hdl hat
  rw [lanes_spE,
    ite_eq_right (show ¬ (u "accBase" ≤ q ∧ q < u "accBase" + 3 * (u "f" + 2)) by omega)]
  rcases hat with h | h | h
  · rw [ite_eq_left (Or.inl ⟨by omega, by omega⟩)]
  · rw [ite_eq_left (Or.inr (Or.inl h))]
  · rw [ite_eq_left (Or.inr (Or.inr (Or.inl h)))]

omit hu in
/-- with every lane's register fresh, the master label is clean on every lane's wires -/
theorem mlab_fresh_owned (L : LaneSys) (LG : LaneGeo L) (tanf : Nat → Nat) (sp : Nat → Bool)
    (y q k : Nat) (ho : L.own q = some k) :
    L.mlab tanf sp (fun _ ↦ 0) y (fun _ ↦ 0) none q = false := by
  obtain ⟨hk, hr⟩ := (LG.own_some q k).mp ho
  by_cases hd : L.dl k ≤ q ∧ q < L.dl k + 3 * L.v "D"
  · rw [mlab_dlog L LG tanf sp _ y _ k q hk hd]
    split_ifs
    · show (0 : Nat).testBit _ = false; exact Nat.zero_testBit _
    · rfl
  · exact mlab_lane_clean L LG tanf sp _ y _ k q ho hd

/-- before the prime loop, the row label is the first trip's master label with every lane's
register fresh -/
theorem labL_in (tanf : Nat → Nat) (z y e : Nat) (q : Nat) :
    labL u z y 0 e q =
      ((trips u).trip (rest u) 0).mlab tanf ((lanes u).spE z e) (fun _ ↦ 0) y (fun _ ↦ 0) none q := by
  have hLp := Lp_pos hu
  have LG := trip_geo hu 0 hLp
  have := hu.dlog_acc; have := hu.dstride
  have hd : u "dlogBase" + 3 * (u "D" + 2) ≤ u "accBase" := by
    have := Nat.mul_le_mul_right (u "dlogStride") (show 1 ≤ u "K" from hu.K_pos); omega
  by_cases he : u "expBase" ≤ q ∧ q < u "expBase" + u "m"
  · rw [mlab_exp ((trips u).trip (rest u) 0) tanf _ _ y _ q he]
    unfold labL; rw [ite_eq_left he]; rfl
  rw [labL_spE z y e q he hd]
  cases ho : ((trips u).trip (rest u) 0).own q with
  | none => exact (mlab_none ((trips u).trip (rest u) 0) tanf _ _ y _ q he ho).symm
  | some k =>
    rw [mlab_fresh_owned _ LG tanf _ y q k ho]
    exact spE_owned hu 0 hLp z e q k ho

omit hu in
/-- off the main dlog register's `3D` wires, the row label does not read its dlog word -/
theorem labL_d (z y d e q : Nat) (hdD : d < 2 ^ u "D")
    (hq : ¬ (u "dlogBase" ≤ q ∧ q < u "dlogBase" + 3 * u "D")) :
    labL u z y d e q = labL u z y 0 e q := by
  unfold labL
  split_ifs with h1 h2 h3
  · rfl
  · rw [Nat.zero_testBit]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hdD (Nat.pow_le_pow_right (by norm_num) (by omega)))
  all_goals rfl

/-- the spectator word is clean on a wire a tail lane owns -/
theorem spE_owned_tail (z e q k : Nat) (ho : (trips u).tail.own q = some k) :
    (lanes u).spE z e q = false := by
  have LG := tail_geo hu
  have := hu.exp_dlog; have := hu.dlog_acc; have := hu.acc_buf; have := hu.buf_res
  have := hu.blocks_top; have := hu.top_cb; have := hu.cb_rec; have := hu.rb3_top
  have := hu.res_help; have := hu.help_addr; have := hu.addr_pp1; have := hu.pp_blk1
  have := hu.dstride
  have hp2 := Nat.two_pow_pos (u "w1")
  have hrb : u "recBase" + u "K" * (u "W1" * recordStride u) ≤ rb3 u := by unfold rb3; omega
  obtain ⟨hk, hr⟩ := (LG.own_some q k).mp ho
  have hk : k < u "K" := hk
  have hds := slot_succ_le k hk (u "dlogStride")
  have hrs := slot_succ_le k hk (u "restStride")
  have hb := Nat.mul_le_mul_right (u "W1" * recordStride u) (show k + 1 ≤ u "K" by omega)
  rw [Nat.succ_mul] at hb
  rw [tail_eq, LaneSys.withOwn_Reg] at hr
  unfold LaneSys.Reg at hr
  simp only [tailPre, lanes] at hr
  rw [lanes_spE, ite_eq_right (show ¬ (u "accBase" ≤ q ∧ q < u "accBase" + 3 * (u "f" + 2)) by
    rcases hr with h | h | h | h <;> omega)]
  rcases hr with h | h | h | h
  · rw [ite_eq_left (Or.inl ⟨by omega, by omega⟩)]
  · rw [ite_eq_left (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  · rw [ite_eq_left (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  · rw [ite_eq_left (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))]

/-- after the prime loop, the row label holding the last lane's dlog word is the tail's master
label: every lane's register clean but the last, the main register -/
theorem labL_out (tanf : Nat → Nat) (z y e : Nat) (x0 : Nat → Nat)
    (hx0 : ∀ k, k + 1 < u "K" → x0 k = 0) (hdD : x0 (u "K" - 1) < 2 ^ u "D") (q : Nat) :
    labL u z y (x0 (u "K" - 1)) e q =
      (trips u).tail.mlab tanf ((lanes u).spE z e) x0 y (fun _ ↦ 0) none q := by
  have LG := tail_geo hu
  have hK := hu.K_pos
  have := hu.dlog_acc; have := hu.dstride
  have hd : u "dlogBase" + 3 * (u "D" + 2) ≤ u "accBase" := by
    have := Nat.mul_le_mul_right (u "dlogStride") (show 1 ≤ u "K" from hu.K_pos); omega
  have hs0 : slot u (u "K" - 1) = 0 := by unfold slot; omega
  by_cases he : u "expBase" ≤ q ∧ q < u "expBase" + u "m"
  · rw [mlab_exp (trips u).tail tanf _ _ y _ q he]
    unfold labL; rw [ite_eq_left he]; rfl
  by_cases hq : u "dlogBase" ≤ q ∧ q < u "dlogBase" + 3 * u "D"
  · -- the main register: the last lane's dlog rails
    have hq' : (trips u).tail.dl (u "K" - 1) ≤ q ∧
        q < (trips u).tail.dl (u "K" - 1) + 3 * (trips u).tail.v "D" := by
      show u "dlogBase" + slot u (u "K" - 1) * u "dlogStride" ≤ q ∧
        q < u "dlogBase" + slot u (u "K" - 1) * u "dlogStride" + 3 * u "D"
      rw [hs0]; omega
    rw [mlab_dlog (trips u).tail LG tanf _ x0 y _ (u "K" - 1) q (by show _ < u "K"; omega) hq']
    unfold labL
    rw [ite_eq_right he, ite_eq_left ⟨hq.1, by omega⟩]
    show _ = (if (q - (u "dlogBase" + slot u (u "K" - 1) * u "dlogStride")) % 3 = 1 then
      (x0 (u "K" - 1)).testBit ((q - (u "dlogBase" + slot u (u "K" - 1) * u "dlogStride")) / 3)
      else false)
    rw [hs0, Nat.zero_mul, Nat.add_zero]
  rw [labL_d z y _ e q hdD hq, labL_spE z y e q he hd]
  cases ho : (trips u).tail.own q with
  | none => exact (mlab_none (trips u).tail tanf _ _ y _ q he ho).symm
  | some k =>
    rw [spE_owned_tail hu z e q k ho]
    obtain ⟨hk, -⟩ := (LG.own_some q k).mp ho
    have hk : k < u "K" := hk
    by_cases hdk : (trips u).tail.dl k ≤ q ∧ q < (trips u).tail.dl k + 3 * (trips u).tail.v "D"
    · rw [mlab_dlog (trips u).tail LG tanf _ x0 y _ k q hk hdk]
      have hk1 : k + 1 < u "K" := by
        by_contra hk1
        have : k = u "K" - 1 := by omega
        subst this
        exact hq (by
          change u "dlogBase" + slot u (u "K" - 1) * u "dlogStride" ≤ q ∧
            q < u "dlogBase" + slot u (u "K" - 1) * u "dlogStride" + 3 * u "D" at hdk
          rw [hs0] at hdk; omega)
      split_ifs
      · show false = (dl _ tanf 0 (x0 k) y).testBit _
        show false = (x0 k).testBit _
        rw [hx0 k hk1, Nat.zero_testBit]
      · rfl
    · exact (mlab_lane_clean (trips u).tail LG tanf _ x0 y _ k q ho hdk).symm

end Concrete

#verify_clean Concrete.labL_in
#verify_clean Concrete.labL_out

end FormalRV.Audit.Gidney2025Fixed.Lanes
