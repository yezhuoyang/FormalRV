import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LanePrimes
import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneLayout

/-!
# The lane program's lanes, at a program valuation

The lane program places lane `k` at register slot `K - 1 - k`: its dlog register at
`dlogBase + (K-1-k)*dlogStride`, and its residue, helper, address and product bases each
`(K-1-k)*restStride` above the program's. Trip `t` reads lane `k`'s tables at the first-trip slot
`P + K + 1 + k` (`t = 0`) or at prime `k*Lp + t`'s serial slot, and writes that prime's loop-1
records at its place in the record band; the tail reads lane `k`'s tables at slot `P + 1 + k` and
writes its records in the tail band at `recBase`. Lane `k`'s rest records at trip `t` take slot
`t*K + k` of the rest band at `recBase + K*W1*L1W`, and the third loop's records the band at
`RB3 = recBase + K*W1*L1W + (P + Lp*(K-1))*PR`.

`LaneFacts` is the lane program's `requires` in naturals: Gidney2025's one-prime scalars and the
lanes' layout. From it every lane's rest valuation meets Gidney2025's one-prime facts
(`vr_num`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FormalRV.Audit.Gidney2025Fixed.Lanes

open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.OnePrimeFramed
open HoareLoop1LookupContract (recordStride)

namespace Concrete

variable (u : String → Nat)

/-- the lane count and the trip count -/
def K : Nat := u "K"
def Lp : Nat := u "P" / u "K"

/-- lane `k`'s register slot -/
def slot (k : Nat) : Nat := u "K" - 1 - k

/-- the third loop's record band -/
def rb3 : Nat := u "recBase" + u "K" * (u "W1" * recordStride u) +
  (u "P" + u "P" / u "K" * (u "K" - 1)) * pW u

/-- the lanes on the shared registers (the trip's tables and records unset) -/
def lanes : LaneSys where
  v := u
  K := u "K"
  dl := fun k ↦ u "dlogBase" + slot u k * u "dlogStride"
  ad := fun k ↦ u "addrBase" + slot u k * u "restStride"
  pp := fun k ↦ u "ppBase" + slot u k * u "restStride"
  tO := fun _ ↦ 0
  rc := fun _ ↦ 0
  own := fun _ ↦ none

/-- the lanes' rest layout -/
def rest : RestLay where
  re := fun k ↦ u "resBase" + slot u k * u "restStride"
  hb := fun k ↦ u "helpBase" + slot u k * u "restStride"
  Lp := u "P" / u "K"
  sl := fun k t ↦ u "recBase" + u "K" * (u "W1" * recordStride u) + (t * u "K" + k) * pW u
  rb3 := rb3 u

/-- the lane program's `requires`, in naturals -/
structure LaneFacts : Prop where
  P_pos : 0 < u "P"
  K_pos : 0 < u "K"
  KP : u "K" * (u "P" / u "K") = u "P"
  cl2 : 2 ≤ u "cl"
  clD : u "cl" ≤ u "D"
  D2 : 2 ≤ u "D"
  W3a2 : 2 ≤ u "W3a"
  w3cl : u "W3a" * u "w3" ≤ u "cl"
  w3D : u "W3a" * u "w3" ≤ u "D"
  W1pos : 0 < u "W1"
  w1two : 2 ≤ u "w1"
  mW1 : u "m" ≤ u "W1" * u "w1"
  W1m : u "W1" * u "w1" < u "m" + u "w1"
  off1 : u "offL1" = 0
  w4two : 2 ≤ u "w4"
  f1 : 1 ≤ u "f"
  ellW4 : u "ell" + 1 ≤ u "W4" * u "w4"
  ell2 : 2 ≤ u "ell"
  w3pos : 0 < u "w3"
  ellW3 : u "ell" ≤ u "W3b" * u "w3"
  trunc_f : u "trunc" ≤ 2 ^ u "f"
  mb_pos : 0 < u "maskBits"
  mb_f : u "maskBits" ≤ u "f" + 1
  mb_trunc : 2 ^ u "maskBits" ≤ u "trunc"
  exp_dlog : u "expBase" + u "m" ≤ u "dlogBase"
  dstride : 3 * (u "D" + 2) ≤ u "dlogStride"
  dlog_acc : u "dlogBase" + u "K" * u "dlogStride" ≤ u "accBase"
  acc_buf : u "accBase" + 3 * (u "f" + 2) ≤ u "bufBase"
  buf_res : u "bufBase" + u "w1" ≤ u "resBase"
  res_help : u "resBase" + 3 * (u "ell" + 2) ≤ u "helpBase"
  resW : u "resBase" + 3 * (u "W3b" * u "w3") ≤ u "helpBase"
  help_addr : u "helpBase" + 3 * (u "ell" + 2) ≤ u "addrBase"
  res_pad : u "resBase" + 3 * (u "W4" * u "w4") ≤ u "addrBase"
  addr_pp3 : u "addrBase" + 2 * u "w3" ≤ u "ppBase"
  addr_pp1 : u "addrBase" + u "w1" ≤ u "ppBase"
  addr_pp4 : u "addrBase" + u "w4" ≤ u "ppBase"
  pp_blk1 : u "ppBase" + 2 ^ u "w1" ≤ u "resBase" + u "restStride"
  pp_blk3 : u "ppBase" + 2 ^ (2 * u "w3") ≤ u "resBase" + u "restStride"
  pp_blk4 : u "ppBase" + 2 ^ u "w4" ≤ u "resBase" + u "restStride"
  blocks_top : u "resBase" + u "K" * u "restStride" ≤ u "top"
  top_cb : u "top" ≤ u "cb"
  cb_rec : u "cb" + u "P" * pW u ≤ u "recBase"
  rb3_top : rb3 u + u "P" * rs u ≤ u "recTop"
  recTop_dim : u "recTop" ≤ u "dim"

variable {u}

/-- a slot's block lies below the next slot's -/
theorem slot_succ_le (k : Nat) (hk : k < u "K") (x : Nat) :
    slot u k * x + x ≤ u "K" * x := by
  have := Nat.mul_le_mul_right x (show slot u k + 1 ≤ u "K" by unfold slot; omega)
  rw [Nat.succ_mul] at this; exact this

/-- a lower slot's block lies below a higher slot's -/
theorem slot_lt_le (k k' : Nat) (h : slot u k < slot u k') (x : Nat) :
    slot u k * x + x ≤ slot u k' * x := by
  have := Nat.mul_le_mul_right x (show slot u k + 1 ≤ slot u k' by omega)
  rw [Nat.succ_mul] at this; exact this

theorem slot_ne (k k' : Nat) (hk : k < u "K") (hk' : k' < u "K") (h : k ≠ k') :
    slot u k ≠ slot u k' := by unfold slot; omega

/-- lane `k`'s window at trip `t` ends before the third loop's band: `t*K + k` slots in, the
window's `P - i` bands end at most `Lp*(K-1)` bands past the rest band's `P` -/
theorem window_fits (k t : Nat) (hk : k < u "K") (ht : t < u "P" / u "K")
    (hKP : u "K" * (u "P" / u "K") = u "P") :
    t * u "K" + k + (u "P" - (k * (u "P" / u "K") + t)) ≤
      u "P" + u "P" / u "K" * (u "K" - 1) := by
  generalize hL : u "P" / u "K" = L at *
  obtain ⟨K', hK'⟩ : ∃ K', u "K" = K' + 1 := ⟨u "K" - 1, by omega⟩
  rw [hK'] at hKP hk ⊢
  have hi : k * L + t < u "P" := by
    have := Nat.mul_le_mul_right L (show k + 1 ≤ K' + 1 by omega)
    rw [Nat.succ_mul] at this; omega
  have h1 : t * K' ≤ L * K' := Nat.mul_le_mul_right _ ht.le
  have h2 : k ≤ k * L := Nat.le_mul_of_pos_right _ (by omega)
  have h3 : t * (K' + 1) = t * K' + t := Nat.mul_succ _ _
  have h4 : L * (K' + 1 - 1) = L * K' := by rw [Nat.add_sub_cancel]
  rw [h3, h4]
  omega

variable (hu : LaneFacts u)
include hu

/-- ★ every lane's rest valuation meets Gidney2025's one-prime facts -/
theorem vr_num (k t : Nat) (hk : k < u "K") (ht : t < u "P" / u "K") :
    OPNum ((lanes u).vr (rest u) k t) := by
  have := hu.K_pos; have := hu.KP; have := hu.cl2; have := hu.clD; have := hu.D2
  have := hu.exp_dlog; have := hu.dstride; have := hu.dlog_acc; have := hu.acc_buf
  have := hu.buf_res; have := hu.res_help; have := hu.resW; have := hu.help_addr
  have := hu.res_pad; have := hu.addr_pp3; have := hu.addr_pp1; have := hu.addr_pp4
  have := hu.pp_blk1; have := hu.pp_blk3; have := hu.pp_blk4; have := hu.blocks_top
  have := hu.top_cb; have := hu.cb_rec; have := hu.rb3_top; have := hu.recTop_dim
  have hds := slot_succ_le k hk (u "dlogStride")
  have hrs := slot_succ_le k hk (u "restStride")
  have hwin := window_fits k t hk ht hu.KP
  have hwin' : (t * u "K" + k) * pW u + (u "P" - (k * (u "P" / u "K") + t)) * pW u ≤
      (u "P" + u "P" / u "K" * (u "K" - 1)) * pW u := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hwin
  have hab : u "addrBase" + slot u k * u "restStride" ≤ u "top" := by
    have h1 := hu.addr_pp1; have h2 := hu.pp_blk1; have h3 := hu.blocks_top
    have h4 : 0 < 2 ^ u "w1" := Nat.two_pow_pos _
    omega
  have hi : k * (u "P" / u "K") + t + 1 ≤ u "P" := by
    have := Nat.mul_le_mul_right (u "P" / u "K") (show k + 1 ≤ u "K" by omega)
    rw [Nat.succ_mul] at this; omega
  have hrs1 := Nat.mul_le_mul_right (rs u) hi
  have hrs2 : (k * (u "P" / u "K") + t + 1) * rs u =
      (k * (u "P" / u "K") + t) * rs u + rs u := Nat.succ_mul _ _
  have hrb : u "recBase" ≤ rb3 u := by unfold rb3; omega
  have hrb3 : rb3 u = u "recBase" + u "K" * (u "W1" * recordStride u) +
      (u "P" + u "P" / u "K" * (u "K" - 1)) * pW u := rfl
  have hsl : u "recBase" ≤ u "recBase" + u "K" * (u "W1" * recordStride u) +
      (t * u "K" + k) * pW u := by omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  (try simp only [LaneSys.vr_dlog, LaneSys.vr_res, LaneSys.vr_help, LaneSys.vr_addr,
    LaneSys.vr_pp, LaneSys.vr_i, LaneSys.vr_cb, LaneSys.vr_recBase, LaneSys.vr_recTop,
    LaneSys.pW_vr, LaneSys.rs_vr, LaneSys.rb_vr]) <;>
  (try simp (disch := decide) only [LaneSys.vr_ne]) <;>
  (try simp only [lanes, rest]) <;>
  first
    | exact hu.W3a2 | exact hu.w3cl | exact hu.w3D | exact hu.W1pos | exact hu.w1two
    | exact hu.mW1 | exact hu.W1m | exact hu.off1 | exact hu.w4two | exact hu.f1
    | exact hu.ellW4 | exact hu.ell2 | exact hu.w3pos | exact hu.ellW3 | exact hu.trunc_f
    | omega

omit hu in
/-- trip `t`'s lanes before their owner map: the trip's tables and loop-1 record bands -/
def tripPre (u : String → Nat) (t : Nat) : LaneSys :=
  { lanes u with
    tO := fun k ↦ if t = 0 then (u "P" + u "K" + 1 + k) * u "primeStride" + u "offL1"
      else (k * (u "P" / u "K") + t) * u "primeStride" + u "offL1"
    rc := fun k ↦ u "cb" + (k * (u "P" / u "K") + t) * pW u }

omit hu in
/-- the tail's lanes before their owner map -/
def tailPre (u : String → Nat) : LaneSys :=
  { lanes u with
    tO := fun k ↦ (u "P" + 1 + k) * u "primeStride" + u "offL1"
    rc := fun k ↦ u "recBase" + k * (u "W1" * recordStride u) }

omit hu in
/-- the prime loop's lane systems -/
def trips (u : String → Nat) : LaneTrips where
  base := lanes u
  tO := fun t ↦ (tripPre u t).tO
  own := fun t ↦ (tripPre u t).withOwn.own
  tOt := (tailPre u).tO
  rct := (tailPre u).rc
  ownt := (tailPre u).withOwn.own

omit hu in
theorem trip_eq (t : Nat) : (trips u).trip (rest u) t = (tripPre u t).withOwn := rfl

omit hu in
theorem tail_eq : (trips u).tail = (tailPre u).withOwn := rfl

/-- two lanes' regions at one trip are apart -/
theorem trip_disj (t : Nat) (ht : t < u "P" / u "K") (k k' q : Nat) (hk : k < u "K")
    (hk' : k' < u "K") (hr : (tripPre u t).Reg k q) (hr' : (tripPre u t).Reg k' q) : k = k' := by
  by_contra hne
  have := hu.exp_dlog; have := hu.dstride; have := hu.dlog_acc; have := hu.acc_buf
  have := hu.buf_res; have := hu.res_help; have := hu.help_addr; have := hu.addr_pp1
  have := hu.pp_blk1; have := hu.blocks_top; have := hu.top_cb; have := hu.cb_rec
  have hs := slot_ne k k' hk hk' hne
  have hds := slot_succ_le k hk (u "dlogStride"); have hds' := slot_succ_le k' hk' (u "dlogStride")
  have hrs := slot_succ_le k hk (u "restStride"); have hrs' := slot_succ_le k' hk' (u "restStride")
  have hw : u "W1" * recordStride u ≤ pW u := by unfold pW; omega
  have hi : k * (u "P" / u "K") + t ≠ k' * (u "P" / u "K") + t := by
    intro h
    exact hne (Nat.eq_of_mul_eq_mul_right (m := u "P" / u "K") (by omega) (by omega))
  have hband := fun (i i' : Nat) (h : i < i') ↦ by
    have := Nat.mul_le_mul_right (pW u) (show i + 1 ≤ i' by omega)
    rw [Nat.succ_mul] at this; exact this
  have hd3 : 3 * u "D" ≤ u "dlogStride" := by omega
  have hwr : u "w1" ≤ u "restStride" := by
    have := Nat.two_pow_pos (u "w1"); omega
  have hra : u "resBase" ≤ u "addrBase" := by omega
  have hp2 := Nat.two_pow_pos (u "w1")
  unfold LaneSys.Reg at hr hr'
  simp only [tripPre, lanes] at hr hr'
  rcases Nat.lt_or_gt_of_ne hs with h | h
  · have e1 := slot_lt_le k k' h (u "dlogStride"); have e2 := slot_lt_le k k' h (u "restStride")
    rcases Nat.lt_or_gt_of_ne hi with h' | h'
    · have e3 := hband _ _ h'
      rcases hr with h1 | h1 | h1 | h1 <;> rcases hr' with h2 | h2 | h2 | h2 <;> omega
    · have e3 := hband _ _ h'
      rcases hr with h1 | h1 | h1 | h1 <;> rcases hr' with h2 | h2 | h2 | h2 <;> omega
  · have e1 := slot_lt_le k' k h (u "dlogStride"); have e2 := slot_lt_le k' k h (u "restStride")
    rcases Nat.lt_or_gt_of_ne hi with h' | h'
    · have e3 := hband _ _ h'
      rcases hr with h1 | h1 | h1 | h1 <;> rcases hr' with h2 | h2 | h2 | h2 <;> omega
    · have e3 := hband _ _ h'
      rcases hr with h1 | h1 | h1 | h1 <;> rcases hr' with h2 | h2 | h2 | h2 <;> omega

/-- ★ every trip's lane system meets the facts its labels read -/
theorem trip_geo (t : Nat) (ht : t < u "P" / u "K") : LaneGeo ((trips u).trip (rest u) t) := by
  rw [trip_eq]
  have := hu.exp_dlog; have := hu.dstride; have := hu.dlog_acc; have := hu.acc_buf
  have := hu.buf_res; have := hu.res_help; have := hu.help_addr; have := hu.addr_pp1
  have := hu.pp_blk1; have := hu.blocks_top; have := hu.top_cb; have := hu.cb_rec
  have := hu.rb3_top; have := hu.recTop_dim; have := hu.W1m; have := hu.mW1; have := hu.w1two
  have := hu.D2; have := hu.KP
  have hp2 := Nat.two_pow_pos (u "w1")
  have hrb : u "recBase" ≤ rb3 u := by unfold rb3; omega
  have hw : u "W1" * recordStride u ≤ pW u := by unfold pW; omega
  refine ⟨fun k hk ↦ ?_, fun q k ↦ ?_, fun k q hk hr ↦ ?_, ?_, ?_, ?_⟩
  · -- lane `k`'s loop-1 geometry
    have hk : k < u "K" := hk
    have hds := slot_succ_le k hk (u "dlogStride")
    have hrs := slot_succ_le k hk (u "restStride")
    have hi : k * (u "P" / u "K") + t + 1 ≤ u "P" := by
      have := Nat.mul_le_mul_right (u "P" / u "K") (show k + 1 ≤ u "K" by omega)
      rw [Nat.succ_mul] at this; omega
    have hb := Nat.mul_le_mul_right (pW u) hi
    have hb' : (k * (u "P" / u "K") + t + 1) * pW u =
        (k * (u "P" / u "K") + t) * pW u + pW u := Nat.succ_mul _ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [LaneSys.withOwn_v, LaneSys.vk_w1, LaneSys.vk_D, LaneSys.vk_W1, LaneSys.vk_m,
      LaneSys.vk_exp, LaneSys.vk_dlog, LaneSys.vk_addr, LaneSys.vk_pp, LaneSys.vk_cb,
      LaneSys.vk_dim, LaneSys.stride_vk, LaneSys.withOwn_dl, LaneSys.withOwn_ad,
      LaneSys.withOwn_pp, LaneSys.withOwn_rc] <;>
    simp only [tripPre, lanes] <;>
    first
      | omega
      | exact Nat.succ_le_of_lt Nat.lt_two_pow_self
      | exact HoareLoop1Coherent.stride_eq _ (by simpa using hu.D2)
  · -- the owner map
    exact LaneSys.withOwn_some (tripPre u t) (fun k k' q hk hk' hr hr' ↦
      trip_disj hu t ht k k' q hk hk' hr hr') q k
  · -- lanes are off the exponent register
    have hk : k < u "K" := hk
    unfold LaneSys.Exp
    rw [LaneSys.withOwn_Reg] at hr
    have hds := slot_succ_le k hk (u "dlogStride")
    have hrs := slot_succ_le k hk (u "restStride")
    unfold LaneSys.Reg at hr
    simp only [LaneSys.withOwn_v, tripPre, lanes] at hr ⊢
    omega
  · simp only [LaneSys.withOwn_v, tripPre, lanes]; omega
  · simp only [LaneSys.withOwn_v, tripPre, lanes]; omega
  · simp only [LaneSys.withOwn_v, tripPre, lanes]; omega

/-- two lanes' regions at the tail are apart -/
theorem tail_disj (k k' q : Nat) (hk : k < u "K") (hk' : k' < u "K")
    (hr : (tailPre u).Reg k q) (hr' : (tailPre u).Reg k' q) : k = k' := by
  by_contra hne
  have := hu.exp_dlog; have := hu.dstride; have := hu.dlog_acc; have := hu.acc_buf
  have := hu.buf_res; have := hu.res_help; have := hu.help_addr; have := hu.addr_pp1
  have := hu.pp_blk1; have := hu.blocks_top; have := hu.top_cb; have := hu.cb_rec
  have hs := slot_ne k k' hk hk' hne
  have hds := slot_succ_le k hk (u "dlogStride"); have hds' := slot_succ_le k' hk' (u "dlogStride")
  have hrs := slot_succ_le k hk (u "restStride"); have hrs' := slot_succ_le k' hk' (u "restStride")
  have hd3 : 3 * u "D" ≤ u "dlogStride" := by omega
  have hwr : u "w1" ≤ u "restStride" := by have := Nat.two_pow_pos (u "w1"); omega
  have hra : u "resBase" ≤ u "addrBase" := by omega
  have hp2 := Nat.two_pow_pos (u "w1")
  have hband := fun (i i' : Nat) (h : i < i') ↦ by
    have := Nat.mul_le_mul_right (u "W1" * recordStride u) (show i + 1 ≤ i' by omega)
    rw [Nat.succ_mul] at this; exact this
  have hpw := Nat.zero_le (u "P" * pW u)
  unfold LaneSys.Reg at hr hr'
  simp only [tailPre, lanes] at hr hr'
  rcases Nat.lt_or_gt_of_ne hs with h | h
  · have e1 := slot_lt_le k k' h (u "dlogStride"); have e2 := slot_lt_le k k' h (u "restStride")
    rcases Nat.lt_or_gt_of_ne hne with h' | h'
    · have e3 := hband _ _ h'
      rcases hr with h1 | h1 | h1 | h1 <;> rcases hr' with h2 | h2 | h2 | h2 <;> omega
    · have e3 := hband _ _ h'
      rcases hr with h1 | h1 | h1 | h1 <;> rcases hr' with h2 | h2 | h2 | h2 <;> omega
  · have e1 := slot_lt_le k' k h (u "dlogStride"); have e2 := slot_lt_le k' k h (u "restStride")
    rcases Nat.lt_or_gt_of_ne hne with h' | h'
    · have e3 := hband _ _ h'
      rcases hr with h1 | h1 | h1 | h1 <;> rcases hr' with h2 | h2 | h2 | h2 <;> omega
    · have e3 := hband _ _ h'
      rcases hr with h1 | h1 | h1 | h1 <;> rcases hr' with h2 | h2 | h2 | h2 <;> omega

/-- ★ the tail's lane system meets the facts its labels read -/
theorem tail_geo : LaneGeo (trips u).tail := by
  rw [tail_eq]
  have := hu.exp_dlog; have := hu.dstride; have := hu.dlog_acc; have := hu.acc_buf
  have := hu.buf_res; have := hu.res_help; have := hu.help_addr; have := hu.addr_pp1
  have := hu.pp_blk1; have := hu.blocks_top; have := hu.top_cb; have := hu.cb_rec
  have := hu.rb3_top; have := hu.recTop_dim; have := hu.W1m; have := hu.mW1; have := hu.w1two
  have := hu.D2; have := hu.KP
  have hp2 := Nat.two_pow_pos (u "w1")
  have hrb3 : u "recBase" + u "K" * (u "W1" * recordStride u) ≤ rb3 u := by unfold rb3; omega
  refine ⟨fun k hk ↦ ?_, fun q k ↦ ?_, fun k q hk hr ↦ ?_, ?_, ?_, ?_⟩
  · have hk : k < u "K" := hk
    have hds := slot_succ_le k hk (u "dlogStride")
    have hrs := slot_succ_le k hk (u "restStride")
    have hb := Nat.mul_le_mul_right (u "W1" * recordStride u) (show k + 1 ≤ u "K" by omega)
    rw [Nat.succ_mul] at hb
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [LaneSys.withOwn_v, LaneSys.vk_w1, LaneSys.vk_D, LaneSys.vk_W1, LaneSys.vk_m,
      LaneSys.vk_exp, LaneSys.vk_dlog, LaneSys.vk_addr, LaneSys.vk_pp, LaneSys.vk_cb,
      LaneSys.vk_dim, LaneSys.stride_vk, LaneSys.withOwn_dl, LaneSys.withOwn_ad,
      LaneSys.withOwn_pp, LaneSys.withOwn_rc] <;>
    simp only [tailPre, lanes] <;>
    first
      | omega
      | exact Nat.succ_le_of_lt Nat.lt_two_pow_self
      | exact HoareLoop1Coherent.stride_eq _ (by simpa using hu.D2)
  · exact LaneSys.withOwn_some (tailPre u) (fun k k' q hk hk' hr hr' ↦
      tail_disj hu k k' q hk hk' hr hr') q k
  · have hk : k < u "K" := hk
    unfold LaneSys.Exp
    rw [LaneSys.withOwn_Reg] at hr
    have hds := slot_succ_le k hk (u "dlogStride")
    have hrs := slot_succ_le k hk (u "restStride")
    unfold LaneSys.Reg at hr
    simp only [LaneSys.withOwn_v, tailPre, lanes] at hr ⊢
    omega
  · simp only [LaneSys.withOwn_v, tailPre, lanes]; omega
  · simp only [LaneSys.withOwn_v, tailPre, lanes]; omega
  · simp only [LaneSys.withOwn_v, tailPre, lanes]; omega

/-- a wire between the lanes' dlog area and their rest blocks, or past `top` and below the record
bands, is in no lane's region -/
theorem reg_off (L : LaneSys) (hv : L.v = u) (hdl : L.dl = (lanes u).dl) (had : L.ad = (lanes u).ad)
    (hpp : L.pp = (lanes u).pp) (hrc : ∀ k < u "K", u "top" ≤ L.rc k) (k q : Nat)
    (hk : k < u "K") (hq : u "accBase" ≤ q ∧ q < u "resBase") : ¬ L.Reg k q := by
  have := hu.exp_dlog; have := hu.dstride; have := hu.dlog_acc; have := hu.acc_buf
  have := hu.buf_res; have := hu.res_help; have := hu.help_addr; have := hu.addr_pp1
  have := hu.pp_blk1; have := hu.blocks_top
  have hds := slot_succ_le k hk (u "dlogStride")
  have hrc' := hrc k hk
  unfold LaneSys.Reg
  rw [hv, hdl, had, hpp]
  simp only [lanes]
  omega

/-- a lane system on the shared registers whose record bands start past `top`: its buffer facts -/
theorem buf_of (Lpre : LaneSys) (hv : Lpre.v = u) (hK : Lpre.K = u "K") (hdl : Lpre.dl = (lanes u).dl)
    (had : Lpre.ad = (lanes u).ad) (hpp : Lpre.pp = (lanes u).pp)
    (hrc : ∀ k < u "K", u "top" ≤ Lpre.rc k)
    (hdisj : ∀ k k' q, k < Lpre.K → k' < Lpre.K → Lpre.Reg k q → Lpre.Reg k' q → k = k') :
    BufGeo Lpre.withOwn (u "bufBase") (u "top") := by
  have := hu.exp_dlog; have := hu.dlog_acc; have := hu.acc_buf; have := hu.buf_res
  have := hu.blocks_top; have := hu.dstride
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, ?_⟩
  · unfold LaneSys.Exp; rw [LaneSys.withOwn_v, hv] at *; omega
  · rw [LaneSys.withOwn_v, hv] at hi
    cases ho : Lpre.withOwn.own (u "bufBase" + i) with
    | none => rfl
    | some k =>
      obtain ⟨hk, hr⟩ := (LaneSys.withOwn_some Lpre hdisj _ k).mp ho
      rw [hK] at hk
      exact absurd hr (reg_off hu Lpre hv hdl had hpp hrc k _ hk ⟨by omega, by omega⟩)
  · rw [LaneSys.withOwn_v, hv]; omega

theorem trip_buf (t : Nat) (ht : t < u "P" / u "K") :
    BufGeo ((trips u).trip (rest u) t) (u "bufBase") (u "top") := by
  rw [trip_eq]
  have := hu.top_cb
  exact buf_of hu (tripPre u t) rfl rfl rfl rfl rfl (fun k _ ↦ by simp only [tripPre]; omega)
    (fun k k' q hk hk' hr hr' ↦ trip_disj hu t ht k k' q hk hk' hr hr')

theorem tail_buf : BufGeo (trips u).tail (u "bufBase") (u "top") := by
  rw [tail_eq]
  have := hu.top_cb; have := hu.cb_rec
  exact buf_of hu (tailPre u) rfl rfl rfl rfl rfl (fun k _ ↦ by simp only [tailPre]; omega)
    (fun k k' q hk hk' hr hr' ↦ tail_disj hu k k' q hk hk' hr hr')

/-- ★ every trip's rests meet the facts their labels read -/
theorem trip_rest (t : Nat) (ht : t < u "P" / u "K") :
    RestGeo ((trips u).trip (rest u) t) (rest u) t := by
  have := hu.exp_dlog; have := hu.dstride; have := hu.dlog_acc; have := hu.acc_buf
  have := hu.buf_res; have := hu.res_help; have := hu.help_addr; have := hu.addr_pp1
  have := hu.pp_blk1; have := hu.blocks_top; have := hu.top_cb; have := hu.cb_rec
  have := hu.rb3_top; have := hu.recTop_dim; have := hu.KP; have := hu.K_pos
  have hp2 := Nat.two_pow_pos (u "w1")
  have hw : u "W1" * recordStride u ≤ pW u := by unfold pW; omega
  have hrb : u "recBase" ≤ rb3 u := by unfold rb3; omega
  have hdisj := fun k k' q hk hk' hr hr' ↦ trip_disj hu t ht k k' q hk hk' hr hr'
  rw [trip_eq]
  refine ⟨fun k hk ↦ vr_num hu k t hk ht, fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_, ?_,
    fun k' k hkk hk ↦ ?_, (show 0 < u "P" / u "K" by omega), fun q k' ho ↦ ?_, fun k hk q h1 h2 ↦ ?_, fun q h1 h2 ↦ ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · have hk : k < u "K" := hk
    have hds := slot_succ_le k hk (u "dlogStride")
    simp only [LaneSys.withOwn_v, LaneSys.withOwn_dl, tripPre, lanes]; omega
  · have hk : k < u "K" := hk
    simp only [LaneSys.withOwn_v, LaneSys.withOwn_K, tripPre, lanes, rest]; omega
  · simp only [LaneSys.withOwn_v, LaneSys.withOwn_K, tripPre, lanes, rest]; omega
  · simp only [LaneSys.withOwn_v, LaneSys.withOwn_K, tripPre, lanes, rest]; exact ⟨hrb, hu.rb3_top⟩
  · have := Nat.mul_le_mul_right (pW u) (show t * u "K" + k' + 1 ≤ t * u "K" + k by omega)
    rw [Nat.succ_mul] at this
    simp only [LaneSys.withOwn_v, LaneSys.withOwn_K, tripPre, lanes, rest]; omega
  · obtain ⟨hk', hr⟩ := (LaneSys.withOwn_some (tripPre u t) hdisj q k').mp ho
    have hk'' : k' < u "K" := hk'
    have hrs := slot_succ_le k' hk'' (u "restStride")
    have hi : k' * (u "P" / u "K") + t + 1 ≤ u "P" := by
      have := Nat.mul_le_mul_right (u "P" / u "K") (show k' + 1 ≤ u "K" by omega)
      rw [Nat.succ_mul] at this; omega
    have hb := Nat.mul_le_mul_right (pW u) hi
    rw [Nat.succ_mul] at hb
    unfold LaneSys.Reg at hr
    simp only [LaneSys.withOwn_v, LaneSys.withOwn_dl, tripPre, lanes] at hr ⊢
    omega
  · have hk : k < u "K" := hk
    cases ho : (tripPre u t).withOwn.own q with
    | none => rfl
    | some k'' =>
      exfalso
      obtain ⟨hk'', hr⟩ := (LaneSys.withOwn_some (tripPre u t) hdisj q k'').mp ho
      have hk3 : k'' < u "K" := hk''
      have hds := slot_succ_le k hk (u "dlogStride")
      have hds'' := slot_succ_le k'' hk3 (u "dlogStride")
      have hrs := slot_succ_le k'' hk3 (u "restStride")
      simp only [LaneSys.withOwn_v, LaneSys.withOwn_dl, tripPre, lanes] at h1 h2
      unfold LaneSys.Reg at hr
      simp only [tripPre, lanes] at hr
      by_cases he : k'' = k
      · subst he; rcases hr with h | h | h | h <;> omega
      · rcases Nat.lt_or_gt_of_ne (slot_ne k'' k hk3 hk he) with hs | hs
        · have := slot_lt_le k'' k hs (u "dlogStride")
          rcases hr with h | h | h | h <;> omega
        · have := slot_lt_le k k'' hs (u "dlogStride")
          rcases hr with h | h | h | h <;> omega
  · cases ho : (tripPre u t).withOwn.own q with
    | none => rfl
    | some k'' =>
      exfalso
      obtain ⟨hk'', hr⟩ := (LaneSys.withOwn_some (tripPre u t) hdisj q k'').mp ho
      simp only [LaneSys.withOwn_v, tripPre, lanes] at h1 h2
      exact reg_off hu (tripPre u t) rfl rfl rfl rfl (fun k _ ↦ by simp only [tripPre]; omega)
        k'' q hk'' ⟨by omega, by omega⟩ hr
  all_goals (simp only [LaneSys.withOwn_v, tripPre, lanes]; omega)

/-- the rest slots grow with the processing order across trips -/
theorem slots_order (t' t k' k : Nat) (htt : t' < t) (hk' : k' < u "K") :
    (rest u).sl k' t' + pW u ≤ (rest u).sl k t := by
  have h1 : t' * u "K" + k' + 1 ≤ t * u "K" + k := by
    have := Nat.mul_le_mul_right (u "K") (show t' + 1 ≤ t by omega)
    rw [Nat.succ_mul] at this; omega
  have := Nat.mul_le_mul_right (pW u) h1
  rw [Nat.succ_mul] at this
  simp only [rest]; omega

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning in
open FormalRV.Framework FormalRV.Framework.BaseCom in
open HoareDlogTables (Tables) in
open HoareDlogValues (dAtN) in
open AnfFold (anfFoldN) in
open FormalRV.Shor.Program.GateLang (ArrEnv) in
open FormalRV.Examples.Lookup.SegCohLowering (arrAt) in
open HoareLoop3Coherent (BrInv) in
/-- ★★★ the lane program's prime loop at a valuation meeting the lane facts, from its tables
and its rests' contexts: the trips and the tail leave every prime's contributions in the
accumulator, the last lane's register holding the last prime's dlog word, the other lanes clean,
and every record forgotten -/
theorem prime_loop (TB : Tables) (aenv : ArrEnv) (tb : Nat → Nat)
    (Cs : ∀ t, t < u "P" / u "K" → ∀ k, k < u "K" →
      RestCtx TB ((lanes u).vr (rest u) k t) aenv tb)
    (htabF : ∀ k < u "K", ∀ j < u "W1", ∀ a < 2 ^ u "w1",
      anfFoldN (arrAt aenv "Tanf") (u "w1") (u "D")
        ((u "P" + u "K" + 1 + k) * u "primeStride" + u "offL1" + j * 2 ^ u "w1") a (2 ^ u "w1") =
          dAtN TB (u "P") (u "W1") (u "w1") (k * (u "P" / u "K")) j a % 2 ^ u "D")
    (htabT : ∀ k, k + 1 < u "K" → ∀ j < u "W1", ∀ a < 2 ^ u "w1",
      anfFoldN (arrAt aenv "Tanf") (u "w1") (u "D")
        ((u "P" + 1 + k) * u "primeStride" + u "offL1" + j * 2 ^ u "w1") a (2 ^ u "w1") =
          HoareLoop1Lookup.delta TB ((k + 1) * (u "P" / u "K")) (u "W1") (u "D") (u "w1")
            ((k + 1) * (u "P" / u "K")) j a % 2 ^ u "D")
    (htabZ : ∀ j < u "W1", ∀ a < 2 ^ u "w1",
      anfFoldN (arrAt aenv "Tanf") (u "w1") (u "D")
        ((u "P" + 1 + (u "K" - 1)) * u "primeStride" + u "offL1" + j * 2 ^ u "w1") a
          (2 ^ u "w1") = 0)
    (F : Nat) (c : Ctx) (hv : ∀ s, c.lookupVar s = (u s : ℂ))
    {κ : Type} (T : Finset κ) (a : κ → ℂ) (zf yf sf : κ → Nat)
    (hT : ∀ x ∈ T, zf x < 2 ^ u "dim" ∧ yf x < 2 ^ u "m" ∧ sf x < u "trunc")
    (ρ : DensityMat (u "dim"))
    (I : BrInv [] [] T (fun _ ↦ a)
      (fun _ x ↦ ((trips u).trip (rest u) 0).mlab (arrAt aenv "Tanf")
        ((lanes u).spE (zf x) (sf x)) (fun _ ↦ 0) (yf x) (fun _ ↦ 0) none) ρ) :
    BrInv [] ((trips u).Bin (rest u) (u "P" / u "K") ++
        (trips u).tail.lrecs (u "W1") 0) T (fun _ ↦ a)
      (fun _ x ↦ (trips u).tail.mlab (arrAt aenv "Tanf")
        ((lanes u).spE (zf x) ((trips u).eIn (rest u) TB (yf x) (sf x) (u "P" / u "K")))
        ((trips u).x0Out (rest u) TB (yf x)) (yf x) (fun _ ↦ 0) none)
      (c_eval ((trips u).primesCmd (rest u) TB (u "bufBase") aenv tb) ρ) := by
  have := hu.exp_dlog; have := hu.dlog_acc; have := hu.acc_buf; have := hu.buf_res
  have := hu.blocks_top; have := hu.top_cb; have := hu.cb_rec; have := hu.rb3_top
  have := hu.recTop_dim; have := hu.pp_blk1; have := hu.K_pos; have := hu.KP
  have hp2 := Nat.two_pow_pos (u "w1")
  have hrb : u "recBase" + u "K" * (u "W1" * recordStride u) ≤ rb3 u := by unfold rb3; omega
  have hLp : 0 < u "P" / u "K" := by
    rcases Nat.eq_zero_or_pos (u "P" / u "K") with h | h
    · have hP := hu.P_pos; rw [h, Nat.mul_zero] at this; omega
    · exact h
  have hw : u "W1" * recordStride u ≤ pW u := by unfold pW; omega
  exact LaneTrips.lane_primes (trips u) (rest u) TB aenv tb (u "bufBase") (u "top")
    (fun t ht ↦ trip_geo hu t ht) (tail_geo hu) (fun t ht ↦ trip_buf hu t ht) (tail_buf hu)
    (by show u "expBase" + u "m" ≤ u "top"; omega) (by show u "top" ≤ u "dim"; omega)
    F c hv
    (fun k hk ↦ by
      have hk : k < u "K" := hk
      have := slot_succ_le k hk (u "restStride")
      show u "ppBase" + slot u k * u "restStride" + 2 ^ u "w1" ≤ u "top"; omega)
    (by show u "top" ≤ u "cb"; omega)
    (by show u "accBase" + 3 * (u "f" + 2) ≤ u "bufBase" ∧ u "bufBase" + u "w1" ≤ u "top"
        exact ⟨by omega, by omega⟩)
    (fun t ht ↦ trip_rest hu t ht) Cs
    (fun k hk j hj a ha ↦ htabF k hk j hj a ha)
    (fun t ht0 ht k hk ↦ if_neg (show ¬ t = 0 by omega))
    (fun t' t k' k htt ht hk' hk ↦ slots_order hu t' t k' k htt hk')
    (fun k hk q h1 h2 ↦ by
      have hk : k < u "K" := hk
      have := Nat.mul_le_mul_right (u "W1" * recordStride u) (show k + 1 ≤ u "K" by omega)
      rw [Nat.succ_mul] at this
      change u "recBase" + k * (u "W1" * recordStride u) ≤ q at h1
      change q < u "recBase" + k * (u "W1" * recordStride u) + u "W1" * recordStride u at h2
      show u "recBase" ≤ q ∧ q < u "recTop"
      exact ⟨by omega, by omega⟩)
    hLp hu.K_pos hu.KP
    (fun k _ ↦ by show u "top" ≤ u "recBase" + k * (u "W1" * recordStride u); omega)
    (fun k _ ↦ by show u "recBase" ≤ u "recBase" + k * (u "W1" * recordStride u); omega)
    (fun k hk k' hk' t' ht' ↦ by
      have hk : k < u "K" := hk
      have := Nat.mul_le_mul_right (u "W1" * recordStride u) (show k + 1 ≤ u "K" by omega)
      rw [Nat.succ_mul] at this
      show u "recBase" + k * (u "W1" * recordStride u) + u "W1" * recordStride u ≤
          u "recBase" + u "K" * (u "W1" * recordStride u) + (t' * u "K" + k') * pW u ∧
        u "recBase" + k * (u "W1" * recordStride u) + u "W1" * recordStride u ≤ rb3 u
      exact ⟨by omega, by omega⟩)
    htabT htabZ T a zf yf sf hT ρ I

end Concrete

#verify_clean Concrete.window_fits
#verify_clean Concrete.vr_num
#verify_clean Concrete.trip_disj
#verify_clean Concrete.trip_geo
#verify_clean Concrete.tail_disj
#verify_clean Concrete.tail_geo
#verify_clean Concrete.trip_buf
#verify_clean Concrete.tail_buf
#verify_clean Concrete.trip_rest
#verify_clean Concrete.slots_order
#verify_clean Concrete.prime_loop

end FormalRV.Audit.Gidney2025Fixed.Lanes
