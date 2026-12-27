import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Labels.OnePrimeLab3
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Callees.OnePrimeUnloop3Pair

/-!
# The reverse third loop on the unit's master label

This module covers the reverse third loop on labels: a label clean on the loop's zeroed bands (`ZeroU3`),
holding the loop's records and its residue word, is the loop's input label at its canonical member and is
admitted (`u3_cadm`, `u3_adm`). On the unit's master label the loop clears the residue band and keeps the
records (`u3_move`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025.OnePrimeFramed

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.Hoare
open HoareUnloop3Coherent (tpIn tpOut tpInIn_ite tpOutIn_ite slotA topW RWn recWires oldN S0R)
open HoareUnloop3StepLowering (flag)
open HoareUnloop3RoundsCells (withU2)
open HoareDlogTables (Tables)

/-- the bands the reverse third loop's input label clears -/
def ZeroU3 (w : String → Nat) (q : Nat) : Prop :=
  q = slotA w ∨ (w "cb" ≤ q ∧ q < w "cb" + topW w) ∨ q = flag w ∨
    (w "helpBase" ≤ q ∧ q < w "helpBase" + 3 * (w "ell" + 1)) ∨
    (w "ppBase" ≤ q ∧ q < w "ppBase" + 2 ^ (2 * w "w3")) ∨
    (w "addrBase" ≤ q ∧ q < w "addrBase" + 2 * w "w3")

/-- a label clean on the reverse loop's zeroed bands, holding its records and its residue
word, is admitted by the loop -/
theorem u3_cadm (T : Tables) (w : String → Nat) (f : Nat → Bool) (hL : (recWires (withU2 w 0)).Nodup)
    (hz : ∀ q, q < w "dim" → ZeroU3 w q → f q = false)
    (hrec : ∀ q ∈ recWires (withU2 w 0),
      f q = (w "rec").testBit ((recWires (withU2 w 0)).idxOf q))
    (hres : ∀ c, c < RWn w → f (w "resBase" + 1 + 3 * c) =
      (oldN T (w "w3") (w "i") (canon3 w f).2 (w "W3a" - 2)).testBit c) :
    CAdm (dim := w "dim") (S0R w) (fun p ↦ tpIn T w p.1 p.2) (canon3 w) f := by
  refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (bitWord_lt _ _),
    Finset.mem_range.mpr (bitWord_lt _ _)⟩, fun q hq ↦ ?_⟩
  show tpIn T w (canon3 w f).1 (canon3 w f).2 q = f q
  unfold tpIn
  rw [writeBits_list _ hL]
  by_cases hW : q ∈ recWires (withU2 w 0)
  · rw [ite_eq_left hW, hrec q hW]
  rw [ite_eq_right hW, tpInIn_ite]
  by_cases hZ : ZeroU3 w q
  · rw [hz q hq hZ]
    unfold ZeroU3 at hZ
    rcases hZ with hZ | hZ | hZ | hZ | hZ | hZ
    · rw [ite_eq_left hZ]
    · simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_self]
    · simp only [ite_eq_left hZ, ite_self]
    · have h3 := Nat.mod_lt (q - w "helpBase") (show 0 < 3 by norm_num)
      rcases (show (q - w "helpBase") % 3 = 0 ∨ (q - w "helpBase") % 3 = 1 ∨
          (q - w "helpBase") % 3 = 2 by omega) with hm | hm | hm <;>
        simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_self]
    · simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_self]
    · simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_self]
  · unfold ZeroU3 at hZ
    simp (disch := omega) only [ite_eq_right]
    by_cases hr : w "resBase" + 1 ≤ q ∧ q < w "resBase" + 1 + 3 * RWn w ∧
        (q - (w "resBase" + 1)) % 3 = 0
    · rw [ite_eq_left hr]
      obtain ⟨c, hc, rfl⟩ : ∃ c, c < RWn w ∧ q = w "resBase" + 1 + 3 * c :=
        ⟨(q - (w "resBase" + 1)) / 3, by omega, by omega⟩
      rw [hres c hc]
      congr 1
      omega
    · rw [ite_eq_right hr]
      by_cases hd : w "dlogBase" + 1 ≤ q ∧ q < w "dlogBase" + 1 + 3 * (w "W3a" * w "w3") ∧
          (q - (w "dlogBase" + 1)) % 3 = 0
      · rw [ite_eq_left hd]
        unfold canon3
        rw [testBit_bitWord _ _ _ (by omega)]
        congr 1
        omega
      · rw [ite_eq_right hd, ite_eq_left ⟨Nat.zero_le _, by omega⟩, Nat.sub_zero]
        exact testBit_bitWord _ _ _ hq

/-- the canonical dlog word of a label whose dlog rail holds `d` -/
theorem canon3_dlog (w : String → Nat) (f : Nat → Bool) (d : Nat)
    (hd : ∀ c, c < w "W3a" * w "w3" → f (w "dlogBase" + 1 + 3 * c) = d.testBit c) :
    (canon3 w f).2 = d % 2 ^ (w "W3a" * w "w3") := by
  apply Nat.eq_of_testBit_eq
  intro c
  rw [Nat.testBit_mod_two_pow]
  by_cases hc : c < w "W3a" * w "w3"
  · show (bitWord _ _).testBit c = _
    rw [testBit_bitWord _ _ _ hc, hd c hc]
    simp [hc]
  · have hlt : (canon3 w f).2 < 2 ^ c :=
      lt_of_lt_of_le (bitWord_lt _ _) (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_lt_two_pow hlt]
    simp [hc]

theorem oldN_mod (T : Tables) (w i d u : Nat) : oldN T w i (d % 2 ^ ((u + 2) * w)) u = oldN T w i d u := by
  unfold oldN
  rw [Nat.mod_mod]

/-! ### The reverse third loop on the unit's master label -/

/-- the reverse third loop's call values, against the unit's and the third loop's records -/
structure U3Rel (v w : String → Nat) (W : List Nat) : Prop where
  dim : w "dim" = v "dim"
  dlog : w "dlogBase" = v "dlogBase"
  res : w "resBase" = v "resBase"
  help : w "helpBase" = v "helpBase"
  addr : w "addrBase" = v "addrBase"
  pp : w "ppBase" = v "ppBase"
  ell : w "ell" = v "ell"
  w3 : w "w3" = v "w3"
  W3a : w "W3a" = v "W3a"
  W3b : w "W3b" = v "W3b"
  i : w "i" = v "i"
  recb : w "recBase" = rb v
  W3a2 : 2 ≤ v "W3a"
  recw : recWires (withU2 w 0) = W
  nodup : W.Nodup
  wpos : ∀ q ∈ W, (rb v ≤ q ∧ q < rb v + (v "W3a" - 2) * v "W3b") ∨ (cb3 v ≤ q ∧ q < cb4 v)
  cb_lo : cb4 v ≤ w "cb"
  cb_hi : w "cb" + topW w ≤ v "cb" + pW v
  rwn : v "resBase" + 3 * RWn w ≤ v "helpBase"
  pp_top : v "ppBase" + 2 ^ (2 * v "w3") ≤ v "top"
  addr_pp : v "addrBase" + 2 * v "w3" ≤ v "ppBase"
  dlogw : v "W3a" * v "w3" ≤ v "D"

theorem rb_ge' (v : String → Nat) (h : OPGeo v) : v "cb" + (v "P" - v "i") * pW v ≤ rb v := by
  have := h.recs_fit; unfold rb; omega

section u3
variable (T : Tables) (v w : String → Nat) (W : List Nat) (h : OPGeo v) (R : U3Rel v w W) (z y d e : Nat)
include h R

theorem u3_slot : slotA w = rb v + (v "W3a" - 2) * v "W3b" := by
  unfold slotA; rw [R.recb, R.W3a, R.W3b]

theorem u3_flag : flag w = v "helpBase" + 3 * (v "ell" + 1) + 2 := by
  unfold flag; rw [R.help, R.ell]

theorem u3_cb4 : v "cb" ≤ cb4 v ∧ cb4 v ≤ v "cb" + pW v ∧ v "cb" ≤ cb3 v ∧ cb3 v ≤ cb4 v := by
  unfold cb4 cb3 cb2 pW; omega

/-- the third loop's records lie above the workspace, off the reverse loop's slot and band -/
theorem u3_wpos (q : Nat) (hq : q ∈ W) :
    v "top" ≤ q ∧ q ≠ slotA w ∧ ¬ (w "cb" ≤ q ∧ q < w "cb" + topW w) := by
  have := h.top_cb; have hc := u3_cb4 v w W h R; have hr := rb_ge' v h
  have := R.cb_lo; have := R.cb_hi; have hb := one_prime_band v h
  rw [u3_slot v w W h R]
  rcases R.wpos q hq with h1 | h1 <;> omega

/-- the master label is clean on the reverse loop's zeroed bands -/
theorem u3_zero (r m q : Nat) (hZ : ZeroU3 w q) : oneLab v W z y d e r m q = false := by
  have := h.exp_dlog; have := h.dlog_acc; have := h.acc_res; have := h.res_help
  have := h.help_addr; have := h.addr_top; have := h.top_cb; have := h.rb_top
  have hc := u3_cb4 v w W h R; have hr := rb_ge' v h; have hb := one_prime_band v h
  have := R.pp_top; have := R.addr_pp; have := R.cb_lo; have := R.cb_hi
  have := Nat.two_pow_pos (2 * v "w3")
  have hrs : rs v = (v "W3a" - 2) * v "W3b" + 2 := rfl
  unfold oneLab
  have hW : q ∉ W := fun hm ↦ by
    obtain ⟨h1, h2, h3⟩ := u3_wpos v w W h R q hm
    unfold ZeroU3 at hZ
    rw [u3_flag v w W h R, R.help, R.ell, R.pp, R.w3, R.addr] at hZ
    omega
  rw [ite_eq_right hW]
  unfold ZeroU3 at hZ
  rw [u3_slot v w W h R, u3_flag v w W h R, R.help, R.ell, R.pp, R.w3, R.addr] at hZ
  rcases hZ with hZ | hZ | hZ | hZ | hZ | hZ <;>
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_self]

/-- the master label holding the third loop's residue word and a reading is admitted by the
reverse loop at that reading -/
theorem u3_adm (r k : Nat) (hk : w "rec" = k) (hr : r = oldN T (v "w3") (v "i") d (v "W3a" - 2)) :
    CAdm (dim := w "dim") (S0R w) (fun p ↦ tpIn T w p.1 p.2) (canon3 w)
      (oneLab v W z y d e r k) := by
  have := h.exp_dlog; have := h.dlog_acc; have := h.acc_res; have := h.res_help
  have := h.help_addr; have := h.addr_top; have := h.top_cb
  have := R.rwn; have := R.dlogw; have := R.W3a2
  have hL : (recWires (withU2 w 0)).Nodup := R.recw ▸ R.nodup
  refine u3_cadm T w _ hL (fun q _ hZ ↦ u3_zero v w W h R z y d e r k q hZ) (fun q hq ↦ ?_)
    (fun c hc ↦ ?_)
  · rw [R.recw] at hq ⊢
    unfold oneLab
    rw [ite_eq_left hq, hk]
  · have hdl : ∀ c, c < w "W3a" * w "w3" →
        oneLab v W z y d e r k (w "dlogBase" + 1 + 3 * c) = d.testBit c := by
      intro c hc
      rw [R.W3a, R.w3] at hc
      rw [R.dlog]
      have hn : v "dlogBase" + 1 + 3 * c ∉ W := fun hm ↦ by
        have := (u3_wpos v w W h R _ hm).1; omega
      unfold oneLab
      rw [ite_eq_right hn, ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩, ite_eq_left (by omega)]
      congr 1
      omega
    rw [canon3_dlog w _ d hdl, R.w3, R.i, R.W3a,
      show v "W3a" * v "w3" = (v "W3a" - 2 + 2) * v "w3" by congr 1; omega, oldN_mod, ← hr,
      R.res]
    have hn : v "resBase" + 1 + 3 * c ∉ W := fun hm ↦ by
      have := (u3_wpos v w W h R _ hm).1; omega
    unfold oneLab
    rw [ite_eq_right hn]
    simp (disch := omega) only [ite_eq_left, ite_eq_right]
    congr 1
    omega

/-- at the reading `k` the reverse loop's output label at the master label's canonical
member is the master label with the residue band cleared -/
theorem u3_move (r k : Nat) (hk : w "rec" = k) (hr2 : r < 2 ^ (v "ell" + 1)) (q : Nat)
    (hq : q < v "dim") :
    tpOut T w (canon3 w (oneLab v W z y d e r k)).1 (canon3 w (oneLab v W z y d e r k)).2 q =
      oneLab v W z y d e 0 k q := by
  have := h.exp_dlog; have := h.dlog_acc; have := h.acc_res; have := h.res_help
  have := h.help_addr; have := h.addr_top; have := h.top_cb; have := h.rb_top
  have hc := u3_cb4 v w W h R; have hrb := rb_ge' v h; have hb := one_prime_band v h
  have := R.pp_top; have := R.addr_pp; have := R.cb_lo; have := R.cb_hi; have := R.rwn
  have := R.dlogw; have hRW := HoareUnloop3Coherent.RWn_ge w
  rw [R.ell] at hRW
  have p2 := Nat.two_pow_pos (2 * v "w3")
  have hrs : rs v = (v "W3a" - 2) * v "W3b" + 2 := rfl
  set f := oneLab v W z y d e r k with hf
  have hz' : ∀ q', q' < v "dim" → (canon3 w f).1.testBit q' = f q' := fun q' hq' ↦ by
    show (bitWord f (w "dim")).testBit q' = f q'
    exact testBit_bitWord _ _ _ (by rw [R.dim]; exact hq')
  have hd' : ∀ c, c < v "W3a" * v "w3" → (canon3 w f).2.testBit c = d.testBit c := by
    intro c hc'
    show (bitWord (fun k ↦ f (w "dlogBase" + 1 + 3 * k)) (w "W3a" * w "w3")).testBit c = _
    rw [testBit_bitWord _ _ _ (by rw [R.W3a, R.w3]; exact hc'), R.dlog]
    have hn : v "dlogBase" + 1 + 3 * c ∉ W := fun hm ↦ by
      have := (u3_wpos v w W h R _ hm).1; omega
    rw [hf]
    unfold oneLab
    rw [ite_eq_right hn, ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩, ite_eq_left (by omega)]
    congr 1
    omega
  have hoff (q' : Nat) (hW : q' ∉ W) (hq' : ¬ (v "resBase" ≤ q' ∧ q' < v "helpBase")) :
      f q' = oneLab v W z y d e 0 k q' := by
    rw [hf]
    unfold oneLab
    rw [ite_eq_right hW, ite_eq_right hW]
    split_ifs <;> rfl
  have hL : (recWires (withU2 w 0)).Nodup := R.recw ▸ R.nodup
  unfold tpOut
  rw [writeBits_list _ hL, R.recw]
  by_cases hW : q ∈ W
  · rw [ite_eq_left hW, hk]
    unfold oneLab
    rw [ite_eq_left hW]
  rw [ite_eq_right hW, tpOutIn_ite, u3_slot v w W h R, u3_flag v w W h R]
  simp only [R.dim, R.dlog, R.res, R.help, R.addr, R.pp, R.ell, R.w3, R.W3a]
  by_cases hs : q = rb v + (v "W3a" - 2) * v "W3b"
  · rw [ite_eq_left hs]
    unfold oneLab
    rw [ite_eq_right hW]
    simp (disch := omega) only [ite_eq_left, ite_eq_right]
  rw [ite_eq_right hs]
  by_cases hhelp : v "helpBase" ≤ q ∧ q < v "top"
  · have hfq : f q = false := by
      rw [hf]; unfold oneLab; rw [ite_eq_right hW]; simp (disch := omega) only [ite_eq_left, ite_eq_right]
    have hrhs : oneLab v W z y d e 0 k q = false := by
      unfold oneLab; rw [ite_eq_right hW]; simp (disch := omega) only [ite_eq_left, ite_eq_right]
    rw [hrhs]
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_self, Nat.sub_zero, hz' q hq, hfq]
  by_cases hres : v "resBase" ≤ q ∧ q < v "helpBase"
  · unfold oneLab
    rw [ite_eq_right hW]
    have h3 := Nat.mod_lt (q - v "resBase") (show 0 < 3 by norm_num)
    rcases (show (q - v "resBase") % 3 = 0 ∨ (q - v "resBase") % 3 = 1 ∨
        (q - v "resBase") % 3 = 2 by omega) with hm | hm | hm
    · simp (disch := omega) only [ite_eq_left, ite_eq_right, Nat.sub_zero, Nat.zero_testBit]
      rw [hz' q hq, hf]
      unfold oneLab
      rw [ite_eq_right hW]
      simp (disch := omega) only [ite_eq_left, ite_eq_right]
    · by_cases hlo : q < v "resBase" + 1 + 3 * RWn w
      · simp (disch := omega) only [ite_eq_left, ite_eq_right, Nat.zero_testBit]
      · have hbit : r.testBit ((q - v "resBase") / 3) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hr2 (Nat.pow_le_pow_right (by norm_num)
            (by omega)))
        simp (disch := omega) only [ite_eq_left, ite_eq_right, Nat.sub_zero, Nat.zero_testBit]
        rw [hz' q hq, hf]
        unfold oneLab
        rw [ite_eq_right hW]
        simp (disch := omega) only [ite_eq_left, ite_eq_right, hbit]
    · simp (disch := omega) only [ite_eq_left, ite_eq_right, Nat.sub_zero, Nat.zero_testBit]
      rw [hz' q hq, hf]
      unfold oneLab
      rw [ite_eq_right hW]
      simp (disch := omega) only [ite_eq_left, ite_eq_right]
  by_cases hrail : v "dlogBase" + 1 ≤ q ∧ q < v "dlogBase" + 1 + 3 * (v "W3a" * v "w3") ∧
      (q - (v "dlogBase" + 1)) % 3 = 0
  · have hcell : (q - (v "dlogBase" + 1)) / 3 < v "W3a" * v "w3" := by omega
    simp (disch := omega) only [ite_eq_left, ite_eq_right]
    rw [hd' _ hcell]
    unfold oneLab
    rw [ite_eq_right hW]
    simp (disch := omega) only [ite_eq_left, ite_eq_right]
    congr 1
    omega
  by_cases hband : w "cb" ≤ q ∧ q < w "cb" + topW w
  · simp (disch := omega) only [ite_eq_left, ite_eq_right]
    unfold oneLab
    rw [ite_eq_right hW]
    simp (disch := omega) only [ite_eq_left, ite_eq_right]
  by_cases hhi : w "cb" + topW w ≤ q
  · simp (disch := omega) only [ite_eq_left, ite_eq_right]
    rw [Nat.testBit_shiftRight, show w "cb" + topW w + (q - (w "cb" + topW w)) = q by omega,
      hz' q hq]
    exact hoff q hW hres
  · simp (disch := omega) only [ite_eq_left, ite_eq_right, Nat.sub_zero]
    rw [hz' q hq]
    exact hoff q hW hres

end u3

#verify_clean u3_cadm
#verify_clean u3_zero
#verify_clean u3_adm
#verify_clean u3_move

end FormalRV.Audit.Gidney2025.OnePrimeFramed
