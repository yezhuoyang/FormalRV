import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.OnePrimeLayout

/-!
# The second loop and its reversal on the unit's master label

This module covers the second loop and its reversal on the unit's master label: at its canonical member the
loop's input label is the master label (`l2_adm`, `u2_adm`), and its output label is the master label with
the loop's value on the dlog rail (`l2_move`); the reverse loop moves the master label back to the loop's
input (`u2_move`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.OnePrimeFramed

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.Hoare

section l2
variable (v : String → Nat) (h : OPGeo v) (W : List Nat) (cbx : Nat) (hc1 : v "cb" ≤ cbx)
  (hc2 : cbx + l2W v ≤ v "cb" + pW v)
  (hW : ∀ q ∈ W, ¬ Reg2 (v "D") (v "cl") (v "dlogBase") (cbx) q)
  (z y d e r m : Nat)
include h hW hc1 hc2

/-- the master label's rail-1 dlog cells hold the dlog word -/
theorem one_rail (k : Nat) (hk : k < v "D" + 2) :
    oneLab v W z y d e r m (v "dlogBase" + 1 + 3 * k) = d.testBit k := by
  have := h.exp_dlog
  have hn : v "dlogBase" + 1 + 3 * k ∉ W := fun hm ↦
    hW _ hm (Or.inl ⟨by omega, by omega⟩)
  unfold oneLab
  rw [if_neg hn, if_neg (by omega), if_pos ⟨by omega, by omega⟩, if_pos (by omega)]
  congr 1
  omega

/-- the master label, read in the second loop's bands, is the loop's label -/
theorem l2_in_region (d' : Nat) (q : Nat) (hq : Reg2 (v "D") (v "cl") (v "dlogBase") (cbx) q) :
    HoareLoop2Coherent.labL (v "D") (v "cl") (v "dlogBase") (cbx) d' d q =
      oneLab v W z y d e r m q := by
  have := h.exp_dlog; have := h.dlog_acc; have := h.acc_res; have := h.res_help
  have := h.help_addr; have := h.addr_top; have := h.top_cb
  have hb := one_prime_band v h
  have hn : q ∉ W := fun hm ↦ hW q hm hq
  have hcb := hc2
  have hc := hc1
  unfold Reg2 at hq
  unfold HoareLoop2Coherent.labL oneLab
  simp only [hn, if_false]
  unfold l2W at hcb
  rcases hq with hq | hq <;> simp (disch := omega) only [if_pos, if_neg]

/-- … and the reverse loop's label -/
theorem u2_in_region (d' : Nat) (q : Nat) (hq : Reg2 (v "D") (v "cl") (v "dlogBase") (cbx) q) :
    HoareUnloop2Coherent.labL (v "D") (v "cl") (v "dlogBase") (cbx) d' d q =
      oneLab v W z y d e r m q := by
  rw [← l2_in_region v h W cbx hc1 hc2 hW z y d e r m d' q hq]
  rfl

omit h hW hc1 hc2 in
/-- the master label off the dlog register does not read the dlog word -/
theorem one_off_dlog (d' : Nat) (q : Nat)
    (hq : ¬ (v "dlogBase" ≤ q ∧ q < v "dlogBase" + 3 * (v "D" + 2))) :
    oneLab v W z y d e r m q = oneLab v W z y d' e r m q := by
  unfold oneLab
  split_ifs <;> rfl

end l2

section stage2
variable (v : String → Nat) (h : OPGeo v) (W : List Nat) (cbx : Nat) (hc1 : v "cb" ≤ cbx)
  (hc2 : cbx + l2W v ≤ v "cb" + pW v)
  (hW : ∀ q ∈ W, ¬ Reg2 (v "D") (v "cl") (v "dlogBase") (cbx) q)
  (z y d e r m md : Nat) (hd2 : d < 2 ^ (v "D" + 2))
include h hW hc1 hc2 hd2

theorem canon2_one :
    (canon2 (v "dim") (v "dlogBase") (v "D") (oneLab v W z y d e r m)).2 = d :=
  (bitWord_eq_iff _ _ _ hd2).mpr (fun k hk ↦ one_rail v h W cbx hc1 hc2 hW z y d e r m k hk)

/-- the second loop admits the master label -/
theorem l2_adm (hdS : d < md * 2 ^ (v "D" - v "cl")) :
    CAdm (dim := v "dim") (HoareLoop2Coherent.indices (v "dim") (v "D") (v "cl") md)
      (fun p ↦ HoareLoop2Coherent.labL (v "D") (v "cl") (v "dlogBase") (cbx) p.1 p.2)
      (canon2 (v "dim") (v "dlogBase") (v "D")) (oneLab v W z y d e r m) := by
  have hx := canon2_one v h W cbx hc1 hc2 hW z y d e r m hd2
  refine ⟨(HoareLoop2Coherent.mem_indices _ _ _ _ _).mpr ⟨bitWord_lt _ _, by rw [hx]; exact hdS⟩,
    fun q hq ↦ ?_⟩
  show HoareLoop2Coherent.labL _ _ _ _ _ (canon2 (v "dim") (v "dlogBase") (v "D")
    (oneLab v W z y d e r m)).2 q = _
  rw [hx]
  by_cases hreg : Reg2 (v "D") (v "cl") (v "dlogBase") (cbx) q
  · exact l2_in_region v h W cbx hc1 hc2 hW z y d e r m _ q hreg
  · rw [l2_spect _ _ _ _ _ _ q hreg, canon2_spect _ _ _ _ q hq]

/-- the second loop moves the master label to its value on the dlog rail -/
theorem l2_move (q : Nat) (hq : q < v "dim") :
    HoareLoop2Coherent.labL (v "D") (v "cl") (v "dlogBase") (cbx)
        (canon2 (v "dim") (v "dlogBase") (v "D") (oneLab v W z y d e r m)).1
        (HoareLoop2Coherent.valT (v "D") (v "cl") md
          (canon2 (v "dim") (v "dlogBase") (v "D") (oneLab v W z y d e r m)).2
          (v "D" - v "cl")) q =
      oneLab v W z y (HoareLoop2Coherent.valT (v "D") (v "cl") md d (v "D" - v "cl")) e r m q := by
  rw [canon2_one v h W cbx hc1 hc2 hW z y d e r m hd2]
  by_cases hreg : Reg2 (v "D") (v "cl") (v "dlogBase") (cbx) q
  · exact l2_in_region v h W cbx hc1 hc2 hW z y _ e r m _ q hreg
  · rw [l2_spect _ _ _ _ _ _ q hreg, canon2_spect _ _ _ _ q hq]
    exact one_off_dlog v W z y d e r m _ q (fun h' ↦ hreg (Or.inl h'))

/-- the reverse second loop admits the master label holding a forward value -/
theorem u2_adm (x0 : Nat) (hx0 : x0 < 2 ^ v "D")
    (hdF : d = HoareUnloop2Coherent.valF (v "D") (v "cl") md x0) :
    CAdm (dim := v "dim") (HoareUnloop2Coherent.indices (v "dim") (v "D"))
      (fun p ↦ HoareUnloop2Coherent.labL (v "D") (v "cl") (v "dlogBase") (cbx) p.1
        (HoareUnloop2Coherent.valF (v "D") (v "cl") md p.2))
      (canonU (v "dim") (v "dlogBase") (v "D") (v "cl") md) (oneLab v W z y d e r m) := by
  have hx : (canonU (v "dim") (v "dlogBase") (v "D") (v "cl") md
      (oneLab v W z y d e r m)).2 = x0 := by
    unfold canonU
    rw [canon2_one v h W cbx hc1 hc2 hW z y d e r m hd2, hdF, unl_valF _ _ _ _ h.clD]
  refine ⟨(HoareUnloop2Coherent.mem_indices _ _ _).mpr ⟨bitWord_lt _ _, by rw [hx]; exact hx0⟩,
    fun q hq ↦ ?_⟩
  show HoareUnloop2Coherent.labL _ _ _ _ _ (HoareUnloop2Coherent.valF _ _ _
    (canonU (v "dim") (v "dlogBase") (v "D") (v "cl") md (oneLab v W z y d e r m)).2) q = _
  rw [hx, ← hdF]
  by_cases hreg : Reg2 (v "D") (v "cl") (v "dlogBase") (cbx) q
  · exact u2_in_region v h W cbx hc1 hc2 hW z y d e r m _ q hreg
  · rw [u2_spect _ _ _ _ _ _ q hreg]
    exact canon2_spect (v "dim") (v "dlogBase") (v "D") _ q hq

/-- the reverse second loop moves the master label back to the loop's input -/
theorem u2_move (x0 : Nat) (hdF : d = HoareUnloop2Coherent.valF (v "D") (v "cl") md x0)
    (q : Nat) (hq : q < v "dim") :
    HoareUnloop2Coherent.labL (v "D") (v "cl") (v "dlogBase") (cbx)
        (canonU (v "dim") (v "dlogBase") (v "D") (v "cl") md (oneLab v W z y d e r m)).1
        (canonU (v "dim") (v "dlogBase") (v "D") (v "cl") md (oneLab v W z y d e r m)).2 q =
      oneLab v W z y x0 e r m q := by
  have hx : (canonU (v "dim") (v "dlogBase") (v "D") (v "cl") md
      (oneLab v W z y d e r m)).2 = x0 := by
    unfold canonU
    rw [canon2_one v h W cbx hc1 hc2 hW z y d e r m hd2, hdF, unl_valF _ _ _ _ h.clD]
  rw [hx]
  by_cases hreg : Reg2 (v "D") (v "cl") (v "dlogBase") (cbx) q
  · exact u2_in_region v h W cbx hc1 hc2 hW z y _ e r m _ q hreg
  · rw [u2_spect _ _ _ _ _ _ q hreg]
    show (canon2 (v "dim") (v "dlogBase") (v "D") (oneLab v W z y d e r m)).1.testBit q = _
    rw [canon2_spect _ _ _ _ q hq]
    exact one_off_dlog v W z y d e r m _ q (fun h' ↦ hreg (Or.inl h'))

end stage2

#verify_clean l2_adm
#verify_clean l2_move
#verify_clean u2_adm
#verify_clean u2_move

end FormalRV.Audit.Gidney2025.OnePrimeFramed
