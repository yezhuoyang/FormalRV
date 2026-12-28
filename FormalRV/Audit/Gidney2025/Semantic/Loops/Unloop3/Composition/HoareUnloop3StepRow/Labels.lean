import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Composition.HoareUnloop3StepRow.Families

/-!
# The step's entry and exit labels, region by region

What the entry label `inLabel` and the exit label `outLabel` of the reverse step hold on each
region of the register, and the exit label as the result of the step's writes (`out_label`).
`HoareUnloop3StepRow` proves the row between the two families.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3StepCells

open Matrix FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter FormalRV.QParamSpec.BasisCascade
open FormalRV.QParam.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareLookupWriters (clearBand clearBand_mem clearBand_notMem)
open HoareUnloop3StepLowering
open FormalRV.QParamSpec.Hoare (fit_app)
open scoped BigOperators ComplexOrder

/-! ### Reading a family label one write at a time -/

theorem cb_off (a st n q : Nat) (f : Nat → Bool) (h : ∀ i < n, q ≠ a + st * i) :
    clearBand (strideWires a st n) f q = f q :=
  clearBand_notMem _ _ _ (by
    rw [mem_strideWires]
    rintro ⟨i, hi, rfl⟩
    exact h i hi rfl)

theorem cb_on (a st n i : Nat) (f : Nat → Bool) (hi : i < n) :
    clearBand (strideWires a st n) f (a + st * i) = false :=
  clearBand_mem _ _ _ ((mem_strideWires _ _ _ _).mpr ⟨i, hi, rfl⟩)

theorem wb1_off (w m q : Nat) (f : Nat → Bool) (h : q ≠ w) : writeBits [w] m f q = f q := by
  rw [writeBits_one]
  simp [FormalRV.Core.update, h]

theorem wb1_on (w m : Nat) (f : Nat → Bool) : writeBits [w] m f w = m.testBit 0 := by
  rw [writeBits_one]
  simp [FormalRV.Core.update]

theorem cb1_off (w q : Nat) (f : Nat → Bool) (h : q ≠ w) : clearBand [w] f q = f q :=
  clearBand_notMem _ _ _ (by simp [h])

theorem cb1_on (w : Nat) (f : Nat → Bool) : clearBand [w] f w = false :=
  clearBand_mem _ _ _ (by simp)

theorem wbs_off (a st v q n : Nat) (f : Nat → Bool) (h : ∀ i < n, q ≠ a + st * i) :
    writeBits (strideWires a st n) v f q = f q :=
  writeBits_stride_off a st v n f q h

/-! ### The entry label on each region -/

section inRegions
variable (v : String → Nat) (h : Layout v) (m z x y acc : Nat)
include h

theorem inLabel_pp (k : Nat) (hk : k < 2 ^ (2 * v "w3")) :
    inLabel v m z x y acc (v "ppBase" + k) = false := by
  have := h.help_addr; have := h.addr_pp; have := h.pp_top; have := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  unfold inLabel flag
  rw [wb1_off _ _ _ _ (by omega), cb_off _ _ _ _ _ (fun i _ ↦ by omega), cb1_off _ _ _ (by omega),
    cb_off _ _ _ _ _ (fun i _ ↦ by omega), wbs_off _ _ _ _ _ _ (fun i _ ↦ by omega),
    cb_off _ _ _ _ _ (fun i _ ↦ by omega)]
  simpa using cb_on (v "ppBase") 1 _ k _ hk

theorem inLabel_rec (k : Nat) (hk : k < bandWidth v) :
    inLabel v m z x y acc (v "cb" + k) = false := by
  have := h.slot_above
  unfold inLabel
  rw [wb1_off _ _ _ _ (by omega)]
  simpa using cb_on (v "cb") 1 _ k _ hk

theorem inLabel_rail2 (k : Nat) (hk : k < v "ell" + 1) :
    inLabel v m z x y acc (v "helpBase" + 2 + 3 * k) = false := by
  have := h.help_addr; have := h.addr_pp; have := h.pp_top; have := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  unfold inLabel flag
  rw [wb1_off _ _ _ _ (by omega), cb_off _ _ _ _ _ (fun i _ ↦ by omega), cb1_off _ _ _ (by omega)]
  exact cb_on _ 3 _ k _ hk

theorem inLabel_rail1 (k : Nat) (hk : k < v "ell" + 1) :
    inLabel v m z x y acc (v "helpBase" + 1 + 3 * k) = acc.testBit k := by
  have := h.help_addr; have := h.addr_pp; have := h.pp_top; have := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  unfold inLabel flag
  rw [wb1_off _ _ _ _ (by omega), cb_off _ _ _ _ _ (fun i _ ↦ by omega), cb1_off _ _ _ (by omega),
    cb_off _ _ _ _ _ (fun i _ ↦ by omega)]
  exact writeBits_stride_at _ 3 acc (by decide) _ _ k hk

theorem inLabel_rail0 (k : Nat) (hk : k < v "ell" + 1) :
    inLabel v m z x y acc (v "helpBase" + 3 * k) = false := by
  have := h.help_addr; have := h.addr_pp; have := h.pp_top; have := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  unfold inLabel flag
  rw [wb1_off _ _ _ _ (by omega), cb_off _ _ _ _ _ (fun i _ ↦ by omega), cb1_off _ _ _ (by omega),
    cb_off _ _ _ _ _ (fun i _ ↦ by omega), wbs_off _ _ _ _ _ _ (fun i _ ↦ by omega)]
  exact cb_on _ 3 _ k _ hk

theorem inLabel_flag : inLabel v m z x y acc (flag v) = false := by
  have := h.help_addr; have := h.addr_pp; have := h.pp_top; have := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  unfold inLabel flag
  rw [wb1_off _ _ _ _ (by omega), cb_off _ _ _ _ _ (fun i _ ↦ by omega)]
  exact cb1_on _ _

theorem inLabel_saved : inLabel v m z x y acc (v "cb" + v "rOff") = m.testBit 0 := by
  unfold inLabel
  exact wb1_on _ _ _

end inRegions

/-- The family member's label after the two copies. -/
noncomputable def famLab (v : String → Nat) (p : Member) : Nat → Bool :=
  HoareLoop3CoherentCopies.copied v (inLabel v (v "m") p.1 p.2.1 p.2.2.1 p.2.2.2)

/-- Every family member satisfies the entry premises of the whole-step theorem. -/
theorem family_premises (v : String → Nat) (h : Layout v) (p : Member)
    (hacc : p.2.2.2 < v "modulus") (hmod : v "modulus" ≤ 2 ^ v "ell") :
    (∀ k < 2 ^ (2 * v "w3"), famLab v p (v "ppBase" + k) = false) ∧
      (∀ k < lkRecords v, famLab v p (v "cb" + k) = false) ∧
      mxSubInput v (fun _ ↦ 0) (famLab v p) ∧
      (∀ q ∈ (carryZ v ++ flagC v ++ recAB v ++ recFix v ++ recsAfterAB v) ++ recSub v,
        famLab v p q.1 = q.2) ∧
      accW v (famLab v p) < v "modulus" := by
  have := h.help_addr; have := h.addr_pp; have := h.pp_top; have := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have off (q : Nat) (hq : q < v "addrBase" ∨ v "addrBase" + 2 * v "w3" ≤ q) :
      famLab v p q = inLabel v (v "m") p.1 p.2.1 p.2.2.1 p.2.2.2 q :=
    HoareLoop3CoherentCopies.copied_off v _ q hq
  have hbw : lkRecords v + v "ell" + (v "ell" + 1) + v "ell" + 1 + 1 + lkRecords v +
      (v "ell" + 1) + (v "ell" + 1) + 2 * relW v ≤ bandWidth v := by
    unfold lkRecords relW bandWidth; omega
  have inRec (k : Nat) (hk : k < bandWidth v) : famLab v p (v "cb" + k) = false := by
    rw [off _ (by omega)]
    exact inLabel_rec v h _ _ _ _ _ k hk
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ inRec k (by omega), ⟨fun k hk ↦ ?_, fun k hk ↦ ?_,
    fun k hk ↦ ?_, fun k hk ↦ ?_⟩, ?_, ?_⟩
  · rw [off _ (by omega)]
    exact inLabel_pp v h _ _ _ _ _ k hk
  · rw [off _ (by omega), show v "helpBase" + (3 * k + 2) = v "helpBase" + 2 + 3 * k by omega]
    exact inLabel_rail2 v h _ _ _ _ _ k hk
  · have := inRec (release v - v "cb" + k) (by unfold release lkRecords at *; omega)
    rwa [show v "cb" + (release v - v "cb" + k) = release v + k by unfold release; omega] at this
  · have := inRec (release v - v "cb" + v "ell" + k) (by unfold release lkRecords at *; omega)
    have e : v "cb" + (release v - v "cb" + v "ell" + k) = release v + v "ell" + k := by
      unfold release; omega
    rwa [e] at this
  · rw [off _ (by omega), inLabel_rail0 v h _ _ _ _ _ k hk]
    simp
  · intro q hq
    have inBand (w : Nat) (h1 : v "cb" ≤ w) (h2 : w < v "cb" + bandWidth v) :
        famLab v p w = false := by
      have := inRec (w - v "cb") (by omega)
      rwa [show v "cb" + (w - v "cb") = w by omega] at this
    have zc (a n : Nat) (ha : v "cb" ≤ a) (hn : a + n ≤ v "cb" + bandWidth v)
        (hm : q ∈ zeroBandCells a n) : famLab v p q.1 = q.2 := by
      obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hm
      exact inBand _ (by omega) (by omega)
    have hb := hbw
    simp only [lkRecords, relW] at hb
    have hR : v "cb" ≤ release v := by unfold release; omega
    simp only [carryZ, flagC, recAB, recFix, recsAfterAB, recFix2, recL2, recCmp, recMx2, recRelL,
      recRelH, recSub, List.mem_append, List.mem_singleton] at hq
    rcases hq with (((((hc | hf) | hab) | hx) | (((((hx2 | hl2) | hcm) | hm2) | hrl) | hrh)) | hs)
    · obtain ⟨k, hk, rfl⟩ :=
        (FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells _ _ _ _ _).mp hc
      rw [off _ (by omega)]
      simpa using inLabel_rail2 v h _ _ _ _ _ k hk
    · subst hf
      rw [off _ (by unfold flag; omega)]
      exact inLabel_flag v h _ _ _ _ _
    · exact zc _ _ (by omega) (by unfold release; omega) hab
    · subst hx
      exact inBand _ (by unfold fixup; omega) (by unfold fixup release; omega)
    · subst hx2
      exact inBand _ (by unfold fixup; omega) (by unfold fixup release; omega)
    · exact zc _ _ (by omega) (by unfold release; omega) hl2
    · exact zc _ _ (by unfold records; omega) (by unfold records; omega) hcm
    · exact zc _ _ (by unfold records; omega) (by unfold records; omega) hm2
    · exact zc _ _ (by unfold records; omega) (by unfold records relW; omega) hrl
    · exact zc _ _ (by unfold records; omega) (by unfold records relW; omega) hrh
    · exact zc _ _ hR (by unfold release; omega) hs
  · have hw : accW v (famLab v p) = p.2.2.2 % 2 ^ (v "ell" + 1) := by
      unfold accW
      rw [← bitWord_testBit_mod]
      apply bitWord_congr
      intro k hk
      rw [off _ (by omega), show v "helpBase" + (3 * k + 1) = v "helpBase" + 1 + 3 * k by omega]
      exact inLabel_rail1 v h _ _ _ _ _ k hk
    have hle := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (Nat.le_succ (v "ell"))
    rw [hw, Nat.mod_eq_of_lt (by omega)]
    exact hacc

section inDigits
variable (v : String → Nat) (h : Layout v) (m z x y acc : Nat)
include h

theorem inLabel_addr (t : Nat) (ht : t < 2 * v "w3") :
    inLabel v m z x y acc (v "addrBase" + t) = false := by
  have := h.help_addr; have := h.addr_pp; have := h.pp_top; have := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  unfold inLabel flag
  rw [wb1_off _ _ _ _ (by omega), cb_off _ _ _ _ _ (fun i _ ↦ by omega), cb1_off _ _ _ (by omega),
    cb_off _ _ _ _ _ (fun i _ ↦ by omega), wbs_off _ _ _ _ _ _ (fun i _ ↦ by omega),
    cb_off _ _ _ _ _ (fun i _ ↦ by omega), cb_off _ _ _ _ _ (fun i _ ↦ by omega)]
  simpa using cb_on (v "addrBase") 1 _ t _ ht

/-- A digit wire below the helper keeps the digit the entry writers put there. -/
theorem inLabel_digit (base idx : String) (d : Nat) (i : Nat) (hi : i < v "w3")
    (hbelow : v base + 3 * (v idx * v "w3") + 3 * v "w3" ≤ v "helpBase")
    (hw : writeBits (strideWires (v "resBase" + 3 * (v "k" * v "w3") + 1) 3 (v "w3")) y
        (writeBits (strideWires (v "dlogBase" + 3 * (v "j" * v "w3") + 1) 3 (v "w3")) x
          (writeBits (strideWires 0 1 (v "dim")) z (fun _ ↦ false)))
        (v base + 3 * (v idx * v "w3") + 1 + 3 * i) = d.testBit i) :
    inLabel v m z x y acc (v base + 3 * (v idx * v "w3") + 1 + 3 * i) = d.testBit i := by
  have := h.help_addr; have := h.addr_pp; have := h.pp_top; have := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  unfold inLabel flag
  generalize v base + 3 * (v idx * v "w3") = P at *
  rw [wb1_off _ _ _ _ (by omega), cb_off _ _ _ _ _ (fun i _ ↦ by omega), cb1_off _ _ _ (by omega),
    cb_off _ _ _ _ _ (fun i _ ↦ by omega), wbs_off _ _ _ _ _ _ (fun i _ ↦ by omega),
    cb_off _ _ _ _ _ (fun i _ ↦ by omega), cb_off _ _ _ _ _ (fun i _ ↦ by omega),
    cb_off _ _ _ _ _ (fun i _ ↦ by omega)]
  exact hw

end inDigits

theorem famLab_accW (v : String → Nat) (h : Layout v) (p : Member) :
    accW v (famLab v p) = p.2.2.2 % 2 ^ (v "ell" + 1) := by
  have := h.help_addr
  unfold accW
  rw [← bitWord_testBit_mod]
  apply bitWord_congr
  intro k hk
  rw [famLab, HoareLoop3CoherentCopies.copied_off v _ _ (Or.inl (by omega)),
    show v "helpBase" + (3 * k + 1) = v "helpBase" + 1 + 3 * k by omega]
  exact inLabel_rail1 v h _ _ _ _ _ k hk

theorem famLab_addrW (v : String → Nat) (h : Layout v) (p : Member)
    (hx : p.2.1 < 2 ^ v "w3") (hy : p.2.2.1 < 2 ^ v "w3") :
    addrW v (famLab v p) = p.2.2.1 + 2 ^ v "w3" * p.2.1 := by
  have := h.help_addr; have := h.addr_pp; have := h.pp_top; have := h.top_cb
  have hdr := h.dlog_res
  have hrh := h.res_help
  have ej : 3 * (v "j" + 1) * v "w3" = 3 * (v "j" * v "w3") + 3 * v "w3" := by ring
  have ek : 3 * (v "k" + 1) * v "w3" = 3 * (v "k" * v "w3") + 3 * v "w3" := by ring
  rw [ej] at hdr
  rw [ek] at hrh
  let g := inLabel v (v "m") p.1 p.2.1 p.2.2.1 p.2.2.2
  have hlt : p.2.2.1 + 2 ^ v "w3" * p.2.1 < 2 ^ (2 * v "w3") := by
    rw [two_mul, pow_add]
    nlinarith
  unfold addrW ewWord
  apply (bitWord_eq_iff _ _ _ hlt).mpr
  intro t ht
  rw [Nat.add_comm p.2.2.1, Nat.testBit_two_pow_mul_add _ hy]
  have cT (i : Nat) : HoareLoop3CopyContract.values v true "cBase" + 3 * i =
      v "dlogBase" + 3 * (v "j" * v "w3") + 1 + 3 * i := rfl
  have cF (i : Nat) : HoareLoop3CopyContract.values v false "cBase" + 3 * i =
      v "resBase" + 3 * (v "k" * v "w3") + 1 + 3 * i := rfl
  have gx (i : Nat) (hi : i < v "w3") :
      g (v "dlogBase" + 3 * (v "j" * v "w3") + 1 + 3 * i) = p.2.1.testBit i :=
    inLabel_digit v h _ _ _ _ _ "dlogBase" "j" _ i hi (by omega) (by
      generalize v "k" * v "w3" = Q at *
      generalize v "j" * v "w3" = P at *
      rw [wbs_off _ _ _ _ _ _ (fun i' _ ↦ by omega)]
      exact writeBits_stride_at _ 3 _ (by decide) _ _ i hi)
  have gy (i : Nat) (hi : i < v "w3") :
      g (v "resBase" + 3 * (v "k" * v "w3") + 1 + 3 * i) = p.2.2.1.testBit i :=
    inLabel_digit v h _ _ _ _ _ "resBase" "k" _ i hi (by omega)
      (writeBits_stride_at _ 3 _ (by decide) _ _ i hi)
  have ga (i : Nat) (hi : i < 2 * v "w3") : g (v "addrBase" + i) = false :=
    inLabel_addr v h _ _ _ _ _ i hi
  by_cases hlo : t < v "w3"
  · rw [ite_eq_left hlo]
    show HoareLoop3CoherentCopies.act v false (HoareLoop3CoherentCopies.act v true g)
      (v "addrBase" + t) = _
    rw [show v "addrBase" + t = v "addrBase" + 1 * t by omega]
    unfold HoareLoop3CoherentCopies.act
    simp only [HoareLoop3CopyContract.values, Bool.false_eq_true, ite_false, ite_true]
    generalize v "k" * v "w3" = Q at *
    generalize v "j" * v "w3" = P at *
    rw [cascActS_at _ _ _ _ _ _ t hlo
      (fun i k hi hk ↦ by simp; omega)
      (fun i k hi hk hne ↦ by simp; omega)]
    simp only [Nat.one_mul]
    rw [cascActS_off _ _ _ _ _ _ _ (fun i hi ↦ by simp; omega),
      cascActS_off _ _ _ _ _ _ _ (fun i hi ↦ by simp; omega),
      ga t (by omega), gy t hlo]
    simp
  · rw [ite_eq_right hlo]
    obtain ⟨i, rfl⟩ : ∃ i, t = v "w3" + i := ⟨t - v "w3", by omega⟩
    show HoareLoop3CoherentCopies.act v false (HoareLoop3CoherentCopies.act v true g)
      (v "addrBase" + (v "w3" + i)) = _
    unfold HoareLoop3CoherentCopies.act
    simp only [HoareLoop3CopyContract.values, Bool.false_eq_true, ite_false, ite_true]
    generalize v "k" * v "w3" = Q at *
    generalize v "j" * v "w3" = P at *
    rw [cascActS_off _ _ _ _ _ _ _ (fun i hi ↦ by simp; omega),
      show v "addrBase" + (v "w3" + i) = (v "addrBase" + v "w3") + 1 * i by omega,
      cascActS_at _ _ _ _ _ _ i (by omega)
        (fun i k hi hk ↦ by simp; omega)
        (fun i k hi hk hne ↦ by simp; omega)]
    simp only [Nat.one_mul]
    rw [show v "addrBase" + v "w3" + i = v "addrBase" + (v "w3" + i) by omega,
      ga _ (by omega), gx i (by omega), show v "w3" + i - v "w3" = i by omega]
    simp

end FormalRV.Audit.Gidney2025.HoareUnloop3StepCells


set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3StepCells

open Matrix FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter FormalRV.QParamSpec.BasisCascade
open FormalRV.QParam.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareLookupWriters (clearBand clearBand_mem clearBand_notMem)
open HoareUnloop3StepLowering
open FormalRV.QParamSpec.Hoare (fit_app)
open HoareModAddBackChain (wrap result)
open HoareModAddBackFamily (label)
open ReadoutGraphSupport (Meets)
open HoareAddNoCarryLabels (addAct final_read final_target_sum final_carry final_rest)
open scoped BigOperators ComplexOrder

/-! ### The step's output label, region by region -/

/-- The first lookup and the subtraction keep every wire off the helper block and the products. -/
theorem lsLabel_keep2 (v : String → Nat) (h : Layout v) (aenv : ArrEnv) (f : Nat → Bool)
    (hpp : ∀ k < 2 ^ (2 * v "w3"), f (v "ppBase" + k) = false)
    (hrec : ∀ k < lkRecords v, f (v "cb" + k) = false)
    (hcar : ∀ k < v "ell" + 1, f (v "helpBase" + (3 * k + 2)) = false)
    (q : Nat) (hq : q < v "dim")
    (hlo : q < v "ppBase" ∨ v "ppBase" + 2 ^ (2 * v "w3") ≤ q)
    (hrc : q < v "cb" ∨ v "cb" + lkRecords v ≤ q)
    (hhelp : q < v "helpBase" ∨ v "helpBase" + 3 * (v "ell" + 1) ≤ q) :
    lsLabel v aenv f q = f q := by
  let lv := lookupValues v (v "tOff") (v "cb")
  have hh := h.help_addr; have ha := h.addr_pp; have hpt := h.pp_top; have hct := h.top_cb
  have hd := h.pp_dim; have he2 := h.ell2
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hcb : v "ppBase" + 2 ^ (2 * v "w3") ≤ v "cb" := hpt.trans hct
  have hfit : v "cb" + lkRecords v ≤ v "dim" := by
    have hf := recSub_fit v h (release v, false)
      ((mem_zeroBandCells _ _ _).mpr ⟨0, by omega, by simp⟩)
    simp only at hf
    have hlk : release v = v "cb" + lkRecords v := by unfold release lkRecords; omega
    omega
  have hl := lookup_layout v h (v "tOff") (v "cb") hcb hfit
  have keepLk (w : Nat) (hw : w < v "dim")
      (hwp : w < v "ppBase" ∨ v "ppBase" + 2 ^ (2 * v "w3") ≤ w)
      (hwr : ∀ j < v "ell" + 1, w ≠ v "helpBase" + 3 * j) :
      HoareLookupConsume.familyLabel false lv (arrAt aenv "Tanf")
        (HoareLookupConsume.canonical lv f) w = f w :=
    HoareLookupConsume.canonical_output_off lv hl (arrAt aenv "Tanf") f hpp hrec w hw
      (by change w < v "ppBase" ∨ v "ppBase" + 2 ^ (2 * v "w3") ≤ w; omega)
      (fun j hj ↦ by change j < v "ell" + 1 at hj; change w ≠ v "helpBase" + 3 * j; exact hwr j hj)
  have hc : ∀ j, j ≤ v "ell" - 1 + 1 → HoareLookupConsume.familyLabel false lv (arrAt aenv "Tanf")
      (HoareLookupConsume.canonical lv f) (v "helpBase" + 3 * j + 2) = false := fun j hj ↦ by
    rw [keepLk _ (by omega) (Or.inl (by omega)) (fun i hi ↦ by omega)]
    simpa only [Nat.add_assoc] using hcar j (by omega)
  unfold lsLabel
  rw [final_rest _ _ _ hc q (fun j hj ↦ by omega)]
  exact keepLk q hq hlo (fun j hj ↦ by omega)

/-- The flag-corrected side keeps every off-band wire outside the helper block. -/
theorem s14_keep (v : String → Nat) (h : Layout v) (r : Fin (2 ^ (v "ell" + 1)))
    (m : Fin (2 ^ 1)) (u : Nat → Bool) (w : Nat) (hw : w < v "dim")
    (hB : w < v "cb" ∨ v "cb" + bandWidth v ≤ w)
    (hhelp : w < v "helpBase" ∨ v "helpBase" + 3 * (v "ell" + 1) ≤ w) (hfl : w ≠ flag v) :
    s14LabelL v r m u w = u w := by
  have hh := h.help_addr; have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hrel : release v = v "cb" + lkRecords v := by unfold release lkRecords; omega
  have hbw : release v + 3 * v "ell" + 3 ≤ v "cb" + bandWidth v := by
    unfold bandWidth; unfold release; omega
  unfold s14LabelL
  rw [update_neq _ _ _ _ (by unfold fixup; omega)]
  unfold s14gL label HoareConstAddCoherent.labIn
  have hfl' : w ≠ v "helpBase" + ModAddBackRow.flagW (v "ell") := by
    unfold ModAddBackRow.flagW; unfold flag at hfl; omega
  rw [ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by simp only [true_and]; exact hfl'),
    ite_eq_right (by omega), testBit_bitWord _ _ _ hw,
    HoareXReadoutInstrument.branch_off _ _ _ _ _ _ _ (fun k hk ↦ by omega) (fun k hk ↦ by omega)]

/-- Off the step's record band, statement 15's selected side is the flag-corrected side. -/
theorem s15_sel (v : String → Nat) (h : Layout v) (aenv : ArrEnv)
    (m2 r : Fin (2 ^ (v "ell" + 1))) (m : Fin (2 ^ 1)) (u : Nat → Bool)
    (hu : Meets (extCells v) u) (w : Nat) (hw : w < v "dim")
    (hB : w < v "cb" ∨ v "cb" + bandWidth v ≤ w) :
    s15LabelL v aenv (Sum.inl (m2, (r, m))) u w = s14LabelL v r m u w := by
  have hh := h.help_addr; have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hrel : release v = v "cb" + lkRecords v := by unfold release lkRecords; omega
  have hrecs : records v = release v + lkRecords v := by unfold records release lkRecords; omega
  have hbw : records v + 5 * v "ell" + 5 ≤ v "cb" + bandWidth v := by
    unfold bandWidth records; omega
  show HoareXReadoutInstrument.branch (v "helpBase") 3 (rec2 v) (v "ell" + 1) m2.val
    (out2 v aenv (s14LabelL v r m u)) w = s14LabelL v r m u w
  have hpost := s14_transfer v h r m u hu
  obtain ⟨_, hr0, _, _, _⟩ := s14LabelL_facts v h r m u
  by_cases hd : ∃ k < v "ell" + 1, w = v "helpBase" + 3 * k
  · obtain ⟨k, hk, rfl⟩ := hd
    rw [HoareXReadoutInstrument.branch_data _ _ _ _ _ _ (by decide)
        (fun a b _ _ ↦ by unfold rec2; omega) k hk, hr0 k hk]
  have hd' : ∀ k < v "ell" + 1, w ≠ v "helpBase" + 3 * k := fun k hk he ↦ hd ⟨k, hk, he⟩
  rw [HoareXReadoutInstrument.branch_off _ _ _ _ _ _ _ hd' (fun k hk ↦ by unfold rec2; omega)]
  by_cases hpp : v "ppBase" ≤ w ∧ w < v "ppBase" + 2 ^ (2 * v "w3")
  · obtain ⟨j, hj, rfl⟩ : ∃ j < 2 ^ (2 * v "w3"), w = v "ppBase" + j :=
      ⟨w - v "ppBase", by omega, by omega⟩
    have e1 : out2 v aenv (s14LabelL v r m u) (v "ppBase" + j) = false :=
      HoareLookupWriters.label_pp (lookup2Values v) _ _ _ j hj
    rw [e1]
    exact (hpost (v "ppBase" + j, false) (by
      have hm : (v "ppBase" + j, false) ∈ ppZ v := (mem_zeroBandCells _ _ _).mpr ⟨j, hj, rfl⟩
      simp only [postCells, List.mem_append]; tauto)).symm
  · exact out2_off v h aenv _ hpost w hw (by omega) hd'

theorem foldl_setAt_congr (b : Nat × Nat → Bool) : ∀ (L : List (Nat × Nat)) (f g : Nat → Bool)
    (w : Nat), f w = g w →
    L.foldl (fun h p ↦ setAt h p.1 (b p)) f w = L.foldl (fun h p ↦ setAt h p.1 (b p)) g w := by
  intro L
  induction L with
  | nil => intro f g w h; exact h
  | cons p L ih =>
    intro f g w h
    simp only [List.foldl_cons]
    apply ih
    simp only [setAt]
    split <;> simp_all

theorem writeBits_congr_at (ws : List Nat) (n : Nat) (f g : Nat → Bool) (w : Nat)
    (h : f w = g w) : writeBits ws n f w = writeBits ws n g w :=
  foldl_setAt_congr (fun p ↦ Nat.testBit n p.2) _ f g w h

section outRegions
variable (v : String → Nat) (h : Layout v) (m z x y o : Nat)
include h

theorem outLabel_pp (k : Nat) (hk : k < 2 ^ (2 * v "w3")) :
    outLabel v m z x y o (v "ppBase" + k) = false := by
  have := h.help_addr; have := h.addr_pp; have := h.pp_top; have := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  unfold outLabel flag
  rw [wb1_off _ _ _ _ (by omega), cb1_off _ _ _ (by omega), cb_off _ _ _ _ _ (fun i _ ↦ by omega),
    wbs_off _ _ _ _ _ _ (fun i _ ↦ by omega), cb_off _ _ _ _ _ (fun i _ ↦ by omega)]
  simpa using cb_on (v "ppBase") 1 _ k _ hk

theorem outLabel_rail0 (k : Nat) (hk : k < v "ell" + 1) :
    outLabel v m z x y o (v "helpBase" + 3 * k) = false := by
  have := h.help_addr; have := h.addr_pp; have := h.pp_top; have := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  unfold outLabel flag
  rw [wb1_off _ _ _ _ (by omega), cb1_off _ _ _ (by omega), cb_off _ _ _ _ _ (fun i _ ↦ by omega),
    wbs_off _ _ _ _ _ _ (fun i _ ↦ by omega)]
  exact cb_on _ 3 _ k _ hk

theorem outLabel_rail1 (k : Nat) (hk : k < v "ell" + 1) :
    outLabel v m z x y o (v "helpBase" + 1 + 3 * k) = o.testBit k := by
  have := h.help_addr; have := h.addr_pp; have := h.pp_top; have := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  unfold outLabel flag
  rw [wb1_off _ _ _ _ (by omega), cb1_off _ _ _ (by omega), cb_off _ _ _ _ _ (fun i _ ↦ by omega)]
  exact writeBits_stride_at _ 3 o (by decide) _ _ k hk

theorem outLabel_rail2 (k : Nat) (hk : k < v "ell" + 1) :
    outLabel v m z x y o (v "helpBase" + 2 + 3 * k) = false := by
  have := h.help_addr; have := h.addr_pp; have := h.pp_top; have := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  unfold outLabel flag
  rw [wb1_off _ _ _ _ (by omega), cb1_off _ _ _ (by omega)]
  exact cb_on _ 3 _ k _ hk

theorem outLabel_flag : outLabel v m z x y o (flag v) = false := by
  have := h.help_addr; have := h.addr_pp; have := h.pp_top; have := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  unfold outLabel flag
  rw [wb1_off _ _ _ _ (by omega)]
  exact cb1_on _ _

theorem outLabel_addr (t : Nat) (ht : t < 2 * v "w3") :
    outLabel v m z x y o (v "addrBase" + t) = false := by
  have := h.help_addr; have := h.addr_pp; have := h.pp_top; have := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  unfold outLabel flag
  rw [wb1_off _ _ _ _ (by omega), cb1_off _ _ _ (by omega), cb_off _ _ _ _ _ (fun i _ ↦ by omega),
    wbs_off _ _ _ _ _ _ (fun i _ ↦ by omega), cb_off _ _ _ _ _ (fun i _ ↦ by omega),
    cb_off _ _ _ _ _ (fun i _ ↦ by omega)]
  simpa using cb_on (v "addrBase") 1 _ t _ ht

/-- On every plain wire off the record band the entry and exit labels agree. -/
theorem in_out_agree (acc w : Nat) (hw : w < v "dim") (hB : w < v "cb" ∨ v "cb" + bandWidth v ≤ w)
    (hs : w ≠ v "cb" + v "rOff") (hfl : w ≠ flag v)
    (hr : w < v "helpBase" ∨ v "helpBase" + 3 * (v "ell" + 1) ≤ w)
    (hpp : w < v "ppBase" ∨ v "ppBase" + 2 ^ (2 * v "w3") ≤ w)
    (had : w < v "addrBase" ∨ v "addrBase" + 2 * v "w3" ≤ w) :
    inLabel v m z x y acc w = outLabel v m z x y o w := by
  have := h.help_addr; have := h.addr_pp; have := h.pp_top; have := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  unfold inLabel outLabel flag
  unfold flag at hfl
  repeat (first
    | rw [wb1_off _ _ _ _ hs] | rw [cb1_off _ _ _ hfl]
    | rw [cb_off _ _ _ _ _ (fun i _ ↦ by omega)]
    | rw [wbs_off (v "helpBase" + 1) 3 _ _ _ _ (fun i _ ↦ by omega)]
    | fail "no outer layer")
  apply writeBits_congr_at
  apply writeBits_congr_at
  rcases hB with hlo | hhi
  · rw [wbs_off (v "cb" + bandWidth v) 1 _ _ _ _ (fun i _ ↦ by omega)]
    have e1 := writeBits_stride_at 0 1 z (by decide) (v "dim") (fun _ ↦ false) w hw
    have e2 := writeBits_stride_at 0 1 z (by decide) (v "cb") (fun _ ↦ false) w hlo
    simp only [Nat.zero_add, Nat.one_mul] at e1 e2
    rw [e1, e2]
  · have e1 := writeBits_stride_at 0 1 z (by decide) (v "dim") (fun _ ↦ false) w hw
    have e2 := writeBits_stride_at (v "cb" + bandWidth v) 1 (z >>> (v "cb" + bandWidth v))
      (by decide) (v "dim" - (v "cb" + bandWidth v))
      (writeBits (strideWires 0 1 (v "cb")) z (fun _ ↦ false)) (w - (v "cb" + bandWidth v))
      (by omega)
    simp only [Nat.zero_add, Nat.one_mul] at e1 e2
    rw [show v "cb" + bandWidth v + (w - (v "cb" + bandWidth v)) = w by omega,
      Nat.testBit_shiftRight, show v "cb" + bandWidth v + (w - (v "cb" + bandWidth v)) = w by
        omega] at e2
    rw [e1, e2]

end outRegions

section digitBits
variable (v : String → Nat) (h : Layout v) (m z x y acc : Nat)
include h

theorem inLabel_resBit (i : Nat) (hi : i < v "w3") :
    inLabel v m z x y acc (v "resBase" + 3 * (v "k" * v "w3") + 1 + 3 * i) = y.testBit i := by
  have hrh := h.res_help
  have ek : 3 * (v "k" + 1) * v "w3" = 3 * (v "k" * v "w3") + 3 * v "w3" := by ring
  rw [ek] at hrh
  exact inLabel_digit v h _ _ _ _ _ "resBase" "k" _ i hi (by omega)
    (writeBits_stride_at _ 3 _ (by decide) _ _ i hi)

theorem inLabel_dlogBit (i : Nat) (hi : i < v "w3") :
    inLabel v m z x y acc (v "dlogBase" + 3 * (v "j" * v "w3") + 1 + 3 * i) = x.testBit i := by
  have hdr := h.dlog_res
  have hrh := h.res_help
  have ej : 3 * (v "j" + 1) * v "w3" = 3 * (v "j" * v "w3") + 3 * v "w3" := by ring
  have ek : 3 * (v "k" + 1) * v "w3" = 3 * (v "k" * v "w3") + 3 * v "w3" := by ring
  rw [ej] at hdr
  rw [ek] at hrh
  exact inLabel_digit v h _ _ _ _ _ "dlogBase" "j" _ i hi (by omega) (by
    generalize v "k" * v "w3" = Q at *
    generalize v "j" * v "w3" = P at *
    rw [wbs_off _ _ _ _ _ _ (fun i' _ ↦ by omega)]
    exact writeBits_stride_at _ 3 _ (by decide) _ _ i hi)

end digitBits

/-- The uncopy clears an address that holds the XOR of the two copied digits. -/
theorem uncopied_addr (v : String → Nat) (h : Layout v) (G : Nat → Bool)
    (hlo : ∀ i < v "w3",
      G (v "addrBase" + i) = G (v "resBase" + 3 * (v "k" * v "w3") + 1 + 3 * i))
    (hhi : ∀ i < v "w3",
      G (v "addrBase" + v "w3" + i) = G (v "dlogBase" + 3 * (v "j" * v "w3") + 1 + 3 * i))
    (t : Nat) (ht : t < 2 * v "w3") :
    HoareLoop3CoherentCopies.uncopied v G (v "addrBase" + t) = false := by
  have := h.help_addr; have := h.addr_pp
  have hdr := h.dlog_res
  have hrh := h.res_help
  have ej : 3 * (v "j" + 1) * v "w3" = 3 * (v "j" * v "w3") + 3 * v "w3" := by ring
  have ek : 3 * (v "k" + 1) * v "w3" = 3 * (v "k" * v "w3") + 3 * v "w3" := by ring
  rw [ej] at hdr
  rw [ek] at hrh
  unfold HoareLoop3CoherentCopies.uncopied HoareLoop3CoherentCopies.act
  simp only [HoareLoop3CopyContract.values, Bool.false_eq_true, ite_false, ite_true]
  by_cases hlow : t < v "w3"
  · rw [cascActS_off _ _ _ _ _ _ _ (fun i hi ↦ by simp; omega),
      show v "addrBase" + t = v "addrBase" + 1 * t by omega,
      cascActS_at _ _ _ _ _ _ t hlow
        (fun i k hi hk ↦ by simp; omega)
        (fun i k hi hk hne ↦ by simp; omega)]
    simp only [Nat.one_mul]
    rw [hlo t hlow]
    simp
  · obtain ⟨i, rfl⟩ : ∃ i, t = v "w3" + i := ⟨t - v "w3", by omega⟩
    rw [show v "addrBase" + (v "w3" + i) = (v "addrBase" + v "w3") + 1 * i by omega,
      cascActS_at _ _ _ _ _ _ i (by omega)
        (fun i k hi hk ↦ by simp; omega)
        (fun i k hi hk hne ↦ by simp; omega)]
    simp only [Nat.one_mul]
    rw [cascActS_off _ _ _ _ _ _ _ (fun i' hi' ↦ by simp; omega),
      cascActS_off _ _ _ _ _ _ _ (fun i' hi' ↦ by simp; omega),
      hhi i (by omega)]
    simp

/-- Off the step's record band, the step's output label is the row's exit label. -/
theorem out_label (v : String → Nat) (h : Layout v) (aenv : ArrEnv) (tb : Nat → Nat)
    (T : Tables v aenv tb) (p : Member) (hp : p ∈ famIdx v) (q0 : R15 v) (w : Nat)
    (hw : w < v "dim") (hB : w < v "cb" ∨ v "cb" + bandWidth v ≤ w) :
    HoareLoop3CoherentCopies.uncopied v (s15LabelL v aenv q0 (lsLabel v aenv (famLab v p))) w =
      outLabel v (v "m") p.1 p.2.1 p.2.2.1
        (result (v "ell") (v "modulus") (swOf v aenv p)) w := by
  have hmem := hp
  simp only [famIdx, Finset.mem_product, Finset.mem_range] at hmem
  obtain ⟨_, hx, hy, hacc⟩ := hmem
  obtain ⟨hpp, hrec, hin, hcl, _⟩ := family_premises v h p hacc T.mod_le
  have hh := h.help_addr; have ha := h.addr_pp; have hpt := h.pp_top; have hct := h.top_cb
  have hsa := h.slot_above; have hst := h.slot_top; have hrd := h.rec_dim
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hdr := h.dlog_res
  have hrh := h.res_help
  have ej : 3 * (v "j" + 1) * v "w3" = 3 * (v "j" * v "w3") + 3 * v "w3" := by ring
  have ek : 3 * (v "k" + 1) * v "w3" = 3 * (v "k" * v "w3") + 3 * v "w3" := by ring
  rw [ej] at hdr
  rw [ek] at hrh
  have hlkb : lkRecords v ≤ bandWidth v := by unfold lkRecords bandWidth; omega
  have hL : Meets (extCells v) (lsLabel v aenv (famLab v p)) :=
    lsLabel_meets v h aenv (fun _ ↦ 0) _ hpp hrec hin
      (fun q hq ↦ hcl q (by simp only [List.mem_append] at hq ⊢; tauto))
  obtain ⟨r, m, hsel⟩ : ∃ r m, ∀ w' < v "dim", (w' < v "cb" ∨ v "cb" + bandWidth v ≤ w') →
      s15LabelL v aenv q0 (lsLabel v aenv (famLab v p)) w' =
        s14LabelL v r m (lsLabel v aenv (famLab v p)) w' := by
    rcases q0 with ⟨m2, r, m⟩ | ⟨r, m⟩
    · exact ⟨r, m, fun w' hw' hB' ↦ s15_sel v h aenv m2 r m _ hL w' hw' hB'⟩
    · exact ⟨r, m, fun _ _ _ ↦ rfl⟩
  have hpost := s14_transfer v h r m _ hL
  obtain ⟨_, hr0, hr1, _, _⟩ := s14LabelL_facts v h r m (lsLabel v aenv (famLab v p))
  have hcar : ∀ k < v "ell" + 1, famLab v p (v "helpBase" + (3 * k + 2)) = false := hin.1
  have h0 : ∀ k < v "ell" + 1, famLab v p (v "helpBase" + 3 * k) = false := fun k hk ↦ by
    simpa using! hin.2.2.2 k hk
  have hAW := famLab_addrW v h p hx hy
  have hacW : accW v (lsLabel v aenv (famLab v p)) = swOf v aenv p := by
    rw [lsLabel_accW v h aenv _ hpp hrec h0 hcar, hAW, famLab_accW v h p]
    unfold swOf
    have hle := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (Nat.le_succ (v "ell"))
    rw [Nat.mod_eq_of_lt (show p.2.2.2 < 2 ^ (v "ell" + 1) by have := T.mod_le; omega),
      Nat.add_comm]
  have keep (q : Nat) (hq : q < v "dim") (hqB : q < v "cb" ∨ v "cb" + bandWidth v ≤ q)
      (hqh : q < v "helpBase" ∨ v "helpBase" + 3 * (v "ell" + 1) ≤ q) (hqf : q ≠ flag v)
      (hqp : q < v "ppBase" ∨ v "ppBase" + 2 ^ (2 * v "w3") ≤ q) :
      s15LabelL v aenv q0 (lsLabel v aenv (famLab v p)) q = famLab v p q := by
    rw [hsel q hq hqB, s14_keep v h r m _ q hq hqB hqh hqf,
      lsLabel_keep2 v h aenv _ hpp hrec hcar q hq hqp (by omega) hqh]
  by_cases hA : v "addrBase" ≤ w ∧ w < v "addrBase" + 2 * v "w3"
  · obtain ⟨t, ht, rfl⟩ : ∃ t < 2 * v "w3", w = v "addrBase" + t :=
      ⟨w - v "addrBase", by omega, by omega⟩
    rw [outLabel_addr v h _ _ _ _ _ t ht]
    have hbits := (bitWord_eq_iff _ _ _ (by
      rw [two_mul, pow_add]; nlinarith)).mp hAW
    have gA (s : Nat) (hs : s < 2 * v "w3") :
        s15LabelL v aenv q0 (lsLabel v aenv (famLab v p)) (v "addrBase" + s) =
          (p.2.2.1 + 2 ^ v "w3" * p.2.1).testBit s := by
      rw [keep _ (by omega) (by omega) (by omega) (by unfold flag; omega) (by omega)]
      exact hbits s hs
    have gD (q : Nat) (hq : q + 1 ≤ v "helpBase") :
        s15LabelL v aenv q0 (lsLabel v aenv (famLab v p)) q =
          inLabel v (v "m") p.1 p.2.1 p.2.2.1 p.2.2.2 q := by
      rw [keep _ (by omega) (by omega) (by omega) (by unfold flag; omega) (by omega)]
      exact HoareLoop3CoherentCopies.copied_off v _ q (Or.inl (by omega))
    apply uncopied_addr v h _ _ _ t ht
    · intro i hi
      rw [gA i (by omega), gD _ (by nlinarith), inLabel_resBit v h _ _ _ _ _ i hi,
        Nat.add_comm p.2.2.1, Nat.testBit_two_pow_mul_add _ hy, ite_eq_left hi]
    · intro i hi
      rw [show v "addrBase" + v "w3" + i = v "addrBase" + (v "w3" + i) by omega,
        gA _ (by omega), gD _ (by nlinarith), inLabel_dlogBit v h _ _ _ _ _ i hi,
        Nat.add_comm p.2.2.1, Nat.testBit_two_pow_mul_add _ hy, ite_eq_right (by omega),
        show v "w3" + i - v "w3" = i by omega]
  rw [HoareLoop3CoherentCopies.uncopied_off v _ w (by omega)]
  by_cases hP : v "ppBase" ≤ w ∧ w < v "ppBase" + 2 ^ (2 * v "w3")
  · obtain ⟨k, hk, rfl⟩ : ∃ k < 2 ^ (2 * v "w3"), w = v "ppBase" + k :=
      ⟨w - v "ppBase", by omega, by omega⟩
    rw [hsel _ hw hB, outLabel_pp v h _ _ _ _ _ k hk]
    exact hpost (v "ppBase" + k, false) (by
      have hm : (v "ppBase" + k, false) ∈ ppZ v := (mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩
      simp only [postCells, List.mem_append]; tauto)
  by_cases hH : v "helpBase" ≤ w ∧ w < v "helpBase" + 3 * (v "ell" + 1)
  · rw [hsel _ hw hB]
    obtain ⟨k, c, hc, hk, rfl⟩ : ∃ k c, c < 3 ∧ k < v "ell" + 1 ∧ w = v "helpBase" + c + 3 * k :=
      ⟨(w - v "helpBase") / 3, (w - v "helpBase") % 3, Nat.mod_lt _ (by decide),
        by omega, by omega⟩
    interval_cases c
    · rw [show v "helpBase" + 0 + 3 * k = v "helpBase" + 3 * k by omega, hr0 k hk,
        outLabel_rail0 v h _ _ _ _ _ k hk]
    · rw [show v "helpBase" + 1 + 3 * k = v "helpBase" + (3 * k + 1) by omega, hr1 k hk,
        hacW, show v "helpBase" + (3 * k + 1) = v "helpBase" + 1 + 3 * k by omega,
        outLabel_rail1 v h _ _ _ _ _ k hk]
    · rw [outLabel_rail2 v h _ _ _ _ _ k hk]
      exact hpost (v "helpBase" + 2 + 3 * k, false) (by
        have hm : (v "helpBase" + 2 + 3 * k, false) ∈ carryZ v :=
          (FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells _ _ _ _ _).mpr
            ⟨k, hk, by simp⟩
        simp only [postCells, List.mem_append]; tauto)
  by_cases hF : w = flag v
  · subst hF
    rw [hsel _ hw hB, outLabel_flag v h]
    exact hpost (flag v, false) (by
      have hm : (flag v, false) ∈ flagC v := by simp [flagC]
      simp only [postCells, List.mem_append]; tauto)
  rw [keep w hw hB (by omega) hF (by omega), famLab,
    HoareLoop3CoherentCopies.copied_off v _ w (by omega)]
  by_cases hS : w = v "cb" + v "rOff"
  · subst hS
    rw [inLabel_saved v h]
    unfold outLabel
    exact (wb1_on _ _ _).symm
  · exact in_out_agree v h _ _ _ _ _ _ w hw hB hS hF (by omega) (by omega) (by omega)

#verify_clean lsLabel_keep2
#verify_clean s14_keep
#verify_clean s15_sel
#verify_clean in_out_agree
#verify_clean uncopied_addr
#verify_clean out_label

end FormalRV.Audit.Gidney2025.HoareUnloop3StepCells


set_option autoImplicit false
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3StepCells

open Matrix FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.QParam.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open HoareLookupWriters (clearBand clearBand_mem clearBand_notMem)
open ResourceProof (gDefs gCmpReq)
open HoareUnloop3StepLowering
open FormalRV.QParamSpec.Hoare (fit_app)
open HoareModAddBackChain (wrap result)
open ReadoutGraphSupport (Meets)
open HoareLoop4LawNumeric (bind_values)
open scoped BigOperators ComplexOrder

end FormalRV.Audit.Gidney2025.HoareUnloop3StepCells
