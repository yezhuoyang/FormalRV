import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Halves.HoareUnloop3StepUse

/-!
# gUnloop3HalfA member label and the trip row on it

This module defines the `gUnloop3HalfA` member label `hLab` (its parsed `ensures` writers at an accumulator),
reads the half's geometry `HLay` from its parsed `requires` (`hlay_of_facts`), and shows what each trip's
parsed step row does to the label: it meets the row's cells (`hLab_meets`), and the row's exit label is the
half's label at the next accumulator (`outL_hLab`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace FormalRV.Audit.Gidney2025.HoareUnloop3Coherent

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareUnloop3StepCells (Member famIdx inLabel outLabel swOf Layout bandWidth)
open HoareUnloop3StepLowering (flag)
open HoareUnloop3HalfLowering (trip)
open HoareUnloop3HalfCells (StepReq)
open HoareLookupWriters (clearBand)
open HoareConstAddCoherent (writeBits_ite1 writeBits_ite3)
open ReadoutGraphSupport (Meets)

/-! ### The half's geometry -/

/-- The half's record-band end. -/
def hEnd (v : String → Nat) : Nat := v "cb" + v "W3b" * bandWidth v
/-- The half's spare saved slot. -/
def slotA (v : String → Nat) : Nat := v "recBase" + (v "W3a" - 2) * v "W3b"
/-- The half's exponent window. -/
def dlogLo (v : String → Nat) : Nat := v "dlogBase" + 3 * ((v "W3a" - 1 - v "u2") * v "w3") + 1

structure HLay (v : String → Nat) : Prop where
  ell2 : 2 ≤ v "ell"
  w_pos : 0 < v "w3"
  wb_pos : 0 < v "W3b"
  mod2 : 2 ≤ v "modulus"
  mod_le : v "modulus" ≤ 2 ^ v "ell"
  j2 : 2 ≤ v "W3a" - 1 - v "u2"
  dlog_res : dlogLo v + 3 * v "w3" ≤ v "resBase" + 1
  res_help : v "resBase" + 3 * (v "W3b" * v "w3") ≤ v "helpBase"
  help_addr : v "helpBase" + 3 * (v "ell" + 2) ≤ v "addrBase"
  addr_pp : v "addrBase" + 2 * v "w3" ≤ v "ppBase"
  pp_top : v "ppBase" + 2 ^ (2 * v "w3") ≤ v "top"
  top_cb : v "top" ≤ v "cb"
  slot_hi : hEnd v ≤ slotA v
  slot_top : slotA v < v "recTop"
  rec_dim : v "recTop" ≤ v "dim"

/-- Every geometry fact at once, with the definitional equations and the power bound omega
needs. -/
theorem HLay.all {v : String → Nat} (h : HLay v) :
    2 ≤ v "ell" ∧ 0 < v "w3" ∧ 0 < v "W3b" ∧ 2 ≤ v "modulus" ∧
    2 ≤ v "W3a" - 1 - v "u2" ∧ dlogLo v + 3 * v "w3" ≤ v "resBase" + 1 ∧
    v "resBase" + 3 * (v "W3b" * v "w3") ≤ v "helpBase" ∧
    v "helpBase" + 3 * (v "ell" + 2) ≤ v "addrBase" ∧
    v "addrBase" + 2 * v "w3" ≤ v "ppBase" ∧ v "ppBase" + 2 ^ (2 * v "w3") ≤ v "top" ∧
    v "top" ≤ v "cb" ∧ hEnd v ≤ slotA v ∧ slotA v < v "recTop" ∧ v "recTop" ≤ v "dim" ∧
    2 * v "w3" < 2 ^ (2 * v "w3") ∧
    flag v = v "helpBase" + 3 * (v "ell" + 1) + 2 ∧
    hEnd v = v "cb" + v "W3b" * bandWidth v ∧
    dlogLo v = v "dlogBase" + 3 * ((v "W3a" - 1 - v "u2") * v "w3") + 1 :=
  ⟨h.ell2, h.w_pos, h.wb_pos, h.mod2, h.j2, h.dlog_res, h.res_help, h.help_addr, h.addr_pp,
    h.pp_top, h.top_cb, h.slot_hi, h.slot_top, h.rec_dim, Nat.lt_two_pow_self, rfl, rfl, rfl⟩

section tripNames
variable (v : String → Nat) (k : Nat)
theorem tr_w3 : trip v false k "w3" = v "w3" := rfl
theorem tr_ell : trip v false k "ell" = v "ell" := rfl
theorem tr_modulus : trip v false k "modulus" = v "modulus" := rfl
theorem tr_dlogBase : trip v false k "dlogBase" = v "dlogBase" := rfl
theorem tr_resBase : trip v false k "resBase" = v "resBase" := rfl
theorem tr_addrBase : trip v false k "addrBase" = v "addrBase" := rfl
theorem tr_ppBase : trip v false k "ppBase" = v "ppBase" := rfl
theorem tr_helpBase : trip v false k "helpBase" = v "helpBase" := rfl
theorem tr_dim : trip v false k "dim" = v "dim" := rfl
theorem tr_top : trip v false k "top" = v "top" := rfl
theorem tr_recTop : trip v false k "recTop" = v "recTop" := rfl
theorem tr_W3b : trip v false k "W3b" = v "W3b" := rfl
theorem tr_j : trip v false k "j" = v "W3a" - 1 - v "u2" := rfl
theorem tr_k : trip v false k "k" = v "W3b" - 1 - k := rfl
theorem tr_cb : trip v false k "cb" = v "cb" + k * bandWidth v := rfl
theorem tr_rOff : trip v false k "rOff" = slotA v - (v "cb" + k * bandWidth v) := rfl
theorem tr_bw : bandWidth (trip v false k) = bandWidth v := rfl
theorem tr_flag : flag (trip v false k) = flag v := rfl
end tripNames

theorem tr_slot (v : String → Nat) (h : HLay v) (k : Nat) (hk : k < v "W3b") :
    trip v false k "cb" + trip v false k "rOff" = slotA v := by
  rw [tr_cb, tr_rOff]
  have := h.slot_hi
  have hks : k * bandWidth v + bandWidth v ≤ v "W3b" * bandWidth v := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hk
  unfold hEnd at this
  omega

/-- The half's geometry from its parsed `requires`, read at the first and last trips. -/
theorem hlay_of_facts (v : String → Nat) (tanf tb : Nat → Nat) (hW : 0 < v "W3b")
    (hf : ∀ k2 < v "W3b", TripFacts v tanf tb k2) : HLay v := by
  have h0 := (hf 0 hW).req
  have hl := (hf (v "W3b" - 1) (by omega)).req
  have hmod := (hf 0 hW).mod_le
  have e0 := h0.res_help
  have e1 := h0.dlog_res
  have e2 := hl.slot_above
  rw [tr_resBase, tr_k, tr_w3, tr_helpBase] at e0
  rw [tr_dlogBase, tr_j, tr_w3, tr_resBase] at e1
  rw [tr_bw, tr_rOff] at e2
  have e3 := hl.slot_top
  rw [tr_cb, tr_rOff, tr_recTop] at e3
  have hrec := h0.rec_dim
  rw [tr_recTop, tr_dim] at hrec
  have hb : 0 < bandWidth v := HoareUnloop3HalfCells.bandWidth_pos v (by
    have := h0.ell2; rwa [tr_ell] at this)
  have hwm : (v "W3b" - 1) * bandWidth v + bandWidth v = v "W3b" * bandWidth v := by
    rw [← Nat.succ_mul]; congr 1; omega
  refine ⟨?_, ?_, hW, ?_, hmod, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := h0.ell2; rwa [tr_ell] at this
  · have := h0.w_pos; rwa [tr_w3] at this
  · have := h0.mod2; rwa [tr_modulus] at this
  · have := h0.j2; rwa [tr_j] at this
  · unfold dlogLo
    have ej : 3 * (v "W3a" - 1 - v "u2" + 1) * v "w3" =
        3 * ((v "W3a" - 1 - v "u2") * v "w3") + 3 * v "w3" := by ring
    rw [ej] at e1; omega
  · have ek : 3 * (v "W3b" - 1 - 0 + 1) * v "w3" = 3 * (v "W3b" * v "w3") := by
      rw [show v "W3b" - 1 - 0 + 1 = v "W3b" by omega]; ring
    rw [ek] at e0; exact e0
  · have := h0.help_addr; rwa [tr_helpBase, tr_ell, tr_addrBase] at this
  · have := h0.addr_pp; rwa [tr_addrBase, tr_w3, tr_ppBase] at this
  · have := h0.pp_top; rwa [tr_ppBase, tr_w3, tr_top] at this
  · have := h0.top_cb; rwa [tr_top, tr_cb, Nat.zero_mul, Nat.add_zero] at this
  · unfold hEnd; omega
  · unfold hEnd at *; omega
  · exact hrec

/-! ### The half's member label -/

/-- The half's member label at spectator `z`, window `x`, residue `r` and accumulator `a`, in
the parsed `ensures` writer order. -/
noncomputable def hLab (v : String → Nat) (z x r a : Nat) : Nat → Bool :=
  clearBand [slotA v] <| clearBand [flag v] <|
  clearBand (strideWires (v "helpBase" + 2) 3 (v "ell" + 1)) <|
  writeBits (strideWires (v "helpBase" + 1) 3 (v "ell" + 1)) a <|
  clearBand (strideWires (v "helpBase") 3 (v "ell" + 1)) <|
  clearBand (strideWires (v "ppBase") 1 (2 ^ (2 * v "w3"))) <|
  clearBand (strideWires (v "addrBase") 1 (2 * v "w3")) <|
  writeBits (strideWires (v "resBase" + 1) 3 (v "W3b" * v "w3")) r <|
  writeBits (strideWires (dlogLo v) 3 (v "w3")) x <|
  writeBits (strideWires (hEnd v) 1 (v "dim" - hEnd v)) (z >>> hEnd v) <|
  writeBits (strideWires 0 1 (v "cb")) z (fun _ ↦ false)

theorem hLab_ite (v : String → Nat) (z x r a q : Nat) :
    hLab v z x r a q =
      if q = slotA v then false
      else if q = flag v then false
      else if v "helpBase" + 2 ≤ q ∧ q < v "helpBase" + 2 + 3 * (v "ell" + 1) ∧
          (q - (v "helpBase" + 2)) % 3 = 0 then false
      else if v "helpBase" + 1 ≤ q ∧ q < v "helpBase" + 1 + 3 * (v "ell" + 1) ∧
          (q - (v "helpBase" + 1)) % 3 = 0 then a.testBit ((q - (v "helpBase" + 1)) / 3)
      else if v "helpBase" ≤ q ∧ q < v "helpBase" + 3 * (v "ell" + 1) ∧
          (q - v "helpBase") % 3 = 0 then false
      else if v "ppBase" ≤ q ∧ q < v "ppBase" + 2 ^ (2 * v "w3") then false
      else if v "addrBase" ≤ q ∧ q < v "addrBase" + 2 * v "w3" then false
      else if v "resBase" + 1 ≤ q ∧ q < v "resBase" + 1 + 3 * (v "W3b" * v "w3") ∧
          (q - (v "resBase" + 1)) % 3 = 0 then r.testBit ((q - (v "resBase" + 1)) / 3)
      else if dlogLo v ≤ q ∧ q < dlogLo v + 3 * v "w3" ∧ (q - dlogLo v) % 3 = 0 then
        x.testBit ((q - dlogLo v) / 3)
      else if hEnd v ≤ q ∧ q < hEnd v + (v "dim" - hEnd v) then
        (z >>> hEnd v).testBit (q - hEnd v)
      else if 0 ≤ q ∧ q < 0 + v "cb" then z.testBit (q - 0) else false := by
  simp only [hLab, clearBand_one_ite, clearBand_ite1, clearBand_ite3, writeBits_ite1,
    writeBits_ite3]

section regions
variable (v : String → Nat) (h : HLay v) (z x r a : Nat)
include h

theorem hLab_slot : hLab v z x r a (slotA v) = false := by
  rw [hLab_ite]; simp

theorem hLab_flag : hLab v z x r a (flag v) = false := by
  have hh := h.all
  rw [hLab_ite]; simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false]

theorem hLab_rail2 (i : Nat) (hi : i < v "ell" + 1) :
    hLab v z x r a (v "helpBase" + 2 + 3 * i) = false := by
  have hh := h.all
  rw [hLab_ite]; simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false]

theorem hLab_rail1 (i : Nat) (hi : i < v "ell" + 1) :
    hLab v z x r a (v "helpBase" + 1 + 3 * i) = a.testBit i := by
  have hh := h.all
  rw [hLab_ite]; simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false]
  congr 1; omega

theorem hLab_rail0 (i : Nat) (hi : i < v "ell" + 1) :
    hLab v z x r a (v "helpBase" + 3 * i) = false := by
  have hh := h.all
  rw [hLab_ite]; simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false]

theorem hLab_pp (t : Nat) (ht : t < 2 ^ (2 * v "w3")) :
    hLab v z x r a (v "ppBase" + t) = false := by
  have hh := h.all
  rw [hLab_ite]; simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false]

theorem hLab_addr (t : Nat) (ht : t < 2 * v "w3") :
    hLab v z x r a (v "addrBase" + t) = false := by
  have hh := h.all
  rw [hLab_ite]; simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false]

theorem hLab_res (i : Nat) (hi : i < v "W3b" * v "w3") :
    hLab v z x r a (v "resBase" + 1 + 3 * i) = r.testBit i := by
  have hh := h.all
  rw [hLab_ite]; simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false]
  congr 1; omega

theorem hLab_dlog (i : Nat) (hi : i < v "w3") :
    hLab v z x r a (dlogLo v + 3 * i) = x.testBit i := by
  have hh := h.all
  rw [hLab_ite]; simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false]
  congr 1; omega

theorem hLab_band (q : Nat) (hq : v "cb" ≤ q ∧ q < hEnd v) : hLab v z x r a q = false := by
  have hh := h.all
  rw [hLab_ite]; simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false]

theorem hLab_out (q : Nat) (hq : v "dim" ≤ q) : hLab v z x r a q = false := by
  have hh := h.all
  rw [hLab_ite]; simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false]

/-- Off the accumulator rail the label does not read the accumulator. -/
theorem hLab_acc (a' q : Nat)
    (hq : ¬ (v "helpBase" + 1 ≤ q ∧ q < v "helpBase" + 1 + 3 * (v "ell" + 1) ∧
      (q - (v "helpBase" + 1)) % 3 = 0)) : hLab v z x r a q = hLab v z x r a' q := by
  rw [hLab_ite, hLab_ite, ite_eq_right hq, ite_eq_right hq]

end regions

/-- The half's assumes label: every named band clear, the spectator on the rest. -/
noncomputable def hInLab (v : String → Nat) (z x r : Nat) : Nat → Bool :=
  clearBand [slotA v] <| clearBand (strideWires (v "cb") 1 (hEnd v - v "cb")) <|
  clearBand [flag v] <|
  clearBand (strideWires (v "helpBase" + 2) 3 (v "ell" + 1)) <|
  clearBand (strideWires (v "helpBase" + 1) 3 (v "ell" + 1)) <|
  clearBand (strideWires (v "helpBase") 3 (v "ell" + 1)) <|
  clearBand (strideWires (v "ppBase") 1 (2 ^ (2 * v "w3"))) <|
  clearBand (strideWires (v "addrBase") 1 (2 * v "w3")) <|
  writeBits (strideWires (v "resBase" + 1) 3 (v "W3b" * v "w3")) r <|
  writeBits (strideWires (dlogLo v) 3 (v "w3")) x <|
  writeBits (strideWires 0 1 (v "dim")) z (fun _ ↦ false)

/-- The assumes label is the ensures label at accumulator `0`. -/
theorem hInLab_eq (v : String → Nat) (h : HLay v) (z x r : Nat) :
    hInLab v z x r = hLab v z x r 0 := by
  have hh := h.all
  funext q
  rw [hLab_ite]
  simp only [hInLab, clearBand_one_ite, clearBand_ite1, clearBand_ite3, writeBits_ite1,
    writeBits_ite3, Nat.zero_testBit]
  by_cases c1 : q = slotA v
  · simp [c1]
  by_cases c2 : v "cb" ≤ q ∧ q < hEnd v
  · simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false]
  by_cases c3 : v "dim" ≤ q
  · simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false]
  by_cases c4 : q < v "cb"
  · simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false, Nat.sub_zero]
  · simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false, Nat.sub_zero]
    rw [Nat.testBit_shiftRight]
    congr 1; omega


/-! ### Each trip on the half's label -/

/-- The trip's residue window. -/
def winR (v : String → Nat) (k r : Nat) : Nat :=
  r / 2 ^ ((v "W3b" - 1 - k) * v "w3") % 2 ^ v "w3"

theorem ks_le (v : String → Nat) (k : Nat) (hk : k < v "W3b") :
    k * bandWidth v + bandWidth v ≤ v "W3b" * bandWidth v := by
  rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hk

theorem kw_le (v : String → Nat) (k : Nat) (hk : 0 < v "W3b") :
    (v "W3b" - 1 - k) * v "w3" + v "w3" ≤ v "W3b" * v "w3" := by
  rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)

section trips
variable (v : String → Nat) (h : HLay v) (k : Nat) (hk : k < v "W3b") (z x r a : Nat)
include h hk

/-- The half's label meets the trip row's cells at saved reading `0`. -/
theorem hLab_meets : Meets (cells (trip v false k) 0) (hLab v z x r a) := by
  have hh := h.all
  have hks := ks_le v k hk
  apply (meets_cells _ 0 _).mpr
  rw [tr_addrBase, tr_w3, tr_ppBase, tr_helpBase, tr_ell, tr_flag, tr_bw, tr_slot v h k hk]
  refine ⟨fun t ht ↦ hLab_addr v h z x r a t ht, fun t ht ↦ hLab_pp v h z x r a t ht,
    fun i hi ↦ hLab_rail0 v h z x r a i hi, fun i hi ↦ hLab_rail2 v h z x r a i hi,
    hLab_flag v h z x r a, fun t ht ↦ ?_, by rw [hLab_slot v h]; rfl⟩
  rw [tr_cb]
  exact hLab_band v h z x r a _ (by omega)

/-- The trip row reads the half's accumulator. -/
theorem hLab_accW (ha : a < 2 ^ (v "ell" + 1)) :
    HoareUnloop3StepCells.accW (trip v false k) (hLab v z x r a) = a := by
  unfold HoareUnloop3StepCells.accW
  rw [tr_helpBase, tr_ell]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < v "ell" + 1
  · rw [testBit_bitWord _ _ _ hi, show v "helpBase" + (3 * i + 1) = v "helpBase" + 1 + 3 * i by
      omega]
    exact hLab_rail1 v h z x r a i hi
  · rw [testBit_bitWord_high _ _ _ (by omega)]
    exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha
      (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm

/-- The trip row reads the half's exponent window. -/
theorem hLab_winX (hx : x < 2 ^ v "w3") :
    winW (hLab v z x r a) (trip v false k "dlogBase" +
      3 * (trip v false k "j" * trip v false k "w3") + 1) (trip v false k "w3") = x := by
  rw [tr_dlogBase, tr_j, tr_w3]
  unfold winW
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < v "w3"
  · rw [testBit_bitWord _ _ _ hi]
    exact hLab_dlog v h z x r a i hi
  · rw [testBit_bitWord_high _ _ _ (by omega)]
    exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx
      (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm

/-- The trip row reads the half's residue window. -/
theorem hLab_winY :
    winW (hLab v z x r a) (trip v false k "resBase" +
      3 * (trip v false k "k" * trip v false k "w3") + 1) (trip v false k "w3") = winR v k r := by
  rw [tr_resBase, tr_k, tr_w3]
  have hkw := kw_le v k (by omega)
  unfold winW winR
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, HoareConstAddCoherent.testBit_div_pow]
  by_cases hi : i < v "w3"
  · rw [testBit_bitWord _ _ _ hi, decide_eq_true hi, Bool.true_and,
      show v "resBase" + 3 * ((v "W3b" - 1 - k) * v "w3") + 1 + 3 * i =
        v "resBase" + 1 + 3 * ((v "W3b" - 1 - k) * v "w3" + i) by ring]
    exact hLab_res v h z x r a _ (by omega)
  · rw [testBit_bitWord_high _ _ _ (by omega), decide_eq_false hi, Bool.false_and]

/-- The trip row's member for the half's label. -/
theorem canon_hLab (hx : x < 2 ^ v "w3") (ha : a < 2 ^ (v "ell" + 1)) :
    canonOf (trip v false k) (hLab v z x r a) =
      (bitWord (hLab v z x r a) (v "dim"), x, winR v k r, a) := by
  unfold canonOf
  rw [hLab_winX v h k hk z x r a hx, hLab_winY v h k hk z x r a, hLab_accW v h k hk z x r a ha,
    tr_dim]

theorem Z_testBit (q : Nat) (hq : q < v "dim") :
    (bitWord (hLab v z x r a) (v "dim")).testBit q = hLab v z x r a q :=
  testBit_bitWord _ _ _ hq

end trips

/-- The exit label of trip `k`, wire by wire, in the half's own values; `s` is the trip's flag
record. -/
theorem outLabel_trip_ite (v : String → Nat) (high : Bool) (k m z x y o q : Nat) {s : Nat}
    (hs : v "cb" + k * bandWidth v + trip v high k "rOff" = s) :
    outLabel (trip v high k) m z x y o q =
      if q = s then m.testBit 0
      else if q = flag v then false
      else if v "helpBase" + 2 ≤ q ∧ q < v "helpBase" + 2 + 3 * (v "ell" + 1) ∧
          (q - (v "helpBase" + 2)) % 3 = 0 then false
      else if v "helpBase" + 1 ≤ q ∧ q < v "helpBase" + 1 + 3 * (v "ell" + 1) ∧
          (q - (v "helpBase" + 1)) % 3 = 0 then o.testBit ((q - (v "helpBase" + 1)) / 3)
      else if v "helpBase" ≤ q ∧ q < v "helpBase" + 3 * (v "ell" + 1) ∧
          (q - v "helpBase") % 3 = 0 then false
      else if v "ppBase" ≤ q ∧ q < v "ppBase" + 2 ^ (2 * v "w3") then false
      else if v "addrBase" ≤ q ∧ q < v "addrBase" + 2 * v "w3" then false
      else if v "resBase" + 3 * ((v "W3b" - 1 - k) * v "w3") + 1 ≤ q ∧
          q < v "resBase" + 3 * ((v "W3b" - 1 - k) * v "w3") + 1 + 3 * v "w3" ∧
          (q - (v "resBase" + 3 * ((v "W3b" - 1 - k) * v "w3") + 1)) % 3 = 0 then
        y.testBit ((q - (v "resBase" + 3 * ((v "W3b" - 1 - k) * v "w3") + 1)) / 3)
      else if v "dlogBase" + 3 * ((v "W3a" - 1 - v "u2") * v "w3") + 1 ≤ q ∧
          q < v "dlogBase" + 3 * ((v "W3a" - 1 - v "u2") * v "w3") + 1 + 3 * v "w3" ∧
          (q - (v "dlogBase" + 3 * ((v "W3a" - 1 - v "u2") * v "w3") + 1)) % 3 = 0 then
        x.testBit ((q - (v "dlogBase" + 3 * ((v "W3a" - 1 - v "u2") * v "w3") + 1)) / 3)
      else if v "cb" + k * bandWidth v + bandWidth v ≤ q ∧
          q < v "cb" + k * bandWidth v + bandWidth v +
            (v "dim" - (v "cb" + k * bandWidth v + bandWidth v)) then
        (z >>> (v "cb" + k * bandWidth v + bandWidth v)).testBit
          (q - (v "cb" + k * bandWidth v + bandWidth v))
      else if 0 ≤ q ∧ q < 0 + (v "cb" + k * bandWidth v) then z.testBit (q - 0) else false := by
  subst hs
  exact outLabel_ite (trip v high k) m z x y o q

/-- On the half's record band below the trip, the trip row's exit label is its spectator
word. -/
theorem outLabel_trip_low (v : String → Nat) (h : HLay v) (k : Nat) (hk : k ≤ v "W3b")
    (m Z X Y o q : Nat) (hq : v "cb" ≤ q ∧ q < v "cb" + k * bandWidth v) :
    outLabel (trip v false k) m Z X Y o q = Z.testBit q := by
  have hh := h.all
  have hkb : k * bandWidth v ≤ v "W3b" * bandWidth v := Nat.mul_le_mul_right _ hk
  have hkw := kw_le v k h.wb_pos
  rw [outLabel_trip_ite v false k _ _ _ _ _ _ rfl, tr_rOff]
  simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false, Nat.sub_zero]

/-- The trip row's exit label reads the spectator word only at the wire itself. -/
theorem outLabel_congr_z (w : String → Nat) (m Z Z' X Y o q : Nat)
    (hz : Z.testBit q = Z'.testBit q) :
    outLabel w m Z X Y o q = outLabel w m Z' X Y o q := by
  rw [outLabel_ite, outLabel_ite]
  refine ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ ?_)
  refine ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ ?_)
  refine ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ ?_)
  refine ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ ?_)
  refine ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ ?_)
  refine ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ ?_)
  refine ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ ?_)
  refine ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ ?_)
  refine ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ ?_)
  refine ite_congr rfl (fun hc ↦ ?_) (fun _ ↦ ?_)
  · rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight,
      show w "cb" + bandWidth w + (q - (w "cb" + bandWidth w)) = q by omega, hz]
  · refine ite_congr rfl (fun _ ↦ ?_) (fun _ ↦ rfl)
    simpa using! hz

/-- The trip row's exit label on the half's label is the half's label at the row's output. -/
theorem outL_hLab (v : String → Nat) (h : HLay v) (k : Nat) (hk : k < v "W3b")
    (z x r a o : Nat) (hx : x < 2 ^ v "w3") (hr : r < 2 ^ (v "W3b" * v "w3")) :
    outLabel (trip v false k) 0 (bitWord (hLab v z x r a) (v "dim")) x (winR v k r) o =
      hLab v z x r o := by
  have hh := h.all
  have hks := ks_le v k hk
  have hkw := kw_le v k (by omega)
  funext q
  by_cases cD : v "dim" ≤ q
  · rw [hLab_out v h _ _ _ _ q cD, outLabel_trip_ite v false k _ _ _ _ _ _ (tr_slot v h k hk)]
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false]
  have hqd : q < v "dim" := by omega
  rw [outLabel_trip_ite v false k _ _ _ _ _ _ (tr_slot v h k hk)]
  by_cases c1 : q = slotA v
  · subst c1
    rw [hLab_slot v h]
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false, Nat.zero_testBit]
  by_cases c4 : v "helpBase" + 1 ≤ q ∧ q < v "helpBase" + 1 + 3 * (v "ell" + 1) ∧
      (q - (v "helpBase" + 1)) % 3 = 0
  · obtain ⟨i, hi, rfl⟩ : ∃ i < v "ell" + 1, q = v "helpBase" + 1 + 3 * i :=
      ⟨(q - (v "helpBase" + 1)) / 3, by omega, by omega⟩
    rw [hLab_rail1 v h z x r o i hi]
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false]
    congr 1; omega
  have hacc : hLab v z x r o q = hLab v z x r a q := hLab_acc v h z x r o a q c4
  rw [hacc]
  by_cases cY : v "resBase" + 3 * ((v "W3b" - 1 - k) * v "w3") + 1 ≤ q ∧
      q < v "resBase" + 3 * ((v "W3b" - 1 - k) * v "w3") + 1 + 3 * v "w3" ∧
      (q - (v "resBase" + 3 * ((v "W3b" - 1 - k) * v "w3") + 1)) % 3 = 0
  · obtain ⟨i, hi, rfl⟩ : ∃ i < v "w3",
        q = v "resBase" + 3 * ((v "W3b" - 1 - k) * v "w3") + 1 + 3 * i :=
      ⟨(q - (v "resBase" + 3 * ((v "W3b" - 1 - k) * v "w3") + 1)) / 3, by omega, by omega⟩
    rw [show v "resBase" + 3 * ((v "W3b" - 1 - k) * v "w3") + 1 + 3 * i =
        v "resBase" + 1 + 3 * ((v "W3b" - 1 - k) * v "w3" + i) by ring,
      hLab_res v h _ _ _ _ _ (by omega)]
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false]
    rw [show (v "resBase" + 1 + 3 * ((v "W3b" - 1 - k) * v "w3" + i) -
        (v "resBase" + 3 * ((v "W3b" - 1 - k) * v "w3") + 1)) / 3 = i by omega]
    unfold winR
    rw [Nat.testBit_mod_two_pow, HoareConstAddCoherent.testBit_div_pow, decide_eq_true hi,
      Bool.true_and]
  by_cases cX : dlogLo v ≤ q ∧ q < dlogLo v + 3 * v "w3" ∧ (q - dlogLo v) % 3 = 0
  · obtain ⟨i, hi, rfl⟩ : ∃ i < v "w3", q = dlogLo v + 3 * i :=
      ⟨(q - dlogLo v) / 3, by omega, by omega⟩
    rw [hLab_dlog v h _ _ _ _ _ hi]
    have e : v "dlogBase" + 3 * ((v "W3a" - 1 - v "u2") * v "w3") + 1 = dlogLo v := rfl
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false, e]
    congr 1; omega
  by_cases cB : v "cb" + k * bandWidth v ≤ q ∧ q < v "cb" + k * bandWidth v + bandWidth v
  · rw [hLab_band v h _ _ _ _ q (by omega)]
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false]
  have e1 := Z_testBit v h k hk z x r a q hqd
  by_cases cT : q < v "top"
  · simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false, Nat.sub_zero]
    rw [e1]
    split_ifs <;> first
      | rfl
      | (rw [hLab_ite]; simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false])
  by_cases cL : q < v "cb" + k * bandWidth v
  · simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false, Nat.sub_zero]
    exact e1
  · simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false, Nat.sub_zero]
    rw [Nat.testBit_shiftRight,
      show v "cb" + k * bandWidth v + bandWidth v + (q - (v "cb" + k * bandWidth v +
        bandWidth v)) = q by omega, e1]


#verify_clean hlay_of_facts
#verify_clean hLab_ite
#verify_clean hInLab_eq
#verify_clean hLab_meets
#verify_clean hLab_accW
#verify_clean canon_hLab
#verify_clean outLabel_trip_low
#verify_clean outLabel_congr_z
#verify_clean outL_hLab

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
