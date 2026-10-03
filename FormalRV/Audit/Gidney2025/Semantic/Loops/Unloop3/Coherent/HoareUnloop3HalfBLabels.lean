import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.HoareUnloop3HalfALabels
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.HoareUnloop3HalfBFacts

/-!
The `gUnloop3HalfB` member label (its parsed `ensures` writers at an accumulator,
with the forward saved bits `ms` on their band), the half's geometry from its parsed `requires`,
and what each trip's parsed step row does to the label at the trip's saved reading
`bitN ms (W3b-1-k)`: it meets the row's cells, and the row's exit label is the half's label at
the next accumulator.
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

/-- HalfB's saved band start. -/
def slotB0 (v : String → Nat) : Nat := v "recBase" + (v "W3a" - 3 - v "u2") * v "W3b"
/-- Trip `k`'s saved slot. -/
def slotB (v : String → Nat) (k : Nat) : Nat := slotB0 v + (v "W3b" - 1 - k)

structure HLayB (v : String → Nat) : Prop where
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
  slot_hi : hEnd v ≤ slotB0 v
  slot_top : slotB0 v + v "W3b" ≤ v "recTop"
  rec_dim : v "recTop" ≤ v "dim"

theorem HLayB.all {v : String → Nat} (h : HLayB v) :
    2 ≤ v "ell" ∧ 0 < v "w3" ∧ 0 < v "W3b" ∧ 2 ≤ v "modulus" ∧
    2 ≤ v "W3a" - 1 - v "u2" ∧ dlogLo v + 3 * v "w3" ≤ v "resBase" + 1 ∧
    v "resBase" + 3 * (v "W3b" * v "w3") ≤ v "helpBase" ∧
    v "helpBase" + 3 * (v "ell" + 2) ≤ v "addrBase" ∧
    v "addrBase" + 2 * v "w3" ≤ v "ppBase" ∧ v "ppBase" + 2 ^ (2 * v "w3") ≤ v "top" ∧
    v "top" ≤ v "cb" ∧ hEnd v ≤ slotB0 v ∧ slotB0 v + v "W3b" ≤ v "recTop" ∧
    v "recTop" ≤ v "dim" ∧ 2 * v "w3" < 2 ^ (2 * v "w3") ∧
    flag v = v "helpBase" + 3 * (v "ell" + 1) + 2 ∧
    hEnd v = v "cb" + v "W3b" * bandWidth v ∧
    dlogLo v = v "dlogBase" + 3 * ((v "W3a" - 1 - v "u2") * v "w3") + 1 :=
  ⟨h.ell2, h.w_pos, h.wb_pos, h.mod2, h.j2, h.dlog_res, h.res_help, h.help_addr, h.addr_pp,
    h.pp_top, h.top_cb, h.slot_hi, h.slot_top, h.rec_dim, Nat.lt_two_pow_self, rfl, rfl, rfl⟩

section tripNamesB
variable (v : String → Nat) (k : Nat)
theorem trB_w3 : trip v true k "w3" = v "w3" := rfl
theorem trB_ell : trip v true k "ell" = v "ell" := rfl
theorem trB_modulus : trip v true k "modulus" = v "modulus" := rfl
theorem trB_dlogBase : trip v true k "dlogBase" = v "dlogBase" := rfl
theorem trB_resBase : trip v true k "resBase" = v "resBase" := rfl
theorem trB_addrBase : trip v true k "addrBase" = v "addrBase" := rfl
theorem trB_ppBase : trip v true k "ppBase" = v "ppBase" := rfl
theorem trB_helpBase : trip v true k "helpBase" = v "helpBase" := rfl
theorem trB_dim : trip v true k "dim" = v "dim" := rfl
theorem trB_top : trip v true k "top" = v "top" := rfl
theorem trB_recTop : trip v true k "recTop" = v "recTop" := rfl
theorem trB_W3b : trip v true k "W3b" = v "W3b" := rfl
theorem trB_j : trip v true k "j" = v "W3a" - 1 - v "u2" := rfl
theorem trB_k : trip v true k "k" = v "W3b" - 1 - k := rfl
theorem trB_cb : trip v true k "cb" = v "cb" + k * bandWidth v := rfl
theorem trB_rOff : trip v true k "rOff" =
    v "recBase" + (v "W3a" - 3 - v "u2") * v "W3b" + v "W3b" - 1 - k -
      (v "cb" + k * bandWidth v) := rfl
theorem trB_bw : bandWidth (trip v true k) = bandWidth v := rfl
theorem trB_flag : flag (trip v true k) = flag v := rfl
end tripNamesB

theorem trB_slot (v : String → Nat) (h : HLayB v) (k : Nat) (hk : k < v "W3b") :
    trip v true k "cb" + trip v true k "rOff" = slotB v k := by
  rw [trB_cb, trB_rOff]
  have := h.slot_hi
  have hks : k * bandWidth v + bandWidth v ≤ v "W3b" * bandWidth v := ks_le v k hk
  unfold hEnd at this
  unfold slotB slotB0 at *
  omega

/-- The half's geometry from its parsed `requires`, read at the first and last trips. -/
theorem hlayB_of_facts (v : String → Nat) (tanf tb : Nat → Nat) (hW : 0 < v "W3b")
    (hf : ∀ k2 < v "W3b", TripFactsB v tanf tb k2) : HLayB v := by
  have h0 := (hf 0 hW).req
  have hl := (hf (v "W3b" - 1) (by omega)).req
  have hmod := (hf 0 hW).mod_le
  have e0 := h0.res_help
  have e1 := h0.dlog_res
  have e2 := hl.slot_above
  rw [trB_resBase, trB_k, trB_w3, trB_helpBase] at e0
  rw [trB_dlogBase, trB_j, trB_w3, trB_resBase] at e1
  rw [trB_bw, trB_rOff] at e2
  have e3 := h0.slot_top
  rw [trB_cb, trB_rOff, trB_recTop] at e3
  have hrec := h0.rec_dim
  rw [trB_recTop, trB_dim] at hrec
  have hb : 0 < bandWidth v := HoareUnloop3HalfCells.bandWidth_pos v (by
    have := h0.ell2; rwa [trB_ell] at this)
  have hwm : (v "W3b" - 1) * bandWidth v + bandWidth v = v "W3b" * bandWidth v := by
    rw [← Nat.succ_mul]; congr 1; omega
  refine ⟨?_, ?_, hW, ?_, hmod, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := h0.ell2; rwa [trB_ell] at this
  · have := h0.w_pos; rwa [trB_w3] at this
  · have := h0.mod2; rwa [trB_modulus] at this
  · have := h0.j2; rwa [trB_j] at this
  · unfold dlogLo
    have ej : 3 * (v "W3a" - 1 - v "u2" + 1) * v "w3" =
        3 * ((v "W3a" - 1 - v "u2") * v "w3") + 3 * v "w3" := by ring
    rw [ej] at e1; omega
  · have ek : 3 * (v "W3b" - 1 - 0 + 1) * v "w3" = 3 * (v "W3b" * v "w3") := by
      rw [show v "W3b" - 1 - 0 + 1 = v "W3b" by omega]; ring
    rw [ek] at e0; exact e0
  · have := h0.help_addr; rwa [trB_helpBase, trB_ell, trB_addrBase] at this
  · have := h0.addr_pp; rwa [trB_addrBase, trB_w3, trB_ppBase] at this
  · have := h0.pp_top; rwa [trB_ppBase, trB_w3, trB_top] at this
  · have := h0.top_cb; rwa [trB_top, trB_cb, Nat.zero_mul, Nat.add_zero] at this
  · unfold hEnd slotB0; omega
  · unfold slotB0; omega
  · exact hrec

/-! ### The half's member label -/

/-- The half's member label at saved bits `ms`, spectator `z`, window `x`, residue `r` and
accumulator `a`, in the parsed `ensures` writer order. -/
noncomputable def hLabB (v : String → Nat) (ms z x r a : Nat) : Nat → Bool :=
  writeBits (strideWires (slotB0 v) 1 (v "W3b")) ms <| clearBand [flag v] <|
  clearBand (strideWires (v "helpBase" + 2) 3 (v "ell" + 1)) <|
  writeBits (strideWires (v "helpBase" + 1) 3 (v "ell" + 1)) a <|
  clearBand (strideWires (v "helpBase") 3 (v "ell" + 1)) <|
  clearBand (strideWires (v "ppBase") 1 (2 ^ (2 * v "w3"))) <|
  clearBand (strideWires (v "addrBase") 1 (2 * v "w3")) <|
  writeBits (strideWires (v "resBase" + 1) 3 (v "W3b" * v "w3")) r <|
  writeBits (strideWires (dlogLo v) 3 (v "w3")) x <|
  writeBits (strideWires (hEnd v) 1 (v "dim" - hEnd v)) (z >>> hEnd v) <|
  writeBits (strideWires 0 1 (v "cb")) z (fun _ ↦ false)

theorem hLabB_ite (v : String → Nat) (ms z x r a q : Nat) :
    hLabB v ms z x r a q =
      if slotB0 v ≤ q ∧ q < slotB0 v + v "W3b" then ms.testBit (q - slotB0 v)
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
  simp only [hLabB, clearBand_one_ite, clearBand_ite1, clearBand_ite3, writeBits_ite1,
    writeBits_ite3]

section regionsB
variable (v : String → Nat) (h : HLayB v) (ms z x r a : Nat)
include h

theorem hLabB_slot (k : Nat) (hk : k < v "W3b") :
    hLabB v ms z x r a (slotB v k) = ms.testBit (v "W3b" - 1 - k) := by
  rw [hLabB_ite]; unfold slotB
  simp (disch := omega) only [if_pos, if_true]
  congr 1; omega

theorem hLabB_flag : hLabB v ms z x r a (flag v) = false := by
  have hh := h.all
  rw [hLabB_ite]; simp (disch := omega) only [if_pos, if_neg, if_true, if_false]

theorem hLabB_rail2 (i : Nat) (hi : i < v "ell" + 1) :
    hLabB v ms z x r a (v "helpBase" + 2 + 3 * i) = false := by
  have hh := h.all
  rw [hLabB_ite]; simp (disch := omega) only [if_pos, if_neg, if_true, if_false]

theorem hLabB_rail1 (i : Nat) (hi : i < v "ell" + 1) :
    hLabB v ms z x r a (v "helpBase" + 1 + 3 * i) = a.testBit i := by
  have hh := h.all
  rw [hLabB_ite]; simp (disch := omega) only [if_pos, if_neg, if_true, if_false]
  congr 1; omega

theorem hLabB_rail0 (i : Nat) (hi : i < v "ell" + 1) :
    hLabB v ms z x r a (v "helpBase" + 3 * i) = false := by
  have hh := h.all
  rw [hLabB_ite]; simp (disch := omega) only [if_pos, if_neg, if_true, if_false]

theorem hLabB_pp (t : Nat) (ht : t < 2 ^ (2 * v "w3")) :
    hLabB v ms z x r a (v "ppBase" + t) = false := by
  have hh := h.all
  rw [hLabB_ite]; simp (disch := omega) only [if_pos, if_neg, if_true, if_false]

theorem hLabB_addr (t : Nat) (ht : t < 2 * v "w3") :
    hLabB v ms z x r a (v "addrBase" + t) = false := by
  have hh := h.all
  rw [hLabB_ite]; simp (disch := omega) only [if_pos, if_neg, if_true, if_false]

theorem hLabB_res (i : Nat) (hi : i < v "W3b" * v "w3") :
    hLabB v ms z x r a (v "resBase" + 1 + 3 * i) = r.testBit i := by
  have hh := h.all
  rw [hLabB_ite]; simp (disch := omega) only [if_pos, if_neg, if_true, if_false]
  congr 1; omega

theorem hLabB_dlog (i : Nat) (hi : i < v "w3") :
    hLabB v ms z x r a (dlogLo v + 3 * i) = x.testBit i := by
  have hh := h.all
  rw [hLabB_ite]; simp (disch := omega) only [if_pos, if_neg, if_true, if_false]
  congr 1; omega

theorem hLabB_band (q : Nat) (hq : v "cb" ≤ q ∧ q < hEnd v) : hLabB v ms z x r a q = false := by
  have hh := h.all
  rw [hLabB_ite]; simp (disch := omega) only [if_pos, if_neg, if_true, if_false]

theorem hLabB_out (q : Nat) (hq : v "dim" ≤ q) : hLabB v ms z x r a q = false := by
  have hh := h.all
  rw [hLabB_ite]; simp (disch := omega) only [if_pos, if_neg, if_true, if_false]

theorem hLabB_acc (a' q : Nat)
    (hq : ¬ (v "helpBase" + 1 ≤ q ∧ q < v "helpBase" + 1 + 3 * (v "ell" + 1) ∧
      (q - (v "helpBase" + 1)) % 3 = 0)) : hLabB v ms z x r a q = hLabB v ms z x r a' q := by
  rw [hLabB_ite, hLabB_ite]
  by_cases hs : slotB0 v ≤ q ∧ q < slotB0 v + v "W3b"
  · rw [if_pos hs, if_pos hs]
  rw [if_neg hs, if_neg hs]
  by_cases hf : q = flag v
  · rw [if_pos hf, if_pos hf]
  rw [if_neg hf, if_neg hf]
  by_cases h2 : v "helpBase" + 2 ≤ q ∧ q < v "helpBase" + 2 + 3 * (v "ell" + 1) ∧
      (q - (v "helpBase" + 2)) % 3 = 0
  · rw [if_pos h2, if_pos h2]
  rw [if_neg h2, if_neg h2, if_neg hq, if_neg hq]

end regionsB

/-- The half's assumes label: every named band as written, the spectator on the rest. -/
noncomputable def hInLabB (v : String → Nat) (ms z x r a : Nat) : Nat → Bool :=
  writeBits (strideWires (slotB0 v) 1 (v "W3b")) ms <|
  clearBand (strideWires (v "cb") 1 (hEnd v - v "cb")) <|
  clearBand [flag v] <|
  clearBand (strideWires (v "helpBase" + 2) 3 (v "ell" + 1)) <|
  writeBits (strideWires (v "helpBase" + 1) 3 (v "ell" + 1)) a <|
  clearBand (strideWires (v "helpBase") 3 (v "ell" + 1)) <|
  clearBand (strideWires (v "ppBase") 1 (2 ^ (2 * v "w3"))) <|
  clearBand (strideWires (v "addrBase") 1 (2 * v "w3")) <|
  writeBits (strideWires (v "resBase" + 1) 3 (v "W3b" * v "w3")) r <|
  writeBits (strideWires (dlogLo v) 3 (v "w3")) x <|
  writeBits (strideWires 0 1 (v "dim")) z (fun _ ↦ false)

/-- ★ The assumes label is the ensures label at the same accumulator. -/
theorem hInLabB_eq (v : String → Nat) (h : HLayB v) (ms z x r a : Nat) :
    hInLabB v ms z x r a = hLabB v ms z x r a := by
  have hh := h.all
  funext q
  rw [hLabB_ite]
  simp only [hInLabB, clearBand_one_ite, clearBand_ite1, clearBand_ite3, writeBits_ite1,
    writeBits_ite3]
  by_cases c1 : slotB0 v ≤ q ∧ q < slotB0 v + v "W3b"
  · rw [if_pos c1, if_pos c1]
  rw [if_neg c1, if_neg c1]
  by_cases c2 : v "cb" ≤ q ∧ q < hEnd v
  · simp (disch := omega) only [if_pos, if_neg, if_true, if_false]
  by_cases c3 : v "dim" ≤ q
  · simp (disch := omega) only [if_pos, if_neg, if_true, if_false]
  by_cases c4 : q < v "cb"
  · simp (disch := omega) only [if_pos, if_neg, if_true, if_false, Nat.sub_zero]
  · simp (disch := omega) only [if_pos, if_neg, if_true, if_false, Nat.sub_zero]
    rw [Nat.testBit_shiftRight]
    congr 1; omega

/-! ### Each trip on the half's label -/

/-- The saved reading of trip `k`. -/
def mB (ms : Nat) (v : String → Nat) (k : Nat) : Nat := bitN ms (v "W3b" - 1 - k)

theorem mB_lt (ms : Nat) (v : String → Nat) (k : Nat) : mB ms v k < 2 := by
  unfold mB bitN; split <;> omega

theorem mB_testBit (ms : Nat) (v : String → Nat) (k : Nat) :
    (mB ms v k).testBit 0 = ms.testBit (v "W3b" - 1 - k) := by
  unfold mB bitN; split <;> simp_all

section tripsB
variable (v : String → Nat) (h : HLayB v) (k : Nat) (hk : k < v "W3b") (ms z x r a : Nat)
include h hk

/-- The half's label meets the trip row's cells at the trip's saved reading. -/
theorem hLabB_meets : Meets (cells (trip v true k) (mB ms v k)) (hLabB v ms z x r a) := by
  have hh := h.all
  have hks := ks_le v k hk
  apply (meets_cells _ _ _).mpr
  rw [trB_addrBase, trB_w3, trB_ppBase, trB_helpBase, trB_ell, trB_flag, trB_bw,
    trB_slot v h k hk]
  refine ⟨fun t ht ↦ hLabB_addr v h ms z x r a t ht, fun t ht ↦ hLabB_pp v h ms z x r a t ht,
    fun i hi ↦ hLabB_rail0 v h ms z x r a i hi, fun i hi ↦ hLabB_rail2 v h ms z x r a i hi,
    hLabB_flag v h ms z x r a, fun t ht ↦ ?_,
    by rw [hLabB_slot v h ms z x r a k hk, mB_testBit]⟩
  rw [trB_cb]
  exact hLabB_band v h ms z x r a _ (by omega)

theorem hLabB_accW (ha : a < 2 ^ (v "ell" + 1)) :
    HoareUnloop3StepCells.accW (trip v true k) (hLabB v ms z x r a) = a := by
  unfold HoareUnloop3StepCells.accW
  rw [trB_helpBase, trB_ell]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < v "ell" + 1
  · rw [testBit_bitWord _ _ _ hi, show v "helpBase" + (3 * i + 1) = v "helpBase" + 1 + 3 * i by
      omega]
    exact hLabB_rail1 v h ms z x r a i hi
  · rw [testBit_bitWord_high _ _ _ (by omega)]
    exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha
      (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm

theorem hLabB_winX (hx : x < 2 ^ v "w3") :
    winW (hLabB v ms z x r a) (trip v true k "dlogBase" +
      3 * (trip v true k "j" * trip v true k "w3") + 1) (trip v true k "w3") = x := by
  rw [trB_dlogBase, trB_j, trB_w3]
  unfold winW
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < v "w3"
  · rw [testBit_bitWord _ _ _ hi]
    exact hLabB_dlog v h ms z x r a i hi
  · rw [testBit_bitWord_high _ _ _ (by omega)]
    exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx
      (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm

theorem hLabB_winY :
    winW (hLabB v ms z x r a) (trip v true k "resBase" +
      3 * (trip v true k "k" * trip v true k "w3") + 1) (trip v true k "w3") = winR v k r := by
  rw [trB_resBase, trB_k, trB_w3]
  have hkw := kw_le v k (by omega)
  unfold winW winR
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, HoareConstAddCoherent.testBit_div_pow]
  by_cases hi : i < v "w3"
  · rw [testBit_bitWord _ _ _ hi, decide_eq_true hi, Bool.true_and,
      show v "resBase" + 3 * ((v "W3b" - 1 - k) * v "w3") + 1 + 3 * i =
        v "resBase" + 1 + 3 * ((v "W3b" - 1 - k) * v "w3" + i) by ring]
    exact hLabB_res v h ms z x r a _ (by omega)
  · rw [testBit_bitWord_high _ _ _ (by omega), decide_eq_false hi, Bool.false_and]

theorem canon_hLabB (hx : x < 2 ^ v "w3") (ha : a < 2 ^ (v "ell" + 1)) :
    canonOf (trip v true k) (hLabB v ms z x r a) =
      (bitWord (hLabB v ms z x r a) (v "dim"), x, winR v k r, a) := by
  unfold canonOf
  rw [hLabB_winX v h k hk ms z x r a hx, hLabB_winY v h k hk ms z x r a,
    hLabB_accW v h k hk ms z x r a ha, trB_dim]

theorem ZB_testBit (q : Nat) (hq : q < v "dim") :
    (bitWord (hLabB v ms z x r a) (v "dim")).testBit q = hLabB v ms z x r a q :=
  testBit_bitWord _ _ _ hq

end tripsB

theorem outLabelB_trip_low (v : String → Nat) (h : HLayB v) (k : Nat) (hk : k ≤ v "W3b")
    (m Z X Y o q : Nat) (hq : v "cb" ≤ q ∧ q < v "cb" + k * bandWidth v) :
    outLabel (trip v true k) m Z X Y o q = Z.testBit q := by
  have hh := h.all
  have hkb : k * bandWidth v ≤ v "W3b" * bandWidth v := Nat.mul_le_mul_right _ hk
  have hkw := kw_le v k h.wb_pos
  rw [outLabel_ite]
  simp only [trB_w3, trB_ell, trB_dlogBase, trB_resBase, trB_addrBase, trB_ppBase, trB_helpBase,
    trB_dim, trB_j, trB_k, trB_cb, trB_rOff, trB_bw, trB_flag]
  unfold slotB0 at hh
  simp (disch := omega) only [if_pos, if_neg, if_true, if_false, Nat.sub_zero]

/-- ★ The trip row's exit label on the half's label is the half's label at the row's output. -/
theorem outL_hLabB (v : String → Nat) (h : HLayB v) (k : Nat) (hk : k < v "W3b")
    (ms z x r a o : Nat) (hx : x < 2 ^ v "w3") (hr : r < 2 ^ (v "W3b" * v "w3")) :
    outLabel (trip v true k) (mB ms v k) (bitWord (hLabB v ms z x r a) (v "dim")) x
      (winR v k r) o = hLabB v ms z x r o := by
  have hh := h.all
  have hks := ks_le v k hk
  have hkw := kw_le v k (by omega)
  have hsl : v "cb" + k * bandWidth v + trip v true k "rOff" = slotB v k := by
    rw [← trB_cb]; exact trB_slot v h k hk
  funext q
  by_cases cD : v "dim" ≤ q
  · rw [hLabB_out v h _ _ _ _ _ q cD, outLabel_ite]
    simp only [trB_w3, trB_ell, trB_dlogBase, trB_resBase, trB_addrBase, trB_ppBase,
      trB_helpBase, trB_dim, trB_j, trB_k, hsl, trB_cb, trB_bw, trB_flag]
    unfold slotB slotB0 at *
    simp (disch := omega) only [if_pos, if_neg, if_true, if_false]
  have hqd : q < v "dim" := by omega
  rw [outLabel_ite]
  simp only [trB_w3, trB_ell, trB_dlogBase, trB_resBase, trB_addrBase, trB_ppBase, trB_helpBase,
    trB_dim, trB_j, trB_k, hsl, trB_cb, trB_bw, trB_flag]
  by_cases c1 : q = slotB v k
  · subst c1
    rw [hLabB_slot v h _ _ _ _ _ k hk, if_pos rfl, mB_testBit]
  have hsB : slotB v k ≥ hEnd v := by unfold slotB; omega
  by_cases c4 : v "helpBase" + 1 ≤ q ∧ q < v "helpBase" + 1 + 3 * (v "ell" + 1) ∧
      (q - (v "helpBase" + 1)) % 3 = 0
  · obtain ⟨i, hi, rfl⟩ : ∃ i < v "ell" + 1, q = v "helpBase" + 1 + 3 * i :=
      ⟨(q - (v "helpBase" + 1)) / 3, by omega, by omega⟩
    rw [hLabB_rail1 v h ms z x r o i hi]
    simp (disch := omega) only [if_pos, if_neg, if_true, if_false]
    congr 1; omega
  have hacc : hLabB v ms z x r o q = hLabB v ms z x r a q := hLabB_acc v h ms z x r o a q c4
  rw [hacc]
  by_cases cY : v "resBase" + 3 * ((v "W3b" - 1 - k) * v "w3") + 1 ≤ q ∧
      q < v "resBase" + 3 * ((v "W3b" - 1 - k) * v "w3") + 1 + 3 * v "w3" ∧
      (q - (v "resBase" + 3 * ((v "W3b" - 1 - k) * v "w3") + 1)) % 3 = 0
  · obtain ⟨i, hi, rfl⟩ : ∃ i < v "w3",
        q = v "resBase" + 3 * ((v "W3b" - 1 - k) * v "w3") + 1 + 3 * i :=
      ⟨(q - (v "resBase" + 3 * ((v "W3b" - 1 - k) * v "w3") + 1)) / 3, by omega, by omega⟩
    rw [show v "resBase" + 3 * ((v "W3b" - 1 - k) * v "w3") + 1 + 3 * i =
        v "resBase" + 1 + 3 * ((v "W3b" - 1 - k) * v "w3" + i) by ring,
      hLabB_res v h _ _ _ _ _ _ (by omega)]
    simp (disch := omega) only [if_pos, if_neg, if_true, if_false]
    rw [show (v "resBase" + 1 + 3 * ((v "W3b" - 1 - k) * v "w3" + i) -
        (v "resBase" + 3 * ((v "W3b" - 1 - k) * v "w3") + 1)) / 3 = i by omega]
    unfold winR
    rw [Nat.testBit_mod_two_pow, HoareConstAddCoherent.testBit_div_pow, decide_eq_true hi,
      Bool.true_and]
  by_cases cX : dlogLo v ≤ q ∧ q < dlogLo v + 3 * v "w3" ∧ (q - dlogLo v) % 3 = 0
  · obtain ⟨i, hi, rfl⟩ : ∃ i < v "w3", q = dlogLo v + 3 * i :=
      ⟨(q - dlogLo v) / 3, by omega, by omega⟩
    rw [hLabB_dlog v h _ _ _ _ _ _ hi]
    have e : v "dlogBase" + 3 * ((v "W3a" - 1 - v "u2") * v "w3") + 1 = dlogLo v := rfl
    simp (disch := omega) only [if_pos, if_neg, if_true, if_false, e]
    congr 1; omega
  by_cases cB : v "cb" + k * bandWidth v ≤ q ∧ q < v "cb" + k * bandWidth v + bandWidth v
  · rw [hLabB_band v h _ _ _ _ _ q (by omega)]
    simp (disch := omega) only [if_pos, if_neg, if_true, if_false]
  have e1 := ZB_testBit v h k hk ms z x r a q hqd
  by_cases cT : q < v "top"
  · simp (disch := omega) only [if_pos, if_neg, if_true, if_false, Nat.sub_zero]
    rw [e1]
    split_ifs <;> first
      | rfl
      | (rw [hLabB_ite]; unfold slotB0 at *; simp (disch := omega) only [if_pos, if_neg,
          if_true, if_false])
  by_cases cL : q < v "cb" + k * bandWidth v
  · simp (disch := omega) only [if_pos, if_neg, if_true, if_false, Nat.sub_zero]
    exact e1
  · simp (disch := omega) only [if_pos, if_neg, if_true, if_false, Nat.sub_zero]
    rw [Nat.testBit_shiftRight,
      show v "cb" + k * bandWidth v + bandWidth v + (q - (v "cb" + k * bandWidth v +
        bandWidth v)) = q by omega, e1]

#verify_clean hlayB_of_facts
#verify_clean hLabB_ite
#verify_clean hInLabB_eq
#verify_clean hLabB_meets
#verify_clean canon_hLabB
#verify_clean outLabelB_trip_low
#verify_clean outL_hLabB

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
