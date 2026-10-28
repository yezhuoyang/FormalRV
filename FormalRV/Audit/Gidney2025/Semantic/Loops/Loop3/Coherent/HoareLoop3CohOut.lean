import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Coherent.HoareLoop3CohGiven
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.HoareUnloop3TopParse
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.HoareUnloop3RoundsSign

/-!
# Parsed ensures writer of the coherent gLoop3 row

This module reads the coherent `gLoop3` row's parsed `ensures` writer. Its bands are the spectator below `cb`
and above the local region, the exponent, the residue lanes (the final residue on lane 1), the clean helper,
address and products, the records at `l3RecPos` (the given band's wires), and the final readout's clean
records. Every other wire (the lookup's and the steps' scratch) is unnamed. `outLab` and `outWires` are the
label and named wires at a member (`out_basis`, `out_wires`), `phase_eq` identifies the trips' phase with the
parsed `l3Phase`, and `coef_value` evaluates the coefficient.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025.HoareLoop3Coherent

open HoareDlogTables (Tables)
open scoped BigOperators
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open HoareLookupWriters (clearBand)
open HoareLoop4LawNumeric (bindValues bind_values)
open HoareLoop3A2OuterInvariant (residue)
open HoareLoop3A2InnerInvariant (accumulator)

/-- The local region's end. -/
def endN (v : String → Nat) : Nat := v "cb" + spanN v

/-- The final readout's records. -/
def mzB (v : String → Nat) : Nat := HoareLoop3Layout.stepBase v (v "W3a") 0

/-- The `ensures` label at a member, with the final residue `py`. -/
noncomputable def outLab (v : String → Nat) (py r z d : Nat) : Nat → Bool :=
  clearBand (strideWires (mzB v) 1 (v "ell" + 1)) <|
  writeBits (givenW v) r <|
  clearBand (strideWires (v "ppBase") 1 (2 ^ (2 * v "w3"))) <|
  clearBand (strideWires (v "addrBase") 1 (2 * v "w3")) <|
  clearBand (strideWires (v "helpBase") 1 (v "addrBase" - v "helpBase")) <|
  clearBand (strideWires (v "resBase" + 3 * (v "ell" + 1)) 1
    (v "helpBase" - (v "resBase" + 3 * (v "ell" + 1)))) <|
  clearBand (strideWires (v "resBase" + 2) 3 (v "ell" + 1)) <|
  writeBits (strideWires (v "resBase" + 1) 3 (v "ell" + 1)) py <|
  clearBand (strideWires (v "resBase") 3 (v "ell" + 1)) <|
  writeBits (strideWires (v "dlogBase" + 1) 3 (v "W3a" * v "w3")) d <|
  writeBits (strideWires (endN v) 1 (v "dim" - endN v)) (z / 2 ^ endN v) <|
  writeBits (strideWires 0 1 (v "cb")) z (fun _ ↦ false)

/-- The wires the `ensures` names. -/
def outWires (v : String → Nat) : List Nat :=
  strideWires 0 1 (v "cb") ++ strideWires (endN v) 1 (v "dim" - endN v) ++
    strideWires (v "dlogBase" + 1) 3 (v "W3a" * v "w3") ++
    strideWires (v "resBase") 3 (v "ell" + 1) ++
    strideWires (v "resBase" + 1) 3 (v "ell" + 1) ++
    strideWires (v "resBase" + 2) 3 (v "ell" + 1) ++
    strideWires (v "resBase" + 3 * (v "ell" + 1)) 1
      (v "helpBase" - (v "resBase" + 3 * (v "ell" + 1))) ++
    strideWires (v "helpBase") 1 (v "addrBase" - v "helpBase") ++
    strideWires (v "addrBase") 1 (2 * v "w3") ++
    strideWires (v "ppBase") 1 (2 ^ (2 * v "w3")) ++ givenW v ++
    strideWires (mzB v) 1 (v "ell" + 1)

/-- The forward and reverse bindings parse the same source defines. -/
theorem defs_eq : l3Defs = HoareUnloop3Coherent.l3Defs := rfl

/-! ### The bands at fuel `F` -/

section bands
variable (F : Nat) (ck : Ctx) (v : String → Nat) (hw : ∀ s, ck.lookupVar s = (v s : ℂ))
  (hpg : 2 * v "w3" + 1 ≤ 2 ^ (2 * v "w3")) (ha : 2 ≤ v "W3a")
include hw hpg ha

theorem endE_value : SExpr.evalF l3Defs F ck endE = ((endN v : Nat) : ℂ) :=
  valN_add _ _ _ _ _ _ _ (valN_var l3Defs F ck "cb" _ (hw "cb")) (spanE_value ck v hw hpg ha F)

theorem mzBaseE_value : SExpr.evalF l3Defs F ck mzBaseE = ((mzB v : Nat) : ℂ) := by
  have vv (s : String) := valN_var l3Defs F ck s (v s) (hw s)
  have lit (n : Nat) := valN_lit l3Defs F ck n
  have hw2 : SExpr.evalF l3Defs F ck w2E = ((2 * v "w3" : Nat) : ℂ) :=
    valN_mul _ _ _ _ _ _ _ (lit 2) (vv "w3")
  have hsw2 : SExpr.evalF l3Defs F ck sw2E = ((2 ^ (2 * v "w3") : Nat) : ℂ) :=
    valN_pow _ _ _ _ _ 2 _ (lit 2) hw2
  have hstep := valN_add _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ hsw2 hw2 (by omega))
    (valN_mul _ _ _ _ _ _ _ (lit 3) (vv "ell"))
  have hround := valN_add _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _
    (valN_mul _ _ _ _ _ _ _ (vv "W3b") hstep) (vv "ell")) (lit 1)
  have h3 := valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _
    (valN_add _ _ _ _ _ _ _ (vv "cb") hsw2) hw2 (by omega)) (lit 1) (by omega)
  have hm := valN_add _ _ _ _ _ _ _ h3
    (valN_mul _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (vv "W3a") (lit 2) ha) hround)
  unfold mzBaseE roundE stepE
  rw [hm]
  congr 1
  unfold mzB HoareLoop3Layout.stepBase HoareLoop3Layout.firstSize HoareLoop3Layout.roundSize
    HoareLoop3Layout.stepSize HoareLoop3State.recordCount
  omega

/-- Every band of the `ensures` writer other than the records. -/
theorem out_bands :
    (Band.range .q (.lit 0) (.var "cb")).wires l3Defs F ck = strideWires 0 1 (v "cb") ∧
    (Band.range .q endE (.var "dim")).wires l3Defs F ck =
      strideWires (endN v) 1 (v "dim" - endN v) ∧
    lane0B.wires l3Defs F ck = strideWires (v "resBase") 3 (v "ell" + 1) ∧
    lane1B.wires l3Defs F ck = strideWires (v "resBase" + 1) 3 (v "ell" + 1) ∧
    lane2B.wires l3Defs F ck = strideWires (v "resBase" + 2) 3 (v "ell" + 1) ∧
    (Band.range .q resEndE (.var "helpBase")).wires l3Defs F ck =
      strideWires (v "resBase" + 3 * (v "ell" + 1)) 1
        (v "helpBase" - (v "resBase" + 3 * (v "ell" + 1))) ∧
    (Band.range .q mzBaseE ((mzBaseE.add (.var "ell")).add (.lit 1))).wires l3Defs F ck =
      strideWires (mzB v) 1 (v "ell" + 1) := by
  have vv (s : String) := valN_var l3Defs F ck s (v s) (hw s)
  have lit (n : Nat) := valN_lit l3Defs F ck n
  have hre : SExpr.evalF l3Defs F ck resEndE = ((v "resBase" + 3 * (v "ell" + 1) : Nat) : ℂ) :=
    valN_add _ _ _ _ _ _ _ (vv "resBase") (valN_mul _ _ _ _ _ _ _ (lit 3)
      (valN_add _ _ _ _ _ _ _ (vv "ell") (lit 1)))
  have lane (o : Nat) (lo hi : SExpr)
      (hlo : SExpr.evalF l3Defs F ck lo = ((v "resBase" + o : Nat) : ℂ))
      (hhi : SExpr.evalF l3Defs F ck hi =
        ((v "resBase" + 3 * (v "ell" + 1) + o : Nat) : ℂ)) :
      (Band.strided .q lo hi (.lit 3)).wires l3Defs F ck =
        strideWires (v "resBase" + o) 3 (v "ell" + 1) := by
    rw [wires_strided_q _ _ _ _ _ _ _ _ 3 hlo hhi (lit 3) (by decide),
      show v "resBase" + 3 * (v "ell" + 1) + o - (v "resBase" + o) + 3 - 1 =
        3 * (v "ell" + 1) + 3 - 1 by omega, stride_cells _ _ (by decide)]
  have tidy (a n : Nat) : a + n - a = n := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using wires_range_q l3Defs F ck _ _ 0 (v "cb") (lit 0) (vv "cb")
  · exact wires_range_q l3Defs F ck _ _ _ _ (endE_value F ck v hw hpg ha) (vv "dim")
  · exact lane 0 _ _ (by simpa using vv "resBase") (by simpa using hre)
  · exact lane 1 _ _ (valN_add _ _ _ _ _ _ _ (vv "resBase") (lit 1))
      (valN_add _ _ _ _ _ _ _ hre (lit 1))
  · exact lane 2 _ _ (valN_add _ _ _ _ _ _ _ (vv "resBase") (lit 2))
      (valN_add _ _ _ _ _ _ _ hre (lit 2))
  · exact wires_range_q l3Defs F ck _ _ _ _ hre (vv "helpBase")
  · have := wires_range_q l3Defs F ck _ _ _ _ (mzBaseE_value F ck v hw hpg ha)
      (valN_add _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (mzBaseE_value F ck v hw hpg ha)
        (vv "ell")) (lit 1))
    rwa [show mzB v + v "ell" + 1 - mzB v = v "ell" + 1 by omega] at this

/-- The `ensures` records sit at the given band's wires. -/
theorem out_rec : recB.wires l3Defs (F + 1) ck = givenW v := by
  have vv (fl : Nat) (s : String) := valN_var l3Defs fl ck s (v s) (hw s)
  have lit (fl n : Nat) := valN_lit l3Defs fl ck n
  unfold recB givenW
  simp only [Band.wires]
  have hn : SExpr.evalF l3Defs (F + 1) ck NE = ((nRec v : Nat) : ℂ) := by
    have := valN_mul _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (vv (F + 1) "W3a") (lit _ 2) ha)
      (valN_add _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (vv (F + 1) "W3b") (vv (F + 1) "ell"))
        (lit _ 1))
    unfold NE; rw [this]; unfold nRec tripLen; congr 2
  rw [valN_toN hn]
  have hsp : ((Space.q == Space.c) = false) := by decide
  simp only [hsp, Bool.false_eq_true, if_false, zero_add]
  apply List.map_congr_left
  intro t _
  have hwt := bind_values ck v hw "t" t
  have vt (s : String) (hs : s ≠ "t") :
      SExpr.evalF l3Defs F (ck.withVar "t" (t : ℂ)) (.var s) = (v s : ℂ) := by
    apply valN_var
    simpa [bindValues, hs] using hwt s
  have hp := HoareUnloop3Coherent.l3RecPos_app_value F (ck.withVar "t" (t : ℂ)) (.var "t")
    (.var "w3") (.var "W3a") (.var "W3b") (.var "ell") (.var "recBase") (.var "cb") t (v "w3")
    (v "W3a") (v "W3b") (v "ell") (v "recBase") (v "cb")
    (valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar]))
    (vt "w3" (by decide)) (vt "W3a" (by decide)) (vt "W3b" (by decide)) (vt "ell" (by decide))
    (vt "recBase" (by decide)) (vt "cb" (by decide)) ha
  unfold recPosE
  rw [defs_eq, hp, toN_natCast]
  rfl

end bands

#verify_clean defs_eq
#verify_clean endE_value
#verify_clean mzBaseE_value
#verify_clean out_bands
#verify_clean out_rec

/-! ### Member values -/

section vals
variable (v : String → Nat) (p : Idx)

theorem givenW_vals : givenW (HoareUnloop3Coherent.valsR v p) = givenW v := by
  simp [givenW, recPosV, nRec, tripLen, HoareUnloop3Coherent.valsR, bindValues]

theorem endN_vals : endN (HoareUnloop3Coherent.valsR v p) = endN v := by
  simp [endN, spanN, HoareUnloop3Coherent.valsR, bindValues]

theorem mzB_vals : mzB (HoareUnloop3Coherent.valsR v p) = mzB v := by
  simp [mzB, HoareLoop3Layout.stepBase, HoareLoop3Layout.firstSize, HoareLoop3Layout.roundSize,
    HoareLoop3Layout.stepSize, HoareLoop3State.recordCount, HoareUnloop3Coherent.valsR, bindValues]

theorem outWires_vals : outWires (HoareUnloop3Coherent.valsR v p) = outWires v := by
  unfold outWires
  rw [givenW_vals, endN_vals, mzB_vals]
  simp [HoareUnloop3Coherent.valsR, bindValues]

theorem outLab_vals (py r z d : Nat) :
    outLab (HoareUnloop3Coherent.valsR v p) py r z d = outLab v py r z d := by
  unfold outLab
  rw [givenW_vals, endN_vals, mzB_vals]
  simp [HoareUnloop3Coherent.valsR, bindValues]

end vals

#verify_clean givenW_vals
#verify_clean endN_vals
#verify_clean mzB_vals
#verify_clean outWires_vals
#verify_clean outLab_vals

/-! ### The label, the named wires and the coefficient -/

theorem evalF_div_any (de : DefEnv) (f : Nat) (c : Ctx) (a b : SExpr) :
    SExpr.evalF de f c (.div a b) = SExpr.evalF de f c a / SExpr.evalF de f c b := by
  simp [SExpr.evalF]

theorem evalF_sqrt_any (de : DefEnv) (f : Nat) (c : Ctx) (a : SExpr) :
    SExpr.evalF de f c (.sqrt a) = (Real.sqrt (SExpr.evalF de f c a).re : ℂ) := by
  simp [SExpr.evalF]

section parse
variable (F : Nat) (ck : Ctx) (v : String → Nat) (hw : ∀ s, ck.lookupVar s = (v s : ℂ))
  (hpg : 2 * v "w3" + 1 ≤ 2 ^ (2 * v "w3")) (ha : 2 ≤ v "W3a") (T : Tables)
  (hcap : T.pr (v "i") ≤ 2 ^ (v "W3b" * v "w3"))
  (hG : 2 * (v "W3a" - 2) + v "W3b" + 10 ≤ F + 1)
include hw hpg ha hcap hG

/-- The `ensures` writer's label at a member. -/
theorem out_basis (hT : T.At ck) (hp1 : 1 < T.pr (v "i")) :
    basisOf l3Defs (F + 1) ck outW (fun _ ↦ false) =
    outLab v (HoareUnloop3Coherent.oldN T (v "w3") (v "i") (v "dlog") (v "W3a" - 2)) (v "rec")
      (v "z") (v "dlog") := by
  obtain ⟨b0, bend, bl0, bl1, bl2, bre, bmz⟩ := out_bands (F + 1) ck v hw hpg ha
  obtain ⟨-, bd, -, bh, ba, bp, -, -⟩ := in_bands (F + 1) ck v hw hpg ha
  have brec := out_rec F ck v hw hpg ha
  have hpy : SExpr.evalF l3Defs (F + 1) ck pyE = ((HoareUnloop3Coherent.oldN T (v "w3") (v "i")
      (v "dlog") (v "W3a" - 2) : Nat) : ℂ) := by
    rw [defs_eq]; exact HoareUnloop3Coherent.py_value (F + 1) ck v hw ha T hT hp1 hcap hG
  have hshr : SExpr.evalF l3Defs (F + 1) ck ((SExpr.var "z").shr endE) =
      ((v "z" / 2 ^ endN v : Nat) : ℂ) :=
    valN_shr _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hw "z")) (endE_value (F + 1) ck v hw hpg ha)
  simp only [outW, zeroR, basisOf, evalF_var_any, hw, toN_natCast, b0, bend, bl0, bl1, bl2, bre,
    bmz, bd, bh, ba, bp, brec, hpy, hshr, outLab, clearBand]

/-- The wires the `ensures` writer names at a member. -/
theorem out_wires (q : Nat) : q ∈ Writer.wires l3Defs (F + 1) ck outW ↔ q ∈ outWires v := by
  obtain ⟨b0, bend, bl0, bl1, bl2, bre, bmz⟩ := out_bands (F + 1) ck v hw hpg ha
  obtain ⟨-, bd, -, bh, ba, bp, -, -⟩ := in_bands (F + 1) ck v hw hpg ha
  have brec := out_rec F ck v hw hpg ha
  simp only [outW, zeroR, Writer.wires, b0, bend, bl0, bl1, bl2, bre, bmz, bd, bh, ba, bp, brec,
    List.mem_append, outWires, or_assoc]

end parse

#verify_clean evalF_div_any
#verify_clean evalF_sqrt_any
#verify_clean out_basis
#verify_clean out_wires

/-! ### The phase in the given order -/

theorem toNat_bitN (e k : Nat) : (e.testBit k).toNat = bitN e k := by
  unfold bitN; cases e.testBit k <;> rfl

theorem contribution_eq (T : Tables) (w i j k a : Nat) :
    HoareLoop3TableAgreement.contribution T w i j k a = HoareLoop3TableAgreement.contribution T w i j k a :=
  rfl

/-- The parent table's borrow is the parsed `l3Wrap` bit. -/
theorem borrow_wrapN (T : Tables) (v : String → Nat) (hmod : v "modulus" = T.pr (v "i"))
    (u k d : Nat) :
    borrowAt T v u k d = HoareUnloop3Coherent.wrapN T (v "w3") (v "i") (u + 2)
      (d / 2 ^ ((u + 2) * v "w3") % 2 ^ v "w3")
      (HoareUnloop3Coherent.oldN T (v "w3") (v "i") d u) k := by
  have hres : residue T v u d = HoareUnloop3Coherent.oldN T (v "w3") (v "i") d u := by
    unfold residue HoareUnloop3Coherent.oldN; rw [hmod]
  have hx : HoareLoop3InnerState.window (v "w3") (u + 2) d < 2 ^ v "w3" :=
    Nat.mod_lt _ (Nat.two_pow_pos _)
  have hy : HoareLoop3InnerState.window (v "w3") k (residue T v u d) < 2 ^ v "w3" :=
    Nat.mod_lt _ (Nat.two_pow_pos _)
  unfold borrowAt HoareLoop3CoherentArithmetic.borrow HoareLoop3CoherentArithmetic.address
  unfold HoareLoop3Address.copied
  rw [HoareLoop1LookupAgreement.xor_zero_bounded _ _ (HoareCascadeFamily.packed_lt _ _ _ hy hx)]
  unfold accumulator HoareLoop3A2InnerInvariant.factor HoareCascadeFamily.packed
    HoareLoop3InnerState.window HoareUnloop3Coherent.wrapN
  rw [hmod, hres, contribution_eq, Nat.add_comm (HoareUnloop3Coherent.oldN T (v "w3") (v "i") d u /
    2 ^ (k * v "w3") % 2 ^ v "w3"), Nat.mul_comm (2 ^ v "w3")]

section phase
variable (v : String → Nat) (h : HoareLoop3Layout.Layout v) (T : Tables)
  (hmod : v "modulus" = T.pr (v "i"))
include h hmod

/-- The trips' phase at the stage-order key of a given reading is the parsed `l3Phase`. -/
theorem phase_eq (rec d : Nat) :
    phaseAt T v (nRec v)
        (RecordOrderSelection.reorderReading (tripsW v (v "W3a" - 2)) (givenW v) rec) d =
      (List.range (v "W3a" - 2)).foldl (fun acc u ↦ acc + HoareUnloop3Coherent.phaseN T (v "w3")
        (v "W3a") (v "W3b") (v "ell") (v "i") rec d u) 0 := by
  rw [HoareUnloop3Coherent.foldl_sum]
  unfold phaseAt
  rw [Finset.sum_congr rfl (fun s hs ↦ by rw [reorder_bit v h rec s (Finset.mem_range.mp hs)]),
    show nRec v = tripLen v * (v "W3a" - 2) by unfold nRec; ring, QParamSpec.BasisAdaptiveReadout.sum_range_mul_split]
  refine Finset.sum_congr rfl (fun u hu ↦ ?_)
  unfold HoareUnloop3Coherent.phaseN
  rw [HoareUnloop3Coherent.foldl_sum, HoareUnloop3Coherent.foldl_sum,
    show Finset.range (tripLen v) = Finset.range (v "W3b" + (v "ell" + 1)) from rfl,
    Finset.sum_range_add]
  have hres : residue T v u d = HoareUnloop3Coherent.oldN T (v "w3") (v "i") d u := by
    unfold residue HoareUnloop3Coherent.oldN; rw [hmod]
  congr 1
  · refine Finset.sum_congr rfl (fun k hk ↦ ?_)
    have hk' := Finset.mem_range.mp hk
    rw [show k + tripLen v * u = u * tripLen v + k by ring,
      gidx_at v u k (by unfold tripLen; omega), if_pos hk',
      coefT_at T v u k d (by unfold tripLen; omega), if_pos hk', borrow_wrapN T v hmod u k d,
      toNat_bitN]
  · refine Finset.sum_congr rfl (fun b hb ↦ ?_)
    have hb' := Finset.mem_range.mp hb
    rw [show v "W3b" + b + tripLen v * u = u * tripLen v + (v "W3b" + b) by ring,
      gidx_at v u _ (by unfold tripLen; omega), if_neg (by omega),
      coefT_at T v u _ d (by unfold tripLen; omega), if_neg (by omega), Nat.add_sub_cancel_left,
      hres, toNat_bitN, toNat_bitN]
    rfl

end phase

/-! ### The coefficient -/

theorem coef_value (G : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ha : 2 ≤ v "W3a") (T : Tables) (hT : T.At c) (hp1 : 1 < T.pr (v "i"))
    (hcap : T.pr (v "i") ≤ 2 ^ (v "W3b" * v "w3"))
    (hGb : 2 * v "W3a" + 2 * v "W3b" + 20 ≤ G) (p : Idx) :
    SExpr.evalF l3Defs (G + 1) (ctx2 c p) coefE =
      c.lookupAmp "α" (p.1 + 2 ^ v "dim" * p.2) *
        (-1 : ℂ) ^ ((List.range (v "W3a" - 2)).foldl (fun acc u ↦ acc +
          HoareUnloop3Coherent.phaseN T (v "w3") (v "W3a") (v "W3b") (v "ell") (v "i") (v "rec")
            p.2 u) 0) / (Real.sqrt ((2 : ℝ) ^ nRec v) : ℂ) := by
  have hw : ∀ s, (ctx2 c p).lookupVar s = (HoareUnloop3Coherent.valsR v p s : ℂ) :=
    HoareUnloop3Coherent.ctxR_values c v hv p
  have vv (fl : Nat) (s : String) (hz : s ≠ "z") (hd : s ≠ "dlog") :
      SExpr.evalF l3Defs fl (ctx2 c p) (.var s) = (v s : ℂ) := by
    apply valN_var
    rw [hw s, HoareUnloop3Coherent.valsR_ne v p s hz hd]
  have vd (fl : Nat) : SExpr.evalF l3Defs fl (ctx2 c p) (.var "dlog") = (p.2 : ℂ) := by
    apply valN_var
    rw [hw "dlog"]; simp [HoareUnloop3Coherent.valsR, bindValues]
  have hph : SExpr.evalF l3Defs (G + 1) (ctx2 c p) phaseE = (((List.range (v "W3a" - 2)).foldl
      (fun acc u ↦ acc + HoareUnloop3Coherent.phaseN T (v "w3") (v "W3a") (v "W3b") (v "ell")
        (v "i") (v "rec") p.2 u) 0 : Nat) : ℂ) :=
    HoareUnloop3Coherent.l3Phase_value G (ctx2 c p) _ _ _ _ _ _ _ (v "rec") (v "w3") (v "W3a")
      (v "W3b") (v "ell") (v "i") p.2 hGb ha (vv G "rec" (by decide) (by decide))
      (vv G "w3" (by decide) (by decide)) (vv G "W3a" (by decide) (by decide))
      (vv G "W3b" (by decide) (by decide)) (vv G "ell" (by decide) (by decide))
      (vv G "i" (by decide) (by decide)) (vd G) T hT hp1 hcap
  have hN : SExpr.evalF l3Defs (G + 1) (ctx2 c p) NE = ((nRec v : Nat) : ℂ) := by
    have := valN_mul _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _
      (vv (G + 1) "W3a" (by decide) (by decide)) (valN_lit _ _ _ 2) ha)
      (valN_add _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (vv (G + 1) "W3b" (by decide) (by decide))
        (vv (G + 1) "ell" (by decide) (by decide))) (valN_lit _ _ _ 1))
    unfold NE; rw [this]; unfold nRec tripLen; congr 2
  have hamp : SExpr.evalF l3Defs (G + 1) (ctx2 c p) (.amp "α" idxE) =
      c.lookupAmp "α" (p.1 + 2 ^ v "dim" * p.2) :=
    HoareUnloop3Coherent.rd_amp (G + 1) c v hv p
  have h2 : ((((2 : Nat) : ℂ)) ^ nRec v).re = (2 : ℝ) ^ nRec v := by
    rw [show (((2 : Nat) : ℂ)) ^ nRec v = (((2 : ℝ) ^ nRec v : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
  unfold coefE
  rw [evalF_div_any, evalF_mul_any, evalF_sqrt_any, evalF_pow_any, evalF_pow_any, evalF_neg_any,
    evalF_lit_any, evalF_lit_any, hamp, hph, hN, toI_natCast, toI_natCast, zpow_natCast,
    zpow_natCast, h2, Nat.cast_one]

#verify_clean toNat_bitN
#verify_clean contribution_eq
#verify_clean borrow_wrapN
#verify_clean phase_eq
#verify_clean coef_value

end FormalRV.Audit.Gidney2025.HoareLoop3Coherent
