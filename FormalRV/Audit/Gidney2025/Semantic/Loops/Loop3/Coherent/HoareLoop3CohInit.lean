import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Coherent.HoareLoop3CohStages
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Coherent.HoareLoop3CohSpec
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Round.HoareUnloop3RoundParse

/-!
# Input of the coherent gLoop3 row

This module reads the coherent `gLoop3` row's input. Its parsed `requires` gives the production layout and
`top ≤ cb` (`layout_draft`); its parsed `assumes` is the finite family over `(z, dlog)` of the closed-form
labels `lab0`, which name every wire (`in_vector`, `in_rest`); and the input state satisfies the branch
invariant with no record written yet (`brInv_input`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025.HoareLoop3Coherent

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.DefCongr
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open HoareLookupWriters (clearBand)
open HoareConstAddCoherent (writeBits_ite1 writeBits_ite3)
open HoareUnloop3Coherent (clearBand_ite1 clearBand_ite3 clearBand_one_ite)
open ResourceProof (gDefs)

/-! ### The layout from the coherent `requires` -/

/-- The coherent `requires` is the production outer `requires` followed by `top ≤ cb`. -/
theorem layout_draft (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds l3Defs F c draft.requires) :
    HoareLoop3Layout.Layout v ∧ v "top" ≤ v "cb" := by
  have hr' := (holds_l3 F draft.requires (by
    intro n hn
    simp [draft, SProp'.appsOf, SExpr.appsOf, gNames] at hn ⊢
    tauto) c).mp hr
  have hold : SProp'.holds gDefs F c HoareLoop3RecordGuard.loopRow.requires := by
    rw [← draft_eq]; exact hr'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h24⟩ := hr'
  refine ⟨HoareLoop3Layout.layout_of_requires F c v hv hold, ?_⟩
  exact le_of_holds _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "top")) (valN_var _ _ _ _ _ (hv "cb"))
    h24

#verify_clean layout_draft

/-! ### The input label -/

/-- The local record region's width `endE - cb`. -/
def spanN (v : String → Nat) : Nat :=
  2 ^ (2 * v "w3") - 2 * v "w3" - 1 +
    (v "W3a" - 2) * (v "W3b" * (2 ^ (2 * v "w3") - 2 * v "w3" + 3 * v "ell") + v "ell" + 1) +
    v "ell" + 1

/-- The saved slots' width. -/
def savedN (v : String → Nat) : Nat := (v "W3a" - 2) * v "W3b"

/-- The `assumes` label at a member `(z, dlog)`. -/
noncomputable def lab0 (v : String → Nat) (z d : Nat) : Nat → Bool :=
  clearBand (strideWires (v "recBase") 1 (savedN v)) <|
  clearBand (strideWires (v "cb") 1 (spanN v)) <|
  clearBand (strideWires (v "ppBase") 1 (2 ^ (2 * v "w3"))) <|
  clearBand (strideWires (v "addrBase") 1 (2 * v "w3")) <|
  clearBand (strideWires (v "helpBase") 1 (v "addrBase" - v "helpBase")) <|
  clearBand (strideWires (v "resBase") 1 (v "helpBase" - v "resBase")) <|
  writeBits (strideWires (v "dlogBase" + 1) 3 (v "W3a" * v "w3")) d <|
  writeBits (strideWires 0 1 (v "dim")) z (fun _ ↦ false)

theorem lab0_ite (v : String → Nat) (z d q : Nat) :
    lab0 v z d q =
      if v "recBase" ≤ q ∧ q < v "recBase" + savedN v then false
      else if v "cb" ≤ q ∧ q < v "cb" + spanN v then false
      else if v "ppBase" ≤ q ∧ q < v "ppBase" + 2 ^ (2 * v "w3") then false
      else if v "addrBase" ≤ q ∧ q < v "addrBase" + 2 * v "w3" then false
      else if v "helpBase" ≤ q ∧ q < v "helpBase" + (v "addrBase" - v "helpBase") then false
      else if v "resBase" ≤ q ∧ q < v "resBase" + (v "helpBase" - v "resBase") then false
      else if v "dlogBase" + 1 ≤ q ∧ q < v "dlogBase" + 1 + 3 * (v "W3a" * v "w3") ∧
          (q - (v "dlogBase" + 1)) % 3 = 0 then d.testBit ((q - (v "dlogBase" + 1)) / 3)
      else if 0 ≤ q ∧ q < 0 + v "dim" then z.testBit (q - 0) else false := by
  simp only [lab0, clearBand_ite1, writeBits_ite1, writeBits_ite3]

/-! ### The parsed input bands -/

section bands
variable (F : Nat) (ck : Ctx) (v : String → Nat) (hw : ∀ s, ck.lookupVar s = (v s : ℂ))
  (hpg : 2 * v "w3" + 1 ≤ 2 ^ (2 * v "w3")) (ha : 2 ≤ v "W3a")
include hw hpg ha

theorem spanE_value (fl : Nat) : SExpr.evalF l3Defs fl ck spanE = ((spanN v : Nat) : ℂ) := by
  have vv (s : String) := valN_var l3Defs fl ck s (v s) (hw s)
  have hp := valN_pow l3Defs fl ck _ _ 2 (2 * v "w3") (evalF_lit_any _ _ _ _)
    (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (vv "w3"))
  have h2 := evalF_mul_nat l3Defs fl ck _ _ _ _ (evalF_lit_any _ _ _ 2) (vv "w3")
  have hd := valN_sub l3Defs fl ck _ _ _ _ hp h2 (by omega)
  have hstep := evalF_add_nat l3Defs fl ck _ _ _ _ hd (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 3)
    (vv "ell"))
  have hround := evalF_add_nat l3Defs fl ck _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
    (evalF_mul_nat _ _ _ _ _ _ _ (vv "W3b") hstep) (vv "ell")) (evalF_lit_any _ _ _ 1)
  have hfirst := valN_sub l3Defs fl ck _ _ _ _ hd (evalF_lit_any _ _ _ 1) (by omega)
  exact evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ hfirst
    (evalF_mul_nat _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (vv "W3a") (evalF_lit_any _ _ _ 2) ha) hround))
    (vv "ell")) (evalF_lit_any _ _ _ 1)

/-- Every band of the `assumes` writer, at fuel `F`. -/
theorem in_bands :
    (Band.range .q (.lit 0) (.var "dim")).wires l3Defs F ck = strideWires 0 1 (v "dim") ∧
    HoareUnloop3Coherent.dlogFullBand.wires l3Defs F ck = strideWires (v "dlogBase" + 1) 3 (v "W3a" * v "w3") ∧
    (Band.range .q (.var "resBase") (.var "helpBase")).wires l3Defs F ck =
      strideWires (v "resBase") 1 (v "helpBase" - v "resBase") ∧
    (Band.range .q (.var "helpBase") (.var "addrBase")).wires l3Defs F ck =
      strideWires (v "helpBase") 1 (v "addrBase" - v "helpBase") ∧
    (Band.range .q (.var "addrBase") ((SExpr.var "addrBase").add w2E)).wires l3Defs F ck =
      strideWires (v "addrBase") 1 (2 * v "w3") ∧
    (Band.range .q (.var "ppBase") ((SExpr.var "ppBase").add sw2E)).wires l3Defs F ck =
      strideWires (v "ppBase") 1 (2 ^ (2 * v "w3")) ∧
    (Band.range .q (.var "cb") endE).wires l3Defs F ck = strideWires (v "cb") 1 (spanN v) ∧
    (Band.range .q (.var "recBase") ((SExpr.var "recBase").add savedE)).wires l3Defs F ck =
      strideWires (v "recBase") 1 (savedN v) := by
  have vv (s : String) := valN_var l3Defs F ck s (v s) (hw s)
  have lit (n : Nat) := evalF_lit_any l3Defs F ck n
  have hw2 : SExpr.evalF l3Defs F ck w2E = ((2 * v "w3" : Nat) : ℂ) :=
    evalF_mul_nat _ _ _ _ _ _ _ (lit 2) (vv "w3")
  have hsw2 : SExpr.evalF l3Defs F ck sw2E = ((2 ^ (2 * v "w3") : Nat) : ℂ) :=
    valN_pow _ _ _ _ _ 2 _ (lit 2) hw2
  have hsaved : SExpr.evalF l3Defs F ck savedE = ((savedN v : Nat) : ℂ) :=
    evalF_mul_nat _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (vv "W3a") (lit 2) ha) (vv "W3b")
  have tidy (a n : Nat) : a + n - a = n := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using wires_range_q l3Defs F ck _ _ 0 (v "dim") (lit 0) (vv "dim")
  · rw [HoareUnloop3Coherent.dlogFullBand, wires_strided_q _ _ _ _ _ _ (v "dlogBase" + 1)
      (v "dlogBase" + 1 + 3 * (v "W3a" * v "w3")) 3
      (evalF_add_nat _ _ _ _ _ _ _ (vv "dlogBase") (lit 1))
      (by rw [show v "dlogBase" + 1 + 3 * (v "W3a" * v "w3") =
          v "dlogBase" + 3 * (v "W3a" * v "w3") + 1 by ring]
          exact evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "dlogBase")
            (evalF_mul_nat _ _ _ _ _ _ _ (lit 3) (evalF_mul_nat _ _ _ _ _ _ _ (vv "W3a") (vv "w3"))))
            (lit 1)) (lit 3) (by decide),
      show v "dlogBase" + 1 + 3 * (v "W3a" * v "w3") - (v "dlogBase" + 1) + 3 - 1 =
        3 * (v "W3a" * v "w3") + 3 - 1 by omega, stride_cells _ _ (by decide)]
  · exact wires_range_q l3Defs F ck _ _ _ _ (vv "resBase") (vv "helpBase")
  · exact wires_range_q l3Defs F ck _ _ _ _ (vv "helpBase") (vv "addrBase")
  · have := wires_range_q l3Defs F ck _ _ _ _ (vv "addrBase")
      (evalF_add_nat _ _ _ _ _ _ _ (vv "addrBase") hw2)
    rwa [tidy] at this
  · have := wires_range_q l3Defs F ck _ _ _ _ (vv "ppBase")
      (evalF_add_nat _ _ _ _ _ _ _ (vv "ppBase") hsw2)
    rwa [tidy] at this
  · have := wires_range_q l3Defs F ck _ _ _ _ (vv "cb")
      (evalF_add_nat _ _ _ _ _ _ _ (vv "cb") (spanE_value ck v hw hpg ha F))
    rwa [tidy] at this
  · have := wires_range_q l3Defs F ck _ _ _ _ (vv "recBase")
      (evalF_add_nat _ _ _ _ _ _ _ (vv "recBase") hsaved)
    rwa [tidy] at this

end bands

#verify_clean lab0_ite
#verify_clean in_bands

/-! ### The parsed `assumes` as a family -/

theorem lab0_vals (v : String → Nat) (p : Idx) :
    lab0 (HoareUnloop3Coherent.valsR v p) = lab0 v := by
  funext z d
  simp [lab0, spanN, savedN, HoareUnloop3Coherent.valsR, HoareLoop4LawNumeric.bindValues]

section parse
variable (F : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
  (hpg : 2 * v "w3" + 1 ≤ 2 ^ (2 * v "w3")) (ha : 2 ≤ v "W3a")
include hv hpg ha

theorem in_basis (p : Idx) :
    basisOf l3Defs F (ctx2 c p) inW (fun _ ↦ false) = lab0 v p.1 p.2 := by
  have hw : ∀ s, (ctx2 c p).lookupVar s = (HoareUnloop3Coherent.valsR v p s : ℂ) :=
    HoareUnloop3Coherent.ctxR_values c v hv p
  have hpg' : 2 * HoareUnloop3Coherent.valsR v p "w3" + 1 ≤
      2 ^ (2 * HoareUnloop3Coherent.valsR v p "w3") := by
    rw [HoareUnloop3Coherent.valsR_ne v p "w3" (by decide) (by decide)]; exact hpg
  have ha' : 2 ≤ HoareUnloop3Coherent.valsR v p "W3a" := by
    rw [HoareUnloop3Coherent.valsR_ne v p "W3a" (by decide) (by decide)]; exact ha
  obtain ⟨b0, bd, br, bh, ba, bp, bc, bs⟩ :=
    in_bands F (ctx2 c p) (HoareUnloop3Coherent.valsR v p) hw hpg' ha'
  rw [← lab0_vals v p]
  simp only [inW, zeroR, basisOf, evalF_var_any, hw, toN_natCast, b0, bd, br, bh, ba, bp, bc, bs,
    lab0, clearBand]
  simp [HoareUnloop3Coherent.valsR, HoareLoop4LawNumeric.bindValues]

theorem in_vector :
    Ket.toVec l3Defs F c (v "dim") (HoareUnloop3Coherent.rdFam (.amp "α" idxE) inW) = ∑ p ∈ S0 v,
      c.lookupAmp "α" (p.1 + 2 ^ v "dim" * p.2) • f_to_vec (v "dim") (lab0 v p.1 p.2) := by
  rw [fam2_vector _ _ c v hv _ _ inW_basis]
  refine Finset.sum_congr rfl (fun p _ ↦ ?_)
  rw [show SExpr.evalF l3Defs F (ctx2 c p) (.amp "α" idxE) =
      c.lookupAmp "α" (p.1 + 2 ^ v "dim" * p.2) from
    HoareUnloop3Coherent.rd_amp F c v hv p, in_basis F c v hv hpg ha p]

theorem in_rest :
    restWires (v "dim") (Ket.wires l3Defs F c (HoareUnloop3Coherent.rdFam (.amp "α" idxE) inW)) = [] := by
  unfold restWires
  rw [List.filter_eq_nil_iff]
  intro q hq
  simp only [decide_eq_true_eq, not_not, List.mem_range] at hq ⊢
  rw [fam2_mem l3Defs F c v hv _ inW q True (fun p _ ↦ ?_)]
  · trivial
  have hw : ∀ s, (ctx2 c p).lookupVar s = (HoareUnloop3Coherent.valsR v p s : ℂ) :=
    HoareUnloop3Coherent.ctxR_values c v hv p
  have hpg' : 2 * HoareUnloop3Coherent.valsR v p "w3" + 1 ≤
      2 ^ (2 * HoareUnloop3Coherent.valsR v p "w3") := by
    rw [HoareUnloop3Coherent.valsR_ne v p "w3" (by decide) (by decide)]; exact hpg
  have ha' : 2 ≤ HoareUnloop3Coherent.valsR v p "W3a" := by
    rw [HoareUnloop3Coherent.valsR_ne v p "W3a" (by decide) (by decide)]; exact ha
  obtain ⟨b0, -⟩ := in_bands F (ctx2 c p) (HoareUnloop3Coherent.valsR v p) hw hpg' ha'
  simp only [inW, zeroR, Writer.wires, List.mem_append, iff_true]
  iterate 7 left
  rw [b0, FormalRV.QParamSpec.BasisRail.mem_stride1,
    HoareUnloop3Coherent.valsR_ne v p "dim" (by decide) (by decide)]
  omega

end parse

/-! ### The input state satisfies the branch invariant with no record -/

theorem keyBranch_nil {dim : Nat} (m : Nat) (X : DensityMat dim) : keyBranch dim [] m X = X := by
  unfold keyBranch
  rw [RecordChannelFrame.band_cells]
  simp [FormalRV.QParamSpec.SeqBasisWriter.cellsProj_nil]

theorem brInv_input {dim : Nat} {ι : Type} (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool) :
    BrInv [] [] S (fun _ ↦ a) (fun _ ↦ lab) (superOf dim S a lab) := by
  refine ⟨HoareUnloop3Coherent.superOf_psd S a lab, ?_, ?_, ?_⟩
  · show _ = ∑ m : Fin (2 ^ ([] : List Nat).length), keyBranch dim [] m.val _
    simp [keyBranch_nil]
  · intro m hm
    rw [keyBranch_nil]
  · intro m hm x _
    simp only [List.length_nil, pow_zero, Nat.lt_one_iff] at hm
    subst hm
    rfl

#verify_clean in_basis
#verify_clean in_vector
#verify_clean in_rest
#verify_clean brInv_input

end FormalRV.Audit.Gidney2025.HoareLoop3Coherent
