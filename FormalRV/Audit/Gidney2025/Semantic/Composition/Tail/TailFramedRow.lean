import FormalRV.Audit.Gidney2025.Semantic.Composition.Tail.TailFramedRun

/-!
# Parsed framed `tailAfterPrimes` row

This module proves the parsed framed `tailAfterPrimes` row `trow`. Its `assumes` is the tail's family
`tfam tIn` before the first loop, the rail holding `dlogAfter(P, y)`, and its `ensures` the family
`tfam tOut` after the windows, with the record band unnamed; the `assumes` names every wire
(`tIn_covers`) and the `ensures` every wire but the record band (`tOut_mem`). With the run, the row holds
at the lowered call: `tail_blockAt`, `tail_block` and `tail_row`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025.TailFramed

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open FormalRV.QParamSpec.BasisForget (mem_restWires)
open FormalRV.QParamSpec.Hoare.FiniteFamilyWriter (sum_toVec)
open ResourceProof (gDefs)
open HoareTailRow (Layout relBase mzBase relStride kL kH tailWidth calleeValues widthE)
open HoareLoop1LookupContract (recordStride)
open HoareLoop1Contract (spect0 spect1 spect2 spect3 spect4 spectW exponentW operandW carryW addressW productW dataBand middle head expEnd dlogEnd addrEnd ppEnd Values band_wires spect_wires ends_value data_wires)
open HoareDlogTables (Tables)

qparmspec_def trow from
  "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "tailAfterPrimes"

/-! ### The parsed row -/

/-- the rail word the tail is handed -/
def dlogE : SExpr := .app "dlogAfter" [.var "P", .var "y"]

/-- the parsed `assumes` writer: the first loop's input slices, the whole record band clean -/
def tIn : Writer := (((middle dlogE).tensor spect4).tensor
  (.ketConst false (.range .q (.var "cb") widthE))).tensor (spectW widthE (.var "dim"))

/-- the parsed `ensures` writer: the rails clean, the record band unnamed -/
def tOut : Writer :=
  ((((((((((spect0.tensor exponentW).tensor spect1).tensor operandW).tensor
    (.ketConst false (dataBand 1))).tensor carryW).tensor spect2).tensor addressW).tensor
    spect3).tensor productW).tensor spect4).tensor (spectW widthE (.var "dim"))

def tIdx : SExpr := .add (.var "z") (.mul (.pow (.lit 2) (.var "dim")) (.var "y"))

/-- the row's family: `Σ z < 2^dim . Σ y < 2^m . α(z + 2^dim·y) · |w⟩` -/
def tfam (w : Writer) : Ket :=
  .sum "z" (.pow (.lit 2) (.var "dim"))
    (.sum "y" (.pow (.lit 2) (.var "m")) (.smul (.amp "α" tIdx) (.w w)))

theorem trow_binders : trow.binders = [("α", none)] := rfl
theorem trow_given : trow.given = none := rfl
theorem trow_assumes : trow.assumes = some { ket := tfam tIn } := rfl
theorem trow_ensures : trow.ensures = some { ket := tfam tOut } := rfl

/-- the row's `requires` is the source's `requires` (both parse the installed `.prog`) -/
theorem req_old (f : Nat) (c : Ctx) (hr : SProp'.holds gDefs f c trow.requires) :
    SProp'.holds gDefs f c HoareTailWindow.tailReq.requires := hr

/-- the row's fuel: the first loop's contract fuel, room for `dlogAfter(P, ·)` -/
def rowFuel (F : Nat) (v : String → Nat) : Nat := HoareTailRow.tailFuel (F + 2 * v "P") v

/-! ### Member contexts and the writers' wires -/

/-- the family's member context at `(z, y)` -/
noncomputable def mctx (c : Ctx) (x : Nat × Nat) : Ctx :=
  (c.withVar "z" (x.1 : ℂ)).withVar "y" (x.2 : ℂ)

theorem valuesZY (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (a b : ℂ) : Values ((c.withVar "z" a).withVar "y" b) v := by
  intro s h0 h1 _
  simpa [Ctx.withVar, Ctx.lookupVar, h0, h1, Ne.symm h0, Ne.symm h1] using! hv s

theorem mctx_z (c : Ctx) (x : Nat × Nat) : (mctx c x).lookupVar "z" = (x.1 : ℂ) := by
  simp [mctx, Ctx.withVar, Ctx.lookupVar]

theorem mctx_y (c : Ctx) (x : Nat × Nat) : (mctx c x).lookupVar "y" = (x.2 : ℂ) := by
  simp [mctx, Ctx.withVar, Ctx.lookupVar]

/-- the record band's top, at the family's values -/
theorem width_valueV (f : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (hD : 2 ≤ v "D") :
    SExpr.evalF gDefs f c widthE = ((v "cb" + tailWidth v : Nat) : ℂ) := by
  have vv (s : String) (h0 : s ≠ "z") (h1 : s ≠ "y") (h2 : s ≠ "x0") :=
    valN_var gDefs f c s (v s) (hv s h0 h1 h2)
  have h1 : v "w1" < 2 ^ v "w1" := Nat.lt_two_pow_self
  have hL : v "w1" / 2 < 2 ^ (v "w1" / 2) := Nat.lt_two_pow_self
  have hH : v "w1" - v "w1" / 2 < 2 ^ (v "w1" - v "w1" / 2) := Nat.lt_two_pow_self
  have w1v := vv "w1" (by decide) (by decide) (by decide)
  have hd : SExpr.evalF gDefs f c ((SExpr.var "w1").fdiv (SExpr.lit 2)) =
      ((v "w1" / 2 : Nat) : ℂ) := valN_fdiv _ _ _ _ _ _ 2 w1v (evalF_lit_any _ _ _ _) (by omega)
  have hrel : SExpr.evalF gDefs f c
      (((((SExpr.lit 2).pow ((SExpr.var "w1").fdiv (SExpr.lit 2))).add
        ((SExpr.lit 2).pow ((SExpr.var "w1").sub ((SExpr.var "w1").fdiv (SExpr.lit 2))))).sub
          (SExpr.var "w1")).sub (SExpr.lit 2)) = (relStride v : ℂ) :=
    valN_sub _ _ _ _ _ _ 2 (valN_sub _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) hd)
        (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
          (valN_sub _ _ _ _ _ _ _ w1v hd (Nat.div_le_self _ _)))) w1v (by omega))
      (evalF_lit_any _ _ _ _) (by omega)
  have := evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (vv "cb" (by decide) (by decide) (by decide))
      (evalF_mul_nat _ _ _ _ _ _ _ (vv "W1" (by decide) (by decide) (by decide))
        (HoareLoop1Contract.stride_value f c v hv hD)))
    (vv "D" (by decide) (by decide) (by decide)))
    (evalF_mul_nat _ _ _ _ _ _ _ (vv "W1" (by decide) (by decide) (by decide)) hrel)
  unfold widthE tailWidth
  rw [this]
  congr 1
  omega

section wires
variable (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v) (h : Layout v)
include hv h

theorem tail_bands :
    Band.wires gDefs F c (.range .q (.var "cb") widthE) =
      strideWires (v "cb") 1 (tailWidth v) ∧
    Band.wires gDefs F c (.range .q widthE (.var "dim")) =
      strideWires (v "cb" + tailWidth v) 1 (v "dim" - (v "cb" + tailWidth v)) := by
  have hw := width_valueV F c v hv h.adder_width
  constructor
  · simpa only [Nat.add_sub_cancel_left] using! wires_range_q gDefs F c _ _ (v "cb")
      (v "cb" + tailWidth v) (valN_var _ _ _ _ _ (hv "cb" (by decide) (by decide) (by decide)))
      hw
  · exact wires_range_q gDefs F c _ _ _ _ hw
      (valN_var _ _ _ _ _ (hv "dim" (by decide) (by decide) (by decide)))

/-- the `assumes` names every wire -/
theorem tIn_covers (q : Nat) (hq : q < v "dim") : q ∈ Writer.wires gDefs F c tIn := by
  have G := geo_of_layout v h
  have := G.exp_dlog; have := G.dlog_addr; have := G.addr_pp; have := G.pp_cb
  have := G.w1_pow; have := G.cb_dim; have hrf := h.records_fit; have hrd := h.rec_dim
  obtain ⟨hA, hP, hE, -⟩ := band_wires F c v hv G.D2
  obtain ⟨s0, s1, s2, s3, s4, -⟩ := spect_wires F c v hv G.D2
  obtain ⟨hR, hS⟩ := tail_bands F c v hv h
  simp only [tIn, middle, head, spect0, spect1, spect2, spect3, spect4, spectW, Writer.wires,
    addressW, productW, exponentW, operandW, carryW, hA, hP, hE, s0, s1, s2, s3, s4, hR, hS,
    data_wires F c v hv, List.mem_append, FormalRV.QParamSpec.BasisRail.mem_stride1, mem_stride3]
  omega

/-- the `ensures` names every wire but the record band -/
theorem tOut_mem (q : Nat) :
    q ∈ Writer.wires gDefs F c tOut ↔ q < v "dim" ∧ ¬ (v "cb" ≤ q ∧ q < v "cb" + tailWidth v) := by
  have G := geo_of_layout v h
  have := G.exp_dlog; have := G.dlog_addr; have := G.addr_pp; have := G.pp_cb
  have := G.w1_pow; have := G.cb_dim; have hrf := h.records_fit; have hrd := h.rec_dim
  obtain ⟨hA, hP, hE, -⟩ := band_wires F c v hv G.D2
  obtain ⟨s0, s1, s2, s3, s4, -⟩ := spect_wires F c v hv G.D2
  obtain ⟨-, hS⟩ := tail_bands F c v hv h
  simp only [tOut, spect0, spect1, spect2, spect3, spect4, spectW, Writer.wires,
    addressW, productW, exponentW, operandW, carryW, hA, hP, hE, s0, s1, s2, s3, s4, hS,
    data_wires F c v hv, List.mem_append, FormalRV.QParamSpec.BasisRail.mem_stride1, mem_stride3]
  constructor
  · intro hq; omega
  · intro hq; omega

end wires

/-- a wire a family names is its writer's at some member context -/
theorem tfam_wires_sub (F : Nat) (c : Ctx) (w : Writer) (q : Nat)
    (hq : q ∈ Ket.wires gDefs F c (tfam w)) :
    ∃ a b : ℂ, q ∈ Writer.wires gDefs F ((c.withVar "z" a).withVar "y" b) w := by
  simp only [tfam, Ket.wires, List.mem_flatMap] at hq
  obtain ⟨a, _, b, _, hq⟩ := hq
  exact ⟨a, b, hq⟩

/-- a wire the writer names at the zero member is named by the family -/
theorem tfam_wires_of (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (w : Writer) (q : Nat)
    (hq : q ∈ Writer.wires gDefs F ((c.withVar "z" 0).withVar "y" 0) w) :
    q ∈ Ket.wires gDefs F c (tfam w) := by
  simp only [tfam, Ket.wires, List.mem_flatMap]
  refine ⟨0, ?_, 0, ?_, hq⟩
  · have hb := valN_pow gDefs F c (.lit 2) (.var "dim") 2 (v "dim")
      (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hv "dim"))
    simp only [valN_toN hb, List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
      List.mem_range, List.mem_singleton]
    exact ⟨0, Nat.two_pow_pos _, by simp⟩
  · have hm : (c.withVar "z" (0 : ℂ)).lookupVar "m" = (v "m" : ℂ) := by
      simpa [Ctx.withVar, Ctx.lookupVar] using! hv "m"
    have hb := valN_pow gDefs F (c.withVar "z" 0) (.lit 2) (.var "m") 2 (v "m")
      (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hm)
    simp only [valN_toN hb, List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
      List.mem_range, List.mem_singleton]
    exact ⟨0, Nat.two_pow_pos _, by simp⟩

theorem in_names_all (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (h : Layout v) :
    restWires (v "dim") (Ket.wires gDefs F c (tfam tIn)) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q hq
  obtain ⟨hlt, hno⟩ := mem_restWires _ _ q hq
  exact hno (tfam_wires_of F c v hv tIn q (tIn_covers F _ v (valuesZY c v hv 0 0) h q hlt))

theorem mem_rest_out (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (h : Layout v) (w : Nat)
    (hw : v "cb" ≤ w ∧ w < v "cb" + tailWidth v) (hwd : w < v "dim") :
    w ∈ restWires (v "dim") (Ket.wires gDefs F c (tfam tOut)) := by
  simp only [restWires, List.mem_filter, List.mem_range, decide_eq_true_eq]
  refine ⟨hwd, fun hm ↦ ?_⟩
  obtain ⟨a, b, hq⟩ := tfam_wires_sub F c tOut w hm
  exact ((tOut_mem F _ v (valuesZY c v hv a b) h w).mp hq).2 hw

/-! ### The writers write the family's labels -/

theorem rs_cv (v : String → Nat) : recordStride (calleeValues v) = recordStride v := rfl

section basis
variable (F : Nat) (c : Ctx) (v : String → Nat) (TT : Tables) (hv : Values c v) (h : Layout v)
  (tanf : Nat → Nat) (z y : Nat) (hz : c.lookupVar "z" = (z : ℂ))
  (hy : c.lookupVar "y" = (y : ℂ)) (hzlt : z < 2 ^ v "dim")
include hv h hz hy hzlt

/-- the `assumes` writer writes the tail's label before the first loop -/
theorem tin_basis (hd : SExpr.evalF gDefs F c dlogE = (dA TT v y : ℂ)) :
    basisOf gDefs F c tIn (fun _ ↦ false) = tl TT v tanf 0 (z, y) := by
  have G := geo_of_layout v h
  have := G.exp_dlog; have := G.dlog_addr; have := G.addr_pp; have := G.pp_cb
  have := G.w1_pow; have := G.cb_dim; have := G.D2
  have hrf := h.records_fit; have hrd := h.rec_dim
  have hmz : mzBase v = v "cb" + v "W1" * recordStride v := rfl
  have htw : v "W1" * recordStride v ≤ tailWidth v := by unfold tailWidth; omega
  obtain ⟨hA, hP, hE, -⟩ := band_wires F c v hv G.D2
  obtain ⟨s0, s1, s2, s3, s4, -⟩ := spect_wires F c v hv G.D2
  obtain ⟨e1, e2, e3, e4, -⟩ := ends_value F c v hv G.D2
  obtain ⟨hR, hS⟩ := tail_bands F c v hv h
  have hw := width_valueV F c v hv h.adder_width
  have hD0 := data_wires F c v hv 0
  have hD1 := data_wires F c v hv 1
  have hD2 := data_wires F c v hv 2
  have vz : toN (SExpr.evalF gDefs F c (.var "z")) = z := valN_toN (valN_var _ _ _ _ _ hz)
  have vy : toN (SExpr.evalF gDefs F c (.var "y")) = y := valN_toN (valN_var _ _ _ _ _ hy)
  have vd : toN (SExpr.evalF gDefs F c dlogE) = dA TT v y := valN_toN hd
  have vs (lo : SExpr) (l : Nat) (hl : SExpr.evalF gDefs F c lo = (l : ℂ)) :
      toN (SExpr.evalF gDefs F c ((SExpr.var "z").shr lo)) = z / 2 ^ l :=
    valN_toN (valN_shr _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hz) hl)
  have hhigh : ∀ q, v "dim" ≤ q → z.testBit q = false := fun q hq ↦
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hzlt (Nat.pow_le_pow_right (by norm_num) hq))
  funext q
  simp only [tIn, middle, head, spect0, spect1, spect2, spect3, spect4, spectW,
    exponentW, operandW, carryW, addressW, productW, basisOf]
  simp only [hA, hP, hE, s0, s1, s2, s3, s4, hR, hS, hD0, hD1, hD2, vz, vy, vd, vs _ _ e1,
    vs _ _ e2, vs _ _ e3, vs _ _ e4, vs _ _ hw]
  simp (config := { maxSteps := 4000000 }) only [FormalRV.Audit.Gidney2025.HoareConstAddCoherent.writeBits_ite1, FormalRV.Audit.Gidney2025.HoareConstAddCoherent.writeBits_ite3, FormalRV.Audit.Gidney2025.HoareConstAddCoherent.clear_ite1,
    FormalRV.Audit.Gidney2025.HoareConstAddCoherent.clear_ite3, FormalRV.Audit.Gidney2025.HoareConstAddCoherent.testBit_div_pow]
  simp (config := { maxSteps := 4000000 }) only [tl, HoareLoop1Coherent.lab,
    HoareLoop1Coherent.dl, spT, rs_cv]
  simp (config := { maxSteps := 4000000 }) (disch := decide) only
    [HoareTailRow.calleeValues_ne]
  rcases (show q < v "expBase" ∨ (v "expBase" ≤ q ∧ q < v "expBase" + v "m") ∨
      (v "expBase" + v "m" ≤ q ∧ q < v "dlogBase") ∨
      (v "dlogBase" ≤ q ∧ q < v "dlogBase" + 3 * v "D" ∧ (q - v "dlogBase") % 3 = 0) ∨
      (v "dlogBase" ≤ q ∧ q < v "dlogBase" + 3 * v "D" ∧ (q - v "dlogBase") % 3 = 1) ∨
      (v "dlogBase" ≤ q ∧ q < v "dlogBase" + 3 * v "D" ∧ (q - v "dlogBase") % 3 = 2) ∨
      (v "dlogBase" + 3 * v "D" ≤ q ∧ q < v "addrBase") ∨
      (v "addrBase" ≤ q ∧ q < v "addrBase" + v "w1") ∨
      (v "addrBase" + v "w1" ≤ q ∧ q < v "ppBase") ∨
      (v "ppBase" ≤ q ∧ q < v "ppBase" + 2 ^ v "w1") ∨
      (v "ppBase" + 2 ^ v "w1" ≤ q ∧ q < v "cb") ∨
      (v "cb" ≤ q ∧ q < v "cb" + v "W1" * recordStride v) ∨
      (v "cb" + v "W1" * recordStride v ≤ q ∧ q < v "cb" + tailWidth v) ∨
      (v "cb" + tailWidth v ≤ q ∧ q < v "dim") ∨ v "dim" ≤ q by omega) with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
  simp (disch := omega) only [ite_eq_left, ite_eq_right] <;>
  first | rfl | (congr 1; omega) | (rw [hhigh q (by omega)])

/-- the `ensures` writer writes the tail's label after the windows -/
theorem tout_basis
    (hdl : HoareLoop1Coherent.dl (calleeValues v) tanf (v "W1") (dA TT v y) y = 0) :
    basisOf gDefs F c tOut (fun _ ↦ false) = tl TT v tanf (v "W1") (z, y) := by
  have G := geo_of_layout v h
  have := G.exp_dlog; have := G.dlog_addr; have := G.addr_pp; have := G.pp_cb
  have := G.w1_pow; have := G.cb_dim; have := G.D2
  have hrf := h.records_fit; have hrd := h.rec_dim
  have hmz : mzBase v = v "cb" + v "W1" * recordStride v := rfl
  have htw : v "W1" * recordStride v ≤ tailWidth v := by unfold tailWidth; omega
  obtain ⟨hA, hP, hE, -⟩ := band_wires F c v hv G.D2
  obtain ⟨s0, s1, s2, s3, s4, -⟩ := spect_wires F c v hv G.D2
  obtain ⟨e1, e2, e3, e4, -⟩ := ends_value F c v hv G.D2
  obtain ⟨-, hS⟩ := tail_bands F c v hv h
  have hw := width_valueV F c v hv h.adder_width
  have hD0 := data_wires F c v hv 0
  have hD1 := data_wires F c v hv 1
  have hD2 := data_wires F c v hv 2
  have vz : toN (SExpr.evalF gDefs F c (.var "z")) = z := valN_toN (valN_var _ _ _ _ _ hz)
  have vy : toN (SExpr.evalF gDefs F c (.var "y")) = y := valN_toN (valN_var _ _ _ _ _ hy)
  have vs (lo : SExpr) (l : Nat) (hl : SExpr.evalF gDefs F c lo = (l : ℂ)) :
      toN (SExpr.evalF gDefs F c ((SExpr.var "z").shr lo)) = z / 2 ^ l :=
    valN_toN (valN_shr _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hz) hl)
  have hhigh : ∀ q, v "dim" ≤ q → z.testBit q = false := fun q hq ↦
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hzlt (Nat.pow_le_pow_right (by norm_num) hq))
  funext q
  simp only [tOut, spect0, spect1, spect2, spect3, spect4, spectW,
    exponentW, operandW, carryW, addressW, productW, basisOf]
  simp only [hA, hP, hE, s0, s1, s2, s3, s4, hS, hD0, hD1, hD2, vz, vy, vs _ _ e1,
    vs _ _ e2, vs _ _ e3, vs _ _ e4, vs _ _ hw]
  simp (config := { maxSteps := 4000000 }) only [FormalRV.Audit.Gidney2025.HoareConstAddCoherent.writeBits_ite1, FormalRV.Audit.Gidney2025.HoareConstAddCoherent.clear_ite1, FormalRV.Audit.Gidney2025.HoareConstAddCoherent.clear_ite3,
    FormalRV.Audit.Gidney2025.HoareConstAddCoherent.testBit_div_pow]
  simp (config := { maxSteps := 4000000 }) only [tl, HoareLoop1Coherent.lab, hdl,
    Nat.zero_testBit, spT, rs_cv]
  simp (config := { maxSteps := 4000000 }) (disch := decide) only
    [HoareTailRow.calleeValues_ne]
  rcases (show q < v "expBase" ∨ (v "expBase" ≤ q ∧ q < v "expBase" + v "m") ∨
      (v "expBase" + v "m" ≤ q ∧ q < v "dlogBase") ∨
      (v "dlogBase" ≤ q ∧ q < v "dlogBase" + 3 * v "D" ∧ (q - v "dlogBase") % 3 = 0) ∨
      (v "dlogBase" ≤ q ∧ q < v "dlogBase" + 3 * v "D" ∧ (q - v "dlogBase") % 3 = 1) ∨
      (v "dlogBase" ≤ q ∧ q < v "dlogBase" + 3 * v "D" ∧ (q - v "dlogBase") % 3 = 2) ∨
      (v "dlogBase" + 3 * v "D" ≤ q ∧ q < v "addrBase") ∨
      (v "addrBase" ≤ q ∧ q < v "addrBase" + v "w1") ∨
      (v "addrBase" + v "w1" ≤ q ∧ q < v "ppBase") ∨
      (v "ppBase" ≤ q ∧ q < v "ppBase" + 2 ^ v "w1") ∨
      (v "ppBase" + 2 ^ v "w1" ≤ q ∧ q < v "cb") ∨
      (v "cb" ≤ q ∧ q < v "cb" + v "W1" * recordStride v) ∨
      (v "cb" + v "W1" * recordStride v ≤ q ∧ q < v "cb" + tailWidth v) ∨
      (v "cb" + tailWidth v ≤ q ∧ q < v "dim") ∨ v "dim" ≤ q by omega) with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
  simp (disch := omega) only [ite_eq_left, ite_eq_right] <;>
  first | rfl | (congr 1; omega) | (rw [hhigh q (by omega)])

end basis

/-! ### The two family columns -/

/-- the family's amplitude at `(z, y)` -/
noncomputable def tamp (c : Ctx) (v : String → Nat) (x : Nat × Nat) : ℂ :=
  c.lookupAmp "α" (x.1 + 2 ^ v "dim" * x.2)

theorem tfam_vector (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (w : Writer) (hw : isBasisWriter w = true) :
    Ket.toVec gDefs F c (v "dim") (tfam w) =
      ∑ x ∈ TS v,
        tamp c v x • f_to_vec (v "dim") (basisOf gDefs F (mctx c x) w (fun _ ↦ false)) := by
  rw [tfam, sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 (v "dim") (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hv "dim")))]
  simp only [TS, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro z _
  have hm : (c.withVar "z" (z : ℂ)).lookupVar "m" = (v "m" : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using! hv "m"
  rw [sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 (v "m") (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hm))]
  apply Finset.sum_congr rfl
  intro y _
  rw [toVec_smul, toVec_of_isBasis _ _ _ _ _ hw]
  congr 1
  have hindex : SExpr.evalF gDefs F ((c.withVar "z" (z : ℂ)).withVar "y" (y : ℂ)) tIdx =
      ((z + 2 ^ v "dim" * y : Nat) : ℂ) := by
    apply evalF_add_nat
    · exact valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar])
    · apply evalF_mul_nat
      · exact valN_pow _ _ _ _ _ 2 (v "dim") (evalF_lit_any _ _ _ _)
          (valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using! hv "dim"))
      · exact valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar])
  rw [SExpr.evalF, hindex, toN_natCast]
  rfl

section columns
variable (F : Nat) (c : Ctx) (v : String → Nat) (TT : Tables) (aenv : ArrEnv) (h : Layout v)
  (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (hT : TT.At c)
include h hv hT

/-- the `assumes` column is the family before the first loop -/
theorem in_density :
    Ket.toVec gDefs (rowFuel F v) c (v "dim") (tfam tIn) *
        (Ket.toVec gDefs (rowFuel F v) c (v "dim") (tfam tIn))ᴴ =
      superOf (v "dim") (TS v) (tamp c v) (tl TT v (arrAt aenv "Tanf") 0) := by
  rw [tfam_vector _ c v hv tIn rfl, ← superOf_eq_ket]
  refine FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr _ _ _ _ _ (fun x hx ↦ ?_)
  have hx' := (mem_TS v x).mp hx
  have vals := valuesZY c v hv (x.1 : ℂ) (x.2 : ℂ)
  refine tin_basis _ (mctx c x) v TT vals h _ x.1 x.2 (mctx_z c x) (mctx_y c x) hx'.1 ?_
  have e := HoareDlogAfter.dlogAfter_app_value (v "P")
    (F + AnfFold.anfFuel (v "w1") (v "D") (2 ^ v "w1") + 1) (mctx c x) (.var "P") (.var "y")
    (v "P") (v "mx") (v "D") (v "w1") (v "W1") x.2 TT hT
    (vals "P" (by decide) (by decide) (by decide)) (vals "mx" (by decide) (by decide) (by decide))
    (vals "D" (by decide) (by decide) (by decide)) (vals "w1" (by decide) (by decide) (by decide))
    (vals "W1" (by decide) (by decide) (by decide))
    (valN_var _ _ _ _ _ (vals "P" (by decide) (by decide) (by decide)))
    (valN_var _ _ _ _ _ (mctx_y c x))
  have hf : F + AnfFold.anfFuel (v "w1") (v "D") (2 ^ v "w1") + 1 + 2 * v "P" + v "W1" +
      v "w1" + 10 = rowFuel F v := by
    unfold rowFuel HoareTailRow.tailFuel HoareLoop1LookupAgreement.fuel; omega
  rw [hf] at e
  exact e

/-- the `ensures` column is the family after the windows -/
theorem out_density (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (htab : TableLaw TT v (arrAt aenv "Tanf")) :
    Ket.toVec gDefs (rowFuel F v) c (v "dim") (tfam tOut) *
        (Ket.toVec gDefs (rowFuel F v) c (v "dim") (tfam tOut))ᴴ =
      superOf (v "dim") (TS v) (tamp c v) (tl TT v (arrAt aenv "Tanf") (v "W1")) := by
  rw [tfam_vector _ c v hv tOut rfl, ← superOf_eq_ket]
  refine FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr _ _ _ _ _ (fun x hx ↦ ?_)
  have hx' := (mem_TS v x).mp hx
  exact tout_basis _ (mctx c x) v TT (valuesZY c v hv (x.1 : ℂ) (x.2 : ℂ)) h _ x.1 x.2
    (mctx_z c x) (mctx_y c x) hx'.1 (dl_zero c v TT aenv h hv ht hT htab 0 x.2 hx'.2)

end columns

/-! ### The row -/

open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)

/-- the framed `tailAfterPrimes` row at one context, from the run -/
theorem tail_blockAt (F : Nat) (c : Ctx) (v : String → Nat) (TT : Tables) (aenv : ArrEnv) (tb : Nat → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ)) (hT : TT.At c)
    (hr : SProp'.holds gDefs (rowFuel F v) c trow.requires) :
    BlockAt trow gDefs (rowFuel F v) c (v "dim") (HoareTailRow.command v aenv tb) := by
  have hr0 := req_old _ c hr
  have h := HoareTailRow.layout_of_requires _ c v hv hr0
  have htab : TableLaw TT v (arrAt aenv "Tanf") := fun j addr hj ha ↦
    HoareTailRow.tail_table _ c v hv hr0 _ ht TT hT j addr hj ha
  intro ρ hρ
  have hin : ρ = superOf (v "dim") (TS v) (tamp c v) (tl TT v (arrAt aenv "Tanf") 0) := by
    have h' := hρ
    unfold AssertionHolds at h'
    rw [trow_assumes] at h'
    have e := (satisfiesKetStab_eq_full _ _ _ _ _ ρ (in_names_all _ c v hv h)).mp h'
    rw [e]
    exact in_density F c v TT aenv h hv hT
  show postHolds gDefs (rowFuel F v) c (v "dim") trow.ensures trow.ensures
    (c_eval (HoareTailRow.command v aenv tb) ρ)
  rw [trow_ensures]
  change satisfiesKetStab gDefs (rowFuel F v) c (v "dim") (tfam tOut)
    (c_eval (HoareTailRow.command v aenv tb) ρ)
  unfold satisfiesKetStab
  dsimp only
  have hB := TB_facts v h (R1 F c v) (R1_mem F c v h hv) (v "W1") le_rfl
  have htop := relBase_top v
  have hmz := (mz_fit v h).1
  have hsub : ∀ w ∈ TB (R1 F c v) v (v "W1"),
      w ∈ restWires (v "dim") (Ket.wires gDefs (rowFuel F v) c (tfam tOut)) := by
    intro w hw
    obtain ⟨h1, h2, h3⟩ := hB w hw
    exact mem_rest_out _ c v hv h w ⟨h1, by rcases h3 with h3 | h3 <;> omega⟩ h2
  have hfit : ∀ w ∈ TB (R1 F c v) v (v "W1"), w < v "dim" := fun w hw ↦ (hB w hw).2.1
  rw [out_density F c v TT aenv h hv hT ht htab, ← forgetRest_absorb_subset _ _ _ hsub hfit,
    ← forgetRest_absorb_subset _ _ _ hsub hfit (superOf _ _ _ _), hin]
  exact congrArg _ (tail_run F c v TT aenv tb h hv ht hT htab (tamp c v))

/-- the framed `tailAfterPrimes` row at the lowered call, from its callees' parsed rows -/
theorem tail_block (F : Nat) (c : Ctx) (v : String → Nat) (TT : Tables) (aenv : ArrEnv) (tb : Nat → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ)) (hT : TT.At c) :
    Block trow gDefs (rowFuel F v) c (v "dim") (HoareTailRow.command v aenv tb) := by
  unfold Block
  rw [trow_binders]
  intro α hr
  exact tail_blockAt F _ v TT aenv tb (fun s ↦ by simpa [Ctx.lookupVar] using! hv s)
    (fun n ↦ by simpa [Ctx.lookupArr] using! ht n) hT hr

theorem tail_row (F : Nat) (c : Ctx) (v : String → Nat) (TT : Tables) (aenv : ArrEnv) (tb : Nat → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ)) (hT : TT.At c) :
    SourceRow trow gDefs (rowFuel F v) c (v "dim") (HoareTailRow.command v aenv tb) :=
  (sourceRow_none _ _ _ _ _ _ trow_given).mpr (tail_block F c v TT aenv tb hv ht hT)

#verify_clean tail_blockAt
#verify_clean tail_row

end FormalRV.Audit.Gidney2025.TailFramed
