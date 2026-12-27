import FormalRV.Audit.Gidney2025.Semantic.Preparation.PrepGadgets
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.AnfFoldValue
import FormalRV.Arithmetic.ModularAdder.Gidney.CondAddTightFlag
import FormalRV.QParamSpec.Hoare.Cells
import FormalRV.QParamSpec.CallFrameTwoWindow

/-!
# Source contracts of the two constant-read preparations

This module proves the source contracts of the constant-read preparations `prepConst` and `prepMaskedP`,
parsed as `constRow` and `maskedRow`. The maintained arithmetic actions `prepareConstRead` and
`prepareMaskedConstRead` supply the implementation (`const_cells`, `masked_cells`), and the local support
rule retains all unnamed wires. `const_block` and `masked_block` give the two rows, `const_parsed` and
`masked_parsed` the parsed rows, and `source_coverage` shows that both rows bind the actual source gadgets
and that neither gadget body has child calls.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.Gidney2025.HoarePrepContracts

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam
open FormalRV.Shor.Program.GateLang FormalRV.Arithmetic
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.SeqBasisWriter
open ResourceProof (gGadgets gDefs)

qparmspec_def constRow from "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "prepConst"
qparmspec_def maskedRow from "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "prepMaskedP"

def context (c : Ctx) (v : String → Nat) : Ctx :=
  { c with vars := [("dim", (v "dim" : ℂ)), ("W", (v "W" : ℂ)),
    ("d", (v "d" : ℂ)), ("p", (v "p" : ℂ)), ("flag", (v "flag" : ℂ))] ++ c.vars }

def readBand : Band := .strided .q (.lit 0) (.mul (.lit 3) (.var "W")) (.lit 3)
def flagBand : Band := .one .q (.var "flag")
def xorValue (d : SExpr) : SExpr := .app "bitXor" [.var "W", .var "x", d]
def readCells (W x : Nat) : List (Nat × Bool) :=
  (List.range W).map (fun i ↦ (3 * i, x.testBit i))

theorem three_mul_value (n : Nat) : (3 : ℂ) * (n : ℂ) = ((3 * n : Nat) : ℂ) := by
  push_cast
  rfl

theorem readCells_fit (dim W x : Nat) (h : 3 * W ≤ dim) :
    ∀ p ∈ readCells W x, p.1 < dim := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
  have := List.mem_range.mp hi
  dsimp only
  omega

theorem const_cells (dim W d x : Nat) (h : 3 * W ≤ dim) :
    CellStep dim (gateCom dim (prepareConstRead W d)) (readCells W x)
      (readCells W (xorNN W x d)) := by
  have hc : IsPairChannel dim (gateCom dim (prepareConstRead W d))
      (Gate.applyNat (prepareConstRead W d)) := by
    by_cases hz : W = 0
    · subst W
      exact IsPairChannel.cskip dim
    · exact IsPairChannel.gateCom _ _ (prepareConstRead_wt_at dim W d (by omega) h)
  apply CellStep.ofMeet _ _ hc _ _ (readCells_fit _ _ _ h) (readCells_fit _ _ _ h)
  intro f hf
  rw [cellsInd_eq_one_iff] at hf ⊢
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
  have hi' := List.mem_range.mp hi
  have hx : f (read_idx i) = x.testBit i :=
    hf (3 * i, x.testBit i) (List.mem_map.mpr ⟨i, hi, rfl⟩)
  change Gate.applyNat (prepareConstRead W d) f (read_idx i) = _
  rw [prepareConstRead_at_read_idx W d f i hi', hx, testBit_xorNN _ _ _ _ hi']

theorem masked_cells (dim W p flag b x : Nat) (hb : b < 2) (h : 3 * W ≤ dim)
    (hf : flag < dim) (hsep : ∀ i < W, flag ≠ 3 * i) :
    CellStep dim (gateCom dim (prepareMaskedConstRead W p flag))
      ((flag, b.testBit 0) :: readCells W x)
      ((flag, b.testBit 0) :: readCells W (xorNN W x (b * p))) := by
  have hs : ∀ i < W, flag ≠ read_idx i := hsep
  apply CellStep.ofMeet _ _ (IsPairChannel.gateCom _ _
    (prepareMaskedConstRead_wt_at dim W p flag (by omega) h hf hs)) _ _
    (by intro q hq; rcases List.mem_cons.mp hq with rfl | hq
        · exact hf
        · exact readCells_fit _ _ _ h q hq)
    (by intro q hq; rcases List.mem_cons.mp hq with rfl | hq
        · exact hf
        · exact readCells_fit _ _ _ h q hq)
  intro f hin
  rw [cellsInd_eq_one_iff] at hin ⊢
  have hbval : f flag = b.testBit 0 := hin (flag, b.testBit 0) (by simp)
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · rw [prepareMaskedConstRead_preserves_outside W p flag f flag hs]
    exact hbval
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    have hi' := List.mem_range.mp hi
    have hx : f (read_idx i) = x.testBit i :=
      hin (3 * i, x.testBit i) (by right; exact List.mem_map.mpr ⟨i, hi, rfl⟩)
    change Gate.applyNat (prepareMaskedConstRead W p flag) f (read_idx i) = _
    rw [prepareMaskedConstRead_at_read_idx W p flag f i hi' hs, hx, hbval,
      testBit_xorNN _ _ _ _ hi']
    interval_cases b <;> simp

theorem read_wires (F : Nat) (c : Ctx) (W : Nat)
    (hw : c.lookupVar "W" = (W : ℂ)) :
    Band.wires gDefs F c readBand = strideWires 0 3 W := by
  rw [readBand, wires_strided_q _ _ _ _ _ _ 0 (3 * W) 3 (evalF_lit_any _ _ _ _)
    (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hw))
    (evalF_lit_any _ _ _ _) (by omega), Nat.sub_zero, stride_cells W 3 (by omega)]

theorem read_cells (F : Nat) (c : Ctx) (W x : Nat) (e : SExpr)
    (hw : c.lookupVar "W" = (W : ℂ)) (he : SExpr.evalF gDefs F c e = (x : ℂ)) :
    writerCells gDefs F c (.ketE e readBand) = readCells W x := by
  simpa only [Nat.zero_add, readCells] using! cellsEq_ketE_stride gDefs F c e readBand
    0 3 W x (read_wires F c W hw) (valN_toN he)

theorem const_block (F : Nat) (c : Ctx) (v : String → Nat) :
    Block constRow gDefs (F + (v "W" + 1)) (context c v) (v "dim")
      (gateCom (v "dim") (prepareConstRead (v "W") (v "d"))) := by
  change ∀ x : Nat, x < _ → _
  intro x hx hr
  let cc := (context c v).withVar "x" (x : ℂ)
  have hw : cc.lookupVar "W" = (v "W" : ℂ) := by simp [cc, context, Ctx.withVar, Ctx.lookupVar]
  have hd : cc.lookupVar "d" = (v "d" : ℂ) := by simp [cc, context, Ctx.withVar, Ctx.lookupVar]
  have hxv : cc.lookupVar "x" = (x : ℂ) := by simp [cc, Ctx.withVar, Ctx.lookupVar]
  have fit : 3 * v "W" ≤ v "dim" := by
    unfold constRow at hr
    simp only [SProp'.holds, CmpOp.rel, evalF_mul_any, evalF_lit_any, evalF_var_any,
      context, Ctx.withVar, Ctx.lookupVar, List.cons_append, List.nil_append,
      List.find?_cons, String.reduceBEq, Option.map_some, Option.getD_some,
      Int.cast_ofNat, Nat.cast_ofNat, three_mul_value, toI_natCast] at hr
    exact_mod_cast hr
  apply blockAt_of_cellStep (pre := { ket := .w (.ketE (.var "x") readBand) })
    (post := { ket := .w (.ketE (xorValue (.var "d")) readBand) }) rfl rfl rfl rfl rfl rfl
  dsimp only [xorValue]
  rw [read_cells _ cc _ x _ hw (valN_var _ _ _ _ _ hxv),
    read_cells _ cc _ (xorNN (v "W") x (v "d")) _ hw
      (AnfFold.bitXor_value_at _ _ (v "W") F cc _ _ _
        (valN_var _ _ _ _ _ hw) (valN_var _ _ _ _ _ hxv) (valN_var _ _ _ _ _ hd))]
  exact const_cells _ _ _ _ fit

theorem masked_block (F : Nat) (c : Ctx) (v : String → Nat) :
    Block maskedRow gDefs (F + (v "W" + 1)) (context c v) (v "dim")
      (gateCom (v "dim") (prepareMaskedConstRead (v "W") (v "p") (v "flag"))) := by
  change ∀ b : Nat, b < toN (SExpr.evalF _ _ _ (.lit 2)) → _
  rw [evalF_lit_any, toN_natCast]
  intro b hb x hx hr
  let cc := ((context c v).withVar "b" (b : ℂ)).withVar "x" (x : ℂ)
  have hw : cc.lookupVar "W" = (v "W" : ℂ) := by simp [cc, context, Ctx.withVar, Ctx.lookupVar]
  have hp : cc.lookupVar "p" = (v "p" : ℂ) := by simp [cc, context, Ctx.withVar, Ctx.lookupVar]
  have hflag : cc.lookupVar "flag" = (v "flag" : ℂ) := by
    simp [cc, context, Ctx.withVar, Ctx.lookupVar]
  have hbval : cc.lookupVar "b" = (b : ℂ) := by simp [cc, Ctx.withVar, Ctx.lookupVar]
  have hxval : cc.lookupVar "x" = (x : ℂ) := by simp [cc, Ctx.withVar, Ctx.lookupVar]
  have guard : 3 * v "W" ≤ v "dim" ∧ v "flag" < v "dim" ∧
      ∀ i < v "W", v "flag" ≠ 3 * i := by
    unfold maskedRow at hr
    simp only [SProp'.holds, CmpOp.rel, evalF_mul_any, evalF_lit_any, evalF_var_any,
      context, Ctx.withVar, Ctx.lookupVar, List.cons_append, List.nil_append,
      List.find?_cons, String.reduceBEq, Option.map_some, Option.getD_some,
      Int.cast_ofNat, Nat.cast_ofNat, three_mul_value, toI_natCast, toN_natCast] at hr
    exact_mod_cast hr
  have fb : writerCells gDefs (F + (v "W" + 1)) cc (.ketE (.var "b") flagBand) =
      [(v "flag", b.testBit 0)] := by
    exact cellsEq_ketE_one _ _ _ _ _ _ _
      (wires_one_q _ _ _ _ _ (valN_var _ _ _ _ _ hflag))
      (valN_toN (valN_var _ _ _ _ _ hbval))
  apply blockAt_of_cellStep
    (pre := { ket := .w (.tensor (.ketE (.var "b") flagBand) (.ketE (.var "x") readBand)) })
    (post := { ket := .w (.tensor (.ketE (.var "b") flagBand)
      (.ketE (xorValue (.mul (.var "b") (.var "p"))) readBand)) }) rfl rfl rfl rfl rfl rfl
  dsimp only [xorValue]
  rw [writerCells_tensor, writerCells_tensor, fb,
    read_cells _ cc _ x _ hw (valN_var _ _ _ _ _ hxval),
    read_cells _ cc _ (xorNN (v "W") x (b * v "p")) _ hw
      (AnfFold.bitXor_value_at _ _ (v "W") F cc _ _ _
        (valN_var _ _ _ _ _ hw) (valN_var _ _ _ _ _ hxval)
        (evalF_mul_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hbval) (valN_var _ _ _ _ _ hp)))]
  exact masked_cells _ _ _ _ _ _ hb guard.1 guard.2.1 guard.2.2

theorem const_parsed (F G : Nat) (c : Ctx) (v : String → Nat) (env : VarEnv) :
    ∃ C : BaseCom (v "dim"),
      (elabAt gGadgets [] (G + 8) env
        (.call "prepConst" [.lit (v "W"), .lit (v "d")] .idM)).toBaseCom
          [] (v "dim") env 0 = some C ∧
      Block constRow gDefs (F + (v "W" + 1)) (context c v) (v "dim") C :=
  ⟨_, PrepGadgets.g_prepConst_lower _ _ _ G env env, const_block F c v⟩

theorem masked_parsed (F G : Nat) (c : Ctx) (v : String → Nat) (env : VarEnv) :
    ∃ C : BaseCom (v "dim"),
      (elabAt gGadgets [] (G + 8) env
        (.call "prepMaskedP" [.lit (v "W"), .lit (v "p"), .lit (v "flag")] .idM)).toBaseCom
          [] (v "dim") env 0 = some C ∧
      Block maskedRow gDefs (F + (v "W" + 1)) (context c v) (v "dim") C :=
  ⟨_, PrepGadgets.g_prepMaskedP_lower _ _ _ _ G env env, masked_block F c v⟩

/-- Both rows bind the actual source gadgets, and both gadget bodies have no child calls. -/
theorem source_coverage :
    ∀ row ∈ [constRow, maskedRow], row.assumes.isSome = true ∧
      row.ensures.isSome = true ∧ ∃ d, GadgetEnv.find gGadgets row.unit = some d ∧
        row.unit = d.name ∧ d.body.callsWellFormed [] = true := by
  intro row hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> exact ⟨rfl, rfl, _, rfl, rfl, rfl⟩

#verify_clean const_parsed
#verify_clean masked_parsed
#verify_clean source_coverage

end FormalRV.Audit.Gidney2025.HoarePrepContracts
