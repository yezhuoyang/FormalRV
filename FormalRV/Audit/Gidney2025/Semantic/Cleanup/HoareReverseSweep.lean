import FormalRV.Audit.Gidney2025.Semantic.Cleanup.HoareReverseSource

/-!
# Parsed reverse sweep with its clean-record band

This module proves the complete parsed reverse sweep, with its whole clean-record band in the source. The
maintained measured-adder loop theorem supplies the implementation and the common support adapter lifts
it to arbitrary caller matrices: `block` proves the row for the result word `result`, `call_lower` lowers
the actual source call to the maintained reverse command at every admitted width, and `parsed_all` covers
arbitrary source parameters, with the width condition derived from the parsed guard.
`recursive_source_coverage` resolves every call inside the reverse core to an explicit state row at its
arity. Relative phases across data binders remain outside this support contract.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareReverseSweep

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.DefCongr
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisMeasChain
open FormalRV.Examples.MeasAdder FormalRV.Examples.MeasAdder.Spec
open HoareReverseCells
open ResourceProof (gDefs gGadgets)

qparmspec_def reverseRow from "FormalRV/Audit/Gidney2025/Gidney2025.prog"
  for "gidneyMeasReverse"

def context (c : Ctx) (dim n cb : Nat) : Ctx :=
  { c with vars := [("dim", (dim : ℂ)), ("n", (n : ℂ)), ("cb", (cb : ℂ))] ++ c.vars }

def names : List String := "vRevSeg" :: HoareReverseSource.names

theorem definitions_agree : DefAgreeOn maDefs gDefs names := by
  intro name hn
  rcases List.mem_cons.mp hn with rfl | hn
  · rfl
  · exact HoareReverseSource.definitions_agree name hn

theorem definitions_closed : DefClosedOn maDefs names := by
  intro name hn d hd x hx
  rcases List.mem_cons.mp hn with rfl | hn
  · unfold maDefs at hd
    simp at hd
    subst d
    simp_all [SExpr.appsOf, names, HoareReverseSource.names]; aesop
  · exact List.mem_cons_of_mem _ (HoareReverseSource.definitions_closed name hn d hd x hx)

def resultExpr : SExpr := .app "vMFirst"
  [.app "vRevSeg" [.sub (.var "n") (.lit 2), .sub (.var "n") (.lit 2),
    .app "vMLast" [.sub (.var "n") (.lit 1), .var "x"]]]

def result (J x : Nat) : Nat := vMFirstNat (vRevSegNat J J (vMLastNat (J+1) x))

theorem result_value (F J x : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((J+2 : Nat) : ℂ)) (hx : c.lookupVar "x" = (x : ℂ)) :
    SExpr.evalF gDefs (F+2*J+10) c resultExpr = (result J x : ℂ) := by
  rw [← evalF_defEnv_congr maDefs gDefs names definitions_agree definitions_closed
    (F+2*J+10) resultExpr
    (by simp [CallsWithin, resultExpr, SExpr.appsOf, names, HoareReverseSource.names]) c]
  have hn1 : ∀ f, SExpr.evalF maDefs f c (.sub (.var "n") (.lit 1)) =
      ((J+1 : Nat) : ℂ) := by
    intro f
    simpa using! valN_sub maDefs f c _ _ (J+2) 1
      (valN_var _ _ _ _ _ hn) (evalF_lit_any _ _ _ _) (by omega)
  have hn2 : ∀ f, SExpr.evalF maDefs f c (.sub (.var "n") (.lit 2)) = (J : ℂ) := by
    intro f
    simpa using! valN_sub maDefs f c _ _ (J+2) 2
      (valN_var _ _ _ _ _ hn) (evalF_lit_any _ _ _ _) (by omega)
  have hlast : SExpr.evalF maDefs (F+2*J+8) c
      (.app "vMLast" [.sub (.var "n") (.lit 1), .var "x"]) =
      (vMLastNat (J+1) x : ℂ) := by
    exact ma_vMLast_value (F+2*J+2) c _ _ (J+1) x (hn1 _)
      (valN_var _ _ _ _ _ hx) (by omega)
  have hseg := ma_vRevSeg_value J (vMLastNat (J+1) x) J F c _ _ _
    le_rfl hn2 hn2 hlast
  exact ma_vMFirst_value (F+2*J+3) c _ _ hseg

theorem segment_local (W J : Nat) (h : 3*J+5 ≤ W) :
    ∀ m, WindowLocal (fun q ↦ q < W) (vRevSeg J m) := by
  intro m
  induction m with
  | zero => exact ⟨fun _ _ hf q hq ↦ hf q hq, fun _ _ _ ↦ rfl⟩
  | succ m ih =>
    have hm : WindowLocal (fun q ↦ q < W) (vMInt (J-m)) :=
      (interior_local (J-m)).mono (by intro q hq; omega)
    have hc := WindowLocal.comp ih hm
    exact hc

theorem reverse_local (J : Nat) : WindowLocal (fun q ↦ q < 3*(J+2)) (vRev J) := by
  have hlast : WindowLocal (fun q ↦ q < 3*(J+2)) (vMLast (J+1)) :=
    (last_local (J+1)).mono (by intro q hq; omega)
  have hfirst : WindowLocal (fun q ↦ q < 3*(J+2)) vMFirst :=
    first_local.mono (by intro q hq; omega)
  have h := WindowLocal.comp hlast (segment_local (3*(J+2)) J (by omega) J)
  have h' := WindowLocal.comp h hfirst
  exact h'

theorem reverse_word (J x : Nat) :
    vRev J (writeBits (List.range (3*(J+2))) x (fun _ ↦ false)) =
      writeBits (List.range (3*(J+2))) (result J x) (fun _ ↦ false) := by
  unfold vRev result
  rw [vMLast_band _ _ _ (by omega), vRevSeg_band _ _ (by omega),
    vMFirst_band _ _ (by omega)]

def band : Band := .range .q (.lit 0) (.mul (.lit 3) (.var "n"))
def input : Writer := .tensor (.ketE (.var "x") band)
  (.ketConst false (.range .q (.var "cb") (.add (.var "cb") (.var "n"))))
def output : Writer := .ketE resultExpr band

theorem source_fields :
    reverseRow.binders = [("x", some (.pow (.lit 2) (.mul (.lit 3) (.var "n"))))] ∧
    reverseRow.assumes = some { ket := .w input } ∧
    reverseRow.ensures = some { ket := .w output } := ⟨rfl, rfl, rfl⟩

theorem range_cells (F n x : Nat) (c : Ctx) (e : SExpr)
    (hn : c.lookupVar "n" = (n : ℂ)) (hx : SExpr.evalF gDefs F c e = (x : ℂ)) :
    writerCells gDefs F c (.ketE e band) = cells (3*n) x := by
  have hw : Band.wires gDefs F c band = strideWires 0 1 (3*n) := by
    simpa only [band, Nat.sub_zero] using! wires_range_q gDefs F c (.lit 0)
      (.mul (.lit 3) (.var "n")) 0 (3*n) (evalF_lit_any _ _ _ _)
      (evalF_mul_nat _ _ _ _ _ 3 n (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hn))
  simpa only [cells, Nat.one_mul, Nat.zero_add] using!
    cellsEq_ketE_stride gDefs F c e band 0 1 (3*n) x hw (valN_toN hx)

theorem block (F : Nat) (c : Ctx) (dim J cb : Nat)
    (hcb : 3*(J+2) ≤ cb) (hd : cb+(J+2) ≤ dim) :
    Block reverseRow gDefs (F+2*J+10) (context c dim (J+2) cb) dim
      (maRevCom dim J cb) := by
  unfold Block
  rw [source_fields.1]
  intro x hx hr
  let cc := (context c dim (J+2) cb).withVar "x" (x : ℂ)
  have hn : cc.lookupVar "n" = ((J+2 : Nat) : ℂ) := by
    simp [cc, context, Ctx.withVar, Ctx.lookupVar]
  have hb : cc.lookupVar "cb" = (cb : ℂ) := by
    simp [cc, context, Ctx.withVar, Ctx.lookupVar]
  have hv : cc.lookupVar "x" = (x : ℂ) := by simp [cc, Ctx.withVar, Ctx.lookupVar]
  apply blockAt_of_cellStep source_fields.2.1 source_fields.2.2 rfl rfl rfl rfl
  change CellStep _ _ (writerCells _ _ cc input) (writerCells _ _ cc output)
  unfold input output
  rw [writerCells_tensor, range_cells _ _ x cc _ hn (valN_var _ _ _ _ _ hv),
    range_cells _ _ (result J x) cc _ hn (result_value F J x cc hn hv)]
  have hw := wires_range_q gDefs (F+2*J+10) cc (.var "cb")
    (.add (.var "cb") (.var "n")) cb (cb+(J+2))
    (valN_var _ _ _ _ _ hb)
    (evalF_add_nat _ _ _ _ _ cb (J+2) (valN_var _ _ _ _ _ hb) (valN_var _ _ _ _ _ hn))
  have hz : writerCells gDefs (F+2*J+10) cc
      (.ketConst false (.range .q (.var "cb") (.add (.var "cb") (.var "n")))) =
      zeroBandCells cb (J+2) := by
    simp only [Nat.add_sub_cancel_left] at hw
    simpa [zeroBandCells, strideWires] using!
      cellsEq_ketConst_stride gDefs (F+2*J+10) cc false _ cb 1 (J+2) hw
  rw [hz]
  exact mixture_band_cells dim (3*(J+2)) cb (J+2) _ (vRev J) (result J) hcb hd
    (reverse_local J) (reverse_word J)
    (MxLC_maRev dim J cb (by omega) (by omega) hd) x

/-- The actual source call lowers to the maintained reverse command at every admitted width. -/
theorem call_lower (dim J cb : Nat) :
    (elabAt gGadgets [] 20 [("n", J+2), ("cb", cb)]
      (.call "gidneyMeasReverse" [.var "n", .var "cb"] .idM)).toBaseCom
        [] dim [("n", J+2), ("cb", cb)] 0 = some (maRevCom dim J cb) := by
  rw [show elabAt gGadgets [] 20 [("n", J+2), ("cb", cb)]
      (.call "gidneyMeasReverse" [.var "n", .var "cb"] .idM) =
    elabAt maGadgets [] 20 [("n", J+2), ("cb", cb)]
      (.call "gidneyMeasReverse" [.var "n", .var "cb"] .idM) by
        cases J <;> rfl]
  exact maRev_lower_zero dim J cb

theorem parsed (F : Nat) (c : Ctx) (dim J cb : Nat)
    (hr : SProp'.holds gDefs (F+2*J+10) (context c dim (J+2) cb) reverseRow.requires) :
    ∃ C : BaseCom dim,
      (elabAt gGadgets [] 20 [("n", J+2), ("cb", cb)]
        (.call "gidneyMeasReverse" [.var "n", .var "cb"] .idM)).toBaseCom
          [] dim [("n", J+2), ("cb", cb)] 0 = some C ∧
      Block reverseRow gDefs (F+2*J+10) (context c dim (J+2) cb) dim C := by
  unfold reverseRow at hr
  simp only [SProp'.holds, CmpOp.rel, evalF_var_any, evalF_lit_any,
    evalF_add_any, evalF_mul_any, context, Ctx.lookupVar,
    List.cons_append, List.nil_append, List.find?_cons, String.reduceBEq,
    Option.map_some, Option.getD_some, ← Nat.cast_mul, ← Nat.cast_add, toI_natCast] at hr
  norm_num at hr
  have hcb : 3*(J+2) ≤ cb := by exact_mod_cast hr.1
  have hd : cb+(J+2) ≤ dim := by exact_mod_cast hr.2
  exact ⟨_, call_lower dim J cb, block F c dim J cb hcb hd⟩

theorem requires_iff (F : Nat) (c : Ctx) (dim n cb : Nat) :
    SProp'.holds gDefs F (context c dim n cb) reverseRow.requires ↔
      2 ≤ n ∧ 3*n ≤ cb ∧ cb+n ≤ dim := by
  unfold reverseRow
  simp only [SProp'.holds, CmpOp.rel, evalF_var_any, evalF_lit_any,
    evalF_add_any, evalF_mul_any, context, Ctx.lookupVar,
    List.cons_append, List.nil_append, List.find?_cons, String.reduceBEq,
    Option.map_some, Option.getD_some, ← Nat.cast_mul, ← Nat.cast_add, toI_natCast]
  norm_num
  intro _
  constructor <;> intro h <;> exact_mod_cast h

/-- Arbitrary source parameters, with the width condition derived from the parsed guard. -/
theorem parsed_all (F : Nat) (c : Ctx) (dim n cb : Nat)
    (hr : SProp'.holds gDefs (F+2*(n-2)+10) (context c dim n cb) reverseRow.requires) :
    ∃ C : BaseCom dim,
      (elabAt gGadgets [] 20 [("n", n), ("cb", cb)]
        (.call "gidneyMeasReverse" [.var "n", .var "cb"] .idM)).toBaseCom
          [] dim [("n", n), ("cb", cb)] 0 = some C ∧
      Block reverseRow gDefs (F+2*(n-2)+10) (context c dim n cb) dim C := by
  have hn := ((requires_iff _ c dim n cb).mp hr).1
  obtain ⟨J, rfl⟩ : ∃ J, n = J+2 := ⟨n-2, by omega⟩
  simpa using! parsed F c dim J cb (by simpa using! hr)

theorem minimal_admission (F : Nat) (c : Ctx) :
    SProp'.holds gDefs F (context c 8 2 6) reverseRow.requires :=
  (requires_iff F c 8 2 6).mpr (by norm_num)

def coreRows : List SpecBlock := [reverseRow, HoareReverseSource.lastRow,
  HoareReverseSource.interiorRow, HoareReverseSource.firstRow]

def coreGadgets : GadgetEnv :=
  gGadgets.filter (fun d ↦ coreRows.any (fun r ↦ r.unit == d.name))

/-- Every call inside the complete reverse core resolves to an explicit state row at its arity. -/
theorem recursive_source_coverage : ∀ r ∈ coreRows,
    r.assumes.isSome = true ∧ r.ensures.isSome = true ∧
      ∃ d, GadgetEnv.find gGadgets r.unit = some d ∧
        d.body.callsWellFormed coreGadgets = true := by
  intro r hr
  simp only [coreRows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals exact ⟨rfl, rfl, _, rfl, rfl⟩

#verify_clean parsed
#verify_clean parsed_all
#verify_clean minimal_admission
#verify_clean recursive_source_coverage

end FormalRV.Audit.Gidney2025.HoareReverseSweep
