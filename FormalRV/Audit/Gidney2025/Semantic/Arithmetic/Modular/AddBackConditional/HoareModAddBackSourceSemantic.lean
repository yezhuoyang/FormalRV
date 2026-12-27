import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.AddBack.ModAddBackRow
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.AddBackConditional.HoareModAddBackSourceConditional
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.AddBack.HoareModAddBackPhysical

/-!
# Add-back conditional row: physical-state and outcome columns

This module proves the physical-state and outcome columns of the canonical conditional add-back row
(`semantic`, `parsed_semantic`, `parsed_placements`), and in `ModAddBackRow` the same for the
`gidneyModAddBack` back row (`backInput`, `backOutput`, `back_block`, `back_semantic`,
`back_parsed_semantic`).
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareModAddBackSource

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open ResourceProof (gDefs gGadgets)
open HoareModAddBackPlacement (command)
open HoareModAddBackCondition (condition)

theorem semantic (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (hr : c.recBase = 3 * (v "bits" + 2)) (hm : v "m" < 2)
    (hreq : SProp'.holds gDefs (F + 1) c row.requires) :
    SourceSemanticAt row gDefs (F + 1) c (v "dim")
      (command (v "dim") (v "base") (v "bits") (v "p") (v "cb") (v "rOff")) := by
  have rr := at_row F c v hv hr hm hreq
  rw [sourceRowAt_some _ _ _ _ _ _ condition source_fields.2.2.1] at rr
  unfold SourceSemanticAt
  rw [source_fields.2.2.1]
  apply RecordRows.semantic_of_comOK
    (HoareModAddBackPhysical.command_comOK _ _ _ _ _ _
      (layout_of_requires (F + 1) c v hv hreq)) rr.1
    ⟨_, source_fields.2.1, rfl⟩
  intro rho hp
  exact ⟨rr.2 rho hp.2, True.intro⟩

theorem parsed_semantic (F G : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (hr : c.recBase = 3 * (v "bits" + 2)) (hm : v "m" < 2)
    (hreq : SProp'.holds gDefs (F + 1) c row.requires) (env : VarEnv) (aenv : ArrEnv) :
    ∃ C : BaseCom (v "dim"),
      (elabAt gGadgets aenv (G + 26) env
        (.call "gidneyModAddBackRec"
          [.lit (v "bits"), .lit (v "p"), .lit (v "rOff"), .lit (v "cb")] .idM)).toBaseCom
          aenv (v "dim") env (v "base") = some C ∧
      SourceSemanticAt row gDefs (F + 1) c (v "dim") C :=
  ⟨_, HoareModAddBackPlacement.lower G _ _ _ _ _ _ env aenv,
    semantic F c v hv hr hm hreq⟩

/-- Each value of the source placement binder selects the corresponding actual lowered call. -/
theorem parsed_placements (F G : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (hr : c.recBase = 3 * (v "bits" + 2)) (env : VarEnv) (aenv : ArrEnv) :
    ∀ off < toN (SExpr.evalF gDefs (F + 1) c (.var "dim")),
      ∃ C : BaseCom (v "dim"),
        (elabAt gGadgets aenv (G + 26) env
          (.call "gidneyModAddBackRec"
            [.lit (v "bits"), .lit (v "p"), .lit (v "rOff"), .lit (v "cb")] .idM)).toBaseCom
              aenv (v "dim") env off = some C ∧
        underBinders gDefs (F + 1) row.binders.tail (c.withVar "base" (off : ℂ)) (fun cc ↦
          SProp'.holds gDefs (F + 1) cc row.requires →
            SourceRowAt row gDefs (F + 1) cc (v "dim") C) := by
  intro off _
  let vv := fun n ↦ if n = "base" then off else v n
  have hv' : ∀ n, (c.withVar "base" (off : ℂ)).lookupVar n = (vv n : ℂ) := by
    intro n
    by_cases hn : n = "base"
    · subst n; simp [vv, Ctx.withVar, Ctx.lookupVar]
    · simpa [vv, Ctx.withVar, Ctx.lookupVar, hn, Ne.symm hn] using! hv n
  exact ⟨_, HoareModAddBackPlacement.lower G _ off _ _ _ _ env aenv,
    placed F (c.withVar "base" (off : ℂ)) vv hv' hr⟩

#verify_clean semantic
#verify_clean parsed_semantic
#verify_clean parsed_placements

end FormalRV.Audit.Gidney2025.HoareModAddBackSource

/-! The standard add-back assertion uses the same checked cell composition.
Its explicit scratch and placement preconditions supply the complete input scope. -/
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.ModAddBackRow
open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.SeqBasisWriter
open ResourceProof (gDefs gGadgets gBackReq)
open HoareModAddSub (band band_wires width width_value)

def backFlag : Band := .one .q HoareModAddBackSource.flagExpr
def backResult : SExpr := .app "modAddBackVal" [.var "bits", .var "p", .var "b"]
def backInput : Writer :=
  (((((Writer.ketConst false (.strided .q (.lit 0) (.mul (.lit 3) width) (.lit 3))).tensor
    (.ketConst false (band 2))).tensor
      (.ketConst false (.range .q (.var "cb") (.add (.var "cb") (.var "bits"))))).tensor
        (.ketConst false (.one .q (.add (.var "cb") (.var "bits"))))).tensor
          (.ketE (.var "b") (band 1))).tensor (.ketConst false backFlag)
def backOutput : Writer := (Writer.ketE backResult (band 1)).tensor (.ketConst false backFlag)

theorem back_assumes : gBackReq.assumes = some { ket := .w backInput } := rfl
theorem back_ensures : gBackReq.ensures = some { ket := .w backOutput } := rfl

theorem back_command_zero (dim bits p cb : Nat) :
    modAddBackCom dim bits p cb = HoareModAddBackPlacement.command dim 0 bits p cb bits := by
  simp only [modAddBackCom, HoareModAddBackPlacement.command, Nat.zero_add,
    HoareConditionalAddPlacement.command,
    ConstAdders.addNoCarryComAt, ConstAdders.addNoCarryCom, HoareConstAddCoherent.shiftGate_zero]

theorem backInput_cells (F bits cb b : Nat) (c : Ctx)
    (hw : c.lookupVar "bits" = (bits : ℂ)) (hc : c.lookupVar "cb" = (cb : ℂ))
    (hb : c.lookupVar "b" = (b : ℂ)) (q : Nat × Bool) :
    q ∈ writerCells gDefs F c backInput ↔ q ∈ HoareModAddBackChain.input bits cb bits b := by
  have vend : SExpr.evalF gDefs F c (.mul (.lit 3) width) = (3*(bits+1) : Nat) :=
    evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (width_value F bits c hw)
  have vrec := evalF_add_nat gDefs F c (.var "cb") (.var "bits") cb bits
    (valN_var _ _ _ _ _ hc) (valN_var _ _ _ _ _ hw)
  have wz : Band.wires gDefs F c (.strided .q (.lit 0) (.mul (.lit 3) width) (.lit 3)) =
      strideWires 0 3 (bits+1) := by
    rw [wires_strided_q _ _ _ _ _ _ 0 (3*(bits+1)) 3 (evalF_lit_any _ _ _ _) vend
      (evalF_lit_any _ _ _ _) (by decide)]
    simp only [Nat.sub_zero, stride_cells _ 3 (by decide)]
  rw [backInput]
  simp only [writerCells_tensor, backFlag]
  rw [cellsEq_ketConst_stride _ _ _ _ _ _ _ _ wz,
    cellsEq_ketConst_stride _ _ _ _ _ _ _ _ (band_wires F bits 2 c hw),
    cellsEq_ketConst_stride _ _ _ _ _ _ _ _
      (wires_range_q _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hc) vrec),
    cellsEq_ketConst_one _ _ _ _ _ _ (wires_one_q _ _ _ _ _ vrec),
    cellsEq_ketE_stride _ _ _ _ _ _ _ _ _ (band_wires F bits 1 c hw)
      (valN_toN (valN_var _ _ _ _ _ hb)),
    cellsEq_ketConst_one _ _ _ _ _ _ (wires_one_q _ _ _ _ _
      (HoareModAddBackSource.flag_value F bits c hw))]
  simp only [HoareModAddBackChain.input, HoareModAddBackChain.data,
    HoareModAddBackChain.records, HoareAddNoCarry.dataCells, HoareAddNoCarry.rail,
    zeroBandCells, Nat.zero_testBit, Nat.add_sub_cancel, Nat.one_mul,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Nat.add_comm]
  tauto


theorem backResult_value (F bits p b : Nat) (c : Ctx) (hbits : 1 ≤ bits)
    (hw : c.lookupVar "bits" = (bits : ℂ)) (hp : c.lookupVar "p" = (p : ℂ))
    (hb : c.lookupVar "b" = (b : ℂ)) :
    SExpr.evalF gDefs (F+2) c backResult = (HoareModAddBackChain.result bits p b : ℂ) := by
  obtain ⟨J, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : bits ≠ 0)
  have he := gModAddBackVal_value F c (.var "bits") (.var "p") (.var "b") J p b
    (valN_var _ _ _ _ _ hw) (valN_var _ _ _ _ _ hp) (valN_var _ _ _ _ _ hb)
  simpa only [backResult, modAddBackValNat, HoareModAddBackChain.result,
    HoareModAddBackChain.wrap, Nat.succ_eq_add_one, ite_mul, one_mul, zero_mul] using! he

theorem backOutput_cells (F bits p b : Nat) (c : Ctx) (hbits : 1 ≤ bits)
    (hw : c.lookupVar "bits" = (bits : ℂ)) (hp : c.lookupVar "p" = (p : ℂ))
    (hb : c.lookupVar "b" = (b : ℂ)) (q : Nat × Bool) :
    q ∈ writerCells gDefs (F+2) c backOutput →
      q ∈ HoareModAddBackChain.output bits (HoareModAddBackChain.result bits p b) := by
  rw [backOutput, writerCells_tensor, backFlag,
    cellsEq_ketE_stride _ _ _ _ _ _ _ _ _ (band_wires (F+2) bits 1 c hw)
      (valN_toN (backResult_value F bits p b c hbits hw hp hb)),
    cellsEq_ketConst_one _ _ _ _ _ _ (wires_one_q _ _ _ _ _
      (HoareModAddBackSource.flag_value (F+2) bits c hw))]
  simp only [HoareModAddBackChain.output, HoareModAddBackChain.data,
    HoareAddNoCarry.dataCells, HoareAddNoCarry.rail, Nat.zero_testBit,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Nat.add_comm]
  tauto

theorem backLayout (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (hr : SProp'.holds gDefs F c gBackReq.requires) :
    HoareModAddBackChain.Layout (v "dim") (v "bits") (v "cb") (v "bits") := by
  change SProp'.holds gDefs F c (.and (.cmp .le (.lit 1) (.var "bits"))
    (.and (.cmp .lt (.lit 0) (.var "p"))
      (.and (.cmp .lt (.var "p") (.pow (.lit 2) (.add (.var "bits") (.lit 1))))
        (.and (.cmp .le (.mul (.lit 3) (.add (.var "bits") (.lit 2))) (.var "cb"))
          (.cmp .le (.add (.add (.var "cb") (.var "bits")) (.lit 1)) (.var "dim")))))) at hr
  have he := evalF_mul_nat gDefs F c (.lit 3) (.add (.var "bits") (.lit 2)) 3 (v "bits"+2)
    (evalF_lit_any _ _ _ _) (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "bits"))
      (evalF_lit_any _ _ _ _))
  have hf := evalF_add_nat gDefs F c (.add (.var "cb") (.var "bits")) (.lit 1)
    (v "cb"+v "bits") 1 (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "cb"))
      (valN_var _ _ _ _ _ (hv "bits"))) (evalF_lit_any _ _ _ _)
  refine ⟨?_, ?_, le_rfl, ?_⟩
  · have h := hr.1
    simp only [SProp'.holds, CmpOp.rel, evalF_lit_any, evalF_var_any, hv,
      toI_natCast] at h
    exact_mod_cast h
  · have h := hr.2.2.2.1
    simp only [SProp'.holds, CmpOp.rel, he, evalF_var_any, hv, toI_natCast] at h
    exact_mod_cast h
  · have h := hr.2.2.2.2
    simp only [SProp'.holds, CmpOp.rel, hf, evalF_var_any, hv, toI_natCast] at h
    exact_mod_cast h

theorem back_block (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (hb : v "b" < 2 ^ (v "bits"+1))
    (hr : SProp'.holds gDefs (F+2) c gBackReq.requires) :
    BlockAt gBackReq gDefs (F+2) c (v "dim")
      (modAddBackCom (v "dim") (v "bits") (v "p") (v "cb")) := by
  let h := backLayout (F+2) c v hv hr
  have hs := HoareModAddBackChain.sequence (v "dim") (v "bits") (v "p")
    (v "cb") (v "bits") (v "b") c h hb
  have hi := HoareModAddBackChain.input_fit _ _ _ _ (v "b") h
  have ho : ∀ q ∈ HoareModAddBackChain.output (v "bits")
      (HoareModAddBackChain.result (v "bits") (v "p") (v "b")), q.1 < v "dim" := by
    intro q hq
    apply HoareModAddBackChain.input_fit _ _ _ _ _ h q
    simpa only [HoareModAddBackChain.output, HoareModAddBackChain.input,
      List.mem_cons, List.mem_append, or_assoc] using! (Or.inl hq :
        q ∈ HoareModAddBackChain.output (v "bits")
          (HoareModAddBackChain.result (v "bits") (v "p") (v "b")) ∨
        q ∈ HoareModAddBackChain.records (v "bits") (v "cb") (v "bits"))
  intro rho hp
  change satisfiesWriter gDefs (F+2) c (v "dim") backInput rho at hp
  rw [satisfiesWriter_iff_satCells _ _ _ _ _ rfl] at hp
  have hh : satCells (v "dim")
      (HoareModAddBackChain.input (v "bits") (v "cb") (v "bits") (v "b")) rho := by
    apply satCells_of_sub _ _ _ ?_ ?_ rho hp
    · intro q hq
      exact hi q ((backInput_cells _ _ _ _ c (hv "bits") (hv "cb") (hv "b") q).mp hq)
    · intro q hq
      exact (backInput_cells _ _ _ _ c (hv "bits") (hv "cb") (hv "b") q).mpr hq
  have hout := hs rho hh
  change satisfiesWriter gDefs (F+2) c (v "dim") backOutput _
  rw [satisfiesWriter_iff_satCells _ _ _ _ _ rfl]
  exact satCells_of_sub _ _ _ ho
    (fun q hq ↦ backOutput_cells F _ _ _ c h.width (hv "bits") (hv "p") (hv "b") q hq)
    _ hout


theorem back_semantic (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (hb : v "b" < 2 ^ (v "bits"+1))
    (hr : SProp'.holds gDefs (F+2) c gBackReq.requires) :
    SourceSemanticAt gBackReq gDefs (F+2) c (v "dim")
      (modAddBackCom (v "dim") (v "bits") (v "p") (v "cb")) := by
  have h := backLayout (F+2) c v hv hr
  have hp : HoareModAddBackPlacement.Layout (v "dim") 0 (v "bits") (v "cb")
      (v "bits") := ⟨h.width, by simpa using! h.records_after, le_rfl, h.records_fit⟩
  have hok := HoareModAddBackPhysical.command_comOK _ _ (v "bits") (v "p") _ _ hp
  rw [← back_command_zero] at hok
  apply (sourceSemanticAt_none _ _ _ _ _ _ rfl).mpr
  apply semanticAt_of_comOK hok ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩
  intro rho hpre
  exact ⟨⟨back_block F c v hv hb hr rho hpre.2.1,
    fun p hp ↦ (List.not_mem_nil hp).elim⟩, True.intro⟩

theorem back_parsed_semantic (F G : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (env : VarEnv) :
    ∃ C : BaseCom (v "dim"),
      (elabAt gGadgets [] (G+26) env (.call "gidneyModAddBack"
        [.lit (v "bits"), .lit (v "p"), .lit (v "cb")] .idM)).toBaseCom
          [] (v "dim") env 0 = some C ∧
      underBinders gDefs (F+2) gBackReq.binders c (fun cc ↦
        SProp'.holds gDefs (F+2) cc gBackReq.requires →
          SourceSemanticAt gBackReq gDefs (F+2) cc (v "dim") C) := by
  refine ⟨_, gModAddBack_lower _ _ _ _ G env env, ?_⟩
  change ∀ b < toN (SExpr.evalF gDefs (F+2) c
    (.pow (.lit 2) (.add (.var "bits") (.lit 1)))), _
  intro b hb hr
  let vv : String → Nat := fun n ↦ if n = "b" then b else v n
  have hvv : ∀ n, (c.withVar "b" (b : ℂ)).lookupVar n = (vv n : ℂ) := by
    intro n
    by_cases hn : n = "b"
    · subst n; simp [vv, Ctx.withVar, Ctx.lookupVar]
    · simpa [vv, Ctx.withVar, Ctx.lookupVar, hn, Ne.symm hn] using! hv n
  have hlim := valN_pow gDefs (F+2) c (.lit 2) (.add (.var "bits") (.lit 1))
    2 (v "bits"+1) (evalF_lit_any _ _ _ _) (width_value _ _ _ (hv "bits"))
  rw [valN_toN hlim] at hb
  simpa only [vv, ↓reduceIte] using!
    back_semantic F (c.withVar "b" (b : ℂ)) vv hvv (by simpa only [vv, ↓reduceIte] using! hb) hr

#verify_clean back_assumes
#verify_clean back_ensures
#verify_clean back_command_zero
#verify_clean backInput_cells
#verify_clean backResult_value
#verify_clean backOutput_cells
#verify_clean backLayout
#verify_clean back_block
#verify_clean back_semantic
#verify_clean back_parsed_semantic

end FormalRV.Audit.Gidney2025.ModAddBackRow
