import FormalRV.Audit.Gidney2025.Semantic.Readout.Graph.HoareReadoutGraphSource

/-!
# Outcome and state clauses of one parsed readout run

This module shows that the authored outcome and state clauses refer to the same parsed readout run: the
outcome clause (`outcomes`), the state rows at each reading (`state_rows`), the semantic rows at the
implementation `mxChain` (`semantic_rows`), the lowering of the `mxDescending` call to `mxChain` (`lower`),
and the rows of the parsed call (`parsed_rows`), also at the absolute context where literal gadget calls are
lowered at offset zero (`absoluteContext`, `absolute_parsed_rows`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025

namespace ReadoutGraphSemantic

open scoped Classical
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang FormalRV.QParam
open HoareReadoutContracts (Geometry mxChain mxCell mx_comOK)
open ReadoutGraphValues (defs)
open ReadoutGraphSourceCheck (row inputKet recordBand bound gadgets)
open ReadoutGraphAssertions (Values names var_value)

theorem outcomes (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v)
    (hr : c.recBase = v "top") (hg : Geometry v) (ht : v "top" ≤ v "cb")
    (hm : v "mr" < 2 ^ v "W")
    (hv : ValidState (PreparedState defs (F + 2) c (v "dim") { ket := inputKet })) :
    specOutcomes row defs (F + 2) c (v "dim")
      (c_eval (mxChain (v "dim") (v "base") (v "stride") (v "cb") (v "W"))
        (PreparedState defs (F + 2) c (v "dim") { ket := inputKet })) := by
  obtain ⟨hb, hlo, hhi⟩ := ReadoutGraphSource.endpoints (F + 2) c v hc ht hr
  have hw : Band.wires defs (F + 2) c recordBand = strideWires (v "cb") 1 (v "W") :=
    RecordPlacement.relative_range_wires _ _ _ _ _ _ _ hb hlo hhi
  have vm := valN_toN (var_value (F + 2) c v hc "mr" (by simp [names]))
  have vp : SExpr.evalF defs (F + 2) c bound = ((2 ^ v "W" : Nat) : ℂ) :=
    valN_pow _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _)
      (var_value _ _ v hc _ (by simp [names]))
  let m : Fin (2 ^ v "W") := ⟨v "mr", hm⟩
  have hp := ReadoutGraphDensity.uniform F c v hc hg.stride_pos hg.data_fit hg.record_fit
    hg.separated hv m
  unfold specOutcomes
  rw [ReadoutGraphSourceCheck.outcome]
  change (bandReadsProb _ _ _ _).re = (SExpr.evalF _ _ _ _).re
  rw [hw, vm, hp, evalF_div_any, evalF_lit_any, vp]
  norm_cast

theorem at_row (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v)
    (hr : c.recBase = v "top") (hm : v "mr" < 2 ^ v "W")
    (hreq : SProp'.holds defs (F + 2) c row.requires) :
    SourceSemanticAt row defs (F + 2) c (v "dim")
      (mxChain (v "dim") (v "base") (v "stride") (v "cb") (v "W")) := by
  have rr := ReadoutGraphSource.row_at F c v hc hr hm hreq
  obtain ⟨hg, ht⟩ := ReadoutGraphSource.geometry (F + 2) c v hc hreq
  rw [sourceRowAt_some _ _ _ _ _ _ _ ReadoutGraphSourceCheck.condition] at rr
  unfold SourceSemanticAt
  rw [ReadoutGraphSourceCheck.condition]
  apply RecordRows.semantic_of_comOK (mx_comOK v hg) rr.1
    ⟨_, ReadoutGraphSourceCheck.output, rfl⟩
  intro rho hp
  refine ⟨rr.2 rho hp.2, ?_⟩
  have he := ReadoutGraphSource.input_exact (F + 2) c v hc rho hp.2
  rw [he] at hp ⊢
  exact outcomes F c v hc hr hg ht hm hp.1

def reading (c : Ctx) (m : Nat) (a b : Nat → ℂ) : Ctx :=
  { c.withVar "mr" (m : ℂ) with amps := [("β", b), ("α", a)] ++ c.amps }

def values (v : String → Nat) (m : Nat) : String → Nat :=
  fun s ↦ if s = "mr" then m else v s

theorem reading_values (c : Ctx) (v : String → Nat) (hc : Values c v)
    (m : Nat) (a b : Nat → ℂ) : Values (reading c m a b) (values v m) := by
  intro s hs
  by_cases he : s = "mr"
  · subst s
    simp [reading, values, Ctx.withVar, Ctx.lookupVar]
  · simpa [reading, values, Ctx.withVar, Ctx.lookupVar, he, Ne.symm he] using! hc s hs

theorem state_rows (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v)
    (hr : c.recBase = v "top") : SourceRow row defs (F + 2) c (v "dim")
      (mxChain (v "dim") (v "base") (v "stride") (v "cb") (v "W")) := by
  unfold SourceRow RecordRows.Row
  rw [ReadoutGraphSourceCheck.binders]
  intro m hm a b hreq
  have hb : m < 2 ^ v "W" := by
    rw [bound] at hm
    rwa [valN_toN (valN_pow defs (F + 2) c (.lit 2) (.var "W") 2 (v "W")
      (evalF_lit_any _ _ _ _) (var_value _ _ v hc _ (by simp [names])))] at hm
  simpa only [values, ite_false, ite_true, String.reduceEq] using!
    ReadoutGraphSource.row_at F (reading c m a b) (values v m) (reading_values c v hc m a b)
      hr hb hreq

theorem semantic_rows (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v)
    (hr : c.recBase = v "top") :
    underBinders defs (F + 2) row.binders c (fun cc ↦
      SProp'.holds defs (F + 2) cc row.requires → SourceSemanticAt row defs (F + 2) cc
        (v "dim") (mxChain (v "dim") (v "base") (v "stride") (v "cb") (v "W"))) := by
  rw [ReadoutGraphSourceCheck.binders]
  intro m hm a b hreq
  have hb : m < 2 ^ v "W" := by
    rw [bound] at hm
    rwa [valN_toN (valN_pow defs (F + 2) c (.lit 2) (.var "W") 2 (v "W")
      (evalF_lit_any _ _ _ _) (var_value _ _ v hc _ (by simp [names])))] at hm
  simpa only [values, ite_false, ite_true, String.reduceEq] using!
    at_row F (reading c m a b) (values v m) (reading_values c v hc m a b) hr hb hreq

theorem lower (dim W base stride cb G : Nat) (env : VarEnv) (aenv : ArrEnv) :
    (elabAt gadgets aenv (G + 6) env
      (.call "mxDescending" [.lit W, .lit base, .lit stride, .lit cb] .idM)).toBaseCom
      aenv dim env 0 = some (mxChain dim base stride cb W) := by
  have h : elabAt gadgets aenv (G + 6) env
      (.call "mxDescending" [.lit W, .lit base, .lit stride, .lit cb] .idM) =
      unrollAsc (fun k ↦ Circ.seq (.H (.lit (base + stride * k)))
        (Circ.mzInto (.lit (base + stride * k)) (.lit (cb + k)))) W := by
    change unrollAsc _ (W - 0) = _
    congr 1
    funext k
    simp [Circ.mzInto, Circ.instantiate, Circ.substE, FormalRV.Symbolic.NExpr.subst, nexpr_eval]
  rw [h]
  apply FormalRV.QParam.ExE.toBaseCom_unrollAsc aenv env 0 _ (mxCell dim base stride cb)
  intro k
  apply FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_seq
  · simp [Circ.toBaseCom, nexpr_eval]
  · simpa only [Nat.zero_add] using!
      FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.mzInto_toBaseCom_cells
        dim aenv env 0 (.lit (base + stride * k)) (.lit (cb + k))

theorem parsed_rows (F G : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v)
    (hr : c.recBase = v "top") (env : VarEnv) (aenv : ArrEnv) :
    ∃ C : BaseCom (v "dim"),
      (elabAt gadgets aenv (G + 6) env (.call row.unit
        [.lit (v "W"), .lit (v "base"), .lit (v "stride"), .lit (v "cb")] .idM)).toBaseCom
        aenv (v "dim") env 0 = some C ∧ SourceRow row defs (F + 2) c (v "dim") C ∧
        underBinders defs (F + 2) row.binders c (fun cc ↦
          SProp'.holds defs (F + 2) cc row.requires →
            SourceSemanticAt row defs (F + 2) cc (v "dim") C) := by
  exact ⟨_, lower _ _ _ _ _ G env aenv, state_rows F c v hc hr, semantic_rows F c v hc hr⟩

def absoluteValues (v : String → Nat) : String → Nat :=
  fun s ↦ if s = "top" then 0 else v s

/-- Literal gadget calls are lowered at offset zero; the assertion uses that same origin. -/
noncomputable def absoluteContext (c : Ctx) (v : String → Nat) : Ctx :=
  { c with vars := names.map (fun s ↦ (s, (absoluteValues v s : ℂ))) ++ c.vars, rbase := 0 }

theorem absolute_values (c : Ctx) (v : String → Nat) :
    Values (absoluteContext c v) (absoluteValues v) := by
  intro s hs
  simp only [names, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [absoluteContext, absoluteValues, names, Ctx.lookupVar]

theorem absolute_parsed_rows (F G : Nat) (c : Ctx) (v : String → Nat)
    (env : VarEnv) (aenv : ArrEnv) :
    ∃ C : BaseCom (v "dim"),
      (elabAt gadgets aenv (G + 6) env (.call row.unit
        [.lit (v "W"), .lit (v "base"), .lit (v "stride"), .lit (v "cb")] .idM)).toBaseCom
        aenv (v "dim") env 0 = some C ∧
        SourceRow row defs (F + 2) (absoluteContext c v) (v "dim") C ∧
        underBinders defs (F + 2) row.binders (absoluteContext c v) (fun cc ↦
          SProp'.holds defs (F + 2) cc row.requires →
            SourceSemanticAt row defs (F + 2) cc (v "dim") C) := by
  simpa only [absoluteValues, String.reduceEq, ite_false] using!
    parsed_rows F G (absoluteContext c v) (absoluteValues v) (absolute_values c v) rfl env aenv

#verify_clean outcomes
#verify_clean at_row
#verify_clean state_rows
#verify_clean semantic_rows
#verify_clean lower
#verify_clean parsed_rows
#verify_clean absolute_values
#verify_clean absolute_parsed_rows

end ReadoutGraphSemantic

end FormalRV.Audit.Gidney2025
