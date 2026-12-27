import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Composition.HoareLoop1AdderContract
import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.HoareXReadoutOutcomes

/-!
# First loop's parsed X-readout call

This module binds the first loop's parsed X-readout call (`parsed_readout`, a call of `mxDescending` with
`readoutArgs`) to the actual source row, with the admission derived by the caller.
`geometry_at_iteration` derives the readout's geometry at each iteration from the loop layout,
`call_lower` lowers the call, and `readout_contract_at_iteration` applies all three source binders with
the actual call's state and exact outcome clauses.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareLoop1ReadoutContract

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs gGadgets gL1Req)
open SemanticProof (gMxDescendingReq)
open HoareReadoutContracts
open HoareLoop1LookupContract (callEnv parentEnv recordStride LoopLayout loop_layout_of_requires)
open HoareLoop1AdderContract (recordBase adderArgs layout_at_iteration record_partition)

def readoutStatement : Circ :=
  match GadgetEnv.find gGadgets "gLoop1" with
  | some d => match d.body with
    | .forRange _ _ _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq readout _))))) => readout
    | _ => .skip
  | none => .skip

def readoutArgs : List GExpr :=
  [.var "D", .var "dlogBase", .lit 3,
    .sub (.add (adderArgs[1]'(by decide)) (.var "D")) (.lit 1)]

theorem parsed_readout : readoutStatement = .call "mxDescending" readoutArgs .idM := rfl

def values (v : String → Nat) (j : Nat) : String → Nat
  | "W" => v "D"
  | "base" => v "dlogBase"
  | "stride" => 3
  | "cb" => recordBase v j + (v "D" - 1)
  | s => v s

def callCtx (c : Ctx) (v : String → Nat) (j : Nat) : Ctx :=
  { c with rbase := 0, vars := (names.map (fun s ↦ (s, (values v j s : ℂ)))) ++ c.vars }

theorem context_values (c : Ctx) (v : String → Nat) (j : Nat) :
    RowCtx (values v j) (callCtx c v j) := by
  refine ⟨?_, rfl⟩
  intro s hs
  simp only [names, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> simp [callCtx, names, Ctx.lookupVar]

theorem argument_values (v : String → Nat) (j : Nat) (hD : 2 ≤ v "D") (aenv : ArrEnv) :
    readoutArgs.map (fun e ↦ e.eval (callEnv v j) aenv) =
      [values v j "W", values v j "base", values v j "stride", values v j "cb"] := by
  have hp : v "w1" < 2 ^ v "w1" := Nat.lt_two_pow_self
  simp [readoutArgs, adderArgs, nexpr_eval, callEnv, parentEnv, values, recordBase, recordStride]
  omega

theorem geometry_at_iteration (v : String → Nat) (h : LoopLayout v)
    (j : Nat) (hj : j < v "W1") : Geometry (values v j) := by
  have hD := h.adder_width
  obtain ⟨hsep, hfit⟩ := layout_at_iteration v h j hj
  have hend : recordBase v j + (v "D" - 1) + v "D" ≤ v "dim" := by
    have hpart := HoareLoop1AdderContract.readout_band_end v hD j
    have ht : (j + 1) * recordStride v ≤ v "W1" * recordStride v :=
      Nat.mul_le_mul_right (recordStride v) hj
    have := h.records_fit
    omega
  refine ⟨by change 0 < 3; decide, ?_, hend, ?_⟩
  · intro k hk
    change k < v "D" at hk
    change v "dlogBase" + 3 * k < v "dim"
    omega
  · intro a b ha hb
    change a < v "D" at ha
    change v "dlogBase" + 3 * a ≠ recordBase v j + (v "D" - 1) + b
    omega

theorem call_lower (dim W base stride cb G : Nat) (env : VarEnv) (aenv : ArrEnv)
    (args : List GExpr) (he : args.map (fun e ↦ e.eval env aenv) = [W, base, stride, cb]) :
    (elabAt gGadgets aenv (G + 6) env (.call "mxDescending" args .idM)).toBaseCom
      aenv dim env 0 = some (mxChain dim base stride cb W) := by
  have hlit : args.map (fun e ↦ GExpr.lit (e.eval env aenv)) =
      [.lit W, .lit base, .lit stride, .lit cb] := by
    simpa only [List.map_map, List.map_cons, List.map_nil] using! congrArg (List.map GExpr.lit) he
  obtain ⟨d, hd⟩ : ∃ d, GadgetEnv.find gGadgets "mxDescending" = some d := ⟨_, rfl⟩
  have heq : elabAt gGadgets aenv (G + 6) env (.call "mxDescending" args .idM) =
      elabAt gGadgets aenv (G + 6) env
        (.call "mxDescending" [.lit W, .lit base, .lit stride, .lit cb] .idM) := by
    rw [elab_call_idM gGadgets aenv (G + 5) env hd args rfl,
      elab_call_idM gGadgets aenv (G + 5) env hd _ rfl, hlit]
    rfl
  rw [heq]
  exact mx_lower dim W base stride cb G env aenv

/-- The parsed binder bound `2^W` at any row context of this iteration. -/
theorem binder_bound (F : Nat) (v : String → Nat) (j : Nat) (cc : Ctx)
    (hcc : RowCtx (values v j) cc) (a : Nat) (ha : a < 2 ^ v "D") :
    a < toN (SExpr.evalF gDefs F cc ((SExpr.lit 2).pow (.var "W"))) := by
  rw [valN_toN (valN_pow _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _)
    (valN_var _ _ _ _ _ (hcc.values _ (by simp [names]))))]
  exact ha

/-- All three source binders use the actual call's state and exact outcome clauses. -/
theorem readout_contract_at_iteration (F G : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs F c gL1Req.requires) (j : Nat) (hj : j < v "W1")
    (aenv : ArrEnv) :
    gMxDescendingReq.unit = "mxDescending" ∧ ∃ C : BaseCom (v "dim"),
      (elabAt gGadgets aenv (G + 6) (callEnv v j) readoutStatement).toBaseCom
        aenv (v "dim") (callEnv v j) 0 = some C ∧
      SourceRow gMxDescendingReq gDefs (F + 2)
        (ReadoutGraphSemantic.absoluteContext c (values v j)) (v "dim") C ∧
      underBinders gDefs (F + 2) gMxDescendingReq.binders
        (ReadoutGraphSemantic.absoluteContext c (values v j)) (fun cc ↦
          SProp'.holds gDefs (F + 2) cc gMxDescendingReq.requires ∧
            SourceSemanticAt gMxDescendingReq gDefs (F + 2) cc (v "dim") C) := by
  have h := loop_layout_of_requires F c v hv hr
  have hg := geometry_at_iteration v h j hj
  let vv := ReadoutGraphSemantic.absoluteValues (values v j)
  let cc := ReadoutGraphSemantic.absoluteContext c (values v j)
  have hc := ReadoutGraphSemantic.absolute_values c (values v j)
  have hgg := ReadoutGraphCells.absolute_geometry (values v j) hg
  refine ⟨rfl, mxChain (v "dim") (v "dlogBase") 3 (values v j "cb") (v "D"), ?_,
    mx_source_rows F vv cc hc rfl, ?_⟩
  · rw [parsed_readout]
    exact call_lower _ _ _ _ _ G _ _ _ (argument_values v j h.adder_width aenv)
  · change underBinders ReadoutGraphValues.defs (F + 2) ReadoutGraphSourceCheck.row.binders
      cc (fun cx ↦ SProp'.holds ReadoutGraphValues.defs (F + 2) cx
        ReadoutGraphSourceCheck.row.requires ∧
        SourceSemanticAt ReadoutGraphSourceCheck.row ReadoutGraphValues.defs (F + 2) cx
          (vv "dim") (mxChain (vv "dim") (vv "base") (vv "stride") (vv "cb") (vv "W")))
    rw [ReadoutGraphSourceCheck.binders]
    intro m hm a b
    have hc' := ReadoutGraphSemantic.reading_values cc vv hc m a b
    have hg' := ReadoutGraphChannel.geometry_values vv hgg m
    have req := ReadoutGraphChannel.requires_of_geometry (F + 2) _ _ hc' hg' (Nat.zero_le _)
    have hm' : m < 2 ^ vv "W" := by
      rwa [ReadoutGraphSourceCheck.bound,
        valN_toN (valN_pow _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _)
          (ReadoutGraphAssertions.var_value _ _ vv hc _ (by
            simp [ReadoutGraphAssertions.names])))] at hm
    refine ⟨req, ?_⟩
    simpa only [ReadoutGraphSemantic.values, ite_false, ite_true, String.reduceEq] using!
      ReadoutGraphSemantic.at_row F (ReadoutGraphSemantic.reading cc m a b)
        (ReadoutGraphSemantic.values vv m) hc' rfl hm' req

#verify_clean parsed_readout
#verify_clean geometry_at_iteration
#verify_clean binder_bound
#verify_clean readout_contract_at_iteration

end FormalRV.Audit.Gidney2025.HoareLoop1ReadoutContract
