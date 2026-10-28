import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.HoareOutcomes
import FormalRV.QParamSpec.Hoare.Measure.ExpMeasureContract
import FormalRV.QParamSpec.Hoare.Physical
import FormalRV.QParamSpec.Hoare.Basis.BasisSupport

/-!
# Shared parsed measurement contracts for the Z and X readouts

This module provides the shared parsed measurement contracts. Fresh physical records are part of the source
`assumes` column, and the existing measured-loop and support proofs supply the semantics. It defines the row
context `RowCtx` and the `Geometry` a row's guard states (`geometry_of_requires`, `requires_of_geometry`),
proves the Z-readout's well-formedness and support (`mz_comOK`, `mz_support`), and defines the X-readout
command `mxChain` with its lowering, well-formedness and support (`mx_lower`, `mx_comOK`, `mx_support`). The
row-level `mz_semantic` and `mz_parsed_contract` of this namespace are in `HoareMzFramedRow`, next to the
spectator-framed row they read.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.Gidney2025.HoareReadoutContracts

open scoped Classical ComplexOrder
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang FormalRV.QParam
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.ProgramAdapters.BaseComCPTP
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open SemanticProof MzOutcomes HoareOutcomes
open Matrix

/-- The `.div` arm of the ONE evaluator, fuel-polymorphic like the `evalF_*_any` family of
`QParamEval` (`.div` is fuel-transparent; only `.app` consumes fuel).  `change` cannot see
through the mutual well-founded definition, so the arm must be named, not unfolded. -/
theorem evalF_div_any (de : DefEnv) (f : Nat) (c : Ctx) (a b : SExpr) :
    SExpr.evalF de f c (.div a b) = SExpr.evalF de f c a / SExpr.evalF de f c b := by
  simp [SExpr.evalF]

def names : List String := ["W", "base", "stride", "cb", "dim"]

structure RowCtx (v : String → Nat) (c : Ctx) : Prop where
  values : ∀ name ∈ names, c.lookupVar name = (v name : ℂ)
  record_base : c.recBase = 0

theorem RowCtx.bind {v : String → Nat} {c : Ctx} (h : RowCtx v c)
    (name : String) (hn : name ∉ names) (z : ℂ) : RowCtx v (c.withVar name z) := by
  refine ⟨?_, h.record_base⟩
  intro x hx
  rw [lookupVar_withVar_ne' _ _ _ _ (by intro he; subst x; exact hn hx)]
  exact h.values x hx

structure Geometry (v : String → Nat) : Prop where
  stride_pos : 0 < v "stride"
  data_fit : ∀ k < v "W", v "base" + v "stride" * k < v "dim"
  record_fit : v "cb" + v "W" ≤ v "dim"
  separated : ∀ i j, i < v "W" → j < v "W" →
    v "base" + v "stride" * i ≠ v "cb" + j

theorem geometry_of_requires (F : Nat) (v : String → Nat) (c : Ctx) (hc : RowCtx v c)
    (hr : SProp'.holds gDefs F c gMzDescendingReq.requires) : Geometry v := by
  rw [mz_requires_is_the_parse] at hr
  obtain ⟨hst, hdata, hrec, hsep⟩ := hr
  have hv (s : String) (hs : s ∈ names) := valN_var gDefs F c s _ (hc.values s hs)
  refine ⟨lt_of_holds _ _ _ _ _ _ _ (valN_lit _ _ _ _) (hv _ (by simp [names])) hst,
    ?_, le_of_holds _ _ _ _ _ _ _
      (valN_add _ _ _ _ _ _ _ (hv _ (by simp [names])) (hv _ (by simp [names])))
      (hv _ (by simp [names])) hrec, ?_⟩
  · intro k hk
    have hck := hc.bind "k" (by simp [names]) (k : ℂ)
    exact lt_of_holds _ _ _ _ _ _ _
      (valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hck.values _ (by simp [names])))
        (valN_mul _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hck.values _ (by simp [names])))
          (valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar]))))
      (valN_var _ _ _ _ _ (hck.values _ (by simp [names])))
      (hdata k (by rwa [valN_toN (hv _ (by simp [names]))]))
  · intro i j hi hj
    have hci := hc.bind "i" (by simp [names]) (i : ℂ)
    have hcij := hci.bind "j" (by simp [names]) (j : ℂ)
    have hij := hsep i (by rwa [valN_toN (hv _ (by simp [names]))]) j
      (by rwa [valN_toN (valN_var _ _ _ _ _ (hci.values _ (by simp [names])))])
    exact ne_of_holds _ _ _ _ _ _ _
      (valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hcij.values _ (by simp [names])))
        (valN_mul _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hcij.values _ (by simp [names])))
          (valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar]))))
      (valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hcij.values _ (by simp [names])))
        (valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar]))) hij

def dataCells (v : String → Nat) (x : Nat) : List (Nat × Bool) :=
  (List.range (v "W")).map (fun k ↦ (v "base" + v "stride" * k, Nat.testBit x k))

/-- Geometry also establishes the complete parsed guard, including both quantified clauses. -/
theorem requires_of_geometry (F : Nat) (v : String → Nat) (c : Ctx) (hc : RowCtx v c)
    (hg : Geometry v) : SProp'.holds gDefs F c gMzDescendingReq.requires := by
  rw [mz_requires_is_the_parse]
  have hv (s : String) (hs : s ∈ names) := valN_var gDefs F c s _ (hc.values s hs)
  refine ⟨holds_lt _ _ _ _ _ _ _ (valN_lit _ _ _ _) (hv _ (by simp [names]))
    hg.stride_pos, ?_, holds_le _ _ _ _ _ _ _
      (valN_add _ _ _ _ _ _ _ (hv _ (by simp [names])) (hv _ (by simp [names])))
      (hv _ (by simp [names])) hg.record_fit, ?_⟩
  · intro k hk
    rw [valN_toN (hv _ (by simp [names]))] at hk
    have hck := hc.bind "k" (by simp [names]) (k : ℂ)
    exact holds_lt _ _ _ _ _ _ _
      (valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hck.values _ (by simp [names])))
        (valN_mul _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hck.values _ (by simp [names])))
          (valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar]))))
      (valN_var _ _ _ _ _ (hck.values _ (by simp [names]))) (hg.data_fit k hk)
  · intro i hi j hj
    rw [valN_toN (hv _ (by simp [names]))] at hi
    have hci := hc.bind "i" (by simp [names]) (i : ℂ)
    have hcij := hci.bind "j" (by simp [names]) (j : ℂ)
    rw [valN_toN (valN_var _ _ _ _ _ (hci.values _ (by simp [names])))] at hj
    exact holds_ne _ _ _ _ _ _ _
      (valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hcij.values _ (by simp [names])))
        (valN_mul _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hcij.values _ (by simp [names])))
          (valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar]))))
      (valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hcij.values _ (by simp [names])))
        (valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar]))) (hg.separated i j hi hj)

theorem data_wires (F : Nat) (v : String → Nat) (c : Ctx) (hc : RowCtx v c)
    (hg : Geometry v) : Band.wires gDefs F c mzBand =
      strideWires (v "base") (v "stride") (v "W") := by
  have hv (s : String) (hs : s ∈ names) := valN_var gDefs F c s _ (hc.values s hs)
  rw [mzBand, wires_strided_q _ _ _ _ _ _ (v "base")
    (v "base" + v "stride" * v "W") (v "stride")
    (hv _ (by simp [names]))
    (valN_add _ _ _ _ _ _ _ (hv _ (by simp [names]))
      (valN_mul _ _ _ _ _ _ _ (hv _ (by simp [names])) (hv _ (by simp [names]))))
    (hv _ (by simp [names])) hg.stride_pos,
    Nat.add_sub_cancel_left, stride_cells _ _ hg.stride_pos]

theorem input_cells (F : Nat) (v : String → Nat) (c : Ctx) (hc : RowCtx v c)
    (hg : Geometry v) (x : Nat) (hx : c.lookupVar "x" = (x : ℂ)) :
    writerCells gDefs F c measureInput = zeroBandCells (v "cb") (v "W") ++ dataCells v x := by
  have hv (s : String) (hs : s ∈ names) := valN_var gDefs F c s _ (hc.values s hs)
  have hw : Band.wires gDefs F c measureRecordBand = strideWires (v "cb") 1 (v "W") := by
    simpa only [Nat.add_sub_cancel_left] using wires_range_q _ _ _ _ _ (v "cb")
      (v "cb" + v "W") (hv _ (by simp [names]))
      (valN_add _ _ _ _ _ _ _ (hv _ (by simp [names])) (hv _ (by simp [names])))
  rw [measureInput, writerCells_tensor, cellsEq_ketConst_stride _ _ _ _ _ _ _ _ hw,
    cellsEq_ketE_stride _ _ _ _ _ _ _ _ _ (data_wires F v c hc hg)
      (valN_toN (valN_var _ _ _ _ _ hx))]
  simp only [zeroBandCells, dataCells, Nat.one_mul]

theorem output_cells (F : Nat) (v : String → Nat) (c : Ctx) (hc : RowCtx v c)
    (hg : Geometry v) : writerCells gDefs F c (.ketConst false mzBand) = dataCells v 0 := by
  rw [cellsEq_ketConst_stride _ _ _ _ _ _ _ _ (data_wires F v c hc hg)]
  simp only [dataCells, Nat.zero_testBit]

theorem mz_comOK (v : String → Nat) (hg : Geometry v) :
    ComOK (mzChain (v "dim") (v "base") (v "stride") (v "cb") (v "W")) := by
  suffices ∀ k ≤ v "W", ComOK
      (FormalRV.QParam.ExE.comAsc (mzCell (v "dim") (v "base") (v "stride") (v "cb")) k) from
    this _ le_rfl
  intro k
  induction k with
  | zero => intro _; exact .cskip
  | succ k ih =>
    intro hk
    have hq := hg.data_fit k (by omega)
    have hc : v "cb" + k < v "dim" := by have := hg.record_fit; omega
    exact .useq (ih (by omega)) (.useq (.meas hq (.embedU (.app1 hc)) .cskip)
      (.meas hc (.embedU (.app1 hq)) .cskip))

theorem mz_support (v : String → Nat) (hg : Geometry v) (x : Nat) :
    Triple (satCells (v "dim") (zeroBandCells (v "cb") (v "W") ++ dataCells v x))
      (mzChain (v "dim") (v "base") (v "stride") (v "cb") (v "W"))
      (satCells (v "dim") (dataCells v 0 ++ wordBandCells (v "cb") (v "W") x)) := by
  have hi : ∀ p ∈ zeroBandCells (v "cb") (v "W") ++ dataCells v x, p.1 < v "dim" := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp <;>
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp <;> rw [List.mem_range] at hk
    · have := hg.record_fit; dsimp only; omega
    · exact hg.data_fit k hk
  have ho : ∀ p ∈ dataCells v 0 ++ wordBandCells (v "cb") (v "W") x, p.1 < v "dim" := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp <;>
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp <;> rw [List.mem_range] at hk
    · exact hg.data_fit k hk
    · have := hg.record_fit; dsimp only; omega
  have labels (a : Nat → Bool)
      (ha : ∀ p ∈ zeroBandCells (v "cb") (v "W") ++ dataCells v x, a p.1 = p.2) :
      ∀ p ∈ dataCells v 0 ++ wordBandCells (v "cb") (v "W") x,
        mzFold (v "base") (v "stride") (v "cb") (v "W") a p.1 = p.2 := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp <;>
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp <;> rw [List.mem_range] at hk
    · simpa only [Nat.zero_testBit] using mzFold_wire_zero _ _ _ _ hg.stride_pos
        hg.separated (v "W") le_rfl a k hk
    · rw [mzFold_slot _ _ _ _ hg.stride_pos hg.separated (v "W") le_rfl a k hk]
      exact ha _ (List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))
  apply triple_of_pair_support _ _ _ hi
  intro f g hf hgf
  rw [mzDescending_pair _ _ _ _ _ hg.stride_pos hg.data_fit hg.record_fit hg.separated
    f g (fun k hk ↦ hf _ (List.mem_append_left _
      (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)))
    (fun k hk ↦ hgf _ (List.mem_append_left _
      (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))) _ rfl]
  exact satCells_smul _ (satCells_outerOf _ ho _ _ (labels f hf) (labels g hgf))

#verify_clean geometry_of_requires
#verify_clean requires_of_geometry
#verify_clean input_cells
#verify_clean mz_support

noncomputable def mxCell (dim base stride cb k : Nat) : BaseCom dim :=
  .useq (.embedU (BaseUCom.H (base + stride * k))) (mzCell dim base stride cb k)

noncomputable def mxChain (dim base stride cb W : Nat) : BaseCom dim :=
  FormalRV.QParam.ExE.comAsc (mxCell dim base stride cb) W

theorem mx_lower (dim W base stride cb G : Nat) (env : VarEnv) (aenv : ArrEnv := []) :
    (elabAt gGadgets aenv (G + 6) env
      (.call "mxDescending" [.lit W, .lit base, .lit stride, .lit cb] .idM)).toBaseCom
      aenv dim env 0 = some (mxChain dim base stride cb W) := by
  have h : elabAt gGadgets aenv (G + 6) env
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
  · simpa only [Nat.zero_add] using
      FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.mzInto_toBaseCom_cells
        dim aenv env 0 (.lit (base + stride * k)) (.lit (cb + k))

theorem mx_comOK (v : String → Nat) (hg : Geometry v) :
    ComOK (mxChain (v "dim") (v "base") (v "stride") (v "cb") (v "W")) := by
  suffices ∀ k ≤ v "W", ComOK
      (FormalRV.QParam.ExE.comAsc (mxCell (v "dim") (v "base") (v "stride") (v "cb")) k) from
    this _ le_rfl
  intro k
  induction k with
  | zero => intro _; exact .cskip
  | succ k ih =>
    intro hk
    have hq := hg.data_fit k (by omega)
    have hc : v "cb" + k < v "dim" := by have := hg.record_fit; omega
    exact .useq (ih (by omega)) (.useq (.embedU (.app1 hq))
      (.useq (.meas hq (.embedU (.app1 hc)) .cskip)
        (.meas hc (.embedU (.app1 hq)) .cskip)))

/-- Fresh records suffice to reset the measured data, for arbitrary supported matrices.
The existing reset proof handles every basis label; the shared Kraus rule handles cross terms. -/
theorem mx_support (F : Nat) (v : String → Nat) (c : Ctx) (hc : RowCtx v c)
    (hg : Geometry v) :
    Triple (satCells (v "dim") (zeroBandCells (v "cb") (v "W")))
      (mxChain (v "dim") (v "base") (v "stride") (v "cb") (v "W"))
      (satCells (v "dim") (dataCells v 0)) := by
  apply triple_of_basis_support
  · intro p hp
    obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
    have := hg.record_fit
    omega
  · intro f hf
    have hzero (k : Nat) (hk : k < v "W") :
        FormalRV.QParamSpec.BasisZeroAt.ZeroAt (v "dim") (v "cb" + k)
          (FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf (v "dim") f) := by
      apply FormalRV.QParamSpec.BasisZeroAt.zeroAt_pureOf
      · have := hg.record_fit; omega
      · exact hf _ ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩)
    rw [← output_cells F v c hc hg]
    apply (satisfiesWriter_iff_satCells _ _ _ _ _ rfl _).mp
    apply satisfiesWriter_ketConst_of_support _ _ _ _ _ _ _
      (FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf (v "dim") f)
      (by simp [FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf, Matrix.conjTranspose_mul])
    intro q hq
    rw [data_wires F v c hc hg] at hq
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
    rw [List.mem_range] at hk
    let env : VarEnv := [("W", v "W"), ("base", v "base"),
      ("stride", v "stride"), ("cb", v "cb")]
    have hC : (elabAt gGadgets [] (0 + 5) env mxLoop).toBaseCom [] (v "dim") env 0 =
        some (mxChain (v "dim") (v "base") (v "stride") (v "cb") (v "W")) := by
      have h := mx_lower (v "dim") (v "W") (v "base") (v "stride") (v "cb") 0 env
      convert h using 1
    simpa only [Nat.zero_add] using
      FormalRV.Examples.Grover.Readout.ez_recordBandAtWiresH (genv := gGadgets) (dim := v "dim")
        [] env env 0 0 "k" (.var "W")
        ((GExpr.var "base").add ((GExpr.var "stride").mul (.var "k")))
        ((GExpr.var "cb").add (.var "k")) (fun k ↦ v "base" + v "stride" * k) (v "cb")
        (fun k ↦ by simp [nexpr_eval, env]) (fun k ↦ by simp [nexpr_eval, env])
        (fun _ _ _ _ hne hh ↦ hne
          (Nat.eq_of_mul_eq_mul_left hg.stride_pos (Nat.add_left_cancel hh)))
        (fun a b ha hb ↦ by
          simpa only [Nat.zero_add] using hg.separated a b
            (by simpa [nexpr_eval, env] using ha) (by simpa [nexpr_eval, env] using hb))
        k (by simpa [nexpr_eval, env] using hk) _ hC
        (FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf (v "dim") f) (hzero k hk)

#verify_clean mx_lower
#verify_clean mx_support

end FormalRV.Audit.Gidney2025.HoareReadoutContracts
