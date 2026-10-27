import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.HoareReadoutContracts
import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Qft
import FormalRV.QParamSpec.Hoare.Frame.ResetFrame
import FormalRV.QParamSpec.Hoare.Record.RecordRelativePlacement
import FormalRV.QParamSpec.Hoare.Frame.ResetFrameCells
import FormalRV.QParamSpec.Basis.ForgetBasis
import FormalRV.QParam.Ex1_ParallelH
import FormalRV.Core.PadAction.PadActionGateEntry.FToVecBridge

/-! The parsed semiclassical QFT stage `gQftStage`: one Hadamard, then one recorded
measurement of the same wire.  The source row fixes the stage wire as the exact `|+⟩`/`|−⟩`
product state selected by its record binder `r`, unentangled from every other wire, next to
a fresh record wire.  The implementation proof is the maintained forget/avoid transport: the
stage touches only its two named wires, so the marginal condition of the parsed `assumes`
transfers to the actual output, whose stage wire reads `r` and whose record reads `r` with
probability one.  Nothing here claims the enclosing `gQftMeasure` row.

2026-09-30: the parsed row is now the spectator-framed coherent family (`∀ r < 2 . ∀α`, a `given`
record and `outcomes none`); its row is proved in `QftStageFramed`. The pins and the row proofs
of the earlier unframed row were removed; the geometry, lowering and channel lemmas below are
shared with the framed proof. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace FormalRV.Audit.Gidney2025.HoareQftStageContract

open scoped Classical
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.BasisForget
open FormalRV.QParamSpec.CallFrame
open FormalRV.QParam (elab_seq elab_H elab_measure)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP
open FormalRV.QParamSpec.SeqBasisWriter (cellsProj)
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge (writeCell writeCell_pureOf)
open ResourceProof (gDefs gGadgets gQftStage_defines)
open Matrix

/-- the pure basis state of the two-rail bridge (the one `writeCell_pureOf` speaks about) -/
local notation "pure0" => FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf

/-! ## §0 The binding and the parse pins -/

qparmspec_def gQftStageReq from "FormalRV/Audit/Gidney2025/Gidney2025.prog"
  for "gQftStage"

theorem stage_unit : gQftStageReq.unit = "gQftStage" := rfl

theorem stage_binders :
    gQftStageReq.binders = [("r", some (SExpr.lit 2)), ("α", none)] := rfl

def stageWire : Band := .one .q ((SExpr.var "base").add (.var "k"))
def recordWire : Band := .one .q (.var "mb")
def recordSlot : Band := .range .c ((SExpr.var "mb").sub (.var "top"))
  (((SExpr.var "mb").add (.lit 1)).sub (.var "top"))

def amplitude : SExpr :=
  (SExpr.omega ((SExpr.var "r").mul (.var "x")) (.lit 2)).div (.sqrt (.lit 2))

def basisWriter : Writer := .tensor (.ketE (.var "x") stageWire) (.ketConst false recordWire)

def inputKet : Ket := .sum "x" (.lit 2) (.smul amplitude (.w basisWriter))

def outputWriter : Writer := .ketE (.var "r") stageWire

theorem stage_requires : gQftStageReq.requires =
    .and (.cmp .lt ((SExpr.var "base").add (.var "k")) (.var "dim"))
      (.and (.cmp .lt (.var "mb") (.var "dim"))
        (.and (.cmp .ne ((SExpr.var "base").add (.var "k")) (.var "mb"))
          (.cmp .le (.var "top") (.var "mb")))) := rfl
theorem stage_resource : gQftStageReq.resource =
    [(ResKey.toffoli, .lit 0), (ResKey.t, .lit 0), (ResKey.rot, .lit 0),
     (ResKey.meas, .lit 1), (ResKey.clifford, .lit 1)] := rfl

/-! ## §1 Row context and geometry, derived from the parsed guard -/

def names : List String := ["base", "k", "mb", "dim", "top"]

structure RowCtx (v : String → Nat) (c : Ctx) : Prop where
  values : ∀ name ∈ names, c.lookupVar name = (v name : ℂ)
  record_base : c.recBase = v "top"

theorem RowCtx.bind {v : String → Nat} {c : Ctx} (h : RowCtx v c)
    (name : String) (hn : name ∉ names) (z : ℂ) : RowCtx v (c.withVar name z) := by
  refine ⟨?_, h.record_base⟩
  intro x hx
  rw [lookupVar_withVar_ne' _ _ _ _ (by intro he; subst x; exact hn hx)]
  exact h.values x hx

structure Geometry (v : String → Nat) : Prop where
  wire_fit : v "base" + v "k" < v "dim"
  record_fit : v "mb" < v "dim"
  separated : v "base" + v "k" ≠ v "mb"
  records_after : v "top" ≤ v "mb"

theorem stage_wire_value (F : Nat) (v : String → Nat) (c : Ctx) (hc : RowCtx v c) :
    SExpr.evalF gDefs F c ((SExpr.var "base").add (.var "k"))
      = ((v "base" + v "k" : Nat) : ℂ) :=
  valN_add gDefs F c _ _ _ _ (valN_var _ _ _ _ _ (hc.values _ (by simp [names])))
    (valN_var _ _ _ _ _ (hc.values _ (by simp [names])))

theorem geometry_of_requires (F : Nat) (v : String → Nat) (c : Ctx) (hc : RowCtx v c)
    (hr : SProp'.holds gDefs F c gQftStageReq.requires) : Geometry v := by
  rw [stage_requires] at hr
  obtain ⟨h1, h2, h3, h4⟩ := hr
  have hv (s : String) (hs : s ∈ names) := valN_var gDefs F c s _ (hc.values s hs)
  have hq := stage_wire_value F v c hc
  exact ⟨lt_of_holds _ _ _ _ _ _ _ hq (hv _ (by simp [names])) h1,
    lt_of_holds _ _ _ _ _ _ _ (hv _ (by simp [names])) (hv _ (by simp [names])) h2,
    ne_of_holds _ _ _ _ _ _ _ hq (hv _ (by simp [names])) h3,
    le_of_holds _ _ _ _ _ _ _ (hv _ (by simp [names])) (hv _ (by simp [names])) h4⟩

theorem requires_of_geometry (F : Nat) (v : String → Nat) (c : Ctx) (hc : RowCtx v c)
    (hg : Geometry v) : SProp'.holds gDefs F c gQftStageReq.requires := by
  rw [stage_requires]
  have hv (s : String) (hs : s ∈ names) := valN_var gDefs F c s _ (hc.values s hs)
  have hq := stage_wire_value F v c hc
  exact ⟨holds_lt _ _ _ _ _ _ _ hq (hv _ (by simp [names])) hg.wire_fit,
    holds_lt _ _ _ _ _ _ _ (hv _ (by simp [names])) (hv _ (by simp [names])) hg.record_fit,
    holds_ne _ _ _ _ _ _ _ hq (hv _ (by simp [names])) hg.separated,
    holds_le _ _ _ _ _ _ _ (hv _ (by simp [names])) (hv _ (by simp [names]))
      hg.records_after⟩

theorem stage_wires (F : Nat) (v : String → Nat) (c : Ctx) (hc : RowCtx v c) :
    Band.wires gDefs F c stageWire = [v "base" + v "k"] :=
  wires_one_q gDefs F c _ _ (stage_wire_value F v c hc)

theorem record_wires (F : Nat) (v : String → Nat) (c : Ctx) (hc : RowCtx v c) :
    Band.wires gDefs F c recordWire = [v "mb"] :=
  wires_one_q gDefs F c _ _ (valN_var _ _ _ _ _ (hc.values _ (by simp [names])))

theorem slot_wires (F : Nat) (v : String → Nat) (c : Ctx) (hc : RowCtx v c)
    (hafter : v "top" ≤ v "mb") :
    Band.wires gDefs F c recordSlot = [v "mb"] := by
  have hmb := valN_var gDefs F c "mb" _ (hc.values _ (by simp [names]))
  have ht := valN_var gDefs F c "top" _ (hc.values _ (by simp [names]))
  have hhi := valN_add gDefs F c _ _ _ _ hmb (valN_lit _ _ _ 1)
  have hlo := valN_sub gDefs F c _ _ _ _ hmb ht hafter
  have hhi' := valN_sub gDefs F c _ _ _ _ hhi ht (by omega)
  have hw := RecordPlacement.relative_range_wires gDefs F c _ _ (v "mb") 1
    (by simpa only [hc.record_base] using hafter)
    (by simpa only [hc.record_base] using valN_toN hlo)
    (by simpa only [hc.record_base] using valN_toN hhi')
  simpa [recordSlot, strideWires] using hw

theorem row_context (F : Nat) (v : String → Nat) (env : VarEnv)
    (hv : ∀ n ∈ names,
      (blockCtx gQftStageReq gDefs F (v "dim") env).lookupVar n = (v n : ℂ)) :
    RowCtx v (blockCtx gQftStageReq gDefs F (v "dim") env) := by
  refine ⟨hv, ?_⟩
  have ht := valN_toN (valN_var gDefs F
    (blockCtx gQftStageReq gDefs F (v "dim") env) "top" _ (hv _ (by simp [names])))
  have hq : gQftStageReq.qWidth = some (.var "top") := rfl
  simpa only [blockCtx, Ctx.recBase, hq, SExpr.evalF, Ctx.lookupVar] using ht

theorem output_cells (F : Nat) (v : String → Nat) (c : Ctx) (hc : RowCtx v c) (r : Nat)
    (hr : c.lookupVar "r" = (r : ℂ)) :
    writerCells gDefs F c outputWriter = [(v "base" + v "k", Nat.testBit r 0)] :=
  cellsEq_ketE_one gDefs F c _ _ _ _ (stage_wires F v c hc) (valN_toN (valN_var _ _ _ _ _ hr))

/-- The `assumes` names exactly the stage wire and the record wire (twice, once per term). -/
theorem input_wires (F : Nat) (v : String → Nat) (c : Ctx) (hc : RowCtx v c) :
    Ket.wires gDefs F c inputKet
      = [v "base" + v "k", v "mb", v "base" + v "k", v "mb"] := by
  have h0 := hc.bind "x" (by simp [names]) (0 : ℂ)
  have h1 := hc.bind "x" (by simp [names]) (1 : ℂ)
  have h2 : List.range 2 = [0, 1] := rfl
  simp [inputKet, basisWriter, Ket.wires, Writer.wires, valN_toN (valN_lit gDefs F c 2), h2,
    stage_wires F v _ h0, record_wires F v _ h0, stage_wires F v _ h1, record_wires F v _ h1]

/-! ## §2 The lowering and the command -/

noncomputable def stageCom (dim q mb : Nat) : BaseCom dim :=
  .useq (.embedU (BaseUCom.H q)) (writeCell dim q mb)

theorem stage_lower (dim base k mb G : Nat) (env : VarEnv) (aenv : ArrEnv := []) :
    (elabAt gGadgets aenv (G + 3) env
      (.call "gQftStage" [.lit base, .lit k, .lit mb] .idM)).toBaseCom aenv dim env 0
      = some (stageCom dim (base + k) mb) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gQftStage_defines
  rw [show G + 3 = G + 2 + 1 from rfl,
    FormalRV.QParam.elab_call_idM gGadgets aenv (G + 2) env hfind _ rfl, hparams, hbody]
  simp only [Circ.substE, FormalRV.Symbolic.NExpr.subst]
  rw [show G + 2 = G + 1 + 1 from rfl, elab_seq, elab_H, elab_measure]
  simp [Circ.toBaseCom, nexpr_eval, stageCom, writeCell]

theorem stage_comOK (dim q mb : Nat) (hq : q < dim) (hmb : mb < dim) :
    ComOK (stageCom dim q mb) :=
  .useq (.embedU (.app1 hq)) (.meas hq (.embedU (.app1 hmb)) .cskip)

theorem stage_avoids (dim q mb w : Nat) (hwq : w ≠ q) (hwm : w ≠ mb) :
    ComAvoids w (stageCom dim q mb) :=
  ComAvoids.useq (ComAvoids.embedU _ ((BaseUCom.fresh_H w q).mp hwq))
    (ComAvoids.writeCell w q mb hwq hwm)

/-! ## §3 The exact channel on the prepared two-term input -/

/-- the all-zero label with the stage wire set to `b` -/
def label (q : Nat) (b : Bool) : BasisFn := update (fun _ => false) q b

/-- the output label: stage wire and record wire both read `b` -/
def outLabel (q mb : Nat) (b : Bool) : BasisFn := update (label q b) mb b

theorem label_stage (q : Nat) (b : Bool) : label q b q = b := by simp [label]

theorem update_label (q : Nat) (a b : Bool) : update (label q a) q b = label q b := by
  funext i; by_cases hi : i = q <;> simp [label, update, hi]

/-- the parsed input vector, explicitly -/
noncomputable def stageVec (dim q : Nat) (b : Bool) : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ :=
  ((1 : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ)) • f_to_vec dim (label q false)
    + ((if b then (-1 : ℂ) else 1) / ((Real.sqrt 2 : ℝ) : ℂ)) • f_to_vec dim (label q true)

theorem sqrt_two_mul_self : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem sqrt_two_ne_zero : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  intro h
  have := sqrt_two_mul_self
  rw [h, mul_zero] at this
  norm_num at this

/-- `H` turns the `|±⟩` input into the basis vector `|b⟩` on the stage wire. -/
theorem hadamard_stageVec (dim q : Nat) (hq : q < dim) (b : Bool) :
    uc_eval (BaseUCom.H q : BaseUCom dim) * stageVec dim q b = f_to_vec dim (label q b) := by
  rw [FormalRV.QParam.Ex1.uc_eval_H_eq_pad, stageVec, Matrix.mul_add, Matrix.mul_smul,
    Matrix.mul_smul, f_to_vec_H_proved dim q hq, f_to_vec_H_proved dim q hq,
    label_stage, label_stage, update_label, update_label, update_label, update_label]
  have hne := sqrt_two_ne_zero
  have hhalf : (1 : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ) / 2)
      = 1 / 2 := by
    rw [div_mul_div_comm, one_mul, ← div_div, div_self hne]
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true, smul_add, smul_smul]
  · rw [add_add_add_comm, ← add_smul, ← add_smul]
    have h1 : (1 : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ) / 2)
        + (1 : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ) / 2) = 1 := by
      rw [hhalf]; norm_num
    have h2 : (1 : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) * (1 * (((Real.sqrt 2 : ℝ) : ℂ) / 2))
        + (1 : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) * (-1 * (((Real.sqrt 2 : ℝ) : ℂ) / 2))
        = 0 := by
      ring
    rw [h1, h2, one_smul, zero_smul, add_zero]
  · rw [add_add_add_comm, ← add_smul, ← add_smul]
    have h1 : (1 : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ) / 2)
        + (-1 : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ) / 2) = 0 := by
      ring
    have h2 : (1 : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) * (1 * (((Real.sqrt 2 : ℝ) : ℂ) / 2))
        + (-1 : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) * (-1 * (((Real.sqrt 2 : ℝ) : ℂ) / 2))
        = 1 := by
      have e : (-1 : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) * (-1 * (((Real.sqrt 2 : ℝ) : ℂ) / 2))
          = (1 : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ) / 2) := by ring
      rw [e, one_mul, hhalf]; norm_num
    rw [h1, h2, one_smul, zero_smul, zero_add]

theorem stage_channel_pure (dim q mb : Nat) (hq : q < dim) (hmb : mb < dim) (hne : q ≠ mb)
    (b : Bool) :
    c_eval (stageCom dim q mb) (stageVec dim q b * (stageVec dim q b)ᴴ)
      = pure0 dim (outLabel q mb b) := by
  show c_eval (writeCell dim q mb) (c_eval (Com.embedU (BaseUCom.H q)) _) = _
  have hH : c_eval (Com.embedU (BaseUCom.H q) : BaseCom dim)
      (stageVec dim q b * (stageVec dim q b)ᴴ) = pure0 dim (label q b) := by
    rw [c_eval_embedU, ← Matrix.mul_assoc, Matrix.mul_assoc _ (stageVec dim q b)ᴴ,
      ← Matrix.conjTranspose_mul, hadamard_stageVec dim q hq b]
    rfl
  rw [hH, writeCell_pureOf dim q mb hq hmb, label_stage]
  cases b
  · simp only [Bool.false_eq_true, if_false]
    congr 1
    funext i
    by_cases hi : i = mb
    · subst hi; simp [outLabel, label, update, Ne.symm hne]
    · simp [outLabel, update, hi]
  · simp only [if_true]
    congr 1
    funext i
    by_cases hi : i = mb
    · subst hi; simp [outLabel, label, update, Ne.symm hne]
    · simp [outLabel, update, hi]

/-! ## §4 The parsed input vector -/

theorem amplitude_value (F : Nat) (c : Ctx) (r x : Nat) (hr : c.lookupVar "r" = (r : ℂ)) :
    SExpr.evalF gDefs F (c.withVar "x" ((x : Nat) : ℂ)) amplitude
      = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((r * x : Nat) : ℂ) / 2)
        / ((Real.sqrt 2 : ℝ) : ℂ) := by
  have hrx : SExpr.evalF gDefs F (c.withVar "x" ((x : Nat) : ℂ))
      ((SExpr.var "r").mul (.var "x")) = ((r * x : Nat) : ℂ) :=
    valN_mul _ _ _ _ _ _ _
      (valN_var _ _ _ _ _ (by rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact hr))
      (valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar]))
  rw [amplitude, HoareReadoutContracts.evalF_div_any]
  simp only [SExpr.evalF, hrx]
  rw [if_neg (by norm_num)]
  norm_num

theorem amplitude_zero (F : Nat) (c : Ctx) (r : Nat) (hr : c.lookupVar "r" = (r : ℂ)) :
    SExpr.evalF gDefs F (c.withVar "x" ((0 : Nat) : ℂ)) amplitude
      = (1 : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) := by
  rw [amplitude_value F c r 0 hr]
  simp

theorem amplitude_one (F : Nat) (c : Ctx) (r : Nat) (hr2 : r < 2)
    (hr : c.lookupVar "r" = (r : ℂ)) :
    SExpr.evalF gDefs F (c.withVar "x" ((1 : Nat) : ℂ)) amplitude
      = (if Nat.testBit r 0 then (-1 : ℂ) else 1) / ((Real.sqrt 2 : ℝ) : ℂ) := by
  rw [amplitude_value F c r 1 hr]
  rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
  · simp
  · have : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * ((1 * 1 : Nat) : ℂ) / 2
        = (Real.pi : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.exp_pi_mul_I]
    simp

theorem basis_term (F : Nat) (v : String → Nat) (c : Ctx) (hc : RowCtx v c)
    (hne : v "base" + v "k" ≠ v "mb") (dim x : Nat) :
    Ket.toVec gDefs F (c.withVar "x" ((x : Nat) : ℂ)) dim (.w basisWriter)
      = f_to_vec dim (label (v "base" + v "k") (Nat.testBit x 0)) := by
  have hcx := hc.bind "x" (by simp [names]) ((x : Nat) : ℂ)
  have hx : toN (SExpr.evalF gDefs F (c.withVar "x" ((x : Nat) : ℂ)) (.var "x")) = x :=
    valN_toN (valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar]))
  simp only [Ket.toVec, Ket.denote, basisWriter, Writer.denote, stage_wires F v _ hcx,
    record_wires F v _ hcx, hx, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    List.append_nil, List.sum_cons, List.sum_nil, add_zero, one_mul, one_smul,
    List.foldl_cons, List.foldl_nil]
  refine congrArg (f_to_vec dim) (funext fun i => ?_)
  unfold writeBits setAt label update
  by_cases hi : i = v "mb"
  · subst hi
    simp [Ne.symm hne]
  · by_cases hiq : i = v "base" + v "k"
    · subst hiq
      simp [hne, List.zipIdx]
    · simp [hi, hiq, List.zipIdx]

theorem input_vec (F : Nat) (v : String → Nat) (c : Ctx) (hc : RowCtx v c) (dim r : Nat)
    (hne : v "base" + v "k" ≠ v "mb") (hr2 : r < 2) (hr : c.lookupVar "r" = (r : ℂ)) :
    Ket.toVec gDefs F c dim inputKet = stageVec dim (v "base" + v "k") (Nat.testBit r 0) := by
  have h2 : List.range 2 = [0, 1] := rfl
  rw [inputKet, toVec_sum, valN_toN (valN_lit gDefs F c 2), h2]
  show Ket.toVec gDefs F (c.withVar "x" ((0 : Nat) : ℂ)) dim (.smul amplitude (.w basisWriter))
      + (Ket.toVec gDefs F (c.withVar "x" ((1 : Nat) : ℂ)) dim (.smul amplitude (.w basisWriter))
        + 0) = _
  rw [add_zero, toVec_smul, toVec_smul, basis_term F v c hc hne dim 0,
    basis_term F v c hc hne dim 1, amplitude_zero F c r hr, amplitude_one F c r hr2 hr]
  rfl

/-! ## §5 Support of the output and the parsed semantic row -/

def outCells (q mb : Nat) (b : Bool) : List (Nat × Bool) := [(q, b), (mb, b)]

theorem out_support (dim q mb : Nat) (hq : q < dim) (hmb : mb < dim) (hne : q ≠ mb)
    (b : Bool) : satCells dim (outCells q mb b) (pure0 dim (outLabel q mb b)) := by
  have hl : ∀ p ∈ outCells q mb b, outLabel q mb b p.1 = p.2 := by
    intro p hp
    simp only [outCells, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · simp [outLabel, label, update, hne]
    · simp [outLabel, update]
  exact satCells_outerOf _ (by
    intro p hp
    simp only [outCells, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> assumption) _ _ hl hl

theorem cellsProj_mul_of_satCells {dim : Nat} (L : List (Nat × Bool)) (ρ : DensityMat dim)
    (h : satCells dim L ρ) : cellsProj dim L * ρ = ρ := by
  have h' : cellsProj dim L * ρ * (cellsProj dim L)ᴴ = ρ := h
  calc cellsProj dim L * ρ
      = cellsProj dim L * (cellsProj dim L * ρ * (cellsProj dim L)ᴴ) := by rw [h']
    _ = (cellsProj dim L * cellsProj dim L) * ρ * (cellsProj dim L)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = ρ := by rw [cellsProj_mul_self, h']

/-! ## §6 The parsed resource line -/

theorem stage_cost (c : Ctx) :
    specCostOK gQftStageReq gDefs 64 c { cliff := 1, meas := 1 } := by
  intro key val hmem
  rw [stage_resource] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ <;> simp [evalF_lit_any, toI]

#verify_clean slot_wires
#verify_clean row_context
#verify_clean stage_lower
#verify_clean input_vec
#verify_clean stage_channel_pure
#verify_clean stage_cost

end FormalRV.Audit.Gidney2025.HoareQftStageContract
