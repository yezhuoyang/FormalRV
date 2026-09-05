import FormalRV.Audit.CainXu2026.ProgramProof
import FormalRV.QParamSpec.Hoare.Outcomes
import FormalRV.QParamSpec.Hoare.ExpMeasure
import FormalRV.QParamSpec.Hoare.Readout
import FormalRV.QParamSpec.Hoare.ExpMeasureSupport

/-! Actual program stages and their density-semantic composition. Each stage below is
extracted from the checked source binding. The equality pin fixes all eight statements,
including the record-base resolution performed by the parser. -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace FormalRV.Audit.CainXu2026.HoareProgram

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.Hoare
open FormalRV.Audit.CainXu2026.ProgramProof
open FormalRV.QParamSpec.BasisMeasBasis
open FormalRV.QParamSpec.BasisReadout
open FormalRV.QParamSpec.BasisRail (toBaseCom_unrollAsc)
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge (writeCell)
open FormalRV.QParamSpec.CallFrame

/-- The eight sequential statements of the checked program. -/
structure Stages where
  cosetFirst : Circ
  cosetSecond : Circ
  hadamards : Circ
  controlInit : Circ
  modExp : Circ
  iqft : Circ
  expMeasure : Circ
  workReadout : Circ

def stages : Stages :=
  match cxProgC with
  | .seq a (.seq b (.seq c (.seq d (.seq e (.seq f (.seq g h)))))) =>
      ⟨a, b, c, d, e, f, g, h⟩
  | _ => ⟨.skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip⟩

/-- This pin prevents a changed program shape from silently selecting the fallback. -/
theorem parsed_program_shape : cxProgC =
    .seq stages.cosetFirst (.seq stages.cosetSecond (.seq stages.hadamards
      (.seq stages.controlInit (.seq stages.modExp (.seq stages.iqft
        (.seq stages.expMeasure stages.workReadout)))))) := rfl

theorem parsed_stage_names :
    (∃ a m, stages.cosetFirst = .call "cosetPrepFromZero" a m) ∧
    (∃ a m, stages.cosetSecond = .call "cosetPrepFromZero" a m) ∧
    (∃ a m, stages.hadamards = .call "hadamards" a m) ∧
    (∃ q, stages.controlInit = .X q) ∧
    (∃ a m, stages.modExp = .call "cxModExp" a m) ∧
    (∃ a m, stages.iqft = .call "cxIQFT" a m) ∧
    (∃ a m, stages.expMeasure = .call "cxExpMeasure" a m) ∧
    (∃ hi q r, stages.workReadout = .forRange "i" (.lit 0) hi (.measure q r)) :=
  ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩, ⟨_, rfl⟩, ⟨_, _, rfl⟩,
    ⟨_, _, rfl⟩, ⟨_, _, rfl⟩, ⟨_, _, _, rfl⟩⟩

def expMeasureArgs : List GExpr :=
  match stages.expMeasure with | .call _ args _ => args | _ => []

def expMeasureEnv (env : VarEnv) (aenv : ArrEnv) : VarEnv :=
  ["wExp", "expWire", "recBase", "numMults", "cb"].zip
    (expMeasureArgs.map (fun e => e.eval env aenv))

/-- The program's record argument is physically rebased past its quantum allocation. -/
theorem expMeasure_record_rebased : ∃ offset,
    expMeasureArgs = [.var "wExp", .var "expWire", .var "recBase", .var "numMults",
      .add (.add (.var "ctrlWire") (.lit 1)) offset] := ⟨_, rfl⟩

/-- The source call's elaboration is the shared body at the source's evaluated parameters. -/
theorem expMeasure_elab (f : Nat) (env : VarEnv) (aenv : ArrEnv) :
    elabAt cxGadgets aenv (f + 7) env stages.expMeasure =
      elabAt cxGadgets aenv (f + 6) (expMeasureEnv env aenv) emLoop := by
  rfl

/-- The actual program's exponent-measurement call lowers to the shared measured loop. -/
theorem expMeasure_lower (dim EW CB RB N f : Nat) (env : VarEnv) (aenv : ArrEnv)
    (hN : emNEg.eval (expMeasureEnv env aenv) aenv = N)
    (hEW : ∀ k, (GExpr.var "expWire").eval (("g", k) :: expMeasureEnv env aenv) aenv = EW)
    (hCB : ∀ k, (GExpr.var "cb").eval (("g", k) :: expMeasureEnv env aenv) aenv = CB)
    (hRB : ∀ k, (GExpr.var "recBase").eval (("g", k) :: expMeasureEnv env aenv) aenv = RB) :
    (elabAt cxGadgets aenv (f + 7) env stages.expMeasure).toBaseCom aenv dim
      env 0 = some ((List.range N).foldl
        (fun acc k => Com.useq acc (emCellCom dim (EW + k) (CB + k) (RB + k))) Com.cskip) := by
  rw [expMeasure_elab]
  exact emLower cxGadgets dim EW CB RB N f (expMeasureEnv env aenv) hN hEW hCB hRB env aenv

def workReadoutArgs : GExpr × GExpr × GExpr :=
  match stages.workReadout with
  | .forRange _ _ hi (.measure q r) => (hi, q, r)
  | _ => (.lit 0, .lit 0, .lit 0)

theorem workReadout_shape : stages.workReadout =
    .forRange "i" (.lit 0) workReadoutArgs.1
      (.measure workReadoutArgs.2.1 workReadoutArgs.2.2) := rfl

/-- The source allocates the final work records immediately after its exponent records.
This relation is pinned to the two parsed statements rather than assumed of two contexts. -/
theorem record_pipeline_syntax : ∃ offset,
    expMeasureArgs = [.var "wExp", .var "expWire", .var "recBase", .var "numMults",
      .add (.add (.var "ctrlWire") (.lit 1)) offset] ∧
    workReadoutArgs.2.2 = .add (.add (.var "ctrlWire") (.lit 1))
      (.add (.add offset (.mul (.var "numMults") (.var "wExp"))) (.var "i")) :=
  ⟨_, rfl, rfl⟩

/-- The actual final program statement lowers to the existing record-only readout.
Its offset and width are evaluated from the source, including the parser's physical base. -/
theorem workReadout_lower (dim B cb N f : Nat) (env : VarEnv) (aenv : ArrEnv)
    (hN : workReadoutArgs.1.eval env aenv = N)
    (hB : ∀ k, workReadoutArgs.2.1.eval (("i", k) :: env) aenv = B + k)
    (hcb : ∀ k, workReadoutArgs.2.2.eval (("i", k) :: env) aenv = cb + k) :
    (elabAt cxGadgets aenv (f + 2) env stages.workReadout).toBaseCom aenv dim env 0 =
      some (roChain dim B cb N) := by
  rw [workReadout_shape, FormalRV.QParam.elab_forRange]
  have hcnt : workReadoutArgs.1.eval env aenv - (GExpr.lit 0).eval env aenv = N := by
    simpa using hN
  rw [hcnt, roChain_eq_foldl]
  refine toBaseCom_unrollAsc aenv dim env 0 _
    (fun k => writeCell dim (B + k) (cb + k)) (fun k => ?_) N
  rw [FormalRV.QParam.elab_measure, hB, hcb]
  change some (writeCell dim (0 + (B + (0 + k))) (cb + (0 + k))) = _
  simp only [Nat.zero_add]

/-- Both final statements of the parsed program lower in the same caller environment. -/
theorem measurementSuffix_lower (dim EW CB RB N B wb W f : Nat) (env : VarEnv) (aenv : ArrEnv)
    (hN : emNEg.eval (expMeasureEnv env aenv) aenv = N)
    (hEW : ∀ k, (GExpr.var "expWire").eval (("g", k) :: expMeasureEnv env aenv) aenv = EW)
    (hCB : ∀ k, (GExpr.var "cb").eval (("g", k) :: expMeasureEnv env aenv) aenv = CB)
    (hRB : ∀ k, (GExpr.var "recBase").eval (("g", k) :: expMeasureEnv env aenv) aenv = RB)
    (hW : workReadoutArgs.1.eval env aenv = W)
    (hB : ∀ k, workReadoutArgs.2.1.eval (("i", k) :: env) aenv = B + k)
    (hwb : ∀ k, workReadoutArgs.2.2.eval (("i", k) :: env) aenv = wb + k) :
    (elabAt cxGadgets aenv (f + 8) env (.seq stages.expMeasure stages.workReadout)).toBaseCom
      aenv dim env 0 = some (Com.useq ((List.range N).foldl
        (fun acc k => Com.useq acc (emCellCom dim (EW + k) (CB + k) (RB + k))) Com.cskip)
        (roChain dim B wb W)) := by
  rw [FormalRV.QParam.elab_seq]
  have hro := workReadout_lower dim B wb W (f + 5) env aenv hW hB hwb
  have hem := expMeasure_lower dim EW CB RB N f env aenv hN hEW hCB hRB
  simp only [Circ.toBaseCom, hem, hro]

/-- Exact coherent transfer through both measured program stages. The residual work
measurement coefficient is computed on the actual exponent-measurement output; no
distribution or probability equation for the whole program is assumed. -/
theorem measurementSuffix_pair (dim EW CB RB N B wb W : Nat)
    (hE : ∀ k, k < N → EW + k < dim)
    (hC : ∀ k, k < N → CB + k < dim)
    (hR : ∀ k, k < N → RB + k < dim)
    (hEC : ∀ a b, a < N → b < N → EW + a ≠ CB + b)
    (hRC : ∀ a b, a < N → b < N → RB + a ≠ CB + b)
    (hER : ∀ a b, a < N → b < N → EW + a ≠ RB + b)
    (hB : ∀ k, k < W → B + k < dim) (hwb : wb + W ≤ dim)
    (hsep : ∀ a b, a < W → b < W → B + a ≠ wb + b)
    (hrecordFresh : ∀ i, i < W → ∀ k, k < N →
      wb + i ≠ EW + k ∧ wb + i ≠ CB + k ∧ wb + i ≠ RB + k)
    (f g : Nat → Bool)
    (hf : ∀ k, k < N → f (CB + k) = false)
    (hg : ∀ k, k < N → g (CB + k) = false)
    (hwf : ∀ k, k < W → f (wb + k) = false)
    (hwg : ∀ k, k < W → g (wb + k) = false) :
    c_eval (Com.useq ((List.range N).foldl
        (fun acc k => Com.useq acc (emCellCom dim (EW + k) (CB + k) (RB + k))) Com.cskip)
        (roChain dim B wb W)) (outerOf dim f g) =
      ((if ∀ k, k < N → f (EW + k) = g (EW + k) then (1 : ℂ) else 0) *
        (if ∀ k, k < W → emFold EW CB RB N f (B + k) = emFold EW CB RB N g (B + k)
          then (1 : ℂ) else 0)) •
        outerOf dim (roFold B wb W (emFold EW CB RB N f))
          (roFold B wb W (emFold EW CB RB N g)) := by
  show c_eval (roChain dim B wb W) (c_eval _ _) = _
  rw [emLoop_pair dim EW CB RB N hE hC hR hEC hRC hER f g hf hg,
    c_eval_smul, roLoop_pair dim B wb W hB hwb hsep _ _
      (fun k hk => (emFold_off EW CB RB N f (wb + k) (hrecordFresh k hk) N le_rfl).trans (hwf k hk))
      (fun k hk =>
        (emFold_off EW CB RB N g (wb + k) (hrecordFresh k hk) N le_rfl).trans (hwg k hk)),
    smul_smul]

/-- A universal contract for the actual final two source statements. A clean exponent
record band suffices to reset every exponent wire, even on coherent or entangled inputs.
The final work readout preserves that zero band by the shared frame rule. -/
theorem measurementSuffix_parsed_cleanup (dim EW CB RB N B wb W f : Nat)
    (env : VarEnv) (aenv : ArrEnv)
    (hN : emNEg.eval (expMeasureEnv env aenv) aenv = N)
    (hEW : ∀ k, (GExpr.var "expWire").eval (("g", k) :: expMeasureEnv env aenv) aenv = EW)
    (hCB : ∀ k, (GExpr.var "cb").eval (("g", k) :: expMeasureEnv env aenv) aenv = CB)
    (hRB : ∀ k, (GExpr.var "recBase").eval (("g", k) :: expMeasureEnv env aenv) aenv = RB)
    (hW : workReadoutArgs.1.eval env aenv = W)
    (hBg : ∀ k, workReadoutArgs.2.1.eval (("i", k) :: env) aenv = B + k)
    (hwbg : ∀ k, workReadoutArgs.2.2.eval (("i", k) :: env) aenv = wb + k)
    (hE : ∀ k, k < N → EW + k < dim)
    (hC : ∀ k, k < N → CB + k < dim)
    (hR : ∀ k, k < N → RB + k < dim)
    (hEC : ∀ a b, a < N → b < N → EW + a ≠ CB + b)
    (hRC : ∀ a b, a < N → b < N → RB + a ≠ CB + b)
    (hER : ∀ a b, a < N → b < N → EW + a ≠ RB + b)
    (hB : ∀ k, k < W → B + k < dim) (hwb : wb + W ≤ dim)
    (hreadoutOff : ∀ a b, a < N → b < W → EW + a ≠ wb + b) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets aenv (f + 8) env (.seq stages.expMeasure stages.workReadout)).toBaseCom
        aenv dim env 0 = some C ∧
      Triple (satCells dim (zeroBandCells CB N)) C (satCells dim (zeroBandCells EW N)) := by
  refine ⟨_, measurementSuffix_lower dim EW CB RB N B wb W f env aenv hN hEW hCB hRB hW hBg hwbg,
    (emLoop_zero_source dim EW CB RB N hE hC hR hEC hRC hER).seq ?_⟩
  apply roLoop_frame dim B wb W hB hwb (zeroBandCells EW N)
  · intro p hp
    obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells EW N p).mp hp
    exact hE k hk
  · intro p hp j hj
    obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells EW N p).mp hp
    exact hreadoutOff k j hk hj

/-- The source spends one elaboration layer at every sequence node. The two final
measurement statements therefore use the same remaining fuel. -/
theorem lower_program_stages (dim F : Nat) (aenv : ArrEnv) (env : VarEnv)
    (C₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ : BaseCom dim)
    (h₁ : (elabAt cxGadgets aenv (F + 6) env stages.cosetFirst).toBaseCom aenv dim env 0 = some C₁)
    (h₂ : (elabAt cxGadgets aenv (F + 5) env stages.cosetSecond).toBaseCom aenv dim env 0 = some C₂)
    (h₃ : (elabAt cxGadgets aenv (F + 4) env stages.hadamards).toBaseCom aenv dim env 0 = some C₃)
    (h₄ : (elabAt cxGadgets aenv (F + 3) env stages.controlInit).toBaseCom aenv dim env 0 = some C₄)
    (h₅ : (elabAt cxGadgets aenv (F + 2) env stages.modExp).toBaseCom aenv dim env 0 = some C₅)
    (h₆ : (elabAt cxGadgets aenv (F + 1) env stages.iqft).toBaseCom aenv dim env 0 = some C₆)
    (h₇ : (elabAt cxGadgets aenv F env stages.expMeasure).toBaseCom aenv dim env 0 = some C₇)
    (h₈ : (elabAt cxGadgets aenv F env stages.workReadout).toBaseCom aenv dim env 0 = some C₈) :
    (elabAt cxGadgets aenv (F + 7) env cxProgC).toBaseCom aenv dim env 0 =
      some (Com.useq C₁ (Com.useq C₂ (Com.useq C₃ (Com.useq C₄
        (Com.useq C₅ (Com.useq C₆ (Com.useq C₇ C₈))))))) := by
  rw [parsed_program_shape]
  simp only [FormalRV.QParam.elab_seq, Circ.toBaseCom, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈]

/-- All intermediate contracts are consumed on the same run. In particular the IQFT
poststate is the input of the actual measurement suffix. -/
theorem parsed_program_hoare (dim F : Nat) (aenv : ArrEnv) (env : VarEnv)
    (P₀ P₁ P₂ P₃ P₄ P₅ P₆ P₇ P₈ : Predicate dim)
    (C₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ : BaseCom dim)
    (hl₁ : (elabAt cxGadgets aenv (F + 6) env stages.cosetFirst).toBaseCom aenv dim env 0 = some C₁)
    (hl₂ : (elabAt cxGadgets aenv (F + 5) env
      stages.cosetSecond).toBaseCom aenv dim env 0 = some C₂)
    (hl₃ : (elabAt cxGadgets aenv (F + 4) env stages.hadamards).toBaseCom aenv dim env 0 = some C₃)
    (hl₄ : (elabAt cxGadgets aenv (F + 3) env
      stages.controlInit).toBaseCom aenv dim env 0 = some C₄)
    (hl₅ : (elabAt cxGadgets aenv (F + 2) env stages.modExp).toBaseCom aenv dim env 0 = some C₅)
    (hl₆ : (elabAt cxGadgets aenv (F + 1) env stages.iqft).toBaseCom aenv dim env 0 = some C₆)
    (hl₇ : (elabAt cxGadgets aenv F env stages.expMeasure).toBaseCom aenv dim env 0 = some C₇)
    (hl₈ : (elabAt cxGadgets aenv F env stages.workReadout).toBaseCom aenv dim env 0 = some C₈)
    (h₁ : Triple P₀ C₁ P₁) (h₂ : Triple P₁ C₂ P₂) (h₃ : Triple P₂ C₃ P₃)
    (h₄ : Triple P₃ C₄ P₄) (h₅ : Triple P₄ C₅ P₅) (h₆ : Triple P₅ C₆ P₆)
    (h₇ : Triple P₆ C₇ P₇) (h₈ : Triple P₇ C₈ P₈) :
    ∃ C : BaseCom dim, (elabAt cxGadgets aenv (F + 7) env cxProgC).toBaseCom
      aenv dim env 0 = some C ∧ Triple P₀ C P₈ :=
  ⟨_, lower_program_stages dim F aenv env C₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈
    hl₁ hl₂ hl₃ hl₄ hl₅ hl₆ hl₇ hl₈,
    h₁.seq (h₂.seq (h₃.seq (h₄.seq (h₅.seq (h₆.seq (h₇.seq h₈))))))⟩

#verify_clean parsed_program_shape
#verify_clean parsed_stage_names
#verify_clean expMeasure_record_rebased
#verify_clean expMeasure_elab
#verify_clean expMeasure_lower
#verify_clean record_pipeline_syntax
#verify_clean workReadout_lower
#verify_clean measurementSuffix_lower
#verify_clean measurementSuffix_pair
#verify_clean measurementSuffix_parsed_cleanup
#verify_clean lower_program_stages
#verify_clean parsed_program_hoare

end FormalRV.Audit.CainXu2026.HoareProgram
