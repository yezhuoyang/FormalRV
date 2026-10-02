import FormalRV.QParamSpecPPM.BoundContract
import FormalRV.QParamSpecPPM.ResourceDerivationSoundness
import FormalRV.QParamSpec.Core.ProgramSource

/-! Strict compatibility with saved four- and five-field operation rows. An omitted bound
is retained as `none`: the compatibility certificate proves an upper bound and never claims
an exact execution count. Layout and capacity remain separate obligations. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.LegacyOperationResources

open FormalRV.QParamPPM
open FormalRV.Shor.Program.GateLang (VarEnv ArrEnv)
open FormalRV.QParamSpec.QParamSpec ResourceUsage

structure Row where
  counts : ResourceExpressions.Counts
  bound : Option ResourceColumn.Bound
  deriving Lean.ToExpr

def keys : List String := ["meas", "frame", "magicT", "synthEps"]

def parseFields (pc : Parser.PCtx) (fields : List (String × String)) : Except String Row := do
  let names := fields.map Prod.fst
  if names.eraseDups.length != names.length then throw "duplicate operation resource field"
  if !names.all (("bound" :: keys).contains ·) then throw "unknown operation resource field"
  if !keys.all (names.contains ·) then throw "missing operation resource field"
  let expression (name : String) : Except String SExpr := do
    let some (_, value) := fields.find? (fun p ↦ p.1 == name)
      | throw s!"missing operation resource field {name}"
    Parser.parseExpr pc (SpecParse.normOps value)
  let bound ← match fields.find? (fun p ↦ p.1 == "bound") with
    | none => pure none
    | some (_, "upper") => pure (some ResourceColumn.Bound.upper)
    | some (_, "exact") => pure (some ResourceColumn.Bound.exact)
    | _ => throw "operation resource bound must be upper or exact"
  return ⟨⟨← expression "meas", ← expression "frame", ← expression "magicT",
    ← expression "synthEps"⟩, bound⟩

def readRow (file : QppmFile) (unit : String) (_de : DefEnv) : Except String Row := do
  parseFields (← SpecParse.pctxOf file) (← BoundContract.resourceFieldsOf file unit)

abbrev Contract := BoundContract.Contract Row

def parse (path src : String) (selection : BoundContract.Selection) : Except String Contract :=
  BoundContract.parseWith readRow path src selection

/-- A resource-only selection deliberately makes no quantum-specification claim. Some
legacy gadget rows contain only operation fields and compilation directives. -/
structure GadgetOperations where
  file : QppmFile
  gadget : PPMGadget
  defs : DefEnv
  resource : Row
  deriving Lean.ToExpr

def GadgetOperations.body (g : GadgetOperations) : QParamPPMAST := g.gadget.body

def parseGadgetOperations (src unit : String) : Except String GadgetOperations := do
  let file ← FormalRV.QParamPPM.Parser.parseFile src
  let [g] := file.gadgets.filter (fun g ↦ g.name == unit)
    | throw "expected one selected gadget"
  let prepared ← SpecParse.prepareFile file
  return ⟨file, g, prepared.defs, ← readRow file unit prepared.defs⟩

open Lean Lean.Elab.Command in
elab "qppm_operation_gadget_def " nm:ident " from " path:str " for " unit:str : command => do
  let text ← liftM (m := IO) (FormalRV.ProgramSource.readText path.getString)
  let g ← match parseGadgetOperations text unit.getString with
    | .ok g => pure g
    | .error reason => throwError "cannot read operation row: {reason}"
  liftTermElabM do
    let name := (← getCurrNamespace) ++ nm.getId
    Lean.addAndCompile (.defnDecl {
      name, levelParams := [], type := mkConst ``GadgetOperations,
      value := toExpr g, hints := .abbrev, safety := .safe })
    Lean.enableRealizationsForConst name

open Lean Lean.Elab.Command in
elab "qppm_operation_contract_def " nm:ident " from " path:str " for " unit:str : command => do
  let text ← liftM (m := IO) (FormalRV.ProgramSource.readText path.getString)
  let selection := if unit.getString == "program" then BoundContract.Selection.program
    else BoundContract.Selection.gadget unit.getString
  let c ← match parse path.getString text selection with
    | .ok c => pure c
    | .error reason => throwError "cannot bind {path.getString} / {unit.getString}: {reason}"
  liftTermElabM do
    let name := (← getCurrNamespace) ++ nm.getId
    Lean.addAndCompile (.defnDecl {
      name, levelParams := [], type := mkConst ``Contract,
      value := toExpr c, hints := .abbrev, safety := .safe })
    Lean.enableRealizationsForConst name

/-- The same real-valued budget is used by the compiler proof. Inherited source error is
additional and is handled by the existing reviewed assertion transport. -/
def ErrorAt (row : Row) (de : DefEnv) (fuel : Nat) (context : Ctx) (compilerError : ℝ) : Prop :=
  (SExpr.evalF de fuel context row.counts.synthEps).im = 0 ∧
    0 ≤ compilerError ∧ compilerError ≤ (SExpr.evalF de fuel context row.counts.synthEps).re

/-- Written integer quantities are exact natural values, without rounding negative or
fractional expressions. `exact` requires equality on every execution, including skipped paths. -/
def CountsAt (row : Row) (de : DefEnv) (fuel : Nat) (context : Ctx)
    (p : QParamPPMAST) (env : VarEnv) (ae : ArrEnv) : Prop :=
  supported p = true ∧ ∃ n : Cost,
    SExpr.evalF de fuel context row.counts.meas = (n.meas : ℂ) ∧
    SExpr.evalF de fuel context row.counts.frame = (n.frame : ℂ) ∧
    SExpr.evalF de fuel context row.counts.magicT = (n.magicT : ℂ) ∧
    match row.bound with
    | some .exact => ∀ choose, costAt false choose env ae p = n
    | _ => (reserved env ae p).LE n

theorem CountsAt.execution {row : Row} {de : DefEnv} {fuel : Nat} {context : Ctx}
    {p : QParamPPMAST} {env : VarEnv} {ae : ArrEnv}
    (h : CountsAt row de fuel context p env ae) (choose : List Nat → Bool) :
    ∃ n : Cost,
      SExpr.evalF de fuel context row.counts.meas = (n.meas : ℂ) ∧
      SExpr.evalF de fuel context row.counts.frame = (n.frame : ℂ) ∧
      SExpr.evalF de fuel context row.counts.magicT = (n.magicT : ℂ) ∧
      (costAt false choose env ae p).LE n := by
  obtain ⟨_, n, hm, hf, ht, hn⟩ := h
  refine ⟨n, hm, hf, ht, ?_⟩
  cases hb : row.bound with
  | none =>
    simp only [hb] at hn
    have hx := execution_le_reserved p env ae choose
    exact ⟨hx.1.trans hn.1, hx.2.1.trans hn.2.1, hx.2.2.trans hn.2.2⟩
  | some b =>
    cases b with
    | exact =>
      simp only [hb] at hn
      simpa only [hn choose] using Cost.le_refl n
    | upper =>
      simp only [hb] at hn
      have hx := execution_le_reserved p env ae choose
      exact ⟨hx.1.trans hn.1, hx.2.1.trans hn.2.1, hx.2.2.trans hn.2.2⟩

theorem of_generated (row : Row) (de : DefEnv) (fuel : Nat) (context : Ctx)
    (p : QParamPPMAST) (env : VarEnv) (ae : ArrEnv)
    (generated : ResourceExpressions.derive [] none p = .ok row.counts)
    (upper : row.bound ≠ some .exact)
    (hc : ResourceExpressions.ResourceInputs env ae context p) :
    CountsAt row de fuel context p env ae ∧ ErrorAt row de fuel context 0 := by
  obtain ⟨hs, hm, hf, ht, he⟩ :=
    ResourceExpressions.derive_value_local p row.counts generated de fuel env ae context hc
  refine ⟨⟨hs, reserved env ae p, hm, hf, ht, ?_⟩, ?_⟩
  · cases hb : row.bound with
    | none => exact Cost.le_refl _
    | some b => cases b <;> simp_all [Cost.le_refl]
  · simp [ErrorAt, he]

#verify_clean CountsAt.execution
#verify_clean of_generated

end FormalRV.QParamSpecPPM.LegacyOperationResources
