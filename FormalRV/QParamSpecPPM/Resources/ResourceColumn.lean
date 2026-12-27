import FormalRV.QParamSpecPPM.Resources.ResourceUsage
import FormalRV.QParamSpecPPM.Surface.ScopedFromQppm
import FormalRV.QParamSpecPPM.Surface.SpecParse
import FormalRV.QParamSpecPPM.Semantics.ApproximateObligation

/-!
# All fields of the compiled resource column

`meas`, `frame`, and `magicT` reserve PPM operations. `synthEps` is a real scalar
expression. `ancilla` counts fresh prepared logical resources; `record` counts fresh
internal records, including preparation resets used by the circuit interpretation.
`parity` is the reusable syndrome workspace needed by that interpretation, distinct
from the VM's SSA resource handles. `embedding` is the ambient register size needed
to embed data, source records, fresh ancillas, fresh internal records, and parity.

The strict reader requires every field exactly once and rejects unknown fields.
`Correct` below is the exact-instruction specialization: its error is explicitly zero.
Resource fit is additional admission to the compiled interpretation; it is not
inferred from the source program's smaller ambient-register precondition.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ResourceColumn

open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpecPPM.ResourceUsage

inductive Bound where | exact | upper
  deriving Repr, DecidableEq, Lean.ToExpr

structure Column where
  meas : GExpr
  frame : GExpr
  magicT : GExpr
  synthEps : SExpr
  bound : Bound
  ancilla : GExpr
  record : GExpr
  parity : GExpr
  embedding : GExpr
  deriving Repr, Lean.ToExpr

def keys : List String :=
  ["meas", "frame", "magicT", "synthEps", "bound", "ancilla", "record", "parity", "embedding"]

def parseFields (pc : Parser.PCtx) (fields : List (String × String)) : Except String Column := do
  let names := fields.map Prod.fst
  if names.eraseDups.length != names.length then throw "duplicate resource field"
  if !names.all (keys.contains ·) then throw "unknown resource field"
  if !keys.all (names.contains ·) then throw "missing resource field"
  let get (name : String) : Except String String :=
    match fields.find? (fun p => p.1 == name) with
    | some (_, value) => pure value
    | none => throw s!"missing resource field {name}"
  let index (name : String) : Except String GExpr := do
    FormalRV.QParamPPM.Parser.parseExpr (← get name)
  let bound ← match ← get "bound" with
    | "upper" => pure Bound.upper
    | "exact" => pure Bound.exact
    | _ => throw "resource bound must be upper or exact"
  return {
    meas := ← index "meas"
    frame := ← index "frame"
    magicT := ← index "magicT"
    synthEps := ← Parser.parseExpr pc (← get "synthEps")
    bound := bound
    ancilla := ← index "ancilla"
    record := ← index "record"
    parity := ← index "parity"
    embedding := ← index "embedding" }

def Column.cost (c : Column) (env : VarEnv) (ae : ArrEnv) : ResourceUsage.Cost :=
  ⟨c.meas.eval env ae, c.frame.eval env ae, c.magicT.eval env ae⟩

/-- The existing count and placement equations at one execution environment. -/
@[simp] def CorrectAt (c : Column) (p : QParamPPMAST) (ancWidth dataEnd : GExpr)
    (env : VarEnv) (ae : ArrEnv) : Prop :=
  reserved env ae p = c.cost env ae ∧
    ancWidth.eval env ae = c.ancilla.eval env ae ∧
    (mWidth p).eval env ae = c.record.eval env ae ∧
    c.parity.eval env ae = 1 ∧
    c.embedding.eval env ae = dataEnd.eval env ae + c.ancilla.eval env ae +
      c.record.eval env ae + c.parity.eval env ae

/-- All written resource fields are given a meaning; no `frame`/error/layout field is dropped. -/
def Correct (c : Column) (p : QParamPPMAST) (ancWidth dataEnd : GExpr) : Prop :=
  c.bound = .upper ∧ supported p = true ∧ c.synthEps = .lit 0 ∧
    ∀ env ae, CorrectAt c p ancWidth dataEnd env ae

/-- Authored total parameters may be defined by sums in the exact parsed `requires` clause.
The shared context checker ties its scalar and array reads to execution parameters. This keeps
the exact-instruction specialization; it does not supply or certify a synthesis policy. -/
noncomputable def CorrectUnder (c : Column) (b : SpecBlock) (de : DefEnv) (fuel : Nat)
    (p : QParamPPMAST) (ancWidth dataEnd : GExpr) : Prop :=
  c.bound = .upper ∧ supported p = true ∧ c.synthEps = .lit 0 ∧
    ∀ dim env ae context, ApproximateObligation.ContextFor dim env ae context →
      b.pre de fuel context → CorrectAt c p ancWidth dataEnd env ae

theorem Correct.toCorrectUnder {c : Column} {p : QParamPPMAST} {ancWidth dataEnd : GExpr}
    (h : Correct c p ancWidth dataEnd) (b : SpecBlock) (de : DefEnv) (fuel : Nat) :
    CorrectUnder c b de fuel p ancWidth dataEnd :=
  ⟨h.1, h.2.1, h.2.2.1, fun _ env ae _ _ _ => h.2.2.2 env ae⟩

def Fits (c : Column) (env : VarEnv) (ae : ArrEnv) (dim : Nat) : Prop :=
  c.embedding.eval env ae ≤ dim

theorem Correct.execution_cost {c : Column} {p : QParamPPMAST} {ancWidth dataEnd : GExpr}
    (h : Correct c p ancWidth dataEnd) (env : VarEnv) (ae : ArrEnv)
    (choose : List Nat → Bool) : (costAt false choose env ae p).LE (c.cost env ae) := by
  rw [← (h.2.2.2 env ae).1]
  exact execution_le_reserved p env ae choose

/-- A guarded resource claim gives an execution bound only at an admitted parameter point. -/
theorem CorrectUnder.execution_cost {c : Column} {b : SpecBlock} {de : DefEnv} {fuel : Nat}
    {p : QParamPPMAST} {ancWidth dataEnd : GExpr}
    (h : CorrectUnder c b de fuel p ancWidth dataEnd) (dim : Nat) (env : VarEnv) (ae : ArrEnv)
    (context : Ctx) (hcontext : ApproximateObligation.ContextFor dim env ae context)
    (hpre : b.pre de fuel context) (choose : List Nat → Bool) :
    (costAt false choose env ae p).LE (c.cost env ae) := by
  rw [← (h.2.2.2 dim env ae context hcontext hpre).1]
  exact execution_le_reserved p env ae choose

/-- VM resource handles remain zero-based; this is only their mathematical wire embedding. -/
structure Layout where
  dataEnd : Nat
  ancilla : Nat
  record : Nat

def Layout.ancBase (l : Layout) : Nat := l.dataEnd
def Layout.recordBase (l : Layout) : Nat := l.dataEnd + l.ancilla
def Layout.parityWire (l : Layout) : Nat := l.dataEnd + l.ancilla + l.record
def Layout.width (l : Layout) : Nat := l.parityWire + 1

theorem Layout.regions (l : Layout) (dim : Nat) (hfit : l.width ≤ dim) :
    (∀ a < l.ancilla, l.ancBase + a < l.recordBase) ∧
    (∀ r < l.record, l.recordBase + r < l.parityWire) ∧
    l.parityWire < dim := by
  dsimp [Layout.width, Layout.ancBase, Layout.recordBase, Layout.parityWire] at *
  exact ⟨fun a ha => by omega, fun r hr => by omega, by omega⟩

theorem Correct.layout_fits {c : Column} {p : QParamPPMAST} {ancWidth dataEnd : GExpr}
    (h : Correct c p ancWidth dataEnd) (env : VarEnv) (ae : ArrEnv) (dim : Nat)
    (hf : Fits c env ae dim) :
    (Layout.mk (dataEnd.eval env ae) (c.ancilla.eval env ae)
      (c.record.eval env ae)).width ≤ dim := by
  obtain ⟨_, _, _, hp, he⟩ := h.2.2.2 env ae
  simpa [Fits, he, hp, Layout.width, Layout.parityWire] using! hf

theorem CorrectUnder.layout_fits {c : Column} {b : SpecBlock} {de : DefEnv} {fuel : Nat}
    {p : QParamPPMAST} {ancWidth dataEnd : GExpr}
    (h : CorrectUnder c b de fuel p ancWidth dataEnd) (dim : Nat) (env : VarEnv) (ae : ArrEnv)
    (context : Ctx) (hcontext : ApproximateObligation.ContextFor dim env ae context)
    (hpre : b.pre de fuel context) (hf : Fits c env ae dim) :
    (Layout.mk (dataEnd.eval env ae) (c.ancilla.eval env ae)
      (c.record.eval env ae)).width ≤ dim := by
  obtain ⟨_, _, _, hp, he⟩ := h.2.2.2 dim env ae context hcontext hpre
  simpa [Fits, he, hp, Layout.width, Layout.parityWire] using! hf

open Lean Lean.Elab Lean.Elab.Command

syntax (name := qppmResourceDef) "qppm_resource_def " ident " from " str : command

@[command_elab qppmResourceDef]
def elabQppmResourceDef : CommandElab := fun stx => do
  match stx with
  | `(qppm_resource_def $nm:ident from $path:str) =>
      let src ← liftM (m := IO) (FormalRV.QParamSpec.Core.SourceLoad.loadProg path.getString)
      let f ← match FormalRV.QParamPPM.Parser.parseFile src with
        | .error e => throwError "{e}"
        | .ok f => pure f
      let fields ← match f.resource? with
        | none => throwError "qppm_resource_def: no program resource column"
        | some fields => pure fields
      let pc ← match SpecParse.pctxOf f with
        | .error e => throwError "{e}"
        | .ok pc => pure pc
      let value ← match parseFields pc fields with
        | .error e => throwError "qppm_resource_def: {e}"
        | .ok c => pure c
      let name := (← getCurrNamespace) ++ nm.getId
      liftTermElabM do
        Lean.addAndCompile (.defnDecl {
          name := name
          levelParams := []
          type := mkConst ``Column
          value := toExpr value
          hints := .abbrev
          safety := .safe })
        Lean.enableRealizationsForConst name
  | _ => throwUnsupportedSyntax

#verify_clean Correct.execution_cost
#verify_clean Layout.regions
#verify_clean Correct.layout_fits
#verify_clean Correct.toCorrectUnder
#verify_clean CorrectUnder.execution_cost
#verify_clean CorrectUnder.layout_fits

end FormalRV.QParamSpecPPM.ResourceColumn
