import FormalRV.QParamSpecPPM.Resources.ResourceColumn
import FormalRV.QParamSpec.QParam.QParamEval
import FormalRV.QParamSpecPPM.Semantics.ApproximateSpec

/-!
# Authored resource columns with specification expressions

This module lets authored resource fields use specification expressions, including finite sums and
parameterized definitions. It defines the `Column` (read by `parseFields`), its `Column.cost`, and the
correctness predicates `CorrectAt`, `CorrectUnder` and `ErrorBoundMatches`, with
`CorrectAt.reserved_eq`, `CorrectUnder.execution_cost`, `CorrectUnder.layout_fits` and
`ErrorBoundMatches.error_value`. Every integer field is proved equal to an actual natural quantity rather
than silently rounded, and the interpretation fuel is supplied by the same selected specification
witness. The separate `ResourceColumn.Column` and its APIs are unchanged.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.AuthoredResourceColumn

open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.Shor.Program.GateLang FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpecPPM.ResourceUsage

structure Column where
  meas : SExpr
  frame : SExpr
  magicT : SExpr
  synthEps : SExpr
  bound : ResourceColumn.Bound
  ancilla : SExpr
  record : SExpr
  parity : SExpr
  embedding : SExpr
  deriving Lean.ToExpr

/-- Strict nine-field parsing, using the existing specification expression parser throughout. -/
def parseFields (pc : Parser.PCtx) (fields : List (String × String)) : Except String Column := do
  let names := fields.map Prod.fst
  if names.eraseDups.length != names.length then throw "duplicate resource field"
  if !names.all (ResourceColumn.keys.contains ·) then throw "unknown resource field"
  if !ResourceColumn.keys.all (names.contains ·) then throw "missing resource field"
  let get (name : String) : Except String String :=
    match fields.find? (fun p => p.1 == name) with
    | some (_, value) => pure value
    | none => throw s!"missing resource field {name}"
  let expression (name : String) : Except String SExpr := do
    Parser.parseExpr pc (SpecParse.normOps (← get name))
  let bound ← match ← get "bound" with
    | "upper" => pure ResourceColumn.Bound.upper
    | "exact" => pure ResourceColumn.Bound.exact
    | _ => throw "resource bound must be upper or exact"
  return {
    meas := ← expression "meas"
    frame := ← expression "frame"
    magicT := ← expression "magicT"
    synthEps := ← expression "synthEps"
    bound
    ancilla := ← expression "ancilla"
    record := ← expression "record"
    parity := ← expression "parity"
    embedding := ← expression "embedding" }

def Column.expressions (c : Column) : List SExpr :=
  [c.meas, c.frame, c.magicT, c.synthEps, c.ancilla, c.record, c.parity, c.embedding]

/-- Names in resource functions are checked just like names in the quantum and outcome rows. -/
def Column.unresolved (c : Column) (file : QppmFile) (de : DefEnv) : SpecParse.Names :=
  let names := (c.expressions.foldl (fun n e => n ++ SpecParse.namesE e) {}).dedup
  { apps := names.apps.filter (fun name => !(de.map Prod.fst).contains name)
    amps := names.amps.filter (fun name => !file.amps.contains name)
    idxs := [] }

noncomputable def Column.cost (c : Column) (de : DefEnv) (fuel : Nat) (context : Ctx) :
    ResourceUsage.Cost :=
  ⟨toN (SExpr.evalF de fuel context c.meas), toN (SExpr.evalF de fuel context c.frame),
    toN (SExpr.evalF de fuel context c.magicT)⟩

/-- All quantities refer to the existing instruction counter and existing allocation widths. -/
noncomputable def CorrectAt (c : Column) (de : DefEnv) (fuel : Nat) (context : Ctx)
    (p : QParamPPMAST) (ancWidth dataEnd : GExpr) (env : VarEnv) (ae : ArrEnv) : Prop :=
  SExpr.evalF de fuel context c.meas = ((reserved env ae p).meas : ℂ) ∧
  SExpr.evalF de fuel context c.frame = ((reserved env ae p).frame : ℂ) ∧
  SExpr.evalF de fuel context c.magicT = ((reserved env ae p).magicT : ℂ) ∧
  SExpr.evalF de fuel context c.ancilla = (ancWidth.eval env ae : ℂ) ∧
  SExpr.evalF de fuel context c.record = ((mWidth p).eval env ae : ℂ) ∧
  SExpr.evalF de fuel context c.parity = (1 : ℂ) ∧
  SExpr.evalF de fuel context c.embedding =
    ((dataEnd.eval env ae + ancWidth.eval env ae + (mWidth p).eval env ae + 1 : Nat) : ℂ)

/-- The resource error is the error written in the same parsed quantum postcondition. -/
def ErrorBoundMatches (c : Column) (b : SpecBlock) : Prop :=
  match b.ensures with
  | none => False
  | some post => match post.err with
    | none => c.synthEps = .lit 0
    | some e => c.synthEps = e

/-- Resolved instructions supply counts; the compiler separately proves the pinned error budget. -/
noncomputable def CorrectUnder (c : Column) (b : SpecBlock) (de : DefEnv) (fuel : Nat)
    (p : QParamPPMAST) (ancWidth dataEnd : GExpr) : Prop :=
  c.bound = .upper ∧ supported p = true ∧ ErrorBoundMatches c b ∧
    ∀ dim env ae context, ApproximateObligation.ContextFor dim env ae context →
      b.pre de fuel context → CorrectAt c de fuel context p ancWidth dataEnd env ae

theorem CorrectAt.reserved_eq {c : Column} {de : DefEnv} {fuel : Nat} {context : Ctx}
    {p : QParamPPMAST} {ancWidth dataEnd : GExpr} {env : VarEnv} {ae : ArrEnv}
    (h : CorrectAt c de fuel context p ancWidth dataEnd env ae) :
    reserved env ae p = c.cost de fuel context := by
  rcases h with ⟨hm, hf, ht, _⟩
  simp only [Column.cost, hm, hf, ht, toN, toI_natCast, Int.toNat_natCast]

theorem CorrectUnder.execution_cost {c : Column} {b : SpecBlock} {de : DefEnv} {fuel : Nat}
    {p : QParamPPMAST} {ancWidth dataEnd : GExpr}
    (h : CorrectUnder c b de fuel p ancWidth dataEnd) (dim : Nat) (env : VarEnv) (ae : ArrEnv)
    (context : Ctx) (hc : ApproximateObligation.ContextFor dim env ae context)
    (hp : b.pre de fuel context) (choose : List Nat → Bool) :
    (costAt false choose env ae p).LE (c.cost de fuel context) := by
  rw [← (h.2.2.2 dim env ae context hc hp).reserved_eq]
  exact execution_le_reserved p env ae choose

theorem CorrectUnder.layout_fits {c : Column} {b : SpecBlock} {de : DefEnv} {fuel : Nat}
    {p : QParamPPMAST} {ancWidth dataEnd : GExpr}
    (h : CorrectUnder c b de fuel p ancWidth dataEnd) (dim : Nat) (env : VarEnv) (ae : ArrEnv)
    (context : Ctx) (hc : ApproximateObligation.ContextFor dim env ae context)
    (hp : b.pre de fuel context)
    (hfit : toN (SExpr.evalF de fuel context c.embedding) ≤ dim) :
    (ResourceColumn.Layout.mk (dataEnd.eval env ae) (ancWidth.eval env ae)
      ((mWidth p).eval env ae)).width ≤ dim := by
  have he := (h.2.2.2 dim env ae context hc hp).2.2.2.2.2.2
  simpa only [he, toN, toI_natCast, Int.toNat_natCast, ResourceColumn.Layout.width,
    ResourceColumn.Layout.parityWire] using! hfit

theorem ErrorBoundMatches.error_value {c : Column} {b : SpecBlock}
    (h : ErrorBoundMatches c b) {post : Assertion} (hp : b.ensures = some post)
    (de : DefEnv) (fuel : Nat) (context : Ctx) :
    (SExpr.evalF de fuel context c.synthEps).re =
      ApproximateSpec.errorValue de fuel context post := by
  simp only [ErrorBoundMatches, hp] at h
  cases he : post.err with
  | none =>
      simp only [he] at h
      simp only [h, evalF_lit_any, Nat.cast_zero, Complex.zero_re,
        ApproximateSpec.errorValue, he]
  | some e =>
      simp only [he] at h
      simp only [h, ApproximateSpec.errorValue, he]

#verify_clean CorrectAt.reserved_eq
#verify_clean CorrectUnder.execution_cost
#verify_clean CorrectUnder.layout_fits
#verify_clean ErrorBoundMatches.error_value

end FormalRV.QParamSpecPPM.AuthoredResourceColumn
