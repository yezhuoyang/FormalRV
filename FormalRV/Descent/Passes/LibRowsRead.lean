import FormalRV.Descent.Passes.SpecText
import FormalRV.QParamSpecPPM.Surface.TraceNormSurface

/-!
# Reading a whole library's rows: source, artifact, alignment, tables

`lib_rows_def x from "A.prog" to "A.qppm"` declares, from the two files,

* `x_source : List Row` — the source's spec rows, parsed (`SpecText.srcRows`, `use` followed);
* `x_srcDefs : DefEnv` — the source's folded `define` table (`parseSpecFile`'s `defenv`);
* `x_artifact : List (String × Option Row)` — the artifact's spec rows, parsed by the located row
  reader: the bound cut (`TraceNormSurface.cut`), `ensures {{…}} given G` split, `ensures
  unspecified within W` read (`SpecText.artRow`), in the artifact's parser context with the noise
  block's count functions added to its `define` lines (`LocRowSurface.countDefines`);
* `x_defs : DefEnv` — the artifact's whole definition table: its `define`s, then the count
  functions (the table `qppm_locrow_def` reads a row in);
* `x_formals`, `x_plan` — the artifact's gadgets (name, formals) and the alignment of its blocks
  with the source's (`SpecText.planOf`, the program's budget the left summand of its bound).

The reader refuses an artifact row that mentions a `define` name the table does not bind (it would
denote `0`), in its clauses or in its bound: the scope check of `SpecParse`, extended to the bound
and the `given` clause.  The trust boundary is the parsers and the `ToExpr` reflection, as for
`spec_transport_def`; every relation between the constants is checked by the kernel.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Lean Elab
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Parser
open FormalRV.QParamSpecPPM
open FormalRV.Descent.Passes.SpecText

namespace FormalRV.Descent.Passes.LibRowsRead

/-- The names a row mentions that a table does not bind (each would denote `0`). -/
def unresolvedRow (de : DefEnv) (r : Row) : List String :=
  let b : SpecBlock :=
    ⟨r.unit, r.binders, r.requires, r.assumes, r.ensures, r.outcomes, [], none, r.given⟩
  let ns := SpecParse.namesOfBlock b
  let nb := match r.bound with | some e => SpecParse.namesE e | none => {}
  let ng := match r.given with
    | some g => SpecParse.namesBand g.1 ++ SpecParse.namesE g.2 | none => {}
  let ks := de.map Prod.fst
  ((ns ++ nb ++ ng).apps.eraseDups).filter (fun x ↦ !ks.contains x)

/-- **The artifact's rows and definition table, read by the located row reader.** -/
def artRowsLoc (text : String) :
    Except String (DefEnv × List (String × Option Row) × List (String × List String)) := do
  let f ← FormalRV.QParamPPM.Parser.parseFile text
  let f := { f with defines := f.defines ++
    FormalRV.QParamSpecPPM.TraceNormSurface.countDefines text }
  let (de, _) ← SpecParse.envOf f
  let pc ← SpecParse.pctxOf f
  let rows ← f.specs.mapM fun (u, lines) ↦ do return (u, ← artRow pc u lines)
  for (u, r?) in rows do
    if let some r := r? then
      let bad := unresolvedRow de r
      unless bad.isEmpty do
        throw s!"spec `{u}` mentions names this artifact cannot resolve — each would denote 0: {bad}"
  return (de, rows, f.gadgets.map fun g ↦ (g.name, g.params))

syntax (name := libRowsDef) "lib_rows_def " ident " from " str " to " str : command

open Lean.Elab.Command in
@[command_elab libRowsDef]
def elabLibRowsDef : CommandElab := fun stx => do
  match stx with
  | `(lib_rows_def $nm:ident from $src:str to $art:str) => do
      let srcText ← liftM (m := IO) (FormalRV.QParamSpec.Core.SourceLoad.loadProg src.getString)
      let artText ← liftM (m := IO) (FormalRV.ProgramSource.readText art.getString)
      let s ← match srcRows srcText with
        | .ok s => pure s
        | .error e => throwError "lib_rows_def: {src.getString}: {e}"
      let sde ← match parseSpecFile srcText with
        | .ok f => pure f.defenv
        | .error e => throwError "lib_rows_def: {src.getString}: {e}"
      let (de, a, fs) ← match artRowsLoc artText with
        | .ok x => pure x
        | .error e => throwError "lib_rows_def: {art.getString}: {e}"
      let plan := planOf true (programKey srcText (s.map (·.unit))) s a
      liftTermElabM do
        let name := (← getCurrNamespace) ++ nm.getId
        let rowT := mkConst ``Row
        let artT ← Meta.mkAppM ``Prod #[mkConst ``String, mkApp (mkConst ``Option [0]) rowT]
        let fT ← Meta.mkAppM ``Prod
          #[mkConst ``String, mkApp (mkConst ``List [0]) (mkConst ``String)]
        let add (n : Name) (type value : Expr) : TermElabM Unit :=
          Lean.addAndCompile (.defnDecl {
            name := n, levelParams := [], type, value, hints := .abbrev, safety := .safe })
        add (name.appendAfter "_source") (mkApp (mkConst ``List [0]) rowT) (toExpr s)
        add (name.appendAfter "_srcDefs") (mkConst ``DefEnv) (toExpr sde)
        add (name.appendAfter "_artifact") (mkApp (mkConst ``List [0]) artT) (toExpr a)
        add (name.appendAfter "_defs") (mkConst ``DefEnv) (toExpr de)
        add (name.appendAfter "_formals") (mkApp (mkConst ``List [0]) fT) (toExpr fs)
        add (name.appendAfter "_plan") (mkApp (mkConst ``List [0]) (mkConst ``Step)) (toExpr plan)
  | _ => throwUnsupportedSyntax

end FormalRV.Descent.Passes.LibRowsRead
