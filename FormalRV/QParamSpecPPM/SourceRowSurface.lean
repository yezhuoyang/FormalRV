import FormalRV.Descent.Passes.SpecText

/-!
# The exact row of an artifact unit and the row the artifact prints

Every row of a regenerated `.qppm` carries its own error bound (P8 v3,
`Descent/Passes/SpecText.lean`):

    ensures   A  within ||Tr_anc(.)||_1 <= E_g + 2 * (pL * NL_g(xs) + pT * NT_g(xs) + pI * N_I)
    outcomes  Pr[ P ] ≥ q - E_g - (L_g) ∧ …          (an `=` bound split into two relaxed bounds)

A module that proved an exact-machine fact about a row (the compiled program on the noiseless
machine meets the row, `ppmSpecSat`, a checked compilation) proved it about the EXACT row: the
source's `requires`/`assumes`/`ensures`/`outcomes`.  That fact still holds; what changed is that the
artifact now prints the exact row transported by `SpecText.transportRow`.

`qppm_source_row_def x from "A.qppm" source_prog "A.prog" for "u"` declares both:

* `x : SpecBlock`, `x_defs`, `x_checks`, `x_outcomeError` — the source's `spec u:` block (for
  `program`, the source block `SpecText.programKey` names), read by the strict `SpecParse` reader
  in the ARTIFACT's `amps` and `define` table, as `qppm_compilation_def` reads an artifact row.  On a
  pre-regeneration artifact (whose rows were the source's rows) this is the same constant
  `qppm_spec_def`/`qppm_compilation_def` declared;
* `x_artifact : SpecText.Row` — the artifact's own `spec u:` row as `SpecText.artRow` reads it:
  the `within ||Tr_anc(.)||_1` suffix cut into `bound`, the relaxed outcomes as printed.

The reader proves nothing about how the two relate.  Each consumer states the transport in the
kernel, with the gadget's own logical-error term written out:

    transportRow (Row.ofBlock x none) "u" E (some (gadgetLterm "u" xs)) = some x_artifact

Trust boundary: the parsers and the `ToExpr` reflection, as for `qppm_compilation_def`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Lean Elab
open FormalRV.QParamPPM
open FormalRV.QParamSpec.QParamSpec
open FormalRV.Descent.Passes.SpecText

namespace FormalRV.QParamSpecPPM.SourceRowSurface

/-- The source's block for the artifact unit `unit`: its own name, or for `program` the block the
artifact's `spec program:` inherits.  Refused when absent, duplicated, or already bounded. -/
def sourceLines (srcText unit : String) : Except String (List String) := do
  let blocks := specBlocks srcText
  let key := if unit == "program" then programKey srcText (blocks.map (·.1)) else unit
  match blocks.filter (·.1 == key) with
  | [(_, ls)] =>
      if ls.any (fun l ↦ (l.splitOn "within ||").length > 1) then
        throw s!"the source block `spec {key}:` already carries a `within` bound"
      return ls
  | [] => throw s!"the source has no `spec {key}:` block"
  | _ => throw s!"the source has more than one `spec {key}:` block"

/-- The exact row and the printed row of one unit. -/
structure SourceRow where
  block : SpecBlock
  defs : DefEnv
  checks : List CompilationChecks.Check
  probability : Option SExpr
  artifact : Row

/-- ★ **The source's row in the artifact's definitions, beside the artifact's own row.** -/
def sourceRowOf (srcText artText unit : String) : Except String SourceRow := do
  let f ← FormalRV.QParamPPM.Parser.parseFile artText
  let [(_, artLines)] := f.specs.filter (·.1 == unit)
    | throw s!"expected exactly one `spec {unit}:` block in the artifact"
  let pc ← SpecParse.pctxOf f
  let some art ← artRow pc unit artLines
    | throw s!"the artifact's `spec {unit}:` block has no clause"
  let sl ← sourceLines srcText unit
  let f' := { f with specs := f.specs.map (fun s ↦ if s.1 == unit then (s.1, sl) else s) }
  let (b, de, checks, probability) ← SpecParse.checkedBlockWithOutcomeOf f' unit
  return ⟨b, de, checks, probability, art⟩

def sourceRowOfFiles (artPath srcPath unit : String) : IO SourceRow := do
  let artText ← FormalRV.ProgramSource.readText artPath
  let srcText ← FormalRV.QParamSpec.Core.SourceLoad.loadProg srcPath
  match sourceRowOf srcText artText unit with
  | .error e => throw <| IO.userError s!"{artPath} / {srcPath}: spec {unit}: {e}"
  | .ok r => return r

/-- `qppm_source_row_def x from "A.qppm" source_prog "A.prog" for "u"` declares `x : SpecBlock`,
`x_defs`, `x_checks`, `x_outcomeError` (the source's exact row in the artifact's definitions) and
`x_artifact : SpecText.Row` (the artifact's printed row, bound and relaxed outcomes). -/
syntax (name := qppmSourceRowDef)
  "qppm_source_row_def " ident " from " str " source_prog " str " for " str : command

open Lean.Elab.Command in
@[command_elab qppmSourceRowDef]
def elabQppmSourceRowDef : CommandElab := fun stx => do
  match stx with
  | `(qppm_source_row_def $nm:ident from $art:str source_prog $src:str for $u:str) => do
      let r ← liftM (m := IO) (sourceRowOfFiles art.getString src.getString u.getString)
      liftTermElabM do
        let name := (← getCurrNamespace) ++ nm.getId
        let add (n : Name) (type value : Expr) : TermElabM Unit :=
          Lean.addAndCompile (.defnDecl {
            name := n, levelParams := [], type, value, hints := .abbrev, safety := .safe })
        add name (mkConst ``SpecBlock) (toExpr r.block)
        add (name.appendAfter "_defs") (mkConst ``DefEnv) (toExpr r.defs)
        add (name.appendAfter "_checks")
          (mkApp (mkConst ``List [0]) (mkConst ``CompilationChecks.Check)) (toExpr r.checks)
        add (name.appendAfter "_outcomeError")
          (mkApp (mkConst ``Option [0]) (mkConst ``SExpr)) (toExpr r.probability)
        add (name.appendAfter "_artifact") (mkConst ``Row) (toExpr r.artifact)
  | _ => throwUnsupportedSyntax

namespace Test

private def art : String :=
  "params  n\n\nprogram[q: n, c: 0]:\n  frame X q[0]\n\nspec program:\n  ∀ v < 2 .\n" ++
  "  requires   0 < n  ∧  n ≤ dim\n  assumes    {{ |v⟩_q[0] }}\n" ++
  "  ensures {{ |1 ⊕ v⟩_q[0] }}  within ||Tr_anc(.)||_1 <= 2 * (pL * N_L + pT * N_T + pI * N_I)\n" ++
  "  outcomes   Pr[ c[0] = 0 ]  ≥  1/2 - (pL * N_L + pT * N_T + pI * N_I)\n" ++
  "  resource   { meas: 0, frame: 1, magicT: 0, synthEps: 0, bound: exact }\n"

private def src : String :=
  "program P[q: n](n):\n  X(0)\n\nspec program:\n  ∀ v < 2 .\n    requires   0 < n  ∧  n ≤ dim\n" ++
  "    assumes    {{ |v⟩_q[0] }}\n    ensures    {{ |1 ⊕ v⟩_q[0] }}\n" ++
  "    outcomes   Pr[ c[0] = 0 ] ≥ 1/2\n    resource   { toffoli: 0, t: 0, clifford: 1, rot: 0,\n" ++
  "                 meas: 0, depth: 1, width: 1, ops: 1, qubits: 1 }\n"

-- The exact row is read from the source: no bound, the unrelaxed outcome, no resource column.
#guard match sourceRowOf src art "program" with
  | .ok r => r.block.ensures.isSome && (r.block.ensures.bind (·.err)).isNone &&
      r.block.resource.isEmpty && r.artifact.bound.isSome &&
      toExpr r.block.outcomes != toExpr r.artifact.outcomes
  | .error _ => false
-- The artifact's row is the transport of it (relaxed by the program's logical-error term).
#guard match sourceRowOf src art "program" with
  | .ok r => (match transportRow (Row.ofBlock r.block none) "program" none (some programLterm) with
      | some t => toExpr t == toExpr r.artifact
      | none => false)
  | .error _ => false
-- A unit the source does not specify is refused, and a source row that already has a bound.
#guard !(sourceRowOf src art "g").isOk
#guard !(sourceRowOf (src.replace "{{ |1 ⊕ v⟩_q[0] }}\n" "{{ |1 ⊕ v⟩_q[0] }}  within ||.|| <= e\n")
  art "program").isOk

end Test

end FormalRV.QParamSpecPPM.SourceRowSurface
