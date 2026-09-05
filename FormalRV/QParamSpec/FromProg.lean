/-
  FormalRV.QParamSpec.FromProg — ★★★★★ **THE `.prog` FILE IS THE SOURCE, AND THE LEAN TERM IS ITS PARSE.**

  `prog_def dj from "FormalRV/Examples/DJ/DJ.prog"` is a COMMAND that, at elaboration time:
    1. reads the file,
    2. runs `Exercise.Parser.parseChecked` on it — parse AND the declaration checks of
       `Parser` §7, so a `q:` / `c:` / call-name violation is a RED BUILD, not a report,
    3. REFLECTS the resulting `Circ` back into a Lean term (`ToExpr`, below), and
    4. DECLARES `name : Circ` to be exactly that term.

  ⇒ `name` is not *compared to* the parse of the file — it **IS** the parse of the file.  There is
  no second copy that could drift, and every theorem about `name` is a theorem about what the
  `.prog` says.

  ⚠ WHY NOT A `rfl` THEOREM OVER THE PARSER?  MEASURED, so it is not re-attempted blind.  Making
  `Programs.dj = parseFile (include_str …)` a `rfl` theorem needs the KERNEL to run the parser.
  `String.splitOn` does not reduce (the UTF-8 positional API); a `List Char` rewrite WOULD reduce,
  but `src.toList.length = 592` on DJ alone already needs `maxRecDepth 4000000` and ~87 s, and
  `Shor.prog` is 6× larger.  Reflection at elaboration time is the right mechanism: the compiler
  runs the parser once, and the KERNEL only ever sees the finished `Circ`.

  ⚠ TRUST BOUNDARY, STATED PLAINLY.  What is trusted is `Exercise.Parser` and the `ToExpr`
  instances below.

-/
import FormalRV.QParamSpec.Parser
import FormalRV.QParamSpec.Core.SourceLoad
import Lean

namespace FormalRV.QParamSpec.FromProg

open Lean Lean.Elab
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.Core (CmpOp SProp SpecDecl)

/-! ## §1. REFLECTION — the parsed AST, back into a Lean term.

⚠ These four instances are the trusted core.  Each is one line per constructor, matching
`GateLang.lean`'s inductives exactly; a constructor added there without a line here is a
COMPILE ERROR at the `match`, not a silent omission. -/

private def gexprToExpr : GExpr → Expr
  | .var s   => mkApp (mkConst ``GExpr.var) (toExpr s)
  | .lit n   => mkApp (mkConst ``GExpr.lit) (toExpr n)
  | .add a b => mkApp2 (mkConst ``GExpr.add) (gexprToExpr a) (gexprToExpr b)
  | .sub a b => mkApp2 (mkConst ``GExpr.sub) (gexprToExpr a) (gexprToExpr b)
  | .mul a b => mkApp2 (mkConst ``GExpr.mul) (gexprToExpr a) (gexprToExpr b)
  | .div a b => mkApp2 (mkConst ``GExpr.div) (gexprToExpr a) (gexprToExpr b)
  | .pow a b => mkApp2 (mkConst ``GExpr.pow) (gexprToExpr a) (gexprToExpr b)
  | .mod a b => mkApp2 (mkConst ``GExpr.mod) (gexprToExpr a) (gexprToExpr b)
  | .idx n i => mkApp2 (mkConst ``GExpr.idx) (toExpr n) (gexprToExpr i)
  | .ifLt x y a b =>
      mkApp4 (mkConst ``GExpr.ifLt) (gexprToExpr x) (gexprToExpr y) (gexprToExpr a) (gexprToExpr b)
  | .recBand lo hi st =>
      mkApp3 (mkConst ``GExpr.recBand) (gexprToExpr lo) (gexprToExpr hi) (gexprToExpr st)

instance : ToExpr GExpr where
  toExpr := gexprToExpr
  toTypeExpr := mkConst ``GExpr

private def gpredToExpr : GPred → Expr
  | .testBit c n => mkApp2 (mkConst ``GPred.testBit) (toExpr c) (toExpr n)
  | .isZero e    => mkApp (mkConst ``GPred.isZero) (toExpr e)
  | .nonzero e   => mkApp (mkConst ``GPred.nonzero) (toExpr e)

instance : ToExpr GPred where
  toExpr := gpredToExpr
  toTypeExpr := mkConst ``GPred

private def mapExprToExpr : MapExpr → Expr
  | .gen e    => mkApp (mkConst ``MapExpr.gen) (toExpr e)
  | .table es => mkApp (mkConst ``MapExpr.table) (toExpr es)

instance : ToExpr MapExpr where
  toExpr := mapExprToExpr
  toTypeExpr := mkConst ``MapExpr

private def circToExpr : Circ → Expr
  | .skip              => mkConst ``Circ.skip
  | .X q               => mkApp (mkConst ``Circ.X) (toExpr q)
  | .CX a b            => mkApp2 (mkConst ``Circ.CX) (toExpr a) (toExpr b)
  | .CCX a b c         => mkApp3 (mkConst ``Circ.CCX) (toExpr a) (toExpr b) (toExpr c)
  | .H q               => mkApp (mkConst ``Circ.H) (toExpr q)
  | .Rz q k            => mkApp2 (mkConst ``Circ.Rz) (toExpr q) (toExpr k)
  | .measure q c       => mkApp2 (mkConst ``Circ.measure) (toExpr q) (toExpr c)
  | .cif c b           => mkApp2 (mkConst ``Circ.cif) (toExpr c) (circToExpr b)
  | .prim n as         => mkApp2 (mkConst ``Circ.prim) (toExpr n) (toExpr as)
  | .call n as m       => mkApp3 (mkConst ``Circ.call) (toExpr n) (toExpr as) (toExpr m)
  | .ctrl c b          => mkApp2 (mkConst ``Circ.ctrl) (toExpr c) (circToExpr b)
  | .embed o b         => mkApp2 (mkConst ``Circ.embed) (toExpr o) (circToExpr b)
  | .ite p a b         => mkApp3 (mkConst ``Circ.ite) (toExpr p) (circToExpr a) (circToExpr b)
  | .seq a b           => mkApp2 (mkConst ``Circ.seq) (circToExpr a) (circToExpr b)
  | .forRange v lo hi b =>
      mkApp4 (mkConst ``Circ.forRange) (toExpr v) (toExpr lo) (toExpr hi) (circToExpr b)
  | .forRangeH v lo hi b =>
      mkApp4 (mkConst ``Circ.forRangeH) (toExpr v) (toExpr lo) (toExpr hi) (circToExpr b)
  | .forRangeDown v hi b =>
      mkApp3 (mkConst ``Circ.forRangeDown) (toExpr v) (toExpr hi) (circToExpr b)

instance : ToExpr Circ where
  toExpr := circToExpr
  toTypeExpr := mkConst ``Circ

/-- A gadget DEFINITION, reflected.  ⚠ `doc` is reflected as `""`: the surface syntax carries no
    docstring, so a `.qprog` can never supply one and inventing it here would be a fiction.  That
    is why the agreement theorems in `FormalRV/QParamSpec/ProgramsQ.lean` compare `name`/`params`/`body` and
    not the whole structure. -/
private def gadgetDefToExpr (d : GadgetDef) : Expr :=
  mkApp4 (mkConst ``GadgetDef.mk) (toExpr d.name) (toExpr d.params) (toExpr d.body) (toExpr "")

instance : ToExpr GadgetDef where
  toExpr := gadgetDefToExpr
  toTypeExpr := mkConst ``GadgetDef

/-! ### The SPEC side — same discipline, one line per constructor.

★ `GExpr` IS REUSED AS THE ARITHMETIC LEAF, so `SProp.cmp` goes through the `ToExpr GExpr` instance
above rather than through a second expression reflector.  That reuse is why adding the spec column
costs two instances and not five. -/

private def cmpOpToExpr : CmpOp → Expr
  | .eq => mkConst ``CmpOp.eq
  | .ne => mkConst ``CmpOp.ne
  | .lt => mkConst ``CmpOp.lt
  | .le => mkConst ``CmpOp.le
  | .gt => mkConst ``CmpOp.gt
  | .ge => mkConst ``CmpOp.ge

instance : ToExpr CmpOp where
  toExpr := cmpOpToExpr
  toTypeExpr := mkConst ``CmpOp

private def spropToExpr : SProp → Expr
  | .tt          => mkConst ``SProp.tt
  | .ff          => mkConst ``SProp.ff
  | .cmp op l r  => mkApp3 (mkConst ``SProp.cmp) (toExpr op) (toExpr l) (toExpr r)
  | .and l r     => mkApp2 (mkConst ``SProp.and) (spropToExpr l) (spropToExpr r)
  | .or  l r     => mkApp2 (mkConst ``SProp.or)  (spropToExpr l) (spropToExpr r)
  | .not p       => mkApp  (mkConst ``SProp.not) (spropToExpr p)
  | .imp l r     => mkApp2 (mkConst ``SProp.imp) (spropToExpr l) (spropToExpr r)
  | .iff l r     => mkApp2 (mkConst ``SProp.iff) (spropToExpr l) (spropToExpr r)
  | .allLt v b p => mkApp3 (mkConst ``SProp.allLt) (toExpr v) (toExpr b) (spropToExpr p)
  | .exLt  v b p => mkApp3 (mkConst ``SProp.exLt)  (toExpr v) (toExpr b) (spropToExpr p)

instance : ToExpr SProp where
  toExpr := spropToExpr
  toTypeExpr := mkConst ``SProp

/-! ## §2. THE COMMANDS -/

open Lean.Elab.Command in
/-- `prog_def name from "FormalRV/Examples/DJ/DJ.prog"` — declare `name : Circ` AS THE PARSE of that file.

    A parse error, a failed declaration check, or a missing file, is an elaboration error. -/
syntax (name := progDef) "prog_def " ident " from " str : command

open Lean.Elab.Command in
@[command_elab progDef]
def elabProgDef : CommandElab := fun stx => do
  match stx with
  | `(prog_def $nm:ident from $path:str) => do
      let p := path.getString
      let src ← liftM (m := IO) (FormalRV.QParamSpec.Core.SourceLoad.loadProg p)
      match Exercise.Parser.parseChecked src with
      | .error e => throwError s!"prog_def: {p} REFUSED — {e}"
      | .ok f =>
          let val := toExpr f.prog
          liftTermElabM do
            -- ⚠ `addAndCompile`, NOT `addDecl`: `addDecl` installs the definition for the KERNEL
            --   only, with no compiler (LCNF) code.  Downstream `#eval`/`#guard` on these programs
            --   then fail with "Failed to find LCNF signature", and every consumer gets dragged
            --   into `noncomputable`.  `FormalRV/QParamSpec/Core/WireCensus.lean` is where that surfaced.
            Lean.addAndCompile (.defnDecl {
              name        := (← getCurrNamespace) ++ nm.getId
              levelParams := []
              type        := mkConst ``Circ
              value       := val
              hints       := .abbrev
              safety      := .safe })
  | _ => throwUnsupportedSyntax

/-- `prog_env name from "FormalRV/Examples/DJ/DJ.prog"` — declare `name : GadgetEnv` as the GADGET BLOCKS of
    that file.

    ★ WHY THIS EXISTS.  `prog_def` takes only the `program:` section and DISCARDS the file's
    `gadget` blocks, so on its own it leaves the gadget definitions sourced from Lean.  That gap is
    real and was caught by a negative control: editing `djOracle`'s body inside `DJ.qprog` did NOT
    move `qprog_def`'s output at all.  With both commands the WHOLE file is the source. -/
syntax (name := progEnv) "prog_env " ident " from " str : command

open Lean.Elab.Command in
@[command_elab progEnv]
def elabProgEnv : CommandElab := fun stx => do
  match stx with
  | `(prog_env $nm:ident from $path:str) => do
      let p := path.getString
      let src ← liftM (m := IO) (FormalRV.QParamSpec.Core.SourceLoad.loadProg p)
      match Exercise.Parser.parseChecked src with
      | .error e => throwError s!"prog_env: {p} REFUSED — {e}"
      | .ok f =>
          let val := toExpr f.env
          liftTermElabM do
            -- ⚠ `addAndCompile`, NOT `addDecl`: `addDecl` installs the definition for the KERNEL
            --   only, with no compiler (LCNF) code.  Downstream `#eval`/`#guard` on these programs
            --   then fail with "Failed to find LCNF signature", and every consumer gets dragged
            --   into `noncomputable`.  `FormalRV/QParamSpec/Core/WireCensus.lean` is where that surfaced.
            Lean.addAndCompile (.defnDecl {
              name        := (← getCurrNamespace) ++ nm.getId
              levelParams := []
              -- ⚠ `List` is universe-polymorphic: `mkConst ``List` with no level is a KERNEL
              --   error ("incorrect number of universe levels"), not an elaboration one.
              type        := mkApp (mkConst ``List [levelZero]) (mkConst ``GadgetDef)
              value       := val
              hints       := .abbrev
              safety      := .safe })
  | _ => throwUnsupportedSyntax

/-- `spec_def dj_requires from "FormalRV/Examples/DJ/DJ.prog" for "program"` — declare `dj_requires : SProp`
    AS THE PARSE of that file's `spec program:` block's `requires` line.

    ★ EXACTLY THE SAME MECHANISM AS `prog_def`, on the same file, through the same
    `parseChecked` — so a spec and the circuit it is about cannot come from two different texts.
    The declared constant is DATA (`SProp`), never a `Prop`: the `Prop` appears only when a
    consumer applies the one interpreter, `FormalRV.QParamSpec.Core.SProp.holds`.

    ⚠ THE UNIT MUST EXIST IN THE FILE.  `parseChecked` already refuses a `spec` block naming a unit
    the file does not declare (`Err.specUnknownUnit`); this command additionally refuses a
    `spec_def` naming a unit the file has no `spec` block FOR — so neither half can drift into
    silence.

    ⚠ THE SEPARATOR IS `for`, NOT `unit`, AND THAT IS NOT A STYLE CHOICE.  A `syntax` atom is
    added to the GLOBAL token table, so spelling it `" unit "` would reserve `unit` as a keyword in
    every module downstream of this one — this file's own `let unit := …` stopped parsing, which is
    how it was found.  `for` is already a Lean token, so referencing it costs nothing. -/
syntax (name := specDef) "spec_def " ident " from " str " for " str : command

open Lean.Elab.Command in
@[command_elab specDef]
def elabSpecDef : CommandElab := fun stx => do
  match stx with
  | `(spec_def $nm:ident from $path:str for $u:str) => do
      let p := path.getString
      let unitName := u.getString
      let src ← liftM (m := IO) (FormalRV.QParamSpec.Core.SourceLoad.loadProg p)
      match Exercise.Parser.parseChecked src with
      | .error e => throwError s!"spec_def: {p} REFUSED — {e}"
      | .ok f =>
          match f.specs.find? (fun s => s.unit == unitName) with
          | none =>
              throwError s!"spec_def: {p} has no `spec {unitName}:` block \
                            (it declares specs for: {f.specs.map (fun s => s.unit)})"
          | some s =>
              let val := toExpr s.requires
              liftTermElabM do
                -- ⚠ `addAndCompile`, NOT `addDecl` — see `elabProgDef` above.
                Lean.addAndCompile (.defnDecl {
                  name        := (← getCurrNamespace) ++ nm.getId
                  levelParams := []
                  type        := mkConst ``SProp
                  value       := val
                  hints       := .abbrev
                  safety      := .safe })
  | _ => throwUnsupportedSyntax

end FormalRV.QParamSpec.FromProg
