/-
  Exercise.FromQProg — ★★★★★ **THE `.qprog` FILE IS THE SOURCE, AND THE LEAN TERM IS ITS PARSE.**

  The owner's rule: the five parametric programs are FIXED in `Exercise/programs/*.qprog`, and Lean
  may only PARSE them.  This module is what makes that literally true instead of aspirational.

  ══════════════════════════════════════════════════════════════════════════════════════════════
  WHAT WAS WRONG BEFORE
  ══════════════════════════════════════════════════════════════════════════════════════════════
  The dependency ran BACKWARDS.  `Exercise/Emit.lean`'s own header says it "regenerate[s] the
  `.qprog` files FROM the canonical Lean terms" and calls them "a review surface".  So the Lean
  term was the source of truth and the `.qprog` was an artefact of it; `Exercise/ParserCheck.lean`
  then COMPARED the two.  A comparison keeps two copies in step — it does not make one of them the
  source.

  ══════════════════════════════════════════════════════════════════════════════════════════════
  WHAT THIS DOES — `qprog_def`
  ══════════════════════════════════════════════════════════════════════════════════════════════
  `qprog_def name from "programs/DJ.qprog"` is a COMMAND that, at elaboration time:
    1. reads the file (`IO.FS.readFile`, at the module's own elaboration),
    2. runs `Exercise.Parser.parseFile` on it,
    3. REFLECTS the resulting `Circ` back into a Lean term (`ToExpr`, below), and
    4. DECLARES `name : Circ` to be exactly that term.
  A parse error is an ELABORATION ERROR, so a malformed `.qprog` is a red build.

  ⇒ `name` is not *compared to* the parse of the file — it **IS** the parse of the file.  There is
  no second copy that could drift, and every theorem about `name` is a theorem about what the
  `.qprog` says.  That is the strongest form the toolchain permits, and it is stronger than the
  gate it replaces.

  ══════════════════════════════════════════════════════════════════════════════════════════════
  ⚠ WHY NOT A `rfl` THEOREM OVER THE PARSER?  MEASURED, SO IT IS NOT RE-ATTEMPTED BLIND
  ══════════════════════════════════════════════════════════════════════════════════════════════
  Making `Exercise.Programs.dj = parseFile (include_str …)` a `rfl` theorem would need the KERNEL
  to run the parser.  It very nearly works and is still not viable:
    * `String.splitOn` does NOT reduce (`"a,b".splitOn "," = ["a","b"]` fails `rfl`) — that is the
      UTF-8 positional API.  ⚠ An earlier note concluded from this that "Lean's String API does not
      reduce", and that conclusion was TOO STRONG;
    * `"abc".toList = ['a','b','c']` DOES reduce, and so does a structural `List Char` function —
      so a parser rewritten over `List Char` WOULD be kernel-reducible in principle;
    * but the COST is prohibitive: `src.toList.length = 592` on `DJ.qprog` alone needs
      `maxRecDepth 4000000`, `maxHeartbeats 0`, and **~87 s**.  `Shor.qprog` is 6× larger, and that
      is before parsing anything.
  ⇒ Reflection at elaboration time (this module) is the right mechanism: the compiler runs the
  parser once, fast, and the KERNEL only ever sees the finished `Circ` term.

  ⚠ TRUST BOUNDARY, STATED PLAINLY.  What is trusted is `Exercise.Parser` and the `ToExpr`
  instances below — the same code the old `#eval` gate trusted.  The difference is the DIRECTION:
  a gate lets both sides exist and checks them; this makes one side the definition.
-/
import Exercise.Parser
import Lean

namespace Exercise.FromQProg

open Lean Lean.Elab
open FormalRV.Shor.Program.GateLang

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
  | .inv b             => mkApp (mkConst ``Circ.inv) (circToExpr b)

instance : ToExpr Circ where
  toExpr := circToExpr
  toTypeExpr := mkConst ``Circ

/-- A gadget DEFINITION, reflected.  ⚠ `doc` is reflected as `""`: the surface syntax carries no
    docstring, so a `.qprog` can never supply one and inventing it here would be a fiction.  That
    is why the agreement theorems in `Exercise/ProgramsQ.lean` compare `name`/`params`/`body` and
    not the whole structure. -/
private def gadgetDefToExpr (d : GadgetDef) : Expr :=
  mkApp4 (mkConst ``GadgetDef.mk) (toExpr d.name) (toExpr d.params) (toExpr d.body) (toExpr "")

instance : ToExpr GadgetDef where
  toExpr := gadgetDefToExpr
  toTypeExpr := mkConst ``GadgetDef

/-! ## §2. THE COMMANDS -/

open Lean.Elab.Command in
/-- `qprog_def name from "programs/DJ.qprog"` — declare `name : Circ` AS THE PARSE of that file.

    A parse error, or a missing file, is an elaboration error. -/
syntax (name := qprogDef) "qprog_def " ident " from " str : command

open Lean.Elab.Command in
@[command_elab qprogDef]
def elabQProgDef : CommandElab := fun stx => do
  match stx with
  | `(qprog_def $nm:ident from $path:str) => do
      let p := path.getString
      let src ← liftM (m := IO) (IO.FS.readFile ("Exercise/" ++ p))
      match Exercise.Parser.parseFile src with
      | .error e => throwError s!"qprog_def: {p} FAILED TO PARSE — {e}"
      | .ok (_, _, c) =>
          let val := toExpr c
          liftTermElabM do
            -- ⚠ `addAndCompile`, NOT `addDecl`: `addDecl` installs the definition for the KERNEL
            --   only, with no compiler (LCNF) code.  Downstream `#eval`/`#guard` on these programs
            --   then fail with "Failed to find LCNF signature", and every consumer gets dragged
            --   into `noncomputable`.  `Exercise/Core/WireCensus.lean` is where that surfaced.
            Lean.addAndCompile (.defnDecl {
              name        := (← getCurrNamespace) ++ nm.getId
              levelParams := []
              type        := mkConst ``Circ
              value       := val
              hints       := .abbrev
              safety      := .safe })
  | _ => throwUnsupportedSyntax

/-- `qprog_env name from "programs/DJ.qprog"` — declare `name : GadgetEnv` as the GADGET BLOCKS of
    that file.

    ★ WHY THIS EXISTS.  `qprog_def` takes only the `program` section and DISCARDS the file's
    `gadget` blocks, so on its own it leaves the gadget definitions sourced from Lean.  That gap is
    real and was caught by a negative control: editing `djOracle`'s body inside `DJ.qprog` did NOT
    move `qprog_def`'s output at all.  With both commands the WHOLE file is the source. -/
syntax (name := qprogEnv) "qprog_env " ident " from " str : command

open Lean.Elab.Command in
@[command_elab qprogEnv]
def elabQProgEnv : CommandElab := fun stx => do
  match stx with
  | `(qprog_env $nm:ident from $path:str) => do
      let p := path.getString
      let src ← liftM (m := IO) (IO.FS.readFile ("Exercise/" ++ p))
      match Exercise.Parser.parseFile src with
      | .error e => throwError s!"qprog_env: {p} FAILED TO PARSE — {e}"
      | .ok (_, env, _) =>
          let val := toExpr env
          liftTermElabM do
            -- ⚠ `addAndCompile`, NOT `addDecl`: `addDecl` installs the definition for the KERNEL
            --   only, with no compiler (LCNF) code.  Downstream `#eval`/`#guard` on these programs
            --   then fail with "Failed to find LCNF signature", and every consumer gets dragged
            --   into `noncomputable`.  `Exercise/Core/WireCensus.lean` is where that surfaced.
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

end Exercise.FromQProg
