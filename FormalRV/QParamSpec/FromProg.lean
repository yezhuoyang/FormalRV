import FormalRV.QParamSpec.Parser
import FormalRV.QParamSpec.Core.SourceLoad
import Lean
import FormalRV.Core.Symbolic.ToExpr

/-!
# Commands that define Lean constants as the parse of `.prog` files

This module defines the commands `prog_def`, `prog_env` and `spec_def` (`elabProgDef`,
`elabProgEnv`, `elabSpecDef`). Each reads a `.prog` file at elaboration time, parses and checks it
with `Exercise.Parser.parseChecked`, so that a declaration error fails the build, reflects the
result back into a Lean term (`circToExpr`, `gadgetDefToExpr`, `spropToExpr`) and declares the
constant to be that term. The constant is the parse of the file, so there is no second copy to
drift.

The term `gadget_body% G "g" [a₁, …, aₙ]` is the parsed body of the gadget `g` of such an
environment `G` at the arguments `aᵢ`, so a proof can name the body without printing it.
-/

namespace FormalRV.QParamSpec.FromProg

open Lean Lean.Elab
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.Core (CmpOp SProp SpecDecl)

/-! ## §1. Reflection — the parsed AST, back into a Lean term.

These four instances are the trusted core.  Each is one line per constructor, matching
`GateLang.lean`'s inductives exactly; a constructor added there without a line here is a
compile error at the `match`, not a silent omission. -/

-- `GExpr` is the one carrier; its `ToExpr` is derived once in `Core/Symbolic/ToExpr.lean`.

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
  | .cifPar v n c q b =>
      mkApp5 (mkConst ``Circ.cifPar) (toExpr v) (toExpr n) (toExpr c) (toExpr q) (circToExpr b)

instance : ToExpr Circ where
  toExpr := circToExpr
  toTypeExpr := mkConst ``Circ

/-- A gadget definition, reflected.  `doc` is reflected as `""`: the surface syntax carries no
    docstring, so a `.qprog` can never supply one and inventing it here would be a fiction.  That
    is why the agreement theorems in `FormalRV/QParamSpec/ProgramsQ.lean` compare
    `name`/`params`/`body` and not the whole structure. -/
private def gadgetDefToExpr (d : GadgetDef) : Expr :=
  mkApp4 (mkConst ``GadgetDef.mk) (toExpr d.name) (toExpr d.params) (toExpr d.body) (toExpr "")

instance : ToExpr GadgetDef where
  toExpr := gadgetDefToExpr
  toTypeExpr := mkConst ``GadgetDef

/-! ### The spec side — same discipline, one line per constructor.

`GExpr` is reused as the arithmetic leaf, so `SProp.cmp` goes through the `ToExpr GExpr` instance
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

/-! ## §2. The commands -/

open Lean.Elab.Command in
/-- `prog_def name from "FormalRV/Examples/DJ/DJLegacy.prog"` — declare `name : Circ` as the parse
of that file.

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
            -- `addAndCompile`, not `addDecl`: `addDecl` installs the definition for the kernel
            --   only, with no compiler (LCNF) code.  Downstream `#eval`/`#guard` on these programs
            --   then fail with "Failed to find LCNF signature", and every consumer gets dragged
            --   into `noncomputable`.
            Lean.addAndCompile (.defnDecl {
              name        := (← getCurrNamespace) ++ nm.getId
              levelParams := []
              type        := mkConst ``Circ
              value       := val
              hints       := .abbrev
              safety      := .safe })
  | _ => throwUnsupportedSyntax

/-- `prog_env name from "FormalRV/Examples/DJ/DJLegacy.prog"` — declare `name : GadgetEnv` as the
    gadget blocks of that file.

    Why this exists.  `prog_def` takes only the `program:` section and discards the file's
    `gadget` blocks, so on its own it leaves the gadget definitions sourced from Lean.  That gap is
    real and was caught by a negative control: editing `djOracle`'s body inside `DJ.qprog` did not
    move `qprog_def`'s output at all.  With both commands the whole file is the source. -/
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
            -- `addAndCompile`, not `addDecl`: `addDecl` installs the definition for the kernel
            --   only, with no compiler (LCNF) code.  Downstream `#eval`/`#guard` on these programs
            --   then fail with "Failed to find LCNF signature", and every consumer gets dragged
            --   into `noncomputable`.
            Lean.addAndCompile (.defnDecl {
              name        := (← getCurrNamespace) ++ nm.getId
              levelParams := []
              -- `List` is universe-polymorphic: `mkConst ``List` with no level is a kernel
              --   error ("incorrect number of universe levels"), not an elaboration one.
              type        := mkApp (mkConst ``List [Level.zero]) (mkConst ``GadgetDef)
              value       := val
              hints       := .abbrev
              safety      := .safe })
  | _ => throwUnsupportedSyntax

/-- `spec_def dj_requires from "FormalRV/Examples/DJ/DJLegacy.prog" for "program"` — declare
    `dj_requires : SProp` as the parse of that file's `spec program:` block's `requires` line.

    Exactly the same mechanism as `prog_def`, on the same file, through the same
    `parseChecked` — so a spec and the circuit it is about cannot come from two different texts.
    The declared constant is data (`SProp`), never a `Prop`: the `Prop` appears only when a
    consumer applies the one interpreter, `FormalRV.QParamSpec.Core.SProp.holds`.

    The unit must exist in the file.  `parseChecked` already refuses a `spec` block naming a unit
    the file does not declare (`Err.specUnknownUnit`); this command additionally refuses a
    `spec_def` naming a unit the file has no `spec` block for — so neither half can drift into
    silence.

    The separator is `for`, not `unit`, and that is not a style choice.  A `syntax` atom is
    added to the global token table, so spelling it `" unit "` would reserve `unit` as a keyword in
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
                -- `addAndCompile`, not `addDecl` — see `elabProgDef` above.
                Lean.addAndCompile (.defnDecl {
                  name        := (← getCurrNamespace) ++ nm.getId
                  levelParams := []
                  type        := mkConst ``SProp
                  value       := val
                  hints       := .abbrev
                  safety      := .safe })
  | _ => throwUnsupportedSyntax

/-! ## §3. The body of a gadget as a term -/

/-- The string of a string literal. -/
private def strLit? : Expr → Option String
  | .lit (.strVal s) => some s
  | _ => none

/-- `Circ.substE` on the reflected term, with Lean terms for the parameters: put `σ s` for every
variable `s`, except where a loop binds `s` again. The identity placement is written
`MapExpr.idM`. -/
private partial def instantiateParams (σ : List (String × Expr)) (e : Expr) : Expr :=
  match e.getAppFn, e.getAppArgs with
  | .const ``FormalRV.Symbolic.NExpr.var _, #[s] =>
      ((strLit? s).bind fun s ↦ σ.lookup s).getD e
  | .const ``MapExpr.gen _, _ =>
      if e == toExpr MapExpr.idM then mkConst ``MapExpr.idM else descend σ e
  -- The arguments after the bounds are in the scope of the loop variable.
  | .const ``Circ.forRange _, #[v, _, _, _] | .const ``Circ.forRangeH _, #[v, _, _, _] =>
      loop v 3 e
  | .const ``Circ.forRangeDown _, #[v, _, _] | .const ``Circ.cifPar _, #[v, _, _, _, _] =>
      loop v 2 e
  | _, _ => descend σ e
where
  descend (σ : List (String × Expr)) (e : Expr) : Expr :=
    mkAppN e.getAppFn (e.getAppArgs.map (instantiateParams σ))
  loop (v : Expr) (scope : Nat) (e : Expr) : Expr :=
    let inner := σ.filter fun p ↦ some p.1 != strLit? v
    mkAppN e.getAppFn (e.getAppArgs.mapIdx fun k a ↦
      instantiateParams (if k < scope then σ else inner) a)

/-- The definition of the gadget `g` in the reflected environment `env`. -/
private partial def findGadget? (g : String) (env : Expr) : Option (List String × Expr) :=
  match env.getAppFn, env.getAppArgs with
  | .const ``List.cons _, #[_, d, rest] =>
      match d.getAppArgs with
      | #[name, params, body, _] =>
          if strLit? name == some g then some (strings params, body) else findGadget? g rest
      | _ => none
  | _, _ => none
where
  strings (l : Expr) : List String := match l.getAppArgs with
    | #[_, s, rest] => (strLit? s).toList ++ strings rest
    | _ => []

/-- `gadget_body% G "g" [a₁, …, aₙ]` is the parsed body of the gadget `g(p₁, …, pₙ)` of `G`, a
constant that `prog_env` declares, with `aᵢ` in place of `pᵢ`. It is a term selected from the value
of `G`; that it is the body is a statement to prove, by `rfl`. -/
syntax (name := gadgetBody) "gadget_body% " ident str " [" term,* "]" : term

open Lean.Elab.Term in
@[term_elab gadgetBody]
def elabGadgetBody : TermElab := fun stx _ => do
  match stx with
  | `(gadget_body% $G:ident $g:str [$args,*]) => do
      let some value := (← getConstInfo (← realizeGlobalConstNoOverloadWithInfo G)).value?
        | throwErrorAt G "gadget_body%: `{G}` has no value"
      let some (params, body) := findGadget? g.getString value
        | throwErrorAt g "gadget_body%: `{G}` has no gadget {g}"
      unless params.length == args.getElems.size do
        throwError "gadget_body%: {g} has the parameters {params}"
      let args ← args.getElems.mapM (elabTermEnsuringType · (mkConst ``GExpr))
      return instantiateParams (params.zip args.toList) body
  | _ => throwUnsupportedSyntax

end FormalRV.QParamSpec.FromProg
