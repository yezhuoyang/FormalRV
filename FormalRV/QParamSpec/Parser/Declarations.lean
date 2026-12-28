-- The namespace `QParamSpec.ProgParser` below differs from the file path; filename/namespace
-- divergence is this repo's convention.
import FormalRV.QParamSpec.Core.Normalise
import FormalRV.QParamSpec.Core.SpecAst
-- The reader of `assumes` and `ensures`, the state language of `GRAMMAR.md` §6, is
-- `QParamParser.parseAssertion`.
import FormalRV.QParamSpec.QParam.QParamParser

/-!
# String helpers and the declarations of a `.prog` file

The string helpers that reconvert `String.Slice` results (`drp`, `drpR`, `splitCommas`,
`stripComment`), the declarations a `.prog` file carries (`MapDef`, `GadgetDecl`, `ProgramDecl`,
`ProgFile`), and the refusal type `Err` with its one spelling `Err.pretty`.
-/

namespace FormalRV.QParamSpec.ProgParser

open FormalRV.QParam.GateLang
open FormalRV.QParamSpec.Core (normE)
open FormalRV.QParamSpec.Core (CmpOp SProp SpecDecl DefBody DefineDecl dimVar)

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! ## §0 String helpers

In this Lean (4.29.1) `String.drop`/`dropEnd` return a `String.Slice`, so chained `String` calls
do not type-check. These wrappers reconvert once, keeping the grammar below readable. -/

def drp (s : String) (n : Nat) : String := (s.drop n).toString
def drpR (s : String) (n : Nat) : String := (s.dropEnd n).toString

-- Splits at bracket depth zero.  A flat `splitOn ","` tore nested calls in half:
-- `GRAMMAR.md` writes `[q: max(ctrl+1, posBase+posStride*W), …]`, which became
-- `["q: max(ctrl+1", "posBase+posStride*W)"]` — the source of every `unparseable index
-- expression: max(ctl` and of `Shor.prog`'s `empty index expression`.
def splitCommas (s : String) : List String := Id.run do
  let mut out : List String := []
  let mut cur : String := ""
  let mut depth : Nat := 0
  for ch in s.toList do
    if ch == '(' || ch == '[' then depth := depth + 1; cur := cur.push ch
    else if ch == ')' || ch == ']' then depth := depth - 1; cur := cur.push ch
    else if ch == ',' && depth == 0 then out := out ++ [cur]; cur := ""
    else cur := cur.push ch
  out := out ++ [cur]
  return (out.map (·.trimAscii.copy)).filter (· ≠ "")

def stripComment (l : String) : String :=
  match (l.splitOn "#") with
  | []      => ""
  | h :: _  => h

/-- Indentation depth in units of two spaces. -/
def indentOf (l : String) : Nat :=
  (l.length - ((l.dropWhile (· == ' ')).toString).length) / 2

/-! ## §1 The declarations a `.prog` file carries -/

/-- A named wire map: `map shift(b)(i) = b + i`, or the table form `map pair(x, y) = [x, y]`.
    `params` are the map's parameters; `body` is a `MapExpr` over them and the reserved local
    index `#i` (`GateLang.idxVar`). -/
structure MapDef where
  name   : String
  params : List String
  body   : MapExpr
  deriving Repr, Inhabited, DecidableEq

/-- A gadget, with its declarations.  `width` is the `q:` field, `cwidth` the `c:` field.
    Neither reaches the emitted circuit — `GadgetDef` has no width fields and adding them is a
    frozen-tree change.  They are checker input, and §6 is what spends them. -/
structure GadgetDecl where
  name   : String
  params : List String
  width  : GExpr
  cwidth : GExpr := .lit 0
  body   : Circ
  deriving Repr

-- `Circ` has no `Inhabited` instance, so the two records below get theirs by hand.  `.skip` is
-- the right default and it is not a legal parse result: `parseFile` refuses an empty `program:`
-- and an empty gadget body, so a default value can never be mistaken for a parsed one.
instance : Inhabited GadgetDecl :=
  ⟨{ name := "", params := [], width := .lit 0, cwidth := .lit 0, body := .skip }⟩

/-- Erase the declarations: the `GadgetDef` that the rest of the project uses. The surface syntax
has no docstring, so `doc` is empty, and `FormalRV/QParamSpec/ProgramsQ.lean` compares only `name`,
`params` and `body`. -/
def GadgetDecl.toDef (d : GadgetDecl) : GadgetDef :=
  { name := d.name, params := d.params, body := d.body, doc := "" }

/-! ### The refusal type

`checkFile` (§7) throws these errors. The type is declared here because `ProgFile` and the spec-side
expression parser (§2) record refusals of this type. -/

/-- `checkFile` refuses with one of these. -/
inductive Err where
  | unknownGadget  (site : String) (callee : String)
  | gadgetArity    (site : String) (callee : String) (expected got : Nat)
  | tooManyRecords (gadget : String) (declared sites : Nat)
  | wireOutOfWidth (gadget : String) (wire width : GExpr) (wv wd : Nat)
  /-- A unit that measures but declares no classical width.  `c:` / `records` defaults to `0`,
      and a silent `0` on a body that measures is exactly the missing declaration this field
      exists to make impossible. -/
  | undeclaredRecords (gadget : String) (sites : Nat)
  /-- An `uncompute` whose callee is not reversible. `Circ.reverse` leaves an `Rz` unchanged, and
  `Rz q k` denotes `diag(1, e^{−iπ/2^k})`, whose conjugate no `Rz` expresses, so the reverse of a
  region that contains one is the wrong circuit. -/
  | irreversible (site : String) (callee : String)
  /-- A record slot written twice.  Records start at |0> and `Com` has no way to clear a
      wire, so `measure q -> c[k]` is `k := k XOR outcome`.  One write is therefore an assignment;
      a second write XORs the two outcomes together and destroys both.  There is no syntax for a
      reset, so this must be refused rather than diagnosed later. -/
  | slotWrittenTwice (gadget : String) (slot : GExpr)
  /-- A `when c[k]:` whose slot no `measure` ever wrote.  Records start at |0>, so this is a
      branch that can never be taken — a silently dead body, not a runtime possibility. -/
  | slotReadBeforeWrite (gadget : String) (slot : GExpr)
  /-- Slots out of time order.  Classical bits are handed out first-come-first-serve: the
      `k`-th measurement writes slot `k`.  A program that numbers them any other way is refused,
      so there is no layout to get wrong and no reuse to detect later. -/
  | slotOutOfOrder (gadget : String) (expected got : GExpr)
  /-- A slot outside the declared classical width.  `c: K` is the top of the range, exactly as
      `q: W` is for wires. -/
  | slotOutOfWidth (gadget : String) (slot width : GExpr) (sv wd : Nat)
  /-- The first slot a unit writes is not `c[0]`.  Slots are handed out first-come-first-serve
      from zero; `slotOutOfOrder` only asks that they are consecutive. -/
  | slotsDoNotStartAtZero (gadget : String) (first : GExpr)
  /-- A record origin at a foreign base.  Every slot a unit is responsible for -- written
      directly, or written by a callee at the base this unit hands it -- lives in one band: the
      program's starts at its declared `q:` width, a gadget's at its record-base parameter.  An
      origin based anywhere else moves the register in the middle of the unit. -/
  | recBaseNotOwn (gadget : String) (origin base : GExpr)
  /-- The first record write is not at the unit's own base.  `slotsDoNotStartAtZero` says
      this of slots a unit writes directly, and only when the offset is closed.  This says it of
      the first write the unit is responsible for -- direct or through a callee -- with every
      enclosing loop binder at its first-trip value, which is what makes it a claim about time. -/
  | recBaseDoesNotStartAtBase (gadget : String) (first base : GExpr)
  /-- Origins that disagree on their base variable: the unit has no single record base, so
      a caller has nothing to thread and the band is not one band. -/
  | recBaseAmbiguous (gadget : String)
  /-- A record origin under a loop that does not mention that loop's binder.

      `recWrites`' own docstring says a slot inside a loop "is one write, not one per trip", and
      `slotsInOrder`' says "trip `i` is the `i`-th measurement and writes slot `i`".  The second
      sentence is only true when the slot expression names `i`, which this clause checks:
      `for 0 <= i < n: measure i -> c[0]` passes the other clauses — one syntactic write site, one
      slot expression, starting at the base — while writing the same record bit `n` times.  Since
      a write is an XOR into a zero slot, `n` trips leave the outcome scrambled and any `when` on
      it reads a bit that is `0` whenever `n` is even.

      A delegated origin has the same defect: `for 0 <= k < m: g(cb)` hands every trip the same
      base. The clause also covers `forRangeDown`. -/
  | recOriginLoopInvariant (gadget binder : String) (origin : GExpr)
  /-- Two record origins that can both run and name the same slot.

      In `program: g(4) @ id(); g(4) @ id()` both instances open at record wire `4`; `recWrites`,
      `slotsInOrder`, `measSites` and `slotExprsB` all lack a `.call` arm, so only this clause sees
      it.  Origins in the two arms of a compile-time `.ite` are alternatives and are not compared
      (`sameBranch`).

      This is the collision half of the sibling-call hole, not the whole of it.  It fires on
      origins that are syntactically the same slot after `normE`; it says nothing about siblings
      that merely overlap or leave a gap (`g(cb)` then `g2(cb+500)`).  Partitioning needs a
      symbolic slot count per callee, and `c: K` is a base-relative top of range — `normE` has no
      ℕ-subtraction rules, and the partition identities the shipped programs satisfy
      (`cb+1+(n-2) = cb+n-1`) are false without an `n ≥ 2` side condition the header grammar cannot
      express. -/
  | recOriginsCollide (gadget : String) (slot : GExpr)
  /-- A `spec <unit>:` for a unit the file does not declare.  Without this the block is dead
      text: nothing would ever look it up, and a typo would be a spec attached to nothing. -/
  | specUnknownUnit (unit : String)
  /-- Two `spec` blocks for one unit.  `GRAMMAR.md` §4: unit names are unique within a file
      (`GE2021.prog` declared `spec program:` twice and a cross-reference could not resolve). -/
  | specDuplicateUnit (unit : String)
  /-- A free name in a `requires` — the vacuity this column is most exposed to.
      `GExpr.eval` returns `0` for an unbound name, so an unchecked typo is not an error but a
      silent `0`: `requires n + 1 ≤ dimm` becomes `n + 1 ≤ 0`, a precondition false at every
      parameter point, and every theorem under it is vacuously true.  Nothing in the tree checked
      this before — `ProgFile.params` was read by the printer and by nothing else. -/
  | specFreeName (unit name : String)
  /-- An array read in a `requires` **that names an array the file does not declare**.
      `SProp.holds` takes an `ArrEnv`, and `GExpr.eval`'s `.idx` arm returns `0` for an absent
      table — the same silent-`0` vacuity as `specFreeName`.
      A read of a declared array (`arrays T`) is admitted, since a consumer can supply it (e.g.
      `lookupAenv tbl = [("T", …)]`); a read of an undeclared name has no possible supplier — the
      `arrays` line is the only thing a consumer can key its `ArrEnv` to — and is refused. -/
  | specArrayRead (unit name : String)
  /-- `dim` declared as a parameter.  `GRAMMAR.md` §4: it is reserved and always in scope.
      `SProp.holds` binds it by consing at the front, so a `params dim` entry would be shadowed —
      i.e. silently ignored — which is why it is refused instead. -/
  | specDimDeclared
  /- ### The `define` clauses (`GRAMMAR.md` §5)

  The parser records these refusals in `ProgFile.defineErrs` and puts the placeholder `#define` in
  the place of the call. `checkFile` throws the first one recorded. A plain parse error would not
  say which clause failed.

  `parseFile` skips the bodies of `define`s, so a call to a declared `define` in a `requires` is
  accepted and keeps the placeholder, which `checkFile` allows. `QParamParser` reads the `define`s
  and resolves such calls. -/
  /-- Two `define`s with one name.  Expansion is by substitution, so two equations are two
      definitions and nothing chooses between them.  (`f(0,…)`/`f(k+1,…)` also lands here, and is
      diagnosed as `specDefineRecursive` first.) -/
  | specDefineDuplicate (name : String)
  /-- A recursive `define`. `GRAMMAR.md` §5 admits recursion on the first argument, `f(0, …)` and
  `f(k+1, …)`. Expansion by substitution does not terminate on it, so it is refused by name. -/
  | specDefineRecursive (name : String)
  /-- A formal that shadows something.  A `params`/`arrays` entry, the reserved `dim`, or
      another formal of the same `define`. Both readings are legal and denote different numbers
      (`GRAMMAR.md` §4 makes the same point about gadget formals). -/
  | specDefineShadowsParam (name formal : String)
  /-- A `define` body that reads something that is not its own formal — including a file-level
      `params` entry. A `define` is expanded at the call site, so a body naming a `param` would
      silently capture a value its caller never passed; and since `GExpr.eval` reads an unbound name
      as `0`, the clause would be false everywhere and every theorem under it vacuous.
      `specFreeName` is the same check on a `requires`. -/
  | specDefineFreeName (name free : String)
  /-- A call to a `define` nothing declares. -/
  | specDefineUnknown (unit callee : String)
  /-- A call at the wrong arity.  Silent otherwise: the missing formals would simply not be
      substituted, leaving the body's own formal names free — i.e. reading as `0`. -/
  | specDefineArity (unit callee : String) (expected got : Nat)
  /-- A `define` calling one declared further down.  `GRAMMAR.md` §5: a function calls only those
      defined above it. That ordering is the totality argument — with it, expansion is a terminating
      fold over a list; without it, mutual recursion is expressible. -/
  | specDefineForwardRef (name callee : String)
  /-- An arithmetic `define` used as a proposition, or a propositional one as a number.
      `wantProp` is what the position demanded.  Refused rather than coerced: `e ≠ 0` and `e = 1`
      are both plausible readings of a number-as-proposition and the grammar picks neither. -/
  | specDefineKind (unit callee : String) (wantProp : Bool)
  deriving Repr, DecidableEq

def Err.pretty : Err → String
  | .unknownGadget s c => s!"{s}: calls undefined gadget `{c}`"
  | .gadgetArity s c e g => s!"{s}: gadget `{c}` expects {e} argument(s), got {g}"
  | .tooManyRecords g d n =>
      s!"gadget `{g}`: declared `c: {d}` but the body has {n} measurement site(s)"
  | .undeclaredRecords g n =>
      s!"`{g}` has {n} measurement site(s) but declares no classical width — write `c: <expr>` \
         on the gadget, or `records <expr>` on the program"
  | .wireOutOfWidth g w wd wv dv =>
      s!"gadget `{g}`: wire {w.pretty} = {wv} is not below the declared width {wd.pretty} = {dv}"
  | .slotWrittenTwice g k =>
      s!"gadget `{g}`: classical slot c[{k.pretty}] is written twice — records start at 0 and a          write is an XOR, so the second outcome would cancel the first.  Use a distinct slot."
  | .slotReadBeforeWrite g k =>
      s!"gadget `{g}`: `when c[{k.pretty}]:` reads a slot no `measure` writes — records start at          0, so that branch can never be taken"
  | .slotOutOfWidth g k cw sv dv =>
      s!"gadget `{g}`: classical slot c[{k.pretty}] = {sv} is not below the declared width          `c: {cw.pretty}` = {dv}"
  | .recBaseNotOwn g o b =>
      s!"`{g}`: record origin c[{o.pretty}] is not in this unit's own record band, which \
         starts at `{b.pretty}` -- a callee's base is the caller's base plus an offset, never \
         a fresh variable"
  | .recBaseDoesNotStartAtBase g e b =>
      s!"`{g}`: the first record slot this unit is responsible for is c[{e.pretty}], not \
         c[{b.pretty}] -- slots are handed out FROM THE UNIT'S OWN BASE, in TIME order.  For \
         the PROGRAM that base is its declared `q:` width; for a GADGET, its record-base param"
  | .recBaseAmbiguous g =>
      s!"`{g}`: its record origins are based at different variables, so it has no record base"
  | .recOriginLoopInvariant g v o =>
      s!"`{g}`: the record origin c[{o.pretty}] sits inside the loop over `{v}` but does not \
         mention `{v}`, so every trip writes the SAME slot -- a record write is an XOR into a \
         slot that starts at 0, so the trips cancel.  Index the slot by the binder"
  | .recOriginsCollide g k =>
      s!"`{g}`: two record origins both open at c[{k.pretty}] -- they can both run and they \
         collide.  Slots are handed out first-come-first-serve; give the second one its own base"
  | .slotsDoNotStartAtZero g e =>
      s!"gadget `{g}`: the first classical slot written is c[{e.pretty}], not c[0] — slots are          handed out from ZERO, in time order"
  | .slotOutOfOrder g e g' =>
      s!"gadget `{g}`: classical slots must be consecutive in TIME ORDER — expected          c[{e.pretty}] as the next measurement, got c[{g'.pretty}]"
  | .irreversible s c =>
      s!"{s}: `uncompute {c}(…)` — `{c}` is not reversible (it, or something it calls, contains          an `Rz`, whose adjoint no `Rz` denotes)"
  | .specUnknownUnit u =>
      s!"`spec {u}:` — this file declares no unit called `{u}`.  A spec's unit is `program` or a \
         `gadget` name; a spec attached to nothing is dead text"
  | .specDuplicateUnit u =>
      s!"`spec {u}:` appears twice — unit names are unique within a file, so a second spec has no \
         way to be referred to"
  | .specFreeName u n =>
      s!"`spec {u}:` — `{n}` is not bound.  A `requires` may name a `params` entry, a gadget \
         formal of `{u}`, its own quantifier binders, or the reserved `dim`.  An unbound name is \
         NOT an error at evaluation time: it silently reads as 0, which makes the precondition \
         false everywhere and every theorem under it vacuous"
  | .specArrayRead u n =>
      s!"`spec {u}:` — array read `{n}[…]`, but this file's `arrays` line does not declare \
         `{n}`.  A consumer keys its `ArrEnv` to the DECLARED array names, so an undeclared one \
         has no supplier and `GExpr.eval`'s `.idx` arm would silently read it as 0"
  | .specDimDeclared =>
      s!"`dim` is RESERVED (the ambient device width, always in scope) and may not be a `params` \
         entry — a declared `dim` is shadowed by the reserved one and silently ignored"
  | .specDefineDuplicate n =>
      s!"`define {n}` is declared twice.  A `define` is expanded by SUBSTITUTION at each call \
         site, so two equations for one name are not a definition by cases — they are two \
         definitions, and nothing chooses between them.  ⚠ If this is `GRAMMAR.md` §5's \
         RECURSIVE shape (`{n}(0, …)` / `{n}(k+1, …)`), see `specDefineRecursive`: it is out of \
         scope and refused, not half-implemented"
  | .specDefineRecursive n =>
      s!"`define {n}` is RECURSIVE (a formal that is not a name — §5's `{n}(0, …)` / \
         `{n}(k+1, …)` shape — or a body that calls `{n}`).  ⚠ THIS IS A STATED LIMITATION, NOT A \
         TYPO: a non-recursive `define` is implemented by expanding its body at the call site, and \
         that expansion does not terminate on a recursive one.  Recursive `define` needs a \
         `Nat.rec` ARM IN THE PROPOSITION LAYER, which is a different change; it is refused here \
         rather than accepted and silently mis-expanded"
  | .specDefineShadowsParam n x =>
      s!"`define {n}`: the formal `{x}` shadows a file-level `params`/`arrays` entry, the \
         reserved `dim`, or another formal of `{n}`.  A shadowed name reads as the FORMAL inside \
         the body and as the PARAMETER everywhere else, and both readings type-check — rename it"
  | .specDefineFreeName n x =>
      s!"`define {n}`: `{x}` is not bound.  A `define` body may name ONLY its own formals \
         ({n}'s are the ones in its header) and EARLIER `define`s.  ⚠ A file-level `params` entry \
         is deliberately NOT in scope: a `define` is expanded at its call site, so a body that \
         read a `param` would capture a name the caller never passed, and `GExpr.eval` reads an \
         unbound name as 0 — a clause that is false everywhere and vacuous underneath"
  | .specDefineUnknown u c =>
      s!"`{u}`: calls `{c}(…)`, which no `define` declares.  ⚠ `GRAMMAR.md` §5: a `define` may \
         call only EARLIER `define`s, so a name declared FURTHER DOWN is `specDefineForwardRef` \
         and this one is genuinely undeclared"
  | .specDefineArity u c e g =>
      s!"`{u}`: `define {c}` takes {e} argument(s), but it is called with {g}"
  | .specDefineForwardRef n c =>
      s!"`define {n}` calls `{c}(…)`, which is declared LATER in the file.  `GRAMMAR.md` §5: \
         a `define` may call only EARLIER `define`s — that ordering is what makes the language \
         total by construction, with no fuel and no termination checker.  Move `{c}` above `{n}`"
  | .specDefineKind u c wantProp =>
      if wantProp then
        s!"`{u}`: `{c}(…)` is used where a PROPOSITION is expected, but `define {c}` has an \
           ARITHMETIC body.  There is no coercion from a number to a proposition that would not be \
           an invention — write the comparison you mean, e.g. `{c}(…) = 1`"
      else
        s!"`{u}`: `{c}(…)` is used where a NUMBER is expected, but `define {c}` has a \
           PROPOSITIONAL body.  There is no coercion from a proposition to a number that would not \
           be an invention — write the `define` you mean, e.g. `if … then 1 else 0`"

/-- One `program` block.  Named, with its own widths and body — the same shape as a
    `GadgetDecl` minus the formals, because a program takes none. -/
structure ProgramDecl where
  name    : String
  qubits  : GExpr
  records : GExpr
  body    : Circ
  deriving Repr

/-- A whole `.prog` file. -/
structure ProgFile where
  params  : List String := []
  arrays  : List String := []
  /-- The `amps` header, the amplitude families in scope. Pass 1 skips the line as a `Circ`
      declaration and keeps its names: `α(e)` and `f(e)` are the same surface form, and only this
      list tells `QParamParser.parseAssertion` which of the two an `assumes`/`ensures` ket means
      (`SExpr.amp` vs `SExpr.app` — different context fields, so a guess is a silent change of
      meaning, not a parse error). -/
  amps    : List String := []
  /-- `qubits <expr>` — the program's declared width. -/
  qubits  : GExpr := .lit 0
  /-- `records <expr>` — the program's declared measurement-site budget. -/
  records : GExpr := .lit 0
  maps    : List MapDef := []
  gadgets : List GadgetDecl := []
  prog    : Circ := .skip
  /-- The program's name, by which its `spec` block refers to it (`GRAMMAR.md` §9.1). The default
  `"program"` is the name of an anonymous `program[…]:` block. -/
  progName : String := "program"
  /-- Every `program` block of the file, in order. A file may declare more than one: `GE2021.prog`
  has `ge2021Ideal` and `ge2021Semiclassical`, the ideal and the semiclassical readout of one
  algorithm. The fields `prog`, `qubits`, `records` and `progName` above describe the first. -/
  programs : List ProgramDecl := []
  /-- The `spec <unit>:` blocks. This reader keeps the unit, the binders and the `requires` line
  (`SpecDecl` in `Core/SpecAst.lean`). A call to a declared `define` in the `requires` is stored as
  the placeholder `#define` and is not expanded. -/
  specs   : List SpecDecl := []
  /-- `define f(x, …) = e` declarations, in declaration order.  Order is semantic: a `define`
      may call only earlier ones (`GRAMMAR.md` §5), and that is what makes expansion a
      terminating fold. -/
  defines : List DefineDecl := []
  /-- Call-site refusals the parser recorded rather than threw, in the order it met them.
      `checkFile` throws the first one before any other clause.  See the `Err` header note above
      for why the refusal is deferred instead of being a `parseFile` string. -/
  defineErrs : List Err := []
  deriving Repr

instance : Inhabited ProgFile := ⟨{}⟩

/-- The gadget environment a file defines. -/
def ProgFile.env (f : ProgFile) : GadgetEnv := f.gadgets.map GadgetDecl.toDef

end FormalRV.QParamSpec.ProgParser
