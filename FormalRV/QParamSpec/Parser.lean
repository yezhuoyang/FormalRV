/-
  Exercise.Parser — ★★★★★★ **THE ONE SURFACE SYNTAX.**  `.prog` text ⟶ `Circ`.
  ═══════════════════════════════════════════════════════════════════════════════════════════════

  There is exactly ONE circuit language in this project and it is called `Circ`
  (`FormalRV/Shor/Program/GateLang.lean`).  This module is its ONE concrete syntax.  There is no
  second AST, no surface type, no elaboration step in between: `parseFile` produces `Circ` and
  `GadgetDef`s directly, so every program in `Exercise/programs/*.prog` travels the one canonical
  path — `Circ ──instantiate──▶ Circ ──toBaseCom──▶ BaseCom ──c_eval──▶`.
  (`scripts/checks/check_semantics_rails.py` sees a `String → Except String _`, never a `Circ → _`, so
  this is not a rail.)

  ══════════════════════════════════════════════════════════════════════════════════════════════
  §A  WHAT THIS GRAMMAR DELETED, AND WHY EACH DELETION IS SAFE
  ══════════════════════════════════════════════════════════════════════════════════════════════
  The previous grammar was the INVERSE OF `Circ.render`, the frozen debug printer.  That is why it
  spoke in the legacy dialect.  Every one of the following productions is now GONE — writing one is
  a parse error, not a deprecation warning:

  | deleted spelling            | replaced by                | note |
  |-----------------------------|----------------------------|------|
  | `for i in 0 ..< n do`       | `for 0 <= i < n:`          | `..<` is gone; BOTH bounds are always written |
  | `forH k in 0 ..< n do`      | `for 0 <= k < n headfirst:` | ⚠ names the `seq` association it really is |
  | `for k = n-1 down to 0 do`  | `for n > k >= 0:`          | descending, and it READS descending |
  | `at offset m:`              | `@ shift(m):`              | `embed` IS the shift map (`Lang/EmbedIsAMap.lean`) — same notation as a placed call |
  | `controlled by qubit q:`    | `ctrl q:`                  | |
  | `reverse:` / `inv:`         | `uncompute g(…) @ m(…)`    | ★ reversal is a modifier on a CALL, not a block: the direction rides on the callee's NAME and so is resolved where the body arrives |
  | `unless p:`                 | `if not p:`                | one compile-time conditional form, with a real `not` |
  | `if c[q]:`                  | `when q:`                  | ★ `when` is the RUNTIME branch; `if` is the COMPILE-TIME one.  They no longer share a keyword |
  | `measure(q) → c[k]`         | `measure q`                | ★★ see §C — the record index is no longer WRITABLE |
  | `prims` header + `prim`     | — deleted outright —       | the canonical lowering refuses `prim`; nothing may use it |
  | `calls` header              | — deleted outright —       | a call resolves against the file's OWN `gadget` blocks; an undefined callee is a parse error |
  | `Rz(q, -π/2^k)`             | `Rz(q, k)`                 | the field is the DEPTH `k`; the phase `exp(−iπ/2^k)` is documentation, not syntax |

  ⚠ **TWO LEGACY SPELLINGS SURVIVE, MARKED, AND THEY ARE NOT AN EXERCISE-SIDE CHOICE.**
  `headfirst` (`Circ.forRangeH`) and `n > k >= 0` (`Circ.forRangeDown`) exist because
  `FormalRV/Shor/Program/Gadgets.lean` — FROZEN, shared with the Shor/GE2021/Gidney columns —
  builds `majChain` / `umaChainRev` / `majChainInv` out of them, and `majChain`'s own docstring
  says the head-first association is what "matches `cuccaro_maj_chain`'s seq association".  Only
  `ShorLegacy.prog` names them (3 sites); the other four files are free of every legacy construct.
  Removing them is `DEMOLITION.md` M2/M3 — a frozen-tree migration needing
  `toBaseCom_forRangeH_c_equiv_forRange` and a `CostExpr.sumDown` collapse — not a parser change.

  ══════════════════════════════════════════════════════════════════════════════════════════════
  §B  WHAT THIS GRAMMAR ADDED — the three declarations the design always had and no program used
  ══════════════════════════════════════════════════════════════════════════════════════════════
  ```
  qubits  rec + n                       -- the PROGRAM's declared width
  records n                             -- the PROGRAM's declared measurement-site budget
  map shift(b)(i) = b + i               -- a NAMED wire map
  gadget andChain[q: anc + n - 2, c: 0](n, anc):   -- gadget width and classical width
    ...
  mcz(n, anc) @ shift(off)              -- CALL-SITE PLACEMENT
  ```
  ★ **A DECLARATION THAT IS NOT CHECKED IS DECORATION.**  `checkFile` (§6) is what makes these
  load-bearing, and `Exercise/ParserCheck.lean` runs it on all five files:
    * `c: K` — a gadget whose body has more than `K` measurement SITES is REFUSED
      (`Err.tooManyRecords`).  This is a syntactic site count, not a slot namespace — see §C.
    * `q: W` — every wire expression in the body is compared against `W`.  Closed cases are
      DECIDED; symbolic ones are RETURNED as obligations (`Check.wireObligations`), never assumed.
      The counts are pinned as theorems, so a body that grows a new unproved wire is a build break.
    * a call to a gadget the file does not define is `Err.unknownGadget`;
    * an argument-count mismatch against the callee's declared `params` is `Err.gadgetArity`;
    * `@ m(...)` with the wrong number of map arguments is `Err.mapArity`, and an undefined map
      name is `Err.unknownMap`.

  ══════════════════════════════════════════════════════════════════════════════════════════════
  §C  ★★ `measure q` — WHY THE RECORD INDEX IS NO LONGER WRITABLE
  ══════════════════════════════════════════════════════════════════════════════════════════════
  `Circ.classicalOK` is `| .measure q c => q == c`, and `Circ.cif c` lowers to `Com.meas c` — it
  RE-MEASURES wire `c`.  A record at a genuinely different address would therefore condition the
  reset on an unrelated wire.  The old grammar let you write `measure(2) → c[7]`, i.e. it let you
  write the defect down.  The new one has no place to put the second index: `measure q` emits
  `Circ.measure q q` and `when q:` emits `Circ.cif q`.

  ⇒ `Circ.classicalOK` is TRUE BY CONSTRUCTION for every `.prog` file, and
  `Exercise/ParserCheck.lean` pins it for all five.  This is the same guarantee the prototype
  elaborator's `elabCore_classicalOK` gave, obtained here by removing the syntax rather than by
  checking it afterwards.

  ⚠ AND `records K` IS NOT A PRIVATE SLOT NAMESPACE.  It is the number of `Circ.measure` SITES the
  body may contain (loops count once — the site, not the trip).  Stated plainly because the design
  document once proposed a `s[0] … s[c-1]` namespace disjoint from the wires, and that is
  unimplementable for exactly the reason above: there is ONE index space.
-/
-- ⚠ 2026-08-22: were `Exercise.Core.*`.  The `Exercise/` -> `FormalRV/QParamSpec/` rename moved
-- the FILES (git records it R100 = content unchanged) but not the import lines inside them, so
-- this module was UN-BUILDABLE from the moment `Exercise/` disappeared.  It looked green only
-- because an olean built while `Exercise/` still existed was being replayed; deleting an unrelated
-- orphaned olean forced a re-derive and exposed it.  The NAMESPACE `Exercise.Parser` below is
-- deliberately left alone -- filename/namespace divergence is this repo's stated convention.
import FormalRV.QParamSpec.Core.Normalise
import FormalRV.QParamSpec.Core.SpecAst
-- ★★★ **THE KET READER, IMPORTED RATHER THAN REBUILT.**  `assumes`/`ensures` carry the STATE
-- language of `GRAMMAR.md` §6 (`Band`/`Writer`/`Ket`/`Assertion`), and that grammar already has a
-- reader: `QParamParser.parseAssertion`.  This file used to SKIP both lines (`specLinesNotYet`), so a
-- malformed assertion in a shipped `.prog` was invisible on this rail.
-- ⚠ NO CYCLE: `QParamParser → QParamAst → QParamExpr → Mathlib`, and none of the three names this
--   module.  A second ket AST here would be exactly the duplicate rail the one-grammar rule forbids.
import FormalRV.QParamSpec.QParam.QParamParser

namespace Exercise.Parser

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.Core (normE)
open FormalRV.QParamSpec.Core (CmpOp SProp SpecDecl DefBody DefineDecl dimVar)

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! ## §0 String helpers

⚠ In this Lean (4.29.1) `String.drop`/`dropEnd` return a `String.Slice`, so chained `String` calls
do not type-check. These wrappers reconvert once, keeping the grammar below readable. -/

private def drp (s : String) (n : Nat) : String := (s.drop n).toString
private def drpR (s : String) (n : Nat) : String := (s.dropEnd n).toString

-- ⚠ Splits at BRACKET DEPTH ZERO.  A flat `splitOn ","` tore nested calls in half:
-- `GRAMMAR.md:374` writes `[q: max(ctrl+1, posBase+posStride*W), …]`, which became
-- `["q: max(ctrl+1", "posBase+posStride*W)"]` — the source of every `unparseable index
-- expression: max(ctl` and of `Shor.prog`'s `empty index expression`.
private def splitCommas (s : String) : List String := Id.run do
  let mut out : List String := []
  let mut cur : String := ""
  let mut depth : Nat := 0
  for ch in s.toList do
    if ch == '(' || ch == '[' then depth := depth + 1; cur := cur.push ch
    else if ch == ')' || ch == ']' then depth := depth - 1; cur := cur.push ch
    else if ch == ',' && depth == 0 then out := out ++ [cur]; cur := ""
    else cur := cur.push ch
  out := out ++ [cur]
  return (out.map String.trim).filter (· ≠ "")

private def stripComment (l : String) : String :=
  match (l.splitOn "#") with
  | []      => ""
  | h :: _  => h

/-- Indentation depth in units of two spaces. -/
def indentOf (l : String) : Nat :=
  (l.length - ((l.dropWhile (· == ' ')).toString).length) / 2

/-! ## §1 The declarations a `.prog` file carries -/

/-- A NAMED WIRE MAP: `map shift(b)(i) = b + i`, or the table form `map pair(x, y) = [x, y]`.
    `params` are the map's parameters; `body` is a `MapExpr` over them and the reserved local
    index `#i` (`GateLang.idxVar`). -/
structure MapDef where
  name   : String
  params : List String
  body   : MapExpr
  deriving Repr, Inhabited, DecidableEq

/-- A GADGET, WITH ITS DECLARATIONS.  `width` is the `q:` field, `cwidth` the `c:` field.
    ⚠ Neither reaches the emitted circuit — `GadgetDef` has no width fields and adding them is a
    frozen-tree change.  They are CHECKER input, and §6 is what spends them. -/
structure GadgetDecl where
  name   : String
  params : List String
  width  : GExpr
  cwidth : GExpr := .lit 0
  body   : Circ
  deriving Repr

-- ⚠ `Circ` has no `Inhabited` instance, so the two records below get theirs by hand.  `.skip` is
-- the right default and it is NOT a legal parse result: `parseFile` refuses an empty `program:`
-- and an empty gadget body, so a default value can never be mistaken for a parsed one.
instance : Inhabited GadgetDecl :=
  ⟨{ name := "", params := [], width := .lit 0, cwidth := .lit 0, body := .skip }⟩

/-- Erase the declarations: the `GadgetDef` the rest of the project consumes.
    ⚠ `doc := ""` — the surface carries no docstring, so inventing one here would be a fiction.
    `Exercise/ProgramsQ.lean` compares `name`/`params`/`body` for exactly that reason. -/
def GadgetDecl.toDef (d : GadgetDecl) : GadgetDef :=
  { name := d.name, params := d.params, body := d.body, doc := "" }

/-! ### ★ THE REFUSAL TYPE.

⚠ IT IS DECLARED HERE, ABOVE `ProgFile`, AND NOT AT §7 WHERE `checkFile` SPENDS IT.  Two
things now need it before §7: `ProgFile` CARRIES the define-expansion refusals the parser
records (below), and the spec-side expression parser (§2) is `Except`-over-`State` in exactly
this type.  Moving the declaration is the whole of the change — `checkFile` is still the only
function that THROWS one, and `Err.pretty` is still the only spelling of one. -/

/-- `checkFile` refuses with one of these. -/
inductive Err where
  | unknownGadget  (site : String) (callee : String)
  | gadgetArity    (site : String) (callee : String) (expected got : Nat)
  | tooManyRecords (gadget : String) (declared sites : Nat)
  | wireOutOfWidth (gadget : String) (wire width : GExpr) (wv wd : Nat)
  /-- ★ A unit that MEASURES but declares no classical width.  `c:` / `records` defaults to `0`,
      and a silent `0` on a body that measures is exactly the missing declaration this field
      exists to make impossible. -/
  | undeclaredRecords (gadget : String) (sites : Nat)
  /-- ★★★ An `uncompute` whose callee is NOT REVERSIBLE.  `Circ.reverse` leaves an `Rz`
      exactly as it found it, and `Rz q k` denotes `diag(1, e^{−iπ/2^k})` — a FIXED sign whose
      conjugate no `Rz` expresses.  So a reversed region containing one is silently the wrong
      circuit.  This is the obligation the deleted `Circ.inv` node could never discharge: it sat
      over an arbitrary term whose eventual content was unknown at a symbolic `n`, whereas a
      reversed CALL names its callee and the closure is decidable HERE. -/
  | irreversible (site : String) (callee : String)
  /-- ★★★ A RECORD SLOT WRITTEN TWICE.  Records start at |0> and `Com` has no way to CLEAR a
      wire, so `measure q -> c[k]` is `k := k XOR outcome`.  ONE write is therefore an assignment;
      a SECOND write XORs the two outcomes together and destroys both.  There is no syntax for a
      reset, so this must be refused rather than diagnosed later. -/
  | slotWrittenTwice (gadget : String) (slot : GExpr)
  /-- ★★ A `when c[k]:` whose slot no `measure` ever wrote.  Records start at |0>, so this is a
      branch that can never be taken — a silently dead body, not a runtime possibility. -/
  | slotReadBeforeWrite (gadget : String) (slot : GExpr)
  /-- ★★★ SLOTS OUT OF TIME ORDER.  Classical bits are handed out first-come-first-serve: the
      `k`-th measurement writes slot `k`.  A program that numbers them any other way is refused,
      so there is no layout to get wrong and no reuse to detect later. -/
  | slotOutOfOrder (gadget : String) (expected got : GExpr)
  /-- ★★★ A SLOT OUTSIDE THE DECLARED CLASSICAL WIDTH.  `c: K` is the TOP of the range, exactly as
      `q: W` is for wires.  Its absence is what let `measurePhase[c: 1]` write `c[rec+i]` for
      `i < n`: the only check was a SITE count, and a loop is one site. -/
  | slotOutOfWidth (gadget : String) (slot width : GExpr) (sv wd : Nat)
  /-- ★★★ THE FIRST SLOT A UNIT WRITES IS NOT `c[0]`.  Slots are handed out first-come-first-serve
      FROM ZERO; `slotOutOfOrder` only made them CONSECUTIVE, so a unit could legally start at 8 and
      leave `c[0..7]` dead.  That is what `measurePhase` did with `c[rec+i]`. -/
  | slotsDoNotStartAtZero (gadget : String) (first : GExpr)
  /-- ★★★ A RECORD ORIGIN AT A FOREIGN BASE.  Every slot a unit is RESPONSIBLE for -- written
      directly, or written by a CALLEE at the base this unit hands it -- lives in ONE band: the
      program's starts at its declared `q:` width, a gadget's at its record-base PARAMETER.  An
      origin based anywhere else re-bases the register mid-flight, which is exactly how
      `MeasAdderLegacy.prog` and `LookupLegacy.prog` shipped with a free `cb` and slots `[0, cb)` dead. -/
  | recBaseNotOwn (gadget : String) (origin base : GExpr)
  /-- ★★★ THE FIRST RECORD WRITE IS NOT AT THE UNIT'S OWN BASE.  `slotsDoNotStartAtZero` says
      this of slots a unit writes DIRECTLY, and only when the offset is CLOSED.  This says it of
      the first write the unit is RESPONSIBLE for -- direct or through a callee -- with every
      enclosing loop binder at its FIRST-TRIP value, which is what makes it a claim about TIME. -/
  | recBaseDoesNotStartAtBase (gadget : String) (first base : GExpr)
  /-- ★★ ORIGINS THAT DISAGREE ON THEIR BASE VARIABLE: the unit has no single record base, so
      a caller has nothing to thread and the band is not one band. -/
  | recBaseAmbiguous (gadget : String)
  /-- ★★★★★★ A RECORD ORIGIN UNDER A LOOP THAT DOES NOT MENTION THAT LOOP'S BINDER — 2026-08-19.

      `recWrites`' own docstring says a slot inside a loop "is one write, not one per trip", and
      `slotsInOrder`' says "trip `i` is the `i`-th measurement and writes slot `i`".  The second
      sentence is only true when the slot expression NAMES `i`, and until now nothing checked it:
      `for 0 <= i < n: measure i -> c[0]` passed every clause — one syntactic write site, one
      slot expression, starting at the base — while writing the SAME record bit `n` times.  Since
      a write is an XOR into a zero slot, `n` trips leave the outcome scrambled and any `when` on
      it reads a bit that is `0` whenever `n` is even.

      ⚠ It is the SAME defect for a delegated origin: `for 0 <= k < m: g(cb)` hands every trip the
      same base.  ⚠ And it is direction-blind — `forRangeDown` has exactly the same hole, which is
      why the descending arm could not be called "safe" merely because its FIRST-TRIP index fails
      to normalise. -/
  | recOriginLoopInvariant (gadget binder : String) (origin : GExpr)
  /-- ★★★★★ TWO RECORD ORIGINS THAT CAN BOTH RUN AND NAME THE SAME SLOT — 2026-08-19.

      `program: g(4) @ id(); g(4) @ id()` was ACCEPTED: `recWrites`, `slotsInOrder`, `measSites`
      and `slotExprsB` all lack a `.call` arm, so nothing between the checker and the callee's
      `measure` could see that both instances open at record wire `4`.  ⚠ Origins in the two arms
      of a compile-time `.ite` are ALTERNATIVES and are NOT compared (`sameBranch`).

      ⚠⚠ THIS IS THE COLLISION HALF OF THE SIBLING-CALL HOLE AND NOT THE WHOLE OF IT.  It fires on
      origins that are SYNTACTICALLY the same slot after `normE`; it says nothing about siblings
      that merely OVERLAP or leave a GAP (`g(cb)` then `g2(cb+500)`).  Partitioning needs a
      symbolic slot COUNT per callee, and `c: K` is a base-relative TOP OF RANGE — three
      record-carrying gadgets declare no `c:` at all, `normE` has no ℕ-subtraction rules, and the
      partition identities the shipped programs satisfy (`cb+1+(n-2) = cb+n-1`) are FALSE without
      an `n ≥ 2` side condition the header grammar cannot express.  Stated here rather than left
      to be discovered. -/
  | recOriginsCollide (gadget : String) (slot : GExpr)
  /-- ★★ A `spec <unit>:` for a unit the file does not declare.  Without this the block is dead
      text: nothing would ever look it up, and a typo would be a spec attached to nothing. -/
  | specUnknownUnit (unit : String)
  /-- ★★ TWO `spec` BLOCKS FOR ONE UNIT.  `GRAMMAR.md` §4: unit names are unique within a file
      (`GE2021.prog` declared `spec program:` twice and a cross-reference could not resolve). -/
  | specDuplicateUnit (unit : String)
  /-- ★★★★ A FREE NAME IN A `requires` — THE VACUITY THIS COLUMN IS MOST EXPOSED TO.
      `GExpr.eval` returns `0` for an unbound name, so an unchecked typo is not an error but a
      SILENT `0`: `requires n + 1 ≤ dimm` becomes `n + 1 ≤ 0`, a precondition FALSE at every
      parameter point, and every theorem under it is vacuously true.  Nothing in the tree checked
      this before — `ProgFile.params` was read by the PRINTER and by nothing else. -/
  | specFreeName (unit name : String)
  /-- ★★ AN ARRAY READ IN A `requires` **THAT NAMES AN ARRAY THE FILE DOES NOT DECLARE**.
      `SProp.holds` takes an `ArrEnv`, and `GExpr.eval`'s `.idx` arm returns `0` for an absent
      table — the same silent-`0` vacuity as `specFreeName`.
      ⚠ NARROWED 2026-08-20.  This used to fire on ANY array read, on the ground that the Phase-1
      consumers all passed `ArrEnv := []`.  `Exercise/Spec/Lookup.lean` now passes a REAL one
      (`lookupAenv tbl = [("T", …)]`), so a read of a DECLARED array (`arrays T`) is honest and is
      admitted; a read of an UNDECLARED name has no possible supplier — the `arrays` line is the
      only thing a consumer can key its `ArrEnv` to — and is still refused, by this clause. -/
  | specArrayRead (unit name : String)
  /-- ★★ `dim` DECLARED AS A PARAMETER.  `GRAMMAR.md` §4: it is reserved and always in scope.
      `SProp.holds` binds it by CONSING at the front, so a `params dim` entry would be shadowed —
      i.e. silently ignored — which is why it is refused instead. -/
  | specDimDeclared
  /- ### ★★★ THE `define` CLAUSES — `SpecTem/GRAMMAR.md` §5

  ⚠⚠ **WHY THEY ARE `Err`s AND NOT PARSE ERRORS, WHEN THE EXPANSION HAPPENS IN THE PARSER.**
  A bare `throw "…"` out of `parseFile` is attributable to nothing: `ParserCheck.verdictOf` reports
  every one of them as the single string `"parse error"`, so a control asserting it cannot tell
  the arity clause from the scope clause from a typo in the fixture — the
  `a-control-asserting-refused-is-not-a-control` defect, in a new column.  So the parser RECORDS
  a call-site refusal in `ProgFile.defineErrs` and expands to the unforgeable placeholder
  `#define`; `checkFile` throws the FIRST recorded one before any other clause runs.  Every door
  into this tree is `parseChecked` (= `parseFile` ▸ `checkFile`), so no consumer can see the
  placeholder — and if one ever could, `#define` is a FREE NAME and `specFreeName` refuses it. -/
  /-- ★★ TWO `define`s WITH ONE NAME.  Expansion is by substitution, so two equations are two
      definitions and nothing chooses between them.  (`f(0,…)`/`f(k+1,…)` also lands here, and is
      diagnosed as `specDefineRecursive` first.) -/
  | specDefineDuplicate (name : String)
  /-- ★★★★ A RECURSIVE `define` — **THE STATED LIMITATION**.  `GRAMMAR.md` §5 admits
      `f(0, …)` / `f(k+1, …)`, recursion on the first argument by `Nat.rec`.  Parse-time expansion
      cannot implement it: substituting the body at the call site does not terminate, and there is
      no `SProp` constructor to carry the fixpoint (adding one is a proposition-layer change, not a
      parser change).  It is REFUSED BY NAME rather than accepted and mis-expanded, because a
      `define` that silently expanded one level would be readable, self-consistent and wrong —
      exactly the mis-transcription §5 warns about. -/
  | specDefineRecursive (name : String)
  /-- ★★ A FORMAL THAT SHADOWS SOMETHING.  A `params`/`arrays` entry, the reserved `dim`, or
      another formal of the same `define`.  Both readings type-check and denote different numbers
      (`GRAMMAR.md` §4 makes the same point about gadget formals). -/
  | specDefineShadowsParam (name formal : String)
  /-- ★★★ A `define` BODY THAT READS SOMETHING THAT IS NOT ITS OWN FORMAL — including a file-level
      `params` entry, which is the DELIBERATE part.  A `define` is expanded AT THE CALL SITE, so a
      body naming a `param` would silently capture a value its caller never passed; and since
      `GExpr.eval` reads an unbound name as `0`, the clause would be false everywhere and every
      theorem under it vacuous.  Same defect class as `specFreeName`, one level in. -/
  | specDefineFreeName (name free : String)
  /-- ★★ A CALL TO A `define` NOTHING DECLARES. -/
  | specDefineUnknown (unit callee : String)
  /-- ★★ A CALL AT THE WRONG ARITY.  ⚠ Silent otherwise: the missing formals would simply not be
      substituted, leaving the body's own formal names free — i.e. reading as `0`. -/
  | specDefineArity (unit callee : String) (expected got : Nat)
  /-- ★★ A `define` CALLING ONE DECLARED FURTHER DOWN.  `GRAMMAR.md` §5: "calls only to
      earlier `define`s".  That ordering IS the totality argument — with it, expansion is a
      terminating fold over a list; without it, mutual recursion is expressible. -/
  | specDefineForwardRef (name callee : String)
  /-- ★★ AN ARITHMETIC `define` USED AS A PROPOSITION, OR A PROPOSITIONAL ONE AS A NUMBER.
      `wantProp` is what the POSITION demanded.  Refused rather than coerced: `e ≠ 0` and `e = 1`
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


/-- ★ ONE `program` BLOCK.  Named, with its own widths and body — the same shape as a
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
  /-- ★★ **THE `amps` HEADER — the amplitude families in scope.**  Pass 1 SKIPS the line as a
      `Circ` declaration (it is not one) but no longer DROPS its names: `α(e)` and `f(e)` are the
      same surface form, and only this list tells `QParamParser.parseAssertion` which of the two an
      `assumes`/`ensures` ket means (`SExpr.amp` vs `SExpr.app` — different context fields, so a
      guess is a silent change of meaning, not a parse error). -/
  amps    : List String := []
  /-- `qubits <expr>` — the program's declared width. -/
  qubits  : GExpr := .lit 0
  /-- `records <expr>` — the program's declared measurement-site budget. -/
  records : GExpr := .lit 0
  maps    : List MapDef := []
  gadgets : List GadgetDecl := []
  prog    : Circ := .skip
  /-- ★★ **THE PROGRAM'S NAME — WHAT ITS `spec` BLOCK NAMES IT BY.**  `GRAMMAR.md` §9.1:
      "program blocks are NAMED, and the name binds the spec".  The named arm of pass 2 has read
      this name since named programs were introduced, checked it with `isIdent` — and then DROPPED
      it on the floor, because there was no field to put it in.  `checkFile` was left comparing
      `s.unit == "program"` against a literal, so `spec dj:` over `program dj[…]:` was refused as
      "this file declares no unit called `dj`" and THREE of the eight corpus files could not parse.

      ⚠ DEFAULTED to `"program"`, which is exactly the ANONYMOUS form's unit name — so every
      `{ f with … }` update, the `Inhabited` instance, and all five `Exercise/programs/*.prog`
      files (which write `program[…]:` and `spec program:`) are unaffected. -/
  progName : String := "program"
  /-- ★★ **EVERY `program` BLOCK THE FILE DECLARES, IN ORDER.**  `GRAMMAR.md` §9.1 rules that
      program blocks are NAMED and that the name binds the spec — and a file may declare more than
      one: `GE2021.prog` has `ge2021Ideal` and `ge2021Semiclassical`, the ideal and
      semiclassical readouts of the same algorithm, and §9.1's own text names both.

      ⚠ BEFORE THIS FIELD THE SECOND BLOCK SILENTLY REPLACED THE FIRST, because `prog`/`qubits`/
      `records` are ONE triple and pass 2 assigned them.  A whole program vanished by assignment.

      ★ `prog`/`qubits`/`records`/`progName` above remain the FIRST program, so every consumer that
      reads them — and there are several, including `Show.renderFile` and `ParserCheck.fileCensus` —
      keeps working unchanged on the single-program files that are the overwhelming majority. -/
  programs : List ProgramDecl := []
  /-- ★ `spec <unit>:` blocks.  PHASE 1 carries only their `requires` line
      (`Exercise/Core/SpecAst.lean`).  ⚠ DEFAULTED, so every `{ f with … }` update and the
      `Inhabited` instance below are unaffected — that is why the field is safe to add.

      ⚠⚠ **THE `requires` STORED HERE IS FULLY EXPANDED.**  A `define` call has already been
      substituted away by the time it lands in this field, which is the design ruling: `SProp`
      gains no constructor, `holdsIn` is untouched, and the reflected datum is the proposition
      itself.  The call site is therefore NOT RECOVERABLE from this field — see
      `Exercise/Show.lean`'s round-trip note for what that costs and what replaces it. -/
  specs   : List SpecDecl := []
  /-- ★ `define f(x, …) = e` declarations, IN DECLARATION ORDER.  Order is semantic: a `define`
      may call only EARLIER ones (`GRAMMAR.md` §5), and that is what makes expansion a
      terminating fold. -/
  defines : List DefineDecl := []
  /-- ★★★ CALL-SITE REFUSALS THE PARSER RECORDED RATHER THAN THREW, in the order it met them.
      `checkFile` throws the first one BEFORE any other clause.  See the `Err` header note above
      for why the refusal is deferred instead of being a `parseFile` string. -/
  defineErrs : List Err := []
  deriving Repr

instance : Inhabited ProgFile := ⟨{}⟩

/-- The gadget environment a file defines. -/
def ProgFile.env (f : ProgFile) : GadgetEnv := f.gadgets.map GadgetDecl.toDef

/-! ## §1c ★★★ `define`, AS A MACRO — the expansion machinery

`SpecTem/GRAMMAR.md` §5 gives `define f(x, …) = e`, a small TOTAL functional language.  ★ THE
DESIGN RULING, and everything below is a consequence of it: **a NON-RECURSIVE `define` is expanded
by SUBSTITUTION at each call site, at PARSE TIME.**

  * `SProp` gains NO constructor, so `SProp.holdsIn` — the one interpreter — is untouched, and so
    is `ToExpr SProp`.  `Exercise/Core/SpecAst.lean` §0.1 rules 1 and 3 hold trivially rather than
    by argument.
  * The datum a lane reflects is the FULLY EXPANDED proposition, so `<lane>_W_eq … := Iff.rfl`
    against hand-written conjuncts keeps working with no unfolding lemma for `define`.
  * ⚠ RECURSIVE `define` (§5's `f(0,…)` / `f(k+1,…)`) cannot be done this way at all, and is
    REFUSED by name (`Err.specDefineRecursive`) rather than half-implemented.

⚠⚠ **THE MONAD, AND WHY THERE IS ONE.**  Expansion can FAIL (unknown callee, wrong arity, wrong
kind) and those failures must be attributable — a `throw` out of the parser is reported by
`ParserCheck.verdictOf` as the single string `"parse error"`, which cannot distinguish one clause
from another and is the `a-control-asserting-refused-is-not-a-control` defect over again.  So the
spec-side parser is `Except String` over a `List Err` of RECORDED refusals: a bad call is noted and
expands to the unforgeable placeholder `#define`, and `checkFile` throws the first recorded refusal
before any other clause.  `parseChecked` (= `parseFile` ▸ `checkFile`) is the only door into this
tree, so no consumer sees the placeholder; and if one ever did, `#define` is a free name and
`Err.specFreeName` refuses it.  ★ THE PROGRAM DIALECT IS UNAFFECTED: `parseExpr` below runs at
`ctx = none`, where no call is admissible and nothing can be recorded. -/

/-- The spec-side parser's monad: the ordinary `Except String` of the rest of the file, over the
    list of RECORDED define refusals. -/
abbrev ExpM := StateT (List Err) (Except String)

/-- Record a refusal instead of throwing it.  See the §1c header for why. -/
private def note (e : Err) : ExpM Unit := modify (fun es => es ++ [e])

/-- ★ THE UNFORGEABLE PLACEHOLDER a refused call expands to.  `#` opens a comment in this grammar,
    so no `.prog` file can write this name; and it is a FREE name, so `Err.specFreeName` is the
    backstop if the recorded refusal were ever lost. -/
def defineErrVar : String := "#define"

/-- The placeholder in PROPOSITION position.  `#define ≠ #define` — FALSE, and free-named. -/
private def defineErrProp : SProp := .cmp .ne (.var defineErrVar) (.var defineErrVar)

/-- What a call site is expanded AGAINST.  ⚠ `defs` is the EARLIER `define`s only — that prefix
    is what `GRAMMAR.md` §5's "calls only to earlier `define`s" means operationally, and it is
    the whole termination argument.  `allNames` is every `define` name in the file, and exists only
    so a call to a LATER one is diagnosed as an ordering error rather than as "undeclared". -/
structure DefCtx where
  /-- The `define`s declared STRICTLY BEFORE this point, in order. -/
  defs     : List DefineDecl
  /-- Every `define` name the file declares. -/
  allNames : List String
  /-- The `define` currently being read, or `""` inside a `requires`. -/
  self     : String := ""
  /-- What to name in a message: `spec <unit>` or `define <name>`. -/
  unit     : String

/-- Split a comma list at DEPTH 0 only.  ⚠ `splitCommas` is a naive `String.splitOn ","` and tears
    `f(g(a, b), c)` in half; a `define` call's arguments are the first place this surface nests
    parentheses inside a comma list, so it needs a depth-aware split. -/
private def splitTopCommas (s : String) : List String := Id.run do
  let mut depth : Nat := 0
  let mut cur : List Char := []
  let mut out : List String := []
  for c in s.toList do
    if c == '(' || c == '[' then
      depth := depth + 1
      cur := cur ++ [c]
    else if c == ')' || c == ']' then
      depth := depth - 1
      cur := cur ++ [c]
    else if c == ',' && depth == 0 then
      out := out ++ [String.mk cur]
      cur := []
    else
      cur := cur ++ [c]
  out := out ++ [String.mk cur]
  return (out.map String.trim).filter (· ≠ "")

/-- Is this a name the grammar admits (`GRAMMAR.md` §4)? -/
def isIdent (s : String) : Bool :=
  !s.isEmpty && s.all (fun c => c.isAlphanum || c == '_')
    && (s.toList.head?).any (fun c => c.isAlpha || c == '_')

/-- Read `name(a₁, …, aₖ)` — the ONE call form of the spec language — as its callee and its
    UNPARSED arguments.  ⚠ The `(` must be MATCHED by the final `)`, or `f(a)+g(b)` (which the
    operator levels have already split, but a future one might not) would read as a call to `f`. -/
private def asCall (s : String) : Option (String × List String) := Id.run do
  let s := s.trim
  unless s.endsWith ")" do return none
  let cs := s.toList
  match (cs.zipIdx.filter (fun p => p.1 == '(')).head?.map Prod.snd with
  | none   => return none
  | some i =>
      let nm := String.mk (cs.take i)
      unless isIdent nm do return none
      -- the `(` at `i` must close at the very last character
      let mut depth : Nat := 0
      let mut close : Option Nat := none
      let mut j := i
      for c in cs.drop i do
        if c == '(' then depth := depth + 1
        else if c == ')' then
          depth := depth - 1
          if depth == 0 && close.isNone then close := some j
        j := j + 1
      unless close == some (cs.length - 1) do return none
      return some (nm, splitTopCommas (String.mk (cs.drop (i + 1) |>.dropLast)))

/-- Resolve a call against the table in scope.  A refusal is RECORDED and `none` returned. -/
private def resolveCall (c : DefCtx) (nm : String) (argc : Nat) : ExpM (Option DefineDecl) := do
  if !c.self.isEmpty && nm == c.self then
    note (.specDefineRecursive nm)
    return none
  match c.defs.find? (fun d => d.name == nm) with
  | none =>
      if c.allNames.contains nm then
        -- ⚠⚠ **NOT A FORWARD REFERENCE — `c.defs` IS ALWAYS EMPTY IN THIS READER.**  The header
        --   loop SKIPS every `define` body by design (its `GExpr` has no `Σ`, no `sqrt`, no `⊕`),
        --   so a call from a `requires` to a name the file DOES declare fell into this branch and
        --   was reported as "declared LATER" — of a define sitting a hundred lines ABOVE it.
        --   Measured 2026-08-22: this refused `Lookup` (`posSeg`, declared :10, used :115) and
        --   `Shor` (`BasicSetting`, :18, used :71), and a one-`define` file reproduces it.
        --   The spec column has exactly ONE reader — `QParamParser` — and it resolves these names
        --   properly; this reader owns the CIRCUIT.  An UNDECLARED name is still refused below,
        --   so a typo is still caught.
        if c.self.isEmpty then pure () else note (.specDefineForwardRef c.self nm)
      else
        note (.specDefineUnknown c.unit nm)
      return none
  | some d =>
      if d.formals.length != argc then
        note (.specDefineArity c.unit nm d.formals.length argc)
        return none
      return some d

/-- Expand a call in ARITHMETIC position.  ★ `GExpr.subst` is unconditionally capture-free —
    `GExpr` has no binders — so the arithmetic half needs nothing beyond it. -/
private def expandCallE (c : DefCtx) (nm : String) (args : List GExpr) : ExpM GExpr := do
  match ← resolveCall c nm args.length with
  | none   => return .var defineErrVar
  | some d =>
      match d.body with
      | .expr e => return e.subst (d.formals.zip args)
      | .prop _ =>
          note (.specDefineKind c.unit nm false)
          return .var defineErrVar

/-- Expand a call in PROPOSITION position, through the capture-AVOIDING `SProp.substE`
    (`Exercise/Core/SpecAst.lean` §4b — the body's own `∀`/`∃` binders are α-renamed when an
    actual argument would otherwise be captured by one). -/
private def expandCallP (c : DefCtx) (nm : String) (args : List GExpr) : ExpM SProp := do
  match ← resolveCall c nm args.length with
  | none   => return defineErrProp
  | some d =>
      match d.body with
      | .prop p => return p.substE (d.formals.zip args)
      | .expr _ =>
          note (.specDefineKind c.unit nm true)
          return defineErrProp

/-- Split on the FIRST top-level occurrence of any operator in `ops`, scanning LEFT TO RIGHT.
    ⚠ `parseExpr`'s `splitTop` scans in REVERSE, which is what makes its operators LEFT-associative.
    The scan direction is the ONLY difference, and it is what makes these RIGHT-associative. -/
private def splitFirstTop (s : String) (ops : List String) :
    Option (String × String × String) := Id.run do
  let cs := s.toList
  let n := cs.length
  let mut depth : Nat := 0
  let mut i : Nat := 0
  for c in cs do
    if c == '(' || c == '[' then depth := depth + 1
    else if c == ')' || c == ']' then depth := depth - 1
    else if depth == 0 && i > 0 then
      for op in ops do
        let ol := op.length
        if i + ol ≤ n && (String.mk (cs.drop i |>.take ol)) == op then
          return some (String.mk (cs.take i), op, String.mk (cs.drop (i + ol)))
    i := i + 1
  return none

/-! ## §2 Index expressions

    Precedence, lowest first: `+`/`-`, then `·`/`/`/`mod`, then `^`, then atoms.
    `a^(b)` and `x[i]` are the bracketed forms. -/

/-- ★ THE ONE ARITHMETIC PARSER, at a `define` context.  `ctx = none` is the PROGRAM dialect,
    where `GRAMMAR.md` §9.3 forbids a spec function outright ("a body is a circuit, and a value
    that must be computed belongs in the `spec`") and nothing can therefore be recorded;
    `ctx = some c` is the spec dialect, where `f(…)` expands.  `parseExpr` below is this function
    at `none`, and it is what every program-side call site still uses, unchanged. -/
partial def parseExprIn (ctx : Option DefCtx) (s : String) : ExpM GExpr :=
  addLevel s.trim
where
  /-- Split on the LAST top-level occurrence of any operator in `ops` (left-assoc). -/
  splitTop (s : String) (ops : List String) : Option (String × String × String) := Id.run do
    let cs := s.toList
    let mut depth := 0
    let mut i := cs.length
    for c in cs.reverse do
      i := i - 1
      if c == ')' || c == ']' then depth := depth + 1
      else if c == '(' || c == '[' then depth := depth - 1
      else if depth == 0 then
        for op in ops do
          let ol := op.length
          if i + ol ≤ cs.length && (String.mk (cs.drop i |>.take ol)) == op then
            -- ⚠ This scan runs RIGHT TO LEFT, so on `(W-1-j) // segLen` it reaches the SECOND
            --   slash first and leaves `(W-1-j) /`, which splits again into an EMPTY right side.
            let secondSlash := op == "/" && i > 0 && (cs.drop (i-1)).head? == some '/'
            if i > 0 && !secondSlash then
              return some (String.mk (cs.take i), op, String.mk (cs.drop (i + ol)))
    return none
  addLevel (s : String) : ExpM GExpr := do
    -- ⚠⚠ THE CONDITIONAL IS CHECKED **BEFORE** THE `+`/`-` SPLIT, AND IT HAS TO BE.
    --   `splitTop` is depth-aware, so it never cuts inside brackets — but once the bracket rule
    --   has STRIPPED an `(if …)` and re-entered here, the body is bare, and a `-` in either arm is
    --   then a top-level operator.  `if w1 < m-j·w1 then w1 else m-j·w1` was split at `m-j` into
    --   `if w1 < m` and `j·w1 then …`, and the conditional arm below reported "malformed
    --   conditional: if w1 < m" — an error naming a string the author never wrote.
    --   Measured on `Gidney2025.prog`'s `cxCascade((if w1 < m-j·w1 then w1 else m-j·w1), …)`.
    if s.trim.startsWith "if " then powLevel s.trim else
    match splitTop s ["+", "-"] with
    | some (l, "+", r) => return .add (← addLevel l.trim) (← mulLevel r.trim)
    | some (l, "-", r) => return .sub (← addLevel l.trim) (← mulLevel r.trim)
    | _ => mulLevel s
  mulLevel (s : String) : ExpM GExpr := do
    -- ⚠ `//` MUST precede `/`: `GRAMMAR.md` §1 defines FLOOR division, and `GExpr.div` IS
    --   ℕ-floor division, so it needs no constructor — only to be SEEN first.
    -- ⚠ `%` IS LISTED UNSPACED, AND THAT IS THE FIX.  The entry was `" % "`, which matches
    --   only when the author put spaces round it; `GE2021.prog` writes `numMults%2` and
    --   got "unparseable index expression".  `*` was already unspaced for the same reason.
    match splitTop s ["·", "*", " mod ", "%", "//", "/"] with
    | some (l, "·", r)     => return .mul (← mulLevel l.trim) (← powLevel r.trim)
    -- ⚠ `*` and `%` are the ASCII spellings the SHIPPED files use (`program[q: 3*n]`,
    --   `(a * ainv) % N`).  This variant's table listed only `·` and ` mod `, so `3*n` came back
    --   as `unparseable index expression`.
    | some (l, "*", r)     => return .mul (← mulLevel l.trim) (← powLevel r.trim)
    | some (l, "%", r)     => return .mod (← mulLevel l.trim) (← powLevel r.trim)
    | some (l, " mod ", r) => return .mod (← mulLevel l.trim) (← powLevel r.trim)
    | some (l, "//", r)    => return .div (← mulLevel l.trim) (← powLevel r.trim)
    | some (l, "/", r)     => return .div (← mulLevel l.trim) (← powLevel r.trim)
    | _ => powLevel s
  powLevel (s : String) : ExpM GExpr := do
    match splitFirstTop s ["^"] with
    | some (l, _, r) =>
        return .pow (← atom l.trim) (← addLevel r.trim)
    | _ => atom s
  atom (s : String) : ExpM GExpr := do
    let s := s.trim
    if s.isEmpty then throw "empty index expression"
    -- ★ `if x < y then a else b` — the ONE conditional, and it exists for the MULTI-BAND wire map
    --   (`map bands(n, anc)(i) = if i < n then i else anc + (i - n)`).  Always parenthesised by
    --   the printer, so this arm sees it already stripped by the bracket rule below.
    if s.startsWith "if " then
      match (drp s 3).splitOn " then " with
      | [cond, rest] =>
          match cond.splitOn " < " with
          | [x, y] =>
              match rest.splitOn " else " with
              | [a, b] => return .ifLt (← addLevel x.trim) (← addLevel y.trim)
                                       (← addLevel a.trim) (← addLevel b.trim)
              | _ => throw s!"conditional has no `else`: {s}"
          | _ => throw s!"a conditional's test must be `x < y`: {cond}"
      | _ => throw s!"malformed conditional (expected `if x < y then a else b`): {s}"
    if s.startsWith "(" && s.endsWith ")" then return ← addLevel (drpR (drp s 1) 1)
    -- ★★★ A `define` CALL IN ARITHMETIC POSITION — `GRAMMAR.md` §5, expanded HERE (§1c).
    --   ⚠ In the PROGRAM dialect (`ctx = none`) this is a REFUSAL, not an expansion: §9.3 says
    --   "spec functions may not appear in a program body — no `define`, no `bit`, no `Σ`".  Before
    --   this arm the same input said "unparseable index expression", which named nothing.
    -- ★★★ `max(a,b)` / `min(a,b)` — `GRAMMAR.md:39` lists them in the operator table and §9's
    --   own example uses one (`gadget unaryQROMSegCoh[q: max(ctrl+1, …)]`).  ⚠ DESUGARED, NOT NEW
    --   CONSTRUCTORS: `GExpr.ifLt` already exists, so no `match` in the program layer changes.
    --   Legal in a WIRE INDEX, unlike a `define` call, because it is grammar arithmetic.
    if let some (nm, argsS) := asCall s then
      if nm == "max" || nm == "min" then
        match argsS with
        | [x, y] =>
            let a ← addLevel x.trim
            let b ← addLevel y.trim
            return if nm == "max" then .ifLt a b b a else .ifLt a b a b
        | _ => throw s!"`{nm}` takes exactly two arguments: {s}"
    if let some (nm, argsS) := asCall s then
      match ctx with
      | none =>
          throw s!"`{nm}(…)`: a `define` is a SPEC function and may not appear in a program body \
                   or a wire index (`SpecTem/GRAMMAR.md` §9.3) — compute the value in the \
                   `spec` and pass it as a parameter"
      | some c =>
          let args ← argsS.mapM (fun a => addLevel a.trim)
          return ← expandCallE c nm args
    -- ★★★ `c[band]` AS A VALUE — `GRAMMAR.md` §7: *"`c[band]` IS A VALUE, AND IT MAY APPEAR IN
    --   `requires` … in `requires` it is a precondition on records already written, which some
    --   other unit's `measure` produced."*  All three §6 spellings, one node (`GExpr.recBand`):
    --     `c[lo, hi)`        contiguous, stride `1`
    --     `c[lo, hi : s)`    strided — `Gidney2025` writes `c[mBase, mBase+stride*w : stride)`
    --     `c[e]`             one slot, i.e. `lo = e`, `hi = e+1`, stride `1`
    --   ⚠⚠ **IT DOES NOT FIRE IN THE PROGRAM DIALECT** (`ctx = none`).  §9.3 keeps a value that
    --     must be computed out of a circuit, a record SLOT in a body is parsed POSITIONALLY by
    --     `parseSlot` and never through this reader, and a program-side `c[i]` that really is an
    --     array read must go on reading as one.  So the program dialect falls through to the
    --     ARRAY-READ arm below, byte-for-byte as before — no `.prog` changes meaning.
    --   ⚠ IT DOES NOT COLLIDE WITH THE ARRAY-READ ARM either: `c` is not a declarable array name,
    --     it is §6's classical BAND space (the corpus's array declarations are `T`, `Tbar`,
    --     `Tanf`, `Pmod`, `Pm1`, `U`, `V` — checked file-wide), and the band forms `c[lo, hi)` /
    --     `c[lo, hi : s)` end in `)`, which no array read ever does.
    --   ⚠ THE COMMAS AND OPERATORS INSIDE THE BRACKET ARE SAFE: `splitTop` counts `[`/`]` with
    --     `(`/`)`, so `c[a, b + c*d : e)` reaches `atom` whole rather than being cut at its `+`.
    if ctx.isSome && s.startsWith "c[" && (s.endsWith ")" || s.endsWith "]") then
      let inner := drpR (drp s 2) 1
      if s.endsWith "]" then
        let e ← addLevel inner.trim
        return .recBand e (.add e (.lit 1)) (.lit 1)
      else
        match splitTopCommas inner with
        | [a, b] =>
            match splitTop b [":"] with
            | some (hi, _, st) =>
                return .recBand (← addLevel a.trim) (← addLevel hi.trim) (← addLevel st.trim)
            | none =>
                return .recBand (← addLevel a.trim) (← addLevel b.trim) (.lit 1)
        | _ => throw s!"a record band needs `lo, hi` between its brackets                         (`GRAMMAR.md` §6: `c[lo,hi)`, `c[lo,hi : s)`, `c[e]`): {s}"
    if s.endsWith "]" then
      match s.splitOn "[" with
      | [nm, rest] => return .idx nm.trim (← addLevel ((drpR rest 1)))
      | _ => throw s!"malformed array index: {s}"
    if s.all Char.isDigit then
      return .lit s.toNat!
    if s.all (fun c => c.isAlphanum || c == '_') then return .var s
    throw s!"unparseable index expression: {s}"

/-- ★ THE PROGRAM DIALECT'S ARITHMETIC — every wire index, width, argument and slot in this file
    still goes through THIS name, and its behaviour is unchanged.  ⚠ `run' []` DISCARDS the
    recorded-refusal state, and that is sound only because `ctx = none` is the one context in which
    nothing can be recorded (`atom` THROWS on a call there rather than noting it). -/
def parseExpr (s : String) : Except String GExpr := (parseExprIn none s).run' []

/-! ## §2b SPEC PROPOSITIONS — `SpecTem/GRAMMAR.md` §2 and §3

★★★ **ONE GRAMMAR, ONE PARSER.**  This is not a second parser: it is the same file reader, and the
arithmetic inside every comparison is `parseExpr` above — the SAME `GExpr` a wire index is written
in.  A separate expression language for specs is exactly the duplication this project forbids
(`Exercise/Core/SpecAst.lean` header), and it is why `requires` inherits the PROGRAM dialect's
spelling of the arithmetic operators (`·` for `*`, ` mod ` for `%`).

★ PRECEDENCE, loosest first, per `GRAMMAR.md` §3 levels 9-15:
      `∀ v < e .` / `∃ v < e .`   body extends MAXIMALLY RIGHT  (level 15)
      `↔`   non-associative                                     (level 14)
      `→`   RIGHT-associative                                   (level 13)
      `∨`   ⚠ RIGHT-associative here                            (level 12)
      `∧`   ⚠ RIGHT-associative here                            (level 11)
      `¬`   prefix                                              (level 10)
      comparisons, non-associative                              (level 9)

⚠⚠ **THE TWO ⚠ LINES ARE A DELIBERATE DIVERGENCE FROM §3, WHICH SAYS `∧`/`∨` ARE LEFT-ASSOCIATIVE,
AND IT IS FORCED BY WHAT THEY DENOTE.**  Lean's own `∧` and `∨` are RIGHT-associative, so a
left-associative parse of `a ∧ b ∧ c ∧ d ∧ e` would denote `(((a ∧ b) ∧ c) ∧ d) ∧ e` and every
`obtain ⟨h₁, h₂, h₃, h₄, h₅⟩` in the tree would stop working against it — `Exercise/Spec/DJ.lean`
has six such sites.  Associativity is not observable up to `↔`, but it IS observable up to the
DEFINITIONAL equality every consumer of a parsed spec relies on.  `GRAMMAR.md` §3 should be
amended to match; it is recorded here rather than silently ignored.

★ SPELLINGS ACCEPTED.  `GRAMMAR.md`'s preamble mandates Unicode with "no ASCII aliases", and the
Unicode spelling is CANONICAL — it is what `Exercise/Show.lean` prints, so a file that round-trips
is a file written in Unicode.  ASCII aliases (`and or not -> <-> <= >= !=`) are nevertheless
ACCEPTED on input, for one reason: the program sublanguage in these same files is already ASCII
(`for 0 <= i < n:`, `(a >> i) % 2 = 1`, `e != 0`), and a file whose program half is ASCII and whose
spec half refuses ASCII teaches the reader a distinction that does not exist. -/

/-- The six comparisons, LONGEST SPELLING FIRST so `<=` is never read as `<` followed by `=`. -/
private def cmpOps : List (String × CmpOp) :=
  [("<=", .le), (">=", .ge), ("!=", .ne), ("≤", .le), ("≥", .ge), ("≠", .ne),
   ("=", .eq), ("<", .lt), (">", .gt)]

/-- The single top-level comparison of an atom, if there is one. -/
private def splitCmp (s : String) : Option (String × CmpOp × String) := Id.run do
  let cs := s.toList
  let n := cs.length
  let mut depth : Nat := 0
  let mut i : Nat := 0
  for c in cs do
    if c == '(' || c == '[' then depth := depth + 1
    else if c == ')' || c == ']' then depth := depth - 1
    else if depth == 0 && i > 0 then
      for (op, k) in cmpOps do
        let ol := op.length
        if i + ol ≤ n && (String.mk (cs.drop i |>.take ol)) == op then
          return some (String.mk (cs.take i), k, String.mk (cs.drop (i + ol)))
    i := i + 1
  return none

private def hasShift (s : String) : Bool := (s.splitOn ">>").length > 1

/-- ★★★ **A SPECIFICATION PROPOSITION, FROM TEXT.**  Total, `Except`-valued, and it REFUSES: there
    is no arm that returns `SProp.tt` on input it did not understand, because a `requires` that
    silently weakens to `True` is a spec that claims nothing while looking like it claims
    something. -/
partial def parseSProp (ctx : DefCtx) (s : String) : ExpM SProp :=
  topLevel s.trim
where
  /-- Quantifiers sit at level 15 — their body extends MAXIMALLY RIGHT — so they are recognised
      BEFORE any connective is split off. -/
  topLevel (s : String) : ExpM SProp := do
    let s := s.trim
    if s.startsWith "∀" || s.startsWith "∃" then quant s else iffLevel s
  quant (s : String) : ExpM SProp := do
    let isAll := s.startsWith "∀"
    let rest := (drp s 1).trim
    match splitFirstTop rest [" . "] with
    | none => throw s!"a bounded quantifier is `∀ v < e . P` (note the spaced `.`); got: {s}"
    | some (hd, _, body) =>
        match splitFirstTop hd.trim ["<"] with
        | none => throw s!"a quantifier must be BOUNDED — `∀ v < e . P`; got: {s}"
        | some (v, _, b) =>
            let v := v.trim
            unless v.all (fun c => c.isAlphanum || c == '_') && !v.isEmpty do
              throw s!"`{v}` is not a variable name"
            if v == dimVar then
              throw s!"`{dimVar}` is RESERVED (the ambient device width) and may not be a binder"
            let bnd ← parseExprIn (some ctx) b.trim
            let inner ← topLevel body
            return if isAll then .allLt v bnd inner else .exLt v bnd inner
  iffLevel (s : String) : ExpM SProp := do
    match splitFirstTop s ["↔", "<->"] with
    | some (l, _, r) =>
        if (splitFirstTop r ["↔", "<->"]).isSome then
          throw s!"`↔` is NON-associative — parenthesise: {s}"
        return .iff (← impLevel l.trim) (← impLevel r.trim)
    | none => impLevel s
  impLevel (s : String) : ExpM SProp := do
    match splitFirstTop s ["→", "->"] with
    | some (l, _, r) => return .imp (← orLevel l.trim) (← impLevel r.trim)
    | none => orLevel s
  orLevel (s : String) : ExpM SProp := do
    match splitFirstTop s ["∨", " or "] with
    | some (l, _, r) => return .or (← andLevel l.trim) (← orLevel r.trim)
    | none => andLevel s
  andLevel (s : String) : ExpM SProp := do
    match splitFirstTop s ["∧", " and "] with
    | some (l, _, r) => return .and (← notLevel l.trim) (← andLevel r.trim)
    | none => notLevel s
  notLevel (s : String) : ExpM SProp := do
    let s := s.trim
    if s.startsWith "¬" then return .not (← notLevel (drp s 1))
    if s.startsWith "not " then return .not (← notLevel (drp s 4))
    atom s
  atom (s : String) : ExpM SProp := do
    let s := s.trim
    if s.isEmpty then throw "empty proposition"
    if s == "true"  then return .tt
    if s == "false" then return .ff
    if s.startsWith "∀" || s.startsWith "∃" then return ← quant s
    if hasShift s then
      throw s!"`>>` is not readable in a spec yet — `GRAMMAR.md` §1 makes it `a // 2^k`, and \
               `GExpr` has no exact `//`.  Write the division explicitly: {s}"
    match splitCmp s with
    | some (l, op, r) =>
        return .cmp op (← parseExprIn (some ctx) l.trim) (← parseExprIn (some ctx) r.trim)
    | none =>
        -- A parenthesised sub-proposition.  ⚠ The bracket test is only reached when there is NO
        -- top-level comparison, so `(a) < (b)` cannot be mis-stripped into `a) < (b`.
        if s.startsWith "(" && s.endsWith ")" then return ← topLevel (drpR (drp s 1) 1)
        -- ★★★ A `define` CALL IN PROPOSITION POSITION — `GRAMMAR.md` §5's
        --   `Order(a, r, N)`, expanded HERE (§1c).  ⚠ It is reached only when there is NO
        --   top-level comparison, so `f(x) = 1` still parses as the COMPARISON it is, with the
        --   call expanded inside its left operand by `parseExprIn`.
        if let some (nm, argsS) := asCall s then
          let args ← argsS.mapM (fun a => parseExprIn (some ctx) a.trim)
          return ← expandCallP ctx nm args
        throw s!"unparseable proposition: {s}             (expected a comparison, a connective, `true`/`false`, or `∀ v < e . P`)"

/-- ★★★ THE RESERVED RECORD BASE.  A slot index is written 0-BASED and PRIVATE — `c[0]`, `c[i]` —
    and resolves to `recBaseVar + k`, where `recBaseVar` is substituted with the PROGRAM's declared
    qubit width once the whole file is parsed (`program[q: …]` comes last, so it is not known while
    a gadget body is being read).  Same device as `GateLang.idxVar` for map bodies.

    ⚠ WHY A BASE AT ALL, when the author never writes one: the record lives on a WIRE
    (`Com` has no classical store), so slot `0` must not BE qubit `0`.  Resolving the base here is
    what lets the surface say `c[0]` and the term still name a wire disjoint from the data. -/
def recBaseVar : String := "#rec"

/-- Remove the record-base node from every slot, for a GADGET — whose namespace IS 0-based, so the
    base is not `0`, it is ABSENT.  ⚠ Substituting `0` would leave `0 + e`, which is a DIFFERENT
    `GExpr` from `e` and so a different `Circ`; the frozen library entries carry `e`. -/
partial def dropRecBase : Circ → Circ
  | .measure q c => .measure q (match c with | .add (.var v) e => if v == recBaseVar then e else c
                                             | _ => c)
  | .cif c b     => .cif (match c with | .add (.var v) e => if v == recBaseVar then e else c
                                       | _ => c) (dropRecBase b)
  | .cifPar x n c q b => .cifPar x n (match c with | .add (.var v) e => if v == recBaseVar then e else c
                                                   | _ => c) q (dropRecBase b)
  | .ctrl q b    => .ctrl q (dropRecBase b)
  | .embed o b   => .embed o (dropRecBase b)
  | .ite p a b   => .ite p (dropRecBase a) (dropRecBase b)
  | .seq a b     => .seq (dropRecBase a) (dropRecBase b)
  | .forRange v lo hi b => .forRange v lo hi (dropRecBase b)
  | .forRangeH v lo hi b => .forRangeH v lo hi (dropRecBase b)
  | .forRangeDown v hi b => .forRangeDown v hi (dropRecBase b)
  | c => c

/-- The same, for a declared `c: K`. -/
def dropRecBaseE : GExpr → GExpr
  | .add (.var v) e => if v == recBaseVar then e else .add (.var v) e
  | e => e

/-- ★★★ **A CLASSICAL REGISTER SLOT: `c[k]`.**  The one place the surface may name the classical
    index space, and the only form accepted after `measure … ->` and after `when`.

    ★ `k` IS 0-BASED AND LOCAL.  The register is PRIVATE to the unit and `c: K` is that unit's own
    width, so a gadget never has to know what its caller measured.  A base parameter appears in a
    `.prog` file ONLY where a gadget is instantiated more than once (MeasAdder's `n` release cells,
    Lookup's recursion) — there it is ALLOCATION, not layout, and the program passes `0`.

    ⚠ THE BRACKET IS NOT AN ARRAY READ.  `parseExpr` turns any `nm[i]` into `GExpr.idx nm i`, the
    array-parameter form (`LookupLegacy.prog` uses a genuine one).  Parsing slots HERE, positionally,
    rather than through `parseExpr` is what keeps the two apart: `c[k]` is a register address in
    exactly two syntactic positions and an ordinary array read nowhere. -/
private def parseSlot (s : String) : Except String GExpr := do
  let t := s.trim
  if !(t.startsWith "c[" && t.endsWith "]") then
    throw s!"expected a classical register slot `c[k]`, got `{t}`"
  return .add (.var recBaseVar) (← parseExpr (drpR (drp t 2) 1))

private def argsOf (inside : String) : Except String (List GExpr) :=
  (splitCommas inside).mapM parseExpr

/-! ## §3 Predicates — with a real `not`

`GPred` has three constructors and no negation, so `not` is realised by SWAPPING the branches of
the `Circ.ite` it guards (`if not p: a else: b` ⟹ `ite p b a`).  That is why `parsePred` returns a
polarity bit rather than a negated predicate: the language gains `not` without `GPred` gaining a
constructor, and `unless` disappears as a keyword. -/

/-- `(predicate, negated?)`. -/
partial def parsePred (s : String) : Except String (GPred × Bool) := do
  -- ⚠ `GRAMMAR.md:540` moved the surface to Unicode; the arms below test ASCII (`!= 0`).
  --   `MeasAdder.prog`'s `i ≠ 0` was refused for that reason alone.
  let s := ((s.trim.replace "≠" "!=").replace "≤" "<=").replace "≥" ">="
  if s.startsWith "not " then
    let (p, n) ← parsePred (drp s 4)
    return (p, !n)
  -- ★★★ `(e >> k) % 2 = 1` — THE BIT TEST, WRITTEN AS ARITHMETIC.
  --
  -- This used to be spelled `bit k of e`, and that phrasing is AMBIGUOUS: it does not say which
  -- end `k` counts from, and a reader has to know that `GPred.testBit` is `Nat.testBit`, which is
  -- LSB-indexed.  The arithmetic form says it: `>>` is a right shift, `% 2` takes the low bit, so
  -- `(5 >> 2) % 2 = 1` is the bit worth 4 in `0b101`.  There is nothing left to guess.
  --
  -- ⚠ THE EMITTED TERM IS UNCHANGED.  This is not an approximation of `testBit`, it IS it:
  -- `Nat.testBit e k = decide ((e / 2 ^ k) % 2 = 1)` is a Mathlib theorem
  -- (`Nat.testBit_to_div_mod`), pinned here as `Exercise.Parser.testBit_is_shift_mod`.  So the
  -- surface got unambiguous without a single downstream proof moving.
  if s.endsWith "% 2 = 1" then
    match (drpR s 7).trim with
    | body =>
      let inner := if body.startsWith "(" && body.endsWith ")" then drpR (drp body 1) 1 else body
      match inner.splitOn ">>" with
      | [e, k] => return (.testBit (← parseExpr e.trim) (← parseExpr k.trim), false)
      | _ => throw s!"a bit test is `(e >> k) % 2 = 1`; got `{s}`"
  if s.endsWith "% 2 = 0" then
    match (drpR s 7).trim with
    | body =>
      let inner := if body.startsWith "(" && body.endsWith ")" then drpR (drp body 1) 1 else body
      match inner.splitOn ">>" with
      | [e, k] => return (.testBit (← parseExpr e.trim) (← parseExpr k.trim), true)
      | _ => throw s!"a bit test is `(e >> k) % 2 = 0`; got `{s}`"
  if s.endsWith "!= 0" then return (.nonzero (← parseExpr ((drpR s 4))), false)
  if s.endsWith "= 0"  then return (.isZero  (← parseExpr ((drpR s 3))), false)
  if s.startsWith "bit " then
    throw s!"`bit k of e` is gone — it did not say which end `k` counts from.  Write the              arithmetic: `(e >> k) % 2 = 1`, where `>>` is a RIGHT shift, so `k = 0` is the              least significant bit."
  throw s!"unparseable predicate: {s}             (expected `(e >> k) % 2 = 1`, `e = 0`, `e != 0`, or `not p`)"

/-- ★★★ **THE SUGAR IS THE DEFINITION, NOT AN APPROXIMATION OF IT.**  `(e >> k) % 2 = 1` and
    `GPred.testBit e k` are the same predicate, so replacing the ambiguous `bit k of e` spelling
    with arithmetic moved NOTHING downstream.  Pinned rather than asserted. -/
theorem testBit_is_shift_mod (e k : Nat) : e.testBit k = decide ((e / 2 ^ k) % 2 = 1) :=
  Nat.testBit_eq_decide_div_mod_eq

/-! ## §4 Wire maps at a use site -/

/-- The reserved local index of a map body. -/
private def idxV : GExpr := .var idxVar

/-- Parse a map USE, `name(a₁, …, aₖ)`, against the file's map table. -/
private def useMap (maps : List MapDef) (t : String) : Except String MapExpr := do
  let t := t.trim
  unless t.endsWith ")" do throw s!"malformed placement: {t}  (expected `name(args)`)"
  match t.splitOn "(" with
  | nm :: restParts =>
      let inside := drpR (String.intercalate "(" restParts) 1
      let nm := nm.trim
      let args ← argsOf inside
      match maps.find? (fun m => m.name == nm) with
      | none   => throw s!"unknown map `{nm}` — declare it with `map {nm}(...)(i) = ...`"
      | some m =>
          if m.params.length != args.length then
            throw s!"map `{nm}` expects {m.params.length} argument(s), got {args.length}"
          else
            -- ⚠ `MapExpr.subst` filters `#i` out of the substitution, so the local index can
            --   never be captured by an argument that happens to be named `#i`.
            -- ★ AND THE RESULT IS NORMALISED.  `Exercise.Core.normE` is ℕ-sound
            --   (`normE_eval`: it changes no value in any environment), and it is what makes
            --   `@ shift(0)` and `@ id()` the SAME TERM — `0 + #i` folds to `#i`, which is
            --   `MapExpr.idM` exactly.  Without it a placement at offset zero would be a
            --   different circuit from no placement at all, which is false and would have
            --   forced every "placed at 0" call to be written the other way.
            return normM (m.body.subst (m.params.zip args))
  | _ => throw s!"malformed placement: {t}"
where
  normM : MapExpr → MapExpr
    | .gen e    => .gen (normE e)
    | .table es => .table (es.map normE)

/-! ## §5 Statements

⚠ ONE block rule: a block opens with a trailing `:` and nothing else.  The previous grammar had
TWO openers (`:` and ` do`), and testing only for `:` silently dropped every loop into the leaf
path — a defect its own acceptance harness caught, on 3 of 5 files. -/

/-- Net unclosed `(`/`[` on a line. -/
private def netOpen (s : String) : Int :=
  s.toList.foldl (fun acc ch =>
    if ch == '(' || ch == '[' then acc + 1
    else if ch == ')' || ch == ']' then acc - 1
    else acc) 0

/-- ★★★ **A WRAPPED STATEMENT - THE ONE RULE THAT MAKES IT DECIDABLE.**

A statement whose brackets are still OPEN cannot have ended, so the next line continues it.  That
is the whole rule, and it is why continuation is unambiguous even though blocks are delimited by
INDENTATION: a nested block is only ever opened by a line ending in `:`, and such a line is
bracket-balanced.  No text can be read both ways.

⚠ WITHOUT IT THE TWO LARGEST CORPUS FILES DO NOT PARSE.  `GE2021.prog` and `Gidney2025.prog`
call gadgets with fifteen-odd arguments and wrap them; the continuation line is indented FURTHER
than the call, so the reader met it as a nested block (`unparseable statement: gLoop3(...`).  The
`params` header had the same disease and was fixed corpus-side by repeating the keyword; a
STATEMENT has no keyword to repeat, so the rule has to live here. -/
private partial def joinOpenBrackets (t : String) (rest : List String) : String × List String :=
  if netOpen t ≤ 0 then (t, rest)
  else match rest with
    | []      => (t, [])          -- unterminated: hand on so the real parser names the fault
    | l :: ls => joinOpenBrackets (t ++ " " ++ (stripComment l).trim) ls

/-- Does this line OPEN a new top-level unit?  The guard that stops `joinHeaderLine` from
    swallowing the rest of the file when a header is genuinely malformed. -/
private def opensUnit (t : String) : Bool :=
  t.startsWith "gadget " || t.startsWith "program" || t.startsWith "spec "

/-- ★★★ **A WRAPPED BLOCK HEADER.**  Brackets alone are not enough: a `gadget`/`program` header
ends with `:`, and its three parts (`[widths]`, `(formals)`, `:`) can each sit on their own line.
`Gidney2025.prog`'s `ventPhaseup` has exactly that shape, and its brackets BALANCE at the end of
the second line while the header is still incomplete - joining on brackets alone stopped there and
handed the width reader a header with no formals. -/
private partial def joinHeaderLine (t : String) (rest : List String) : String × List String :=
  if netOpen t ≤ 0 && t.endsWith ":" then (t, rest)
  else match rest with
    | []      => (t, [])
    | l :: ls =>
        let nxt := (stripComment l).trim
        if nxt.isEmpty then joinHeaderLine t ls
        else if opensUnit nxt then (t, l :: ls)
        else joinHeaderLine (t ++ " " ++ nxt) ls

private partial def parseBlock (maps : List MapDef) (ind : Nat) :
    List String → Except String (Circ × List String)
  | [] => return (Circ.skip, [])
  | ls@(l :: rest) => do
    let body := stripComment l
    if body.trim.isEmpty then return ← parseBlock maps ind rest
    if indentOf body < ind then return (Circ.skip, ls)
    let (t, rest) := joinOpenBrackets body.trim rest
    let (stmt, rem) ← parseOne maps ind t rest
    let (more, rem') ← parseBlock maps ind rem
    return (if more == Circ.skip then stmt else Circ.seq stmt more, rem')
where
  parseOne (maps : List MapDef) (ind : Nat) (t : String) (rest : List String) :
      Except String (Circ × List String) := do
    ------------------------------------------------------------------ BLOCK FORMS
    if t.endsWith ":" then
      let head := (drpR t 1).trim
      let (inner, rem) ← parseBlock maps (ind + 1) rest
      -- ★★★ `when c[k]:` — THE RUNTIME BRANCH, ON A NAMED CLASSICAL REGISTER SLOT.
      -- It used to be `when q:`, taking a WIRE, with a header comment explaining that the record
      -- and the qubit are the same index.  That was true of the rail but it made the surface
      -- SILENT about the thing a reader most needs to know: which stored bit is being tested.
      -- `Circ.cif` reads `St.c` — the CLASSICAL array, disjoint from `St.q` (`GateLang.lean`
      -- §`runAt`) — so the slot really is a register index, and now it is written as one.
      -- ★★★ `when ⊕ v < n . (c[k] ∧ P):` — THE RECORD-PARITY GUARD
      --   (`docs/design/RECORD_PARITY_GUARD.md` §2).  Runs the body once iff
      --   `⊕_{v<n} (c[k(v)] ∧ P(v)) = 1`.  `Circ.cifPar`'s meaning is PER RECORD, which is that
      --   parity exactly when the body is an involution that does not read `v` — so the body is
      --   restricted to one `X`, `Z`, `CX` or `CZ` not mentioning `v`, and a negated predicate
      --   (`GPred` has no negation) is refused rather than approximated.
      if head.startsWith "when ⊕" then
        let spec := (drp head 6).trim
        match spec.splitOn " . " with
        | bnd :: guardParts =>
            let guard := (String.intercalate " . " guardParts).trim
            let (vn, nE) ← match bnd.splitOn "<" with
              | [v, n] => pure (v.trim, ← parseExpr n.trim)
              | _ => throw s!"a record parity binds `v < n`: `when ⊕ v < n . (c[k] ∧ P):`, got `{head}`"
            if vn.isEmpty then throw s!"a record parity needs a binder: {head}"
            let g := if guard.startsWith "(" && guard.endsWith ")" then (drpR (drp guard 1) 1).trim else guard
            let (slotS, predS) := match g.splitOn "∧" with
              | [s] => (s.trim, "")
              | s :: ps => (s.trim, (String.intercalate "∧" ps).trim)
              | [] => ("", "")
            let slot ← parseSlot slotS
            let pr ← if predS.isEmpty then pure (GPred.nonzero (.lit 1)) else do
              let (pr, neg) ← parsePred predS
              if neg then throw s!"a record-parity predicate must be positive (`GPred` has no negation): `{predS}`"
              pure pr
            let involutive := match inner with
              | .X _ | .CX _ _ | .Rz _ (.lit 0) | .ctrl _ (.Rz _ (.lit 0)) => true
              | _ => false
            unless involutive do
              throw s!"the body of a record parity must be ONE `X`, `Z`, `CX` or `CZ` (an involution) — got another form under `{head}`"
            if (inner.freeVars []).contains vn then
              throw s!"the body of `{head}` reads its binder `{vn}`: the parity guard runs the body ONCE, so it cannot depend on the record index"
            return (Circ.cifPar vn nE slot pr inner, rem)
        | [] => throw s!"malformed record parity: {head}"
      if head.startsWith "when " then
        return (Circ.cif (← parseSlot (drp head 5)) inner, rem)
      -- the old spelling is a parse error that names its replacement
      if head.startsWith "when" && !(head.startsWith "when c[") then
        throw s!"`when` reads a CLASSICAL REGISTER SLOT — write `when c[k]:`, not `{head}`"
      -- `ctrl q:` — quantum control.
      if head.startsWith "ctrl " then
        return (Circ.ctrl (← parseExpr (drp head 5)) inner, rem)
      -- ★★★ `inv:` IS GONE, AND SO IS THE BLOCK FORM.  Reversal is now a property of a CALL
      -- (`uncompute g(...) @ m(...)`, below), for two reasons that are not stylistic:
      --   (1) `Circ.reverse` cannot produce the adjoint of an `Rz` — the sign in
      --       `diag(1, e^{−iπ/2^k})` is fixed — so a reversed region must be CHECKED
      --       `reverseOk`.  On a call the checker can do that: it knows the callee and can
      --       close over its body transitively.  On an arbitrary block it could too, but
      --       the block form had no need to exist once the call form did.
      --   (2) an `inv:` block reversed SOURCE; a reversed call reverses the INLINED body,
      --       which is the only order that gets a nested call's direction right.
      if head == "inv" then
        throw "`inv:` is gone — reverse a CALL instead: `uncompute g(args) @ m(args)`"
      -- `@ shift(e):` — a PLACED BLOCK.  Only `shift` is expressible: `Circ.embed` is a
      -- translation and nothing else, which `Lang/EmbedIsAMap.lean`'s `MapTranslatesBy` is
      -- exactly the statement of.  A `table`/permutation map on a block is REFUSED rather than
      -- silently approximated.
      -- WARNING: **THE PLACED BLOCK IS ILL SYNTAX -- OWNER RULING, 2026-08-31.**  `@ map` is a
      -- POSTFIX on a gadget CALL (`GRAMMAR.md:645`: "`f(a) @ id()` is `(f(a)) @ (id())`"),
      -- never a prefix header over a region.  It was accepted here as an undocumented extension
      -- and used at 16 sites; all 16 are now written the supported way, and this production
      -- REFUSES so the form cannot come back silently.
      --
      -- THE REWRITE IS MECHANICAL AND NEEDS NO NEW CONSTRUCT.  To place a region at `base`:
      --     a CALL keeps its arguments and takes the map      `g(args) @ shift(base)`
      --     a GATE adds the offset to each of its WIRES       `CX(base+a, base+b)`
      --     a RECORD SLOT is NOT shifted -- a placement addresses qubits, and the `c` register
      --       is global (`Circ.place`'s `.measure`/`.cif` arms leave it alone).
      if head.startsWith "@ " then
        throw ("a placed BLOCK is not syntax: `@ map` is a POSTFIX on a gadget call. Put the map on the call (`g(args) @ shift(base)`) and add the offset to each gate wire (`CX(base+a, base+b)`); record slots are NOT shifted. Got: " ++ head)
      -- `for lo <= v < hi:` / `for lo < v < hi:` / `for lo <= v < hi headfirst:`
      --                    / `for hi > v >= 0:`
      if head.startsWith "for " then
        let d := (drp head 4).trim
        -- ⚠ `GRAMMAR.md:540`: "Both are now the Unicode form: `for 0 ≤ i < n:`".  The splitter
        --   below splits on `"<"`, so the Unicode form yielded TWO parts and every corpus file
        --   was refused.
        let d := (d.replace "≤" "<=").replace "≥" ">="
        -- descending: `for hi > v >= 0`
        if d.endsWith ">= 0" then
          match (drpR d 4).splitOn ">" with
          | [hi, vn] => return (Circ.forRangeDown vn.trim (← parseExpr hi) inner, rem)
          | _ => throw s!"malformed descending loop: {head}  (expected `for hi > v >= 0:`)"
        let (d, headFirst) := if d.endsWith " headfirst" then ((drpR d 10).trim, true) else (d, false)
        -- ascending: `lo <= v < hi` or `lo < v < hi`
        match d.splitOn "<" with
        | [lo, mid, hi] =>
            -- `lo <= v < hi` splits as ["lo ", "= v ", " hi"]; `lo < v < hi` as ["lo ", " v ", " hi"]
            let m := mid.trim
            let loRaw ← parseExpr lo
            -- ★ `lo < v < hi` is SUGAR for `(lo+1) <= v < hi`, and it is desugared HERE so the
            --   emitted `Circ.forRange` always carries the bound the reader wrote.
            let (loE, vn) :=
              if m.startsWith "=" then (loRaw, (drp m 1).trim)
              else (GExpr.add loRaw (.lit 1), m)
            let hiE ← parseExpr hi
            return (if headFirst then Circ.forRangeH vn loE hiE inner
                    else Circ.forRange vn loE hiE inner, rem)
        | _ => throw s!"malformed loop: {head}  (expected `for lo <= v < hi:`)"
      -- `if p:` with an optional `else:` at the SAME indent.  `if not p:` swaps the branches.
      if head.startsWith "if " then
        let (p, neg) ← parsePred (drp head 3)
        let mk (a b : Circ) := if neg then Circ.ite p b a else Circ.ite p a b
        match rem with
        | e :: rest' =>
            let eb := stripComment e
            if indentOf eb == ind && eb.trim == "else:" then
              let (elseC, rem') ← parseBlock maps (ind + 1) rest'
              return (mk inner elseC, rem')
            else return (mk inner Circ.skip, rem)
        | [] => return (mk inner Circ.skip, rem)
      throw s!"unknown block header: {head}"
    ------------------------------------------------------------------ LEAF FORMS
    -- ★★★ `measure q -> c[k]` — BOTH INDICES ARE WRITTEN.  Which qubit is measured, and which
    -- classical register slot stores the outcome.  Neither is inferred and neither is optional.
    if t.startsWith "measure " then
      let body := (drp t 8).trim
      -- ⚠ `GRAMMAR.md:540`: the measure arrow is `↦`.
      match (body.replace "↦" "->").splitOn "->" with
      | [qs, cs] => return (Circ.measure (← parseExpr qs.trim) (← parseSlot cs.trim), rest)
      | _ =>
        throw s!"`measure` must say where the outcome goes — write `measure {body} -> c[k]`.                   The qubit and the classical slot are different indices and the program must                  name both."
    -- `g(args) @ map(margs)` — a PLACED CALL.  ★ THE PLACEMENT IS MANDATORY (see the leaf-form
    -- refusal at the end of this function): a call with no `@` says nothing about which of the
    -- caller's wires the callee's local wires land on, which is the whole question a call raises.
    if let some k := (t.splitOn " @ ")[1]? then
      let callPart := ((t.splitOn " @ ")[0]!).trim
      let m ← useMap maps k
      -- ★★★ `uncompute g(args) @ m(args)` — THE CALL, RUN BACKWARDS.  This is the ONLY way to
      -- reverse anything, and it is a modifier on a CALL rather than a block or a node because
      -- the direction then rides on the callee's NAME (`!rev!g`) and is resolved where the body
      -- arrives.  See `GateLang.lean` §7c for why that ordering is the only correct one.
      let (callPart, rev) :=
        if callPart.startsWith "uncompute " then ((drp callPart 10).trim, true)
        else (callPart, false)
      match callPart.splitOn "(" with
      | nm :: restParts =>
          let inside := drpR (String.intercalate "(" restParts) 1
          let nm := nm.trim
          if rev then return (Circ.callRev nm (← argsOf inside) m, rest)
          -- ★★★ **A PURE SHIFT DESUGARS TO `embed`, AND THAT IS THE CANONICAL FORM.**
          --
          -- `@ shift(b)` on a call means "place the callee at offset `b`" -- which is exactly what
          -- `Circ.embed b` is, and `embed` is the node every rail already handles: `toGate?` shifts
          -- at its own `.embed` arm, `toBaseCom`/`runAt`/`denote` agree on it, and the proofs
          -- `show` it (`Audit/Vanilla/Proof.lean` `modMulMCP_toGate`).
          --
          -- ⚠⚠ WITHOUT THIS THE ELABORATION SILENTLY CHANGES SHAPE.  `Circ.instantiate`'s `.call`
          -- arm is `(Circ.place m body).getD (.call n args m)`: `place` DISTRIBUTES the offset into
          -- every leaf where `embed` WRAPS.  The two agree semantically but not structurally, so
          -- routing a shift through `place` breaks every `show` that names the wrapper -- and
          -- worse, `place` can REFUSE, in which case `.getD` quietly leaves the call un-inlined.
          --
          -- ⚠ `@ id()` is NOT a shift and stays a plain call: `embed 0` would be noise.  A
          -- non-shift map (a `table`) also stays, because only a shift IS a window.
          let args ← argsOf inside
          match m with
          | .gen (.add off i) =>
              if i == idxV then return (Circ.embed off (Circ.call nm args .idM), rest)
              else if off == idxV then return (Circ.embed i (Circ.call nm args .idM), rest)
              else return (Circ.call nm args m, rest)
          | _ => return (Circ.call nm args m, rest)
      | _ => throw s!"malformed placed call: {t}"
    -- `uncompute` without a placement is the same refusal as a bare call, said precisely.
    if t.startsWith "uncompute " then
      throw s!"`uncompute` needs a placement too — write `uncompute g(…) @ <map>(…)`: {t}"
    if t.endsWith ")" then
      match t.splitOn "(" with
      | nm :: restParts =>
          let inside := drpR (String.intercalate "(" restParts) 1
          let nm := nm.trim
          if nm == "X"  then return (Circ.X  (← parseExpr inside), rest)
          if nm == "H"  then return (Circ.H  (← parseExpr inside), rest)
          if nm == "Z"  then return (Circ.Rz (← parseExpr inside) (.lit 0), rest)
          if nm == "CX" then
            match ← argsOf inside with
            | [a, b] => return (Circ.CX a b, rest)
            | _ => throw s!"CX needs 2 arguments: {t}"
          if nm == "CCX" then
            match ← argsOf inside with
            | [a, b, c] => return (Circ.CCX a b c, rest)
            | _ => throw s!"CCX needs 3 arguments: {t}"
          if nm == "CZ" then
            match ← argsOf inside with
            | [a, b] => return (Circ.ctrl a (Circ.Rz b (.lit 0)), rest)
            | _ => throw s!"CZ needs 2 arguments: {t}"
          if nm == "Rz" then
            match ← argsOf inside with
            | [q, k] => return (Circ.Rz q k, rest)
            | _ => throw s!"Rz needs 2 arguments (`Rz(q, k)`, phase exp(-iπ/2^k)): {t}"
          -- ★★★★★ **A GADGET CALL WITHOUT A PLACEMENT IS REFUSED — OWNER RULING, 2026-08-22:
          --   "@ map is a must!!  It cannot be omitted anywhere when calling a gadget."**
          --
          --   A bare `g(args)` does not say which of the caller's wires the callee's local wires
          --   land on — the one question a call raises.  There is NO default.
          --
          --   ⚠ THIS WAS BRIEFLY RELAXED, AND THE RELAXATION IS REVERTED.  `GRAMMAR.md` §9.5
          --   had claimed "`@ id()` may be OMITTED; a bare call means identity placement", which
          --   contradicted §9.2's "mandatory placement" — and the permissive reading won only
          --   because the corpus had been written against it.  Silently supplying `MapExpr.idM`
          --   is exactly the hazard `@map`-is-semantics names: an unwritten placement is an
          --   UNCHECKED one, and a mis-landing would look like a correct program.  All 243 bare
          --   calls in `FormalRV/QParamSpec/QParam/*.prog` now write `@ id()`, and the five
          --   `Exercise/programs/*.prog` files always did.
          throw s!"a gadget call needs a PLACEMENT — write `{nm}(…) @ id()`, or the map that says \
                   where the callee's wires land.  `@ map` is mandatory (`GRAMMAR.md` §9.2): a \
                   bare call says nothing about which of this unit's wires the callee occupies, \
                   and there is no silent default.  Got: {t}"
      | _ => throw s!"malformed invocation: {t}"
    throw s!"unparseable statement: {t}"

/-! ## §6 The file -/

/-- `gadget name[q: W, c: K](p₁, …, pₖ):` — the header line.  `c:` defaults to `0`. -/
private def parseGadgetHead (t : String) : Except String (String × List String × GExpr × GExpr) := do
  let t := (drpR (drp t 7).trim 1).trim          -- after "gadget ", before ":"
  -- ⚠ SPLIT AT THE `(` THAT FOLLOWS THE `]`, NOT THE FIRST ONE.  A width expression may contain
  -- parentheses — `GExpr.pretty` prints `pow` as `2^(d)` — so splitting on the first `(` tore
  -- `c: cb+2^(d)-1` in half and reported a malformed header.  Caught by the Lookup round-trip.
  let cs := t.toList
  let close := (cs.zipIdx.filter (fun p => p.1 == ']')).getLast?.map Prod.snd
  let cut := match close with
    | some i => (cs.zipIdx.filter (fun p => p.1 == '(' && p.2 > i)).head?.map Prod.snd
    | none   => (cs.zipIdx.filter (fun p => p.1 == '(')).head?.map Prod.snd
  match cut with
  | some i =>
      let decl := String.ofList (cs.take i)
      let ps   := String.ofList (cs.drop (i + 1))
      let params := splitCommas (drpR ps.trim 1)
      let decl := decl.trim
      unless decl.endsWith "]" do
        throw s!"gadget `{decl}` has no width declaration — write `gadget {decl}[q: <expr>](…):`"
      match decl.splitOn "[" with
      | [nm, fields] =>
          let mut w : Option GExpr := none
          let mut c : GExpr := .lit 0
          for fld in splitCommas (drpR fields 1) do
            if fld.startsWith "q:" then w := some (← parseExpr (drp fld 2))
            -- ★ `c: K` IS BASED THE SAME WAY THE SLOTS ARE, so the range check compares like with
            --   like.  The author writes the LOCAL count `K`; the term carries `#rec + K`, and
            --   `slot < width` reduces to `k < K` in the unit's own 0-based namespace.
            else if fld.startsWith "c:" then
              c := .add (.var recBaseVar) (← parseExpr (drp fld 2))
            else throw s!"unknown gadget field `{fld}` (expected `q:` or `c:`)"
          match w with
          | none    => throw s!"gadget `{nm.trim}` declares no `q:` width"
          | some wE => return (nm.trim, params, wE, c)
      | _ => throw s!"malformed gadget declaration: {decl}"
  | none => throw s!"malformed gadget header: {t}"

/-- `map name(p₁, …, pₖ)(v) = <expr>` or `map name(p₁, …) = [e₁, …, eₘ]`.

    ★ THE BINDER IS RENAMED TO `GateLang.idxVar` (`#i`) HERE.  A map body is a function of the
    LOCAL WIRE, and `MapExpr.apply` substitutes `#i`; `#i` cannot be written in a `.prog` file
    (`parseExpr`'s atom rule admits only alphanumerics and `_`), so the binder name in the source
    is arbitrary and unforgeable at the same time. -/
private def parseMapDef (t : String) : Except String MapDef := do
  match (drp t 4).splitOn "=" with
  | [lhs, rhs] =>
      let lhs := lhs.trim
      let rhs := rhs.trim
      -- the generator form ends in a `(v)` binder; the table form has none
      let (headPart, binder) :=
        if lhs.endsWith ")" then
          match lhs.splitOn "(" with
          | parts@(_ :: _ :: _ :: _) =>
              -- `nm(p…)(v)` — three or more parts after splitting on '('
              let last := parts[parts.length - 1]!
              (String.intercalate "(" (parts.take (parts.length - 1)), some (drpR last 1).trim)
          | _ => (lhs, none)
        else (lhs, none)
      match headPart.splitOn "(" with
      | [nm, ps] =>
          let params := splitCommas (drpR ps.trim 1)
          if let some v := binder then
            let e ← parseExpr rhs
            return { name := nm.trim, params := params, body := .gen (e.subst [(v, .var idxVar)]) }
          else
            unless rhs.startsWith "[" && rhs.endsWith "]" do
              throw s!"map `{nm.trim}` has no `(i)` binder, so its body must be a table `[…]`: {rhs}"
            return { name := nm.trim, params := params,
                     body := .table (← (splitCommas (drpR (drp rhs 1) 1)).mapM parseExpr) }
      | _ => throw s!"malformed map header: {lhs}"
  | _ => throw s!"malformed map definition (expected one `=`): {t}"

/-! ### A `spec` BLOCK

⚠ `parseBlock` is `Circ`-valued and cannot be reused: a spec block's lines are not statements.
Rather than widen its return type — which would put a spec-shaped hole in every circuit arm — the
LINES are collected here and read separately.  This is the only generic line collector in the file
and it exists for exactly that reason. -/

/-- Take the lines indented at least `ind`, stopping at the first line that is not.  Blank and
    comment-only lines are dropped (they belong to neither side). -/
private def takeIndented (ind : Nat) : List String → List String × List String
  | [] => ([], [])
  | l :: rest =>
      let body := stripComment l
      if body.trim.isEmpty then takeIndented ind rest
      else if indentOf body < ind then ([], l :: rest)
      else
        let (inner, rem) := takeIndented ind rest
        (body.trim :: inner, rem)

/-- The `GRAMMAR.md` §7 lines this reader still does not read.  ⚠ They are SKIPPED here only
    because `QParamParser` owns them (see the arm in `parseSpecBlock`).

    ⚠⚠ **`assumes` AND `ensures` ARE NO LONGER IN THIS LIST.**  They carry §6's state language, and
    §6 already has a reader — `QParamParser.parseAssertion`.  Skipping them here meant a malformed
    assertion in a shipped `.prog` was invisible on the PROGRAM rail: the file parsed clean with the
    line dropped, which is precisely the "a spec that promises less than it appears to" vacuity this
    list was written to prevent. -/
private def specLinesNotYet : List String := ["outcomes", "resource", "∀", "∃"]

/-! ### A `define` DECLARATION — `SpecTem/GRAMMAR.md` §5 -/

/-- The index of the `)` matching the `(` at `i`. -/
private def matchParen (cs : List Char) (i : Nat) : Option Nat := Id.run do
  let mut depth : Nat := 0
  let mut j := i
  for c in cs.drop i do
    if c == '(' then depth := depth + 1
    else if c == ')' then
      depth := depth - 1
      if depth == 0 then return some j
    j := j + 1
  return none

/-- ★★★ `define f(x, …) = e` — ONE DECLARATION.

    ⚠ **THE SPLIT IS AT THE `=` AFTER THE HEADER'S `)`, NOT AT THE FIRST `=`.**  A body is very
    often a proposition and a proposition very often contains `=`:
    `define Order(a, r, N) = 0 < r ∧ a^(r) mod N = 1 ∧ …` has three of them.  Splitting on the
    first `=` after the formals is what keeps the body whole.

    ★ **WHICH KIND OF BODY IS DECIDED BY READING IT, AND THE TIE IS BROKEN BY REFUSALS.**
    `GRAMMAR.md` §5 lists arithmetic and propositional bodies in one production and gives no
    marker, so the body is parsed as a proposition first and as arithmetic second.  ⚠ A BARE CALL
    (`define c2(i) = carryIdx(i)`) parses BOTH ways — as a proposition it is a kind error, as
    arithmetic it is correct — so the reading that RECORDS NO REFUSAL wins.  Without that rule a
    one-line alias of an arithmetic `define` would be accepted as a false proposition. -/
private def parseDefineDecl (defs : List DefineDecl) (allNames : List String) (t : String)
    : ExpM DefineDecl := do
  let hd := (drp t 7).trim                                   -- after "define "
  let cs := hd.toList
  let some iOpen := (cs.zipIdx.filter (fun p => p.1 == '(')).head?.map Prod.snd
    | throw s!"a `define` needs an argument list — `define f(x, …) = e`; got: {t}"
  let name := (String.mk (cs.take iOpen)).trim
  unless isIdent name do
    throw s!"`{name}` is not a name a `define` may take (`GRAMMAR.md` §4); got: {t}"
  let some iClose := matchParen cs iOpen
    | throw s!"`define {name}`: the argument list is not closed; got: {t}"
  let formals := splitTopCommas (String.mk (cs.drop (iOpen + 1) |>.take (iClose - iOpen - 1)))
  let after := (String.mk (cs.drop (iClose + 1))).trim
  -- ⚠ §5's AMPLITUDE-RETURNING form `define l1Update(n, s, α)(x) = …` needs `amps`, which PHASE 1
  --   does not read at all.  Refused by name rather than mis-read as a nullary second header.
  if after.startsWith "(" then
    throw s!"`define {name}(…)(x) = …`: the amplitude-returning form of `GRAMMAR.md` §5 needs \
             an `amps` declaration, which is NOT READ yet.  Refusing rather than dropping the \
             second binder"
  unless after.startsWith "=" do
    throw s!"`define {name}` has no `= <body>`; got: {t}"
  let bodyS := (drp after 1).trim
  if bodyS.isEmpty then throw s!"`define {name}` has an empty body"
  let ctx : DefCtx := { defs := defs, allNames := allNames, self := name
                      , unit := "define " ++ name }
  let st ← get
  let asProp := (parseSProp ctx bodyS).run st
  let asExpr := (parseExprIn (some ctx) bodyS).run st
  match asProp, asExpr with
  | .ok (p, stP), .ok (e, stE) =>
      -- both readings parse: take the one that records no refusal (see the docstring)
      if stP.length == st.length then
        set stP; return { name := name, formals := formals, body := .prop p }
      else
        set stE; return { name := name, formals := formals, body := .expr e }
  | .ok (p, stP), .error _ => set stP; return { name := name, formals := formals, body := .prop p }
  | .error _, .ok (e, stE) => set stE; return { name := name, formals := formals, body := .expr e }
  | .error ep, .error ee =>
      throw s!"`define {name}`: the body reads neither as a proposition nor as arithmetic.\n\
               as a proposition: {ep}\n               as arithmetic:    {ee}"

/-- ★★ **THE NAMES A `∀`/`∃` PREFIX LINE BINDS.**  A spec block may open with its binders on
their own line — `∀ i < P + 1 . ∀ y < 2^m . ∀ x0 < 2^D .` — and that prefix scopes over the whole
triple, `requires` included.  The line is skipped as a spec line (`specLinesNotYet`), so without
this its names were simply LOST and the precondition read them as free, i.e. as `0`.

Each fragment is the text after a `∀`/`∃`, and the name runs up to the bound (`<`) or, for an
unbounded amplitude binder like `∀α .`, up to the separating `.`. -/
private def prefixBinders (t : String) : List String :=
  let frags := (t.splitOn "∀").flatMap (fun u => u.splitOn "∃")
  frags.filterMap (fun frag =>
    let nm := (String.mk (frag.trim.toList.takeWhile (fun c => c != '<' && c != '.'))).trim
    if nm.isEmpty then none else some nm)

/-! ### ★★★ `assumes` / `ensures` — READ BY `QParamParser`, NOT BY A SECOND READER

§6's state language (`Band` / `Writer` / `Ket` / `Assertion`) has exactly one reader in this tree,
`FormalRV/QParamSpec/QParamParser.lean`, and these three helpers CALL it.  Nothing below defines a
band, a writer or a ket: the AST is `QParamAst`'s and the parse is `parseAssertion`'s. -/

/-- The index space a band names.  ⚠ A one-line destructor, not a new notion — `Band` carries the
    `Space` in every constructor and `Band.wires` already branches on it. -/
private def bandSpace : FormalRV.QParamSpec.QParamSpec.Band → FormalRV.QParamSpec.QParamSpec.Space
  | .range   sp _ _   => sp
  | .strided sp _ _ _ => sp
  | .one     sp _     => sp
  | .mapped  sp _ _ _ => sp

private def writerOverC : FormalRV.QParamSpec.QParamSpec.Writer → Bool
  | .ketE _ b     => bandSpace b == .c
  | .ketConst _ b => bandSpace b == .c
  | .ketPlus b    => bandSpace b == .c
  | .ketMinus b   => bandSpace b == .c
  | .tensor l r   => writerOverC l || writerOverC r

private def ketOverC : FormalRV.QParamSpec.QParamSpec.Ket → Bool
  | .w x            => writerOverC x
  | .smul _ k       => ketOverC k
  | .sum _ _ k      => ketOverC k
  | .tensorIx _ _ k => ketOverC k
  | .add l r        => ketOverC l || ketOverC r
  | .ampAt _ _      => false

/-- ★★★ **ONE `assumes` / `ensures` LINE, PARSED AND CHECKED.**

The `Assertion` is DISCARDED on purpose: `Core/SpecAst.lean`'s `SpecDecl` has three fields
(`unit`, `requires`, `binders`) and no place to put a ket, and inventing one here would put a
half-read spec column on the PROGRAM rail beside the fully-read one on the SPEC rail
(`QParamParser.SpecBlock.assumes`).  What is bought is the REFUSAL: a line that does not parse, or
that parses into an assertion the grammar bans, now stops the file instead of being skipped.

⚠⚠ **`|v⟩_c[…]` IS BANNED AND WAS ACCEPTED BY EVERY READER IN THE TREE.**  `QParamAst.lean:59`
states the rule — *"`|x⟩_c[…]` remains ILLEGAL (§7) … and the checker refuses it rather than
silently accepting a ket over the classical register"* — and `Assertion.creg` repeats it: a record
is not a quantum state, so what a record HOLDS is written as an EQUATION (`∧ c[lo, hi) = e`), never
as a ket.  There was no such checker.  This is it. -/
private def readAssertionLine (amps : List String) (unit kw body : String) : ExpM Unit := do
  let pc : FormalRV.QParamSpec.QParamSpec.Parser.PCtx := { amps := amps }
  match FormalRV.QParamSpec.QParamSpec.Parser.parseAssertion pc body with
  | .error e => throw s!"spec `{unit}`: `{kw}` does not parse (`GRAMMAR.md` §6): {e}"
  | .ok a => do
      if kw != "ensures" && a.err.isSome then
        throw "approximation belongs to `ensures`; approximate `assumes` has no input semantics"
      if ketOverC a.ket then
        throw <|
          s!"spec `{unit}`: `{kw}` writes a KET over the CLASSICAL band — `|…⟩_c[…]` is BANNED "
          ++ "(`GRAMMAR.md` §7; `QParamAst.lean` `Assertion.creg`).  A record is not a quantum "
          ++ "state: say what it HOLDS with an EQUATION, `∧ c[lo, hi) = e`, and keep the ket over "
          ++ s!"`q[…]`.  Got: {body.trim}"
      else pure ()

/-- Read the body of one `spec <unit>:` block. -/
private def parseSpecBlock (ctx : DefCtx) (amps : List String) (unit : String) (ls : List String)
    : ExpM SpecDecl := do
  let mut req : Option SProp := none
  let mut bnds : List String := []
  let mut canGive := false
  let mut sawEnsures := false
  let mut sawGiven := false
  let mut approximateEnsures := false
  -- ⚠⚠ FOLD WRAPPED LINES FIRST.  The corpus wraps a `requires` across lines with a leading `∧`
  --   (`Grover`, `Lookup`, `Shor`).  `QParamParser.logicalLines` folds continuations for
  --   the SPEC reader; this reader had none, so `∧ 1 ≤ W` hit `unknown spec line`.
  let specHeads : List String :=
    ["requires", "assumes", "ensures", "given", "outcomes", "resource", "∀", "∃"]
  let ls : List String := ls.foldl (fun acc t =>
    if (specHeads.find? (fun k => t.startsWith k)).isSome then acc ++ [t]
    else match acc.getLast? with
         | some prev => acc.dropLast ++ [prev ++ " " ++ t]
         | none      => acc ++ [t]) []
  let mut inSkipped := false
  for t in ls do
    if !t.startsWith "given" && !t.startsWith "ensures" then canGive := false
    if t.startsWith "requires " then
      if req.isSome then throw s!"spec `{unit}`: two `requires` lines — one spec, one precondition"
      req := some (← parseSProp ctx (drp t 9))
    else if t == "requires" then
      throw s!"spec `{unit}`: `requires` with no proposition"
    -- ★★★ THE TWO §6 LINES, READ BY `QParamParser.parseAssertion`.  ⚠ Their failure is a PARSE
    --   REFUSAL of the whole file, not a recorded `Err`: an assertion that does not parse is not a
    --   weaker spec, it is a spec whose text nobody has read.
    else if t.startsWith "assumes" then
      readAssertionLine amps unit "assumes" (drp t 7)
    else if t.startsWith "ensures" then
      if sawEnsures then throw s!"spec `{unit}`: duplicate ensures"
      readAssertionLine amps unit "ensures" (drp t 7)
      match FormalRV.QParamSpec.QParamSpec.Parser.parseAssertion { amps := amps } (drp t 7) with
      | .error e => throw e
      | .ok post => approximateEnsures := post.err.isSome
      sawEnsures := true
      canGive := true
    else if t.startsWith "given" then
      if sawGiven then throw s!"spec `{unit}`: duplicate given"
      if !canGive then throw s!"spec `{unit}`: given must follow ensures"
      if approximateEnsures then throw "conditional ensures must be exact"
      match FormalRV.QParamSpec.QParamSpec.Parser.parseGiven { amps := amps } (drp t 5) with
      | .error e => throw e
      | .ok _ => pure ()
      sawGiven := true
      canGive := false
    else
      match specLinesNotYet.find? (fun k => t.startsWith k) with
      -- ⚠⚠ SKIPPED, AND SAFE ONLY BECAUSE ANOTHER READER NOW OWNS THEM.  This arm used to THROW,
      --   with the correct reasoning that "a dropped line is a spec that claims less than it
      --   appears to".  That held while NOTHING read the four lines.  `QParamParser` now reads all
      --   five columns (6/6 corpus files, 75/75 blocks) and `QParamMeaning` gives them meaning on
      --   the canonical rail, so refusing here instead stops the shipped `.prog` files from ever
      --   CARRYING them — the opposite of the intent.
      | some _ =>
          -- ★ a `∀`/`∃` PREFIX still BINDS, even though this reader stores only `requires`.
          if t.startsWith "∀" || t.startsWith "∃" then bnds := bnds ++ prefixBinders t
          inSkipped := true
      | none   =>
          if inSkipped then pure ()
          else throw s!"spec `{unit}`: unknown spec line: {t}"
  match req with
  | none   => throw s!"spec `{unit}`: no `requires` line"
  | some r => return { unit := unit, requires := r, binders := bnds }

/-- Parse a whole `.prog` file. -/
partial def parseFile (src : String) : Except String ProgFile := do
  let lines := (src.splitOn "\n").map (fun l => l.replace "\r" "")
  let mut f : ProgFile := {}
  let mut ls := lines
  -- ★★★ PRE-SCAN THE `define` NAMES.  `GRAMMAR.md` §5 admits calls to EARLIER `define`s only,
  -- and the table below is therefore built as a PREFIX.  Knowing all the names in advance is what
  -- lets a call to a LATER one be reported as an ORDERING error (`specDefineForwardRef`) instead
  -- of as "undeclared" — two different fixes, and the message has to name the right one.
  let mut defNames : List String := []
  for l in lines do
    let t := (stripComment l).trim
    -- ⚠ `program <name>[…]` IS THE GRAMMAR'S FORM (`GRAMMAR.md:518`: "program blocks are
    --   NAMED, and the name binds the spec").  Matching only `program[` walked pass 1 past a named
    --   header into the body — `unknown header line: program shor[q: rec + m, c: m]:`.
    if t.startsWith "program[" || t.startsWith "program " || t.startsWith "gadget " then break
    if t.startsWith "define " then
      let hd := (drp t 7).trim
      match (hd.toList.zipIdx.filter (fun p => p.1 == '(')).head?.map Prod.snd with
      | some i => defNames := defNames ++ [(String.mk (hd.toList.take i)).trim]
      | none   => pure ()
  -- ── pass 1: header (`params` / `arrays` / `define` / `map`) ──
  let mut nHdr := 0
  -- ⚠⚠ TRUE WHILE THE CURRENT LOGICAL HEADER LINE IS A `define`/`amps` THIS READER SKIPS.
  --   `QParamParser` owns the `define` column now; this reader keeps `requires` only.
  let mut inSkipped := false
  for l in lines do
    let t := (stripComment l).trim
    -- ⚠ `program <name>[…]` IS THE GRAMMAR'S FORM (`GRAMMAR.md:518`: "program blocks are
    --   NAMED, and the name binds the spec").  Matching only `program[` walked pass 1 past a named
    --   header into the body — `unknown header line: program shor[q: rec + m, c: m]:`.
    if t.startsWith "program[" || t.startsWith "program " || t.startsWith "gadget " then break
    -- ⚠ ACCUMULATE, not replace: with `use` a file legitimately sees TWO `params` lines (the
    --   used file's and its own).  Assigning dropped the first, so `DJ.prog` lost
    --   `primer`'s `theta, phaseNum, phaseDen`.
    if t.startsWith "params "  then
      inSkipped := false
      f := { f with params  := f.params ++ (splitCommas (drp t 7)).filter (fun x => !f.params.contains x) }
    -- ★★ `code` / `witness` — THE PROGRAM'S OWN COMPILATION TARGET AND ITS OWN LEGAL
    --   PARAMETER SETTING.  ⚠⚠ THEY WERE READABLE ONLY IN THE `.qppm` AND WRITABLE NOWHERE.
    --   16 of the 22 shipped artifacts open with `code surface d=3`; no `.prog` declared it,
    --   so the artifact carried a fact its source did not and could not be the compilation of
    --   it — `progc --check` reported 16 DIFFERS whose entire divergence was that prologue.
    --   The artifact's own comment states the rule this arm implements: *"Declared by the
    --   SOURCE, not by the invocation."*
    --   ⚠ SKIPPED HERE, NOT PARSED, exactly as `define`/`amps` are: this reader builds a
    --   `Circ`, and neither declaration is part of one.  They are carried to the artifact by
    --   the emitter, which copies the source's preamble verbatim.  Refusing them (the old
    --   behaviour, via the `unknown header line` fall-through) made every `.prog` that
    --   declares its own code UNPARSEABLE, which is why the declaration lived only downstream.
    else if t.startsWith "code " || t.startsWith "witness " then
      inSkipped := false
    else if t.startsWith "arrays "  then
      inSkipped := false
      f := { f with arrays  := f.arrays ++ (splitCommas (drp t 7)).filter (fun x => !f.arrays.contains x) }
    -- ★ A `define` SEES ONLY THE `define`s ABOVE IT (`f.defines`), and its refusals ACCUMULATE
    --   into `f.defineErrs` rather than being thrown — see the `Err` §1c header.
    -- ⚠⚠ **SKIPPED, NOT PARSED.**  This reader's `GExpr` has no `Σ`, no `sqrt`, no `⊕`, and its
    --   only conditional tests `<` — the corpus `define`s use every one of them, so PARSING them
    --   could only ever REFUSE (`define binom`, `define bit` did exactly that).  The column is
    --   read by `QParamParser`/`qparmspec_defs`; the call site is still refused loudly by
    --   `Err.specDefineNotRead`, so nothing is dropped silently.
    else if t.startsWith "define " then
      inSkipped := true
    -- ★ `amps` IS STILL SKIPPED AS A `Circ` DECLARATION, BUT ITS NAMES ARE NOW KEPT — see
    --   `ProgFile.amps`.  Seven corpus files declare `amps α`, and `primer.prog` (which the
    --   others `use`) is one of them.
    else if t.startsWith "amps " then
      inSkipped := true
      let ns := FormalRV.QParamSpec.QParamSpec.Parser.parseNameList (drp t 5)
      f := { f with amps := f.amps ++ ns.filter (fun x => !f.amps.contains x) }
    else if t.startsWith "map "     then
      inSkipped := false
      f := { f with maps := f.maps ++ [← parseMapDef t] }
    -- ★★ THE OLD HEADER LINES ARE GONE.  A program declares its widths in the SAME BRACKET FORM
    -- as a gadget (`program[q: …, c: …]:`), because it IS one — `checkFile` puts it through the
    -- identical width and slot checks, and two spellings for one declaration is one too many.
    else if t.startsWith "qubits " || t.startsWith "records " then
      throw s!"`qubits`/`records` header lines are gone — declare them like a gadget: \
               `program[q: <expr>, c: <expr>]:`"
    -- ⚠⚠★★★ **A `spec` BLOCK IN HEADER POSITION IS REFUSED — IT USED TO VANISH.**
    --   Pass 2 begins at `lines.drop nHdr`, i.e. at the FIRST `gadget`/`program` line, so a
    --   `spec <unit>:` written ABOVE that line can never be read.  It was not refused either: the
    --   fall-through below is guarded by `!inSkipped`, and ANY preceding `define`/`amps` latches
    --   that flag TRUE.  The file therefore parsed CLEAN with the whole block GONE — a spec that
    --   claims nothing, silently.
    --   ⚠ The five shipped files escaped by ACCIDENT OF ORDERING, not by design: each happens to
    --   end its header with a `map` line, which clears the flag.  The design corpus is already in
    --   the vulnerable shape — `DJ`, `Grover`, `MeasAdder` and `Lookup` all end their
    --   headers with a `define`.  Tested by `ParserCheck.lean`'s header-spec control, which
    --   discriminates: the vulnerable shape must REFUSE and the legal placement must still be
    --   ACCEPTED *with its spec present*.
    else if t.startsWith "spec " then
      throw s!"a `spec` block must come AFTER the unit it is about — this one sits in the HEADER, \
               above the first `gadget`/`program` line, where the reader would never see it.  \
               Move it below its unit; got: {t}"
    -- ⚠ a WRAPPED `define` continues onto the next line; `inSkipped` is that rule.
    else if !t.isEmpty && !inSkipped then throw s!"unknown header line: {t}"
    nHdr := nHdr + 1
  ls := lines.drop nHdr
  -- ── pass 2: gadget blocks, then the program ──
  let mut sawProgram := false
  while !ls.isEmpty do
    match ls with
    | [] => break
    | l :: rest =>
      -- ★ A BLOCK HEADER WRAPS TOO, and pass 2 does not go through `parseBlock`.
      let t0 := (stripComment l).trim
      let (t, rest) :=
        if opensUnit t0 then joinHeaderLine t0 rest else joinOpenBrackets t0 rest
      if t.isEmpty then ls := rest
      else if t.startsWith "program " then
        -- ★ NAMED PROGRAM.  Same bracket reader as a gadget; the name binds the spec block.
        let after := (drp t 8).trim
        let some iOpen := (after.toList.zipIdx.filter (fun q => q.1 == '[')).head?.map Prod.snd
          | throw s!"a named `program` needs a width bracket — `program <name>[q: …]:`; got: {t}"
        let nm := (String.mk (after.toList.take iOpen)).trim
        unless isIdent nm do
          throw s!"`{nm}` is not a name a `program` may take (`GRAMMAR.md` §4); got: {t}"
        let brackets := drpR (String.mk (after.toList.drop iOpen)) 1
        let (_, _, w, cw) ← parseGadgetHead ("gadget " ++ nm ++ brackets ++ "():")
        let (c, rem) ← parseBlock f.maps 1 rest
        if c == Circ.skip then throw s!"the `program {nm}[…]:` block is empty"
        -- ★★ ACCUMULATED, NOT ASSIGNED.  A second block used to REPLACE the first silently
        --   (`GE2021.prog` declares two).  `programs` keeps them all; the legacy
        --   `prog`/`qubits`/`records`/`progName` fields are set from the FIRST, below.
        if (f.programs.any (fun d => d.name == nm)) then
          throw s!"`program {nm}[…]:` is declared twice — unit names are unique within a file"
        f := { f with programs := f.programs ++ [{ name := nm, qubits := w, records := cw,
                                                   body := c }] }
        sawProgram := true
        ls := rem
      else if t.startsWith "program[" then
        -- ★ THE SAME BRACKET READER AS A GADGET.  `parseGadgetHead` wants a `gadget NAME[…](…):`
        -- shape, so the program is handed to it as the zero-parameter gadget it effectively is.
        let (_, _, w, cw) ← parseGadgetHead ("gadget program" ++ drpR (drp t 7) 1 ++ "():")
        let (c, rem) ← parseBlock f.maps 1 rest
        if c == Circ.skip then throw "the `program[…]:` block is empty"
        if sawProgram then
          throw "`program[…]:` is the SECOND program block in this file"
        f := { f with programs := f.programs ++ [{ name := "program", qubits := w,
                                                   records := cw, body := c }] }
        sawProgram := true
        ls := rem
      else if t.startsWith "gadget " then
        let (nm, ps, w, cw) ← parseGadgetHead t
        let (bodyC, rem) ← parseBlock f.maps 1 rest
        if bodyC == Circ.skip then throw s!"gadget `{nm}` has an empty body"
        f := { f with gadgets := f.gadgets ++ [{ name := nm, params := ps, width := w,
                                                 cwidth := cw, body := bodyC }] }
        ls := rem
      -- ★★★ A `spec <unit>:` BLOCK.  It may appear before or after the unit it is about; the
      -- unit's EXISTENCE is checked once the whole file is read (`checkFile`, §7), so a spec on a
      -- gadget declared further down is legal and a spec on a name nothing declares is REFUSED.
      else if t.startsWith "spec " then
        unless t.endsWith ":" do
          throw s!"a spec block opens `spec <unit>:` — the colon is the block opener; got: {t}"
        let unit := (drpR (drp t 5) 1).trim
        if unit.isEmpty then throw "a `spec` block must name its unit: `spec <unit>:`"
        let (inner, rem) := takeIndented 1 rest
        if inner.isEmpty then throw s!"spec `{unit}`: the block is empty"
        -- ★ `self := ""` — a `requires` is not inside any `define`, so EVERY declared `define` is
        --   "earlier" and none of them can be a self-call.
        let ctx : DefCtx := { defs := f.defines, allNames := defNames, self := ""
                            , unit := "spec " ++ unit }
        let (sd, errs) ← (parseSpecBlock ctx f.amps unit inner).run f.defineErrs
        f := { f with specs := f.specs ++ [sd], defineErrs := errs }
        ls := rem
      else throw s!"expected `gadget …:`, `spec …:` or `program[q: …, c: …]:`, got: {t}"
  -- ⚠ A file of SHARED CELLS has no program, and `GRAMMAR.md` names `primer.prog` as
  --   exactly that ("which every other file `use`s").  Demanding a program refused it.
  unless sawProgram || !f.gadgets.isEmpty do
    throw "no `program[q: …, c: …]:` section, and no `gadget` either — the file declares nothing"
  -- ★★★ RESOLVE THE RECORD BASE, ONCE, NOW THAT THE PROGRAM'S QUBIT WIDTH IS KNOWN.
  -- Slots are written 0-based and private (`c[0]`, `c[i]`); the physical record wire is
  -- `<program qubits> + k`, disjoint from the data band by construction.  Doing it here rather
  -- than at each `c[…]` is what lets a GADGET body — parsed before `program[q: …]` is seen — use
  -- the same 0-based spelling as the program.
  -- ★★★ THE BASE RESOLVES DIFFERENTLY FOR THE PROGRAM AND FOR A GADGET, and the asymmetry is the
  -- encapsulation:
  --   * THE PROGRAM owns the device, so its `c[k]` is the physical record wire `qubits + k`.
  --     Records sit immediately above the data band, disjoint by construction.
  --   * A GADGET is SHARED — the same library entry is inlined into programs of different widths —
  --     so it cannot know any program's `qubits`.  Its `c[k]` is `k` in its OWN 0-based namespace,
  --     and a gadget instantiated more than once takes an explicit base PARAMETER, which the
  --     caller supplies.  That is allocation, and it is the caller's job.
  -- ★★ EACH PROGRAM RESOLVES ITS OWN BASE.  `c[k]` is wire `<that program's qubits> + k`, and
  -- with two programs in one file the two bases genuinely differ, so the substitution is per
  -- program rather than once over a single `prog`.
  f := { f with programs := f.programs.map (fun (d : ProgramDecl) =>
                  { d with body    := d.body.substE [(recBaseVar, d.qubits)]
                         , records := d.records.subst [(recBaseVar, d.qubits)] })
              , gadgets := f.gadgets.map (fun d =>
                  { d with body := dropRecBase d.body, cwidth := dropRecBaseE d.cwidth }) }
  -- ★ THE LEGACY FIELDS ARE THE FIRST PROGRAM.  Every consumer that reads `f.prog` predates
  -- multi-program files and means "the program"; on the single-program files that is exactly what
  -- it still is, and on `GE2021.prog` it is `ge2021Ideal`, the one its `spec` calls the
  -- headline.  ⚠ `f.programs` is the complete list and is what `checkFile` walks.
  match f.programs.head? with
  | none   => return f
  | some d => return { f with prog := d.body, qubits := d.qubits, records := d.records
                            , progName := d.name }

/-! ## §7 THE DECLARATION CHECKS — what makes `q:` / `c:` / call names more than decoration -/

/-- Placed-BLOCK sites (`Circ.embed`, written `@ shift(e):`). -/
partial def embedSites : Circ → Nat
  | .embed _ b            => 1 + embedSites b
  | .seq a b | .ite _ a b => embedSites a + embedSites b
  | .cif _ b | .ctrl _ b | .cifPar _ _ _ _ b => embedSites b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => embedSites b
  | _                     => 0

/-- ★★★ **EVERY SLOT EXPRESSION, UNDER THE BINDERS IN SCOPE** — the classical counterpart of
    `wireExprsB`, and the thing whose absence let `c: 1` stand on a gadget that writes `n` slots.

    ⚠ `c: K` MEANS THE SAME AS `q: W`: the TOP of the index range, not a count.  `checkFile`
    compares every slot against it exactly as it compares every wire against `q:` — closed cases
    DECIDED, symbolic ones returned as OBLIGATIONS.  Counting measurement SITES (which is all the
    old `Err.tooManyRecords` did) cannot catch this: a loop is one site and `n` slots. -/
partial def slotExprsB (bs : List (String × GExpr)) : Circ → List (List (String × GExpr) × GExpr)
  | .measure _ c => [(bs, c)]
  | .cif c b     => (bs, c) :: slotExprsB bs b
  | .cifPar v n c _ b => ((v, n) :: bs, c) :: slotExprsB bs b
  | .ctrl _ b | .embed _ b => slotExprsB bs b
  | .ite _ a b | .seq a b => slotExprsB bs a ++ slotExprsB bs b
  | .forRange v lo hi b | .forRangeH v lo hi b => slotExprsB ((v, hi) :: bs) b
  | .forRangeDown v hi b => slotExprsB ((v, hi) :: bs) b
  | _ => []

/-- ★★★ **RECORD SLOTS WRITTEN**, as the expressions they are written as.  A `measure q -> c[k]`
    writes `k`.  ⚠ A slot inside a LOOP is counted ONCE here — the loop body is one site — which
    is why a slot written inside a loop is one write, not one per trip.

    ⚠⚠ **`partial` REMOVED 2026-08-31 — DELIBERATELY, AND IT IS THE ENABLING CHANGE.**  Every arm
    recurses on a DIRECT subterm, so structural recursion accepts it as written; `partial` only ever
    cost the equation lemmas.  Without them this function can be COMPUTED but never REASONED about,
    and `Audit/PlacementFixesRecords.lean` needs induction on it to state the project-wide invariant
    "no placement, anywhere, changes the slots a circuit writes".  Nothing about the returned value
    changed. -/
def recWrites : Circ → List GExpr
  | .measure _ c => [c]
  | .seq a b | .ite _ a b => recWrites a ++ recWrites b
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => recWrites b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => recWrites b
  | _ => []

/-- **RECORD SLOTS READ** — every `when c[k]:`.  ⚠ `partial` removed 2026-08-31 for the same reason
    as `recWrites` above: the invariant is stated by induction, so the equations must exist. -/
def recReads : Circ → List GExpr
  | .cif c b => c :: recReads b
  | .cifPar _ _ c _ b => c :: recReads b
  | .seq a b | .ite _ a b => recReads a ++ recReads b
  | .ctrl _ b | .embed _ b => recReads b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => recReads b
  | _ => []

/-- ★★★ **SLOTS ARE ASSIGNED FIRST-COME-FIRST-SERVE, AND THE CHECKER SAYS SO.**

    The owner's rule: a classical bit is used ONCE, and the indices grow `0, 1, 2, …` in TIME
    ORDER.  So the slot a `measure` writes is not a free choice — it is DETERMINED by how many
    measurements precede it, and writing anything else is an error rather than a different layout.

    This returns the slot expressions in EXECUTION ORDER.  `checkFile` then requires consecutive
    slots to differ by exactly one, which is the whole rule: contiguous, ascending, no reuse, no
    gaps.  A unit may start at any base (`cb` in MeasAdder) because a gadget cannot know how many
    measurements ran before it was called — the base is what the caller threads.

    ⚠ A LOOP CONTRIBUTES ITS BODY ONCE, symbolically.  `for 0 <= i < n: measure q -> c[i]` is the
    rule satisfied exactly: trip `i` is the `i`-th measurement and writes slot `i`. -/
partial def slotsInOrder : Circ → List GExpr
  | .measure _ c => [c]
  | .seq a b | .ite _ a b => slotsInOrder a ++ slotsInOrder b
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => slotsInOrder b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => slotsInOrder b
  | _ => []

/-- ★★ **IS EVERY READ PRECEDED BY ITS WRITE?**  Walks the term in EXECUTION ORDER carrying the
    set of slots written so far, and reports the first `when c[k]:` whose slot was never written.

    ⚠ This is what makes `when` mean what it says.  Before the classical register was written down,
    `when q:` RE-MEASURED a qubit, so a `when` with no preceding `measure` was not an error — it
    just measured whatever was on the wire.  A read of an unwritten record is now a genuine defect:
    records start at |0>, so it is a branch that can never be taken. -/
partial def firstUnwrittenRead (wr : List GExpr) : Circ → Option GExpr
  | .measure _ _ => none
  | .cif c b => if wr.contains c then firstUnwrittenRead wr b else some c
  | .cifPar _ _ c _ b => if wr.contains c then firstUnwrittenRead wr b else some c
  | .seq a b =>
      match firstUnwrittenRead wr a with
      | some e => some e
      | none   => firstUnwrittenRead (wr ++ recWrites a) b
  | .ite _ a b =>
      match firstUnwrittenRead wr a with | some e => some e | none => firstUnwrittenRead wr b
  | .ctrl _ b | .embed _ b => firstUnwrittenRead wr b
  -- a loop's body may read what an EARLIER TRIP wrote, so its own writes are in scope
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b =>
      firstUnwrittenRead (wr ++ recWrites b) b
  | _ => none

/-- A measurement SITE count.  Loops count once: this is a property of the TEXT, not of a trip. -/
def measSites : Circ → Nat
  | .measure _ _ => 1
  | .seq a b | .ite _ a b => measSites a + measSites b
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => measSites b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => measSites b
  | _ => 0

/-- Every wire-position expression of a term, **with the loop binders in scope at that position**
    and their upper bounds.  ⚠ The binders are what makes the `q:` check more than a syntactic
    comparison: `base+i < base+n` is not a fact about `i`, it is a fact about `i` UNDER `i < n`,
    and a walk that drops the binder can never discharge it.

    ⚠ `forRangeDown v hi` binds `v` with the same upper bound `hi` (it runs `hi-1 … 0`), so it is
    treated identically here. -/
partial def wireExprsB (rb : String → Option Nat) (bs : List (String × GExpr)) :
    Circ → List (List (String × GExpr) × GExpr)
  | .X q | .H q => [(bs, q)]
  | .Rz q _ => [(bs, q)]
  | .CX a b => [(bs, a), (bs, b)]
  | .CCX a b c => [(bs, a), (bs, b), (bs, c)]
  -- ⚠⚠★ **A RECORD INDEX IS NOT A WIRE POSITION**, and treating it as one MANUFACTURED
  -- OBLIGATIONS NOBODY COULD EVER DISCHARGE.  `Circ.wires` does merge the two index spaces, but the
  -- declared `q:` is the top of the QUBIT band and records sit AT OR ABOVE it by construction — so
  -- `slot < q:` is false the moment the convention holds.  Measured before this fix: 22 such
  -- obligations across the five `.prog` files, including the hard-false `rec+m < rec+m` on Shor
  -- (no binders, so not even a parameter point could rescue it).  `Exercise/Core/WireCensus.lean:87`
  -- has always made this exclusion (`| .measure q _ => [q]`); `wireExprsB` never got it.
  | .measure q _ => [(bs, q)]
  | .cif _ b => wireExprsB rb bs b
  | .cifPar v n _ _ b => wireExprsB rb (bs ++ [(v, n)]) b
  | .ctrl c b => (bs, c) :: wireExprsB rb bs b
  | .embed _ b => wireExprsB rb bs b
  | .seq a b | .ite _ a b => wireExprsB rb bs a ++ wireExprsB rb bs b
  | .forRange v _ hi b | .forRangeH v _ hi b => wireExprsB rb (bs ++ [(v, hi)]) b
  | .forRangeDown v hi b => wireExprsB rb (bs ++ [(v, hi)]) b
  -- ★ …and the same exclusion at a CALL: the argument sitting at the callee's record-base
  -- position is a SLOT base, not a wire.  This is the one that made Shor's `rec+m < rec+m`.
  | .call n args _ =>
      let bad := rb (if isRev n then dropRev n else n)
      (args.zipIdx).filterMap (fun (a, i) =>
        if bad == some i then none else some (bs, a))
  | _ => []

/-- Every wire-position expression, binders discarded. -/
def wireExprs (c : Circ) : List GExpr := (wireExprsB (fun _ => none) [] c).map Prod.snd

/-- Gadget names a term calls. -/
partial def callsOf : Circ → List String
  | .call n _ _ => [n]
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => callsOf b
  | .seq a b | .ite _ a b => callsOf a ++ callsOf b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => callsOf b
  | _ => []

/-- Calls, with the argument count and the PLACEMENT at each site. -/
partial def callSites : Circ → List (String × Nat × MapExpr)
  | .call n args m => [(n, args.length, m)]
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => callSites b
  | .seq a b | .ite _ a b => callSites a ++ callSites b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => callSites b
  | _ => []

/-- ★★★ **IS THIS GADGET REVERSIBLE, TRANSITIVELY?**  `Circ.reverseOk` answers it for one body;
    a body that CALLS is only as reversible as everything it reaches, so this closes over the
    call graph.  `fuel` bounds the walk — a cyclic gadget set returns `false` rather than
    diverging, which is the safe direction (it refuses an `uncompute`, it does not admit one).

    ⚠ THIS IS THE OBLIGATION `Circ.inv` COULD NOT DISCHARGE.  As a node it sat over an arbitrary
    term; deciding `reverseOk` for it meant deciding what that term would BECOME after
    instantiation at a symbolic `n`, which no traversal can do.  As a modifier on a CALL the
    question is finite and local: name the callee, close over the graph, decide. -/
partial def reverseClosureOk (gs : List GadgetDecl) : Nat → String → Bool
  | 0, _ => false
  | fuel + 1, nm =>
      match gs.find? (fun d => d.name == nm) with
      | none   => false
      | some d =>
          d.body.reverseDOk
            && (callsOf d.body).all (fun c =>
                 reverseClosureOk gs fuel (if isRev c then dropRev c else c))

/-- A residual well-formedness obligation the checker could NOT decide.  Returned as DATA, never
    assumed: `holds` is the `Prop` it stands for, so a later lane can discharge it. -/
structure WireObligation where
  gadget  : String
  wire    : GExpr
  width   : GExpr
  /-- The loop binders in scope, OUTERMOST FIRST, with their upper bounds.  An obligation whose
      statement drops them is not the obligation the program actually owes. -/
  binders : List (String × GExpr) := []
  deriving Repr, DecidableEq

/-- `∀ x₀ < n₀, ∀ x₁ < n₁, …, wire < W` — the meaning of a residual obligation UNDER its binders.
    Written out rather than hand-waved: an obligation whose statement is not a `Prop` cannot be
    discharged by anyone later. -/
def underBinders (aenv : ArrEnv) : VarEnv → List (String × GExpr) → GExpr → GExpr → Prop
  | env, [],           wire, w => wire.eval env aenv < w.eval env aenv
  | env, (v, n) :: bs, wire, w =>
      ∀ x, x < n.eval env aenv → underBinders aenv ((v, x) :: env) bs wire w

/-- What a residual obligation means. -/
def WireObligation.holds (o : WireObligation) : Prop :=
  ∀ env aenv, underBinders aenv env o.binders o.wire o.width

/-- What the checker found. -/
structure CheckReport where
  /-- Wire bounds DECIDED (both sides closed, and the wire really is below the width). -/
  decided    : Nat
  /-- Wire bounds left as obligations, because a side is symbolic. -/
  obligations : List WireObligation
  /-- ★ THE PLACEMENT LEDGER.  Call sites whose map is NOT the identity — i.e. where the wiring
      is genuinely carried by the map — against sites at `@ id()`, where the callee's local wires
      land where they lie and the placement (if any) rides in a wire-valued PARAMETER instead.
      Reported as a number so the debt is visible and pinnable, not as a silence. -/
  placed     : Nat
  atIdentity : Nat
  /-- Placed BLOCKS (`@ shift(e):`, i.e. `Circ.embed`).  A block placement is carried by a map by
      construction — there is no parameter to smuggle it through — so this column is the one that
      is currently non-zero, and it is non-zero only in Shor. -/
  blocks     : Nat
  deriving Repr, Inhabited

/-- Is this expression closed (no variables, no array reads)? -/
private def closedE (e : GExpr) : Bool := (e.freeVars []).isEmpty && e.arrSyms.isEmpty

/-! ### The AFFINE DISCHARGE — what makes `q:` decide rather than defer

A wire obligation is `wire < W` under the loop binders in scope.  The overwhelmingly common shape
in real programs is *affine in one binder*: `base + i` under `i < n` against `q: base + n`, or
`3·i + 1` under `i < n` against `q: 3·n`.  Both are decidable, and deciding them is the whole point
of writing the width down. -/

/-- Split `e` as `c·v + k` with `k` free of `v`.  `none` if `e` is not affine in `v` (a `sub`,
    `div`, `mod`, `pow` or `idx` mentioning `v`, or a non-literal coefficient).
    ⚠ `sub` is REFUSED even when it looks harmless: ℕ truncation makes `a - b + b = a` false, the
    same trap `Core/PlacementLimit.lean` §3 turns on. -/
partial def affineIn (v : String) (e : GExpr) : Option (Nat × GExpr) :=
  if !(e.freeVars []).contains v then some (0, e) else
  match e with
  | .var s   => if s == v then some (1, .lit 0) else none
  | .lit _   => some (0, e)
  | .add a b => do
      let (c₁, k₁) ← affineIn v a
      let (c₂, k₂) ← affineIn v b
      return (c₁ + c₂, normE (.add k₁ k₂))
  | .mul a b =>
      match affineIn v a, affineIn v b with
      -- one side must be v-free AND a literal, or the product is not affine
      | some (0, ka), some (cb, kb) =>
          match ka with
          | .lit m => some (m * cb, normE (.mul ka kb))
          | _      => none
      | some (ca, ka), some (0, kb) =>
          match kb with
          | .lit m => some (ca * m, normE (.mul ka kb))
          | _      => none
      | _, _ => none
  | _ => none

/-- ★★ **THE ARITHMETIC OF THE AFFINE DISCHARGE, PROVED.**  `c·v + k < c·b + j` whenever `v < b`,
    `1 ≤ c` and `k < c + j`.  Every case `dischargeAffine` accepts is an instance: `j := k` (then
    `k < c + k` is `0 < c`) covers `base + i < base + n`; `k` literal below `c` covers
    `3·i + 1 < 3·n`.

    ⚠ **WHAT THIS DOES *NOT* PROVE, STATED SO IT IS NOT READ AS MORE THAN IT IS.**  The residual
    trust is `affineIn`: that when it returns `(c, k)` the expression really denotes `c·v + k` at
    every environment.  That is a statement about the EXTRACTION, and it is unproved here.  So the
    discharge is "sound arithmetic over an unverified reading of the syntax" — strictly better than
    an unexamined `decide`, strictly weaker than a discharged obligation, and the honest place to
    put the next lane's effort (`affineIn_eval : (affineIn v e = some (c,k)) → ∀ env aenv,
    e.eval env aenv = c * (env-lookup v) + k.eval env aenv`). -/
theorem affine_lt {c v k b j : Nat} (hv : v < b) (hc : 1 ≤ c) (hk : k < c + j) :
    c * v + k < c * b + j := by
  have h1 : c * v + c ≤ c * b := by
    have : c * (v + 1) ≤ c * b := Nat.mul_le_mul_left c hv
    simpa [Nat.mul_add] using this
  omega

/-- Read `W` as `c·b + j` and return `j`.  Structural: `W` must literally be `c·b`, or a sum with
    `c·b` on one side.  Anything cleverer would need symbolic ℕ subtraction, which is exactly the
    unsound direction (`a - b + b = a` is FALSE in ℕ). -/
private def slackOver (cb W : GExpr) : Option GExpr :=
  let W' := normE W
  if W' == cb then some (.lit 0)
  else match W' with
    | .add x y => if normE x == cb then some (normE y)
                  else if normE y == cb then some (normE x)
                  else none
    | _ => none

/-- Try to discharge `wire < W` from ONE binder.  An instance of `affine_lt`: read `wire` as
    `c·v + k`, read `W` as `c·b + j`, and check `k < c + j`.  The three cases below are the ones
    decidable without an arithmetic decision procedure — `k = j`, both literal, or `k` literal
    below `c` — and each is `affine_lt` at that `j`. -/
def dischargeAffine (wire W : GExpr) (v : String) (b : GExpr) : Option String := do
  let (c, k) ← affineIn v wire
  if c == 0 then none else
  let cb := normE (.mul (.lit c) b)
  let j ← slackOver cb W
  let ok :=
    if normE k == j then true                                    -- k < c + k  ⇔  1 ≤ c
    else match normE k, j with
      | .lit m, .lit n => m < c + n                              -- both literal: decide
      | .lit m, _      => m < c                                  -- k < c ≤ c + j
      | _,      _      => false
  if ok then
    some s!"affine: {c}·{v}+{k.pretty} < {c}·{b.pretty}+{j.pretty}, from {v} < {b.pretty}"
  else none

/-- ★ SOUNDNESS OF THE BINDER-FREE RULE: a wire strictly below the width by a positive literal
    slack needs no binder at all.  `n < n+1` is the shape (`djOracle`'s target wire against
    `q: n+1`). -/
theorem slack_lt {w j : Nat} (hj : 0 < j) : w < w + j := by omega

/-- Try to discharge `wire < W` with no binder: `W` is `wire + j` for a positive literal `j`. -/
def dischargeSlack (wire W : GExpr) : Option String :=
  match slackOver (normE wire) W with
  | some (.lit j) => if 0 < j then some s!"slack: {wire.pretty} + {j} = {W.pretty}" else none
  | _             => none

/-- Try the binder-free rule, then every binder in scope. -/
def dischargeWire (bs : List (String × GExpr)) (wire W : GExpr) : Option String :=
  match dischargeSlack wire W with
  | some r => some r
  | none   => bs.findSome? (fun (v, b) => dischargeAffine wire W v b)

/-! ## §7b. THE RECORD BASE, ACROSS CALLS

`slotsInOrder` has NO `.call` arm, so a unit that measures nothing and delegates everything showed
an EMPTY slot list and the whole classical block was a no-op on it.  That is exactly the shape of
`MeasAdderLegacy.prog`'s and `LookupLegacy.prog`'s top-level program, and it is why a free `cb` survived every
check.  ★ **A CALL IS A RECORD ORIGIN**, and its origin is the argument sitting at the callee's
record-base parameter.

★★★★★★ **2026-08-19 — WHAT (1d) NOW DECIDES, AND WHAT IT STILL DOES NOT.**  The 2026-08-18 clause
anchored ONE origin: the head of a flattened traversal had to equal the unit's base, and every
other origin had to lie on that base's `+`/`-` spine.  Four things it accepted are now refused,
each with a fixture in `ParserCheck` §11–§12 that used to pass:

  (1d-0) a unit that OWNS records and declares no `c:` — `Err.undeclaredRecords` was reachable
         only through `measSites`, which has no `.call` arm, so every DELEGATING unit was exempt;
  (1d-i) a record origin under a loop that does not MENTION the loop's binder — the same slot on
         every trip, invisible to `slotWrittenTwice` because `recWrites` counts a loop body once;
  (1d-ii) two origins that can both run and open at the same slot;
  (1d-iii) a compile-time `if` whose ELSE arm opens the register somewhere else — the old
         traversal flattened `.ite` into `.seq`, so the head was always the THEN arm's.

⚠ **AND WHAT REMAINS OPEN, SAID PLAINLY RATHER THAN LEFT TO BE FOUND.**  (1d) anchors and
de-duplicates the band; it does not PARTITION it.  `g(cb)` followed by `g2(cb+500)` is still
accepted, with 499 dead slots, because deciding it needs a symbolic slot COUNT per callee:
`c: K` is a base-relative TOP OF RANGE, `normE` has no ℕ-subtraction rules, and the partition
identity `MeasAdder` satisfies (`cb+1+(n-2) = cb+n-1`) is FALSE without an `n ≥ 2` side condition
the header grammar has no production for.  A check that could not fire on a symbolic base would be
this clause restated, not a stronger one. -/

/-- The variable an offset expression is based at -- the LEFT SPINE of `+`/`-`.
    ⚠ `sub` is on the spine because the OFFSET may itself be a subtraction: `LookupLegacy.prog` really
    writes `c[cb+2^d-2]`, whose head node is a `.sub`.  In ℕ every offset is ≥ 0, so there is no
    non-negativity left to test; what needs testing is the BASE. -/
partial def baseVarOf : GExpr → Option String
  | .var v   => some v
  | .add a _ => baseVarOf a
  | .sub a _ => baseVarOf a
  | _        => none

/-- Is `e` based at the already-normalised `b`? -/
partial def basedAt (b : GExpr) (e : GExpr) : Bool :=
  if normE e == b then true
  else match e with
       | .add a _ => basedAt b a
       | .sub a _ => basedAt b a
       | _        => false

/-- Calls WITH THEIR ARGUMENTS.  `callSites` keeps only the arity, which is all the arity check
    needed; a record base lives in an ARGUMENT, so this needs the arguments. -/
partial def callArgSites : Circ → List (String × List GExpr)
  | .call n args _ => [(n, args)]
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => callArgSites b
  | .seq a b | .ite _ a b => callArgSites a ++ callArgSites b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => callArgSites b
  | _ => []

/-- A RECORD ORIGIN, with everything clause (1d) needs in order to judge it.

    * `bs`    — the enclosing loop binders at their FIRST-TRIP value (`lo` ascending, `hi-1`
                descending).  ⚠ NOT the upper bound as in `slotExprsB`/`wireExprsB`: the question
                here is where the FIRST write lands, which is about TIME, not about range.
    * `loops` — the same binders as NAMES.  An origin that does not mention them writes the SAME
                slot on every trip; see `Err.recOriginLoopInvariant`.
    * `path`  — the `.ite` branch trail, outermost first.  A compile-time `if` picks ONE arm, so
                two origins whose paths DISAGREE are ALTERNATIVES and must not be compared with
                each other.  ⚠ The pre-2026-08-19 traversal flattened `.ite` exactly like `.seq`
                and therefore had no way to say this. -/
structure RecOrigin where
  bs    : List (String × GExpr)
  loops : List String
  path  : List Bool
  e     : GExpr
  deriving Repr, DecidableEq

-- ⚠ `GExpr` has no `Inhabited`, so the `deriving` above cannot produce one and `partial def`
-- needs it.  Written out rather than dropped: the traversals below are `partial`.
instance : Inhabited RecOrigin := ⟨⟨[], [], [], .lit 0⟩⟩

/-- Can two origins BOTH run?  Only if their `.ite` trails agree wherever both are defined. -/
def sameBranch : List Bool → List Bool → Bool
  | [], _ => true
  | _, [] => true
  | a :: p, b :: q => a == b && sameBranch p q

/-- ★★★ EVERY RECORD ORIGIN OF A UNIT, IN EXECUTION ORDER, WITH ITS LOOP AND BRANCH CONTEXT. -/
partial def recOriginsX (rb : String → Option Nat) (bs : List (String × GExpr))
    (loops : List String) (path : List Bool) : Circ → List RecOrigin
  | .measure _ c => [⟨bs, loops, path, c⟩]
  | .call n args _ =>
      (match rb (if isRev n then dropRev n else n) with
       | some p => (match args[p]? with | some a => [⟨bs, loops, path, a⟩] | none => [])
       | none   => [])
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => recOriginsX rb bs loops path b
  | .seq a b => recOriginsX rb bs loops path a ++ recOriginsX rb bs loops path b
  | .ite _ a b =>
      recOriginsX rb bs loops (path ++ [true]) a ++ recOriginsX rb bs loops (path ++ [false]) b
  | .forRange v lo _ b | .forRangeH v lo _ b => recOriginsX rb ((v, lo) :: bs) (v :: loops) path b
  | .forRangeDown v hi b => recOriginsX rb ((v, .sub hi (.lit 1)) :: bs) (v :: loops) path b
  | _ => []

/-- Does this term produce a record origin on EVERY path through it?  Conservative: `.cif` and
    `.ctrl` are runtime-conditional and a loop may run zero trips, so none of them counts.  Used
    only to decide whether `firstOriginsX` must keep looking past a `.seq`'s left half — being
    too pessimistic here makes the head check STRICTER, never weaker. -/
partial def surelyOrigin (rb : String → Option Nat) : Circ → Bool
  | .measure _ _ => true
  | .call n args _ =>
      (match rb (if isRev n then dropRev n else n) with
       | some p => (args[p]?).isSome
       | none   => false)
  | .seq a b => surelyOrigin rb a || surelyOrigin rb b
  | .ite _ a b => surelyOrigin rb a && surelyOrigin rb b
  | .embed _ b => surelyOrigin rb b
  | _ => false

/-- ★★★★★ THE ORIGINS THAT COULD BE **FIRST IN TIME** — one per executable branch.

    ⚠⚠ **THIS IS HOLE (c), CLOSED.**  Clause (1d) used to test `recOriginsB`'s HEAD, and the head
    of a flattened `.ite` is always the THEN arm's.  A compile-time `if` whose ELSE arm opened the
    register at a different offset was therefore never checked against the unit's base — the
    `basedAt` sweep passed it, because `basedAt` walks the left spine of `+`/`-` and cannot see an
    offset.  Here the two arms are ALTERNATIVES: both contribute a possible first origin and
    (1d) tests every one of them.

    `.seq` keeps first-wins, so a straight-line body yields the same singleton it always did; it
    only looks past `a` when `a` might produce no origin at all. -/
partial def firstOriginsX (rb : String → Option Nat) (bs : List (String × GExpr))
    (loops : List String) : Circ → List RecOrigin
  | .measure _ c => [⟨bs, loops, [], c⟩]
  | .call n args _ =>
      (match rb (if isRev n then dropRev n else n) with
       | some p => (match args[p]? with | some a => [⟨bs, loops, [], a⟩] | none => [])
       | none   => [])
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => firstOriginsX rb bs loops b
  | .seq a b =>
      let fa := firstOriginsX rb bs loops a
      if surelyOrigin rb a then fa else fa ++ firstOriginsX rb bs loops b
  | .ite _ a b => firstOriginsX rb bs loops a ++ firstOriginsX rb bs loops b
  | .forRange v lo _ b | .forRangeH v lo _ b => firstOriginsX rb ((v, lo) :: bs) (v :: loops) b
  | .forRangeDown v hi b => firstOriginsX rb ((v, .sub hi (.lit 1)) :: bs) (v :: loops) b
  | _ => []

/-- The origins alone, for the base-variable inference below, which has no use for the context. -/
def recOriginsB (rb : String → Option Nat) (bs : List (String × GExpr)) (c : Circ) :
    List (List (String × GExpr) × GExpr) :=
  (recOriginsX rb bs [] [] c).map (fun o => (o.bs, o.e))

/-- The base variable of every origin of a gadget, READS INCLUDED: a `when c[k]:` at a foreign
    base is the same defect as a write at one. -/
def recBaseVarsOf (rb : String → Option Nat) (d : GadgetDecl) : List (Option String) :=
  let es := (recWrites d.body ++ recReads d.body)
            ++ (callArgSites d.body).filterMap (fun q =>
                 match rb (if isRev q.1 then dropRev q.1 else q.1) with
                 | some p => q.2[p]?
                 | none   => none)
  es.map (fun e => (baseVarOf (normE e)).filter (fun v => d.params.contains v))

/-- ⚠⚠★★★ **THE FIXPOINT IS ITERATED OVER A TABLE OF DATA, NOT A CHAIN OF CLOSURES — AND THAT IS
THE WHOLE POINT.**

It used to build `gs.length + 1` NESTED CLOSURES, each round being `fun nm => … recBaseVarsOf rb d`
with `rb` the round below.  Nothing was memoised, so evaluating the top layer at ONE name called
the layer beneath it ONCE PER CALL SITE in that gadget's body — making the cost
`(call sites) ^ (gadgets + 1)`.

The five live files have 11 gadgets and thin bodies, so it merely looked slow-free.
`GE2021.prog` has 35 gadgets, i.e. 36 layers over bodies with several calls each, and
`checkFile` **did not terminate on it** — measured: no result in 10 minutes, localised to the
first `rb` lookup that actually RESOLVES (`wireExprsB` forces one per call site).

A `List (String × Nat)` threaded through the same number of rounds computes the identical fixpoint
in O(rounds × gadgets × call sites): each round reads the PREVIOUS table instead of re-deriving it.
⚠ The iteration count and the meaning are unchanged — only the sharing. -/
def recBaseRoundL (gs : List GadgetDecl) (tbl : List (String × Nat)) : List (String × Nat) :=
  let look : String → Option Nat := fun nm => (tbl.find? (fun q => q.1 == nm)).map Prod.snd
  gs.filterMap (fun d =>
    match recBaseVarsOf look d with
    | []       => none
    | v0 :: vs =>
        if vs.all (fun x => x == v0) then
          (v0.bind (fun v => d.params.findIdx? (fun y => y == v))).map (fun i => (d.name, i))
        else none)

/-- ⚠ A FIXPOINT, NOT A PASS.  `unaryQROMSegCoh` calls ITSELF, and `gidneyAddMeasured` inherits
    its base from a gadget declared eight blocks LATER -- so neither declaration order nor a
    single pass is enough.  Fuel is `gs.length + 1`; running out leaves `none`, which REFUSES the
    caller rather than admitting it. -/
def recBaseIterL (gs : List GadgetDecl) : Nat → List (String × Nat) → List (String × Nat)
  | 0,     t => t
  | k + 1, t => recBaseIterL gs k (recBaseRoundL gs t)

def recBaseTable (gs : List GadgetDecl) : String → Option Nat :=
  let tbl := recBaseIterL gs (gs.length + 1) []
  fun nm => (tbl.find? (fun q => q.1 == nm)).map Prod.snd

/-- ★★★★★ **RESOLVE A PROGRAM-LEVEL RECORD-BASE ARGUMENT FROM SURFACE TO PHYSICAL.**

`GRAMMAR.md` §9.6 rules that a record's PHYSICAL base "is resolved by the elaborator, **never
written here**", and that the surface index is 0-based and private.  A gadget taking a record-base
parameter is therefore handed a SURFACE offset by its caller, and the elaborator adds the caller's
own base.  This is that addition, for calls made from the PROGRAM - whose base is its declared `q:`
width.  ⚠ Gadget bodies are NOT touched: a gadget's base is its own `cb` parameter, already
relative, and adding a program width to it would be meaningless.

⚠⚠ **THE TWO CORPORA DISAGREED, AND THIS SETTLES IT.**  `Exercise/programs/` wrote the PHYSICAL
base at the call site (`gidneyAddMeasured(n, 3·n)`, `unaryQROMCoh(..., ctrl+1)`,
`measurePhase(m, 0, rec, rec+m)`), which §9.6 forbids; `FormalRV/QParamSpec/QParam/` writes the
SURFACE base, which it requires.  The checker implemented the legacy reading, so `MeasAdder` and
`Lookup` were refused with *"record origin c[0] is not in this unit's own record band"*.  All
three live call sites are migrated to `0` in the same change.

★ `.lit 0` IS SPECIAL-CASED so a surface base of `0` yields the program's width EXACTLY, not
`w + 0`.  That is what keeps the elaborated `Circ` character-identical to what the legacy spelling
produced - measured against a full pre-migration snapshot of all five live files, not argued. -/
partial def Circ.rebaseRecArgs (rb : String → Option Nat) (base : GExpr) : Circ → Circ
  | .call n args m =>
      let key := if isRev n then dropRev n else n
      match rb key with
      | none   => .call n args m
      | some p =>
          .call n (args.zipIdx.map (fun (a, i) =>
            if i == p then (match a with | .lit 0 => base | _ => .add base a) else a)) m
  | .seq a b             => .seq (Circ.rebaseRecArgs rb base a) (Circ.rebaseRecArgs rb base b)
  | .cif c b             => .cif c (Circ.rebaseRecArgs rb base b)
  | .cifPar v n c q b    => .cifPar v n c q (Circ.rebaseRecArgs rb base b)
  | .ctrl q b            => .ctrl q (Circ.rebaseRecArgs rb base b)
  | .embed o b           => .embed o (Circ.rebaseRecArgs rb base b)
  | .ite p a b           => .ite p (Circ.rebaseRecArgs rb base a) (Circ.rebaseRecArgs rb base b)
  | .forRange v lo hi b  => .forRange v lo hi (Circ.rebaseRecArgs rb base b)
  | .forRangeH v lo hi b => .forRangeH v lo hi (Circ.rebaseRecArgs rb base b)
  | .forRangeDown v hi b => .forRangeDown v hi (Circ.rebaseRecArgs rb base b)
  | c                    => c

/-- ★★ **THE RESOLUTION STEP, SHARED.**  Surface record-base arguments ⟶ physical, for EVERY
program (§9.6).  `parseChecked` applies it — and so must any consumer that runs `checkFile` on a
raw `parseFile`, or the checker sees an unresolved surface index and refuses a conforming file.

⚠ THAT IS NOT HYPOTHETICAL: `ParserCheck.lean`'s acceptance gate calls `parseFile` then
`checkFile` directly, and reported `MeasAdder`/`Lookup`/`Shor` as *"record origin c[0] is not in
this unit's own record band"* — three false refusals of files that `parseChecked` accepts.  ⚠ It is
NOT idempotent (a second application would add the base twice), so it belongs in exactly one place
per pipeline. -/
def resolveRecArgs (f : ProgFile) : ProgFile :=
  let rb := recBaseTable f.gadgets
  let ps := f.programs.map (fun (d : ProgramDecl) =>
              { d with body := Circ.rebaseRecArgs rb d.qubits d.body })
  match ps.head? with
  | none   => { f with programs := ps }
  | some d => { f with programs := ps, prog := d.body }



/-- A unit's own record base as the checker sees it.  The program and a gadget genuinely differ
    (`#rec` is SUBSTITUTED for one and STRIPPED for the other, `parseFile` above), so the union is
    written down rather than papered over. -/
inductive RecBase where
  | at (b : GExpr)
  | literal
  | ambiguous
  deriving Repr, DecidableEq

def recBaseOf (rb : String → Option Nat) (d : GadgetDecl) : RecBase :=
  match rb d.name with
  | some p => (match d.params[p]? with | some v => .at (.var v) | none => .ambiguous)
  | none   => (match recBaseVarsOf rb d with
               | []       => .literal
               | v0 :: vs => if vs.all (fun x => x == v0) then .literal else .ambiguous)

/-! ## §7c. THE RECORD BAND ACROSS CALLS — **FINISHING A REPAIR THE SIBLING CLAUSE ALREADY HAS**

★★★★★ **A CALL IS A RECORD ORIGIN** — `recOriginsX` (`:2028` above) has said so since 2026-08-19,
and clause (1d) has decided the BASE of a delegated band ever since.  Clauses (1b)
(`firstUnwrittenRead`) and (1c) (`slotsInOrder`) never got the same arm, and the consequence was
not a missing feature but a pair of **jointly unsatisfiable** requirements:

* **(1b)** tested membership with `wr.contains`, i.e. RAW STRUCTURAL EQUALITY against the list of
  slot expressions this unit's own literal `measure`s wrote.  A `when c[k]:` could therefore read
  only a slot its OWN unit measured, spelled CHARACTER-IDENTICALLY.
* **(1c)** flattened calls away entirely, so a callee-owned band was an invisible GAP and
  consecutive literal `measure`s had to satisfy `normE (a+1) == normE b` ACROSS it.

⇒ A unit could DELEGATE its band (and then never `when`-read it) or OWN it literally (and then
every literal `measure` had to form one unbroken `+1` run).  **A unit that delegates a band to a
callee AND reads it could not be expressed.**  `Gidney2025.prog` is written in exactly that
shape: `gLoop4Step` reads `c[cb+2·(2^w4−w4)+4·f+1+b]` for `b < f+1`, which is precisely the band
`mxDescending(f+1, accBase, 3, cb+2·(2^w4−w4)+4·f+1)` opens.  Fixing that read by INLINING the
callee's `measure` (the only move (1b) admitted) makes (1c) fire on the same unit, because the
conditional `lookupPP` + `gidneyCompare` own `(2^w4−w4)+f+1` slots BETWEEN the two literal
regions — no spelling makes that gap `+1`.

★ **WHY THIS IS A NEW SIBLING RATHER THAN A MUTATION OF `recWrites`.**  `recWrites` returns a list
of POINTS and its one other consumer is `slotWrittenTwice`, which compares those points with raw
`==`.  Crediting a callee's band BASE there as if it were a written point would (i) claim one slot
where the callee owns many, and (ii) manufacture false `slotWrittenTwice` refusals on the `.ite`
ALTERNATIVES that (1d-ii) deliberately exempts via `sameBranch`.  So the `.call` arm lives here, on
a type that can carry a WIDTH, and `recWrites` keeps its narrow meaning.  Its docstring is amended
to point here.

⚠ **WHAT THIS LAYER DOES NOT DO, SAID PLAINLY.**  `normE` COLLECTS NO LINEAR COMBINATION — it is a
constant-folder with unit/zero laws and a proved `normE_eval`, and `…+2·ell+1+ell+1` and the
arithmetically identical `…+3·ell+2` are DIFFERENT EXPRESSIONS to it.  It is NOT fixed here and
deliberately so: it is the load-bearing lemma of `Core/PlacementLimit.lean` and the elaborator
normalises placed wires with it, so a rewrite would need `normE_eval` re-proved and would move
every elaborated `Circ` in the corpus.  Instead the band algebra below works on the `+` SPINE —
which is how every `.prog` in the tree actually spells a running record base — and defers what it
cannot align, exactly as `checkFile`'s wire clause defers `wire < W`. -/

/-- A record REGION: `[base, base + width)`.  A literal `measure` is a region of width `1`; a CALL
    is a region of the callee's own declared width.  `via` names the callee (`""` for a `measure`)
    and exists only so a refusal can say whose band it was. -/
structure RecBand where
  base  : GExpr
  width : GExpr
  via   : String
  deriving Repr, DecidableEq

instance : Inhabited RecBand := ⟨⟨.lit 0, .lit 0, ""⟩⟩

/-- ★ THE WIDTH OF A GADGET'S OWN BAND: its declared `c:` with the record-base PARAMETER set to
    `0`.  `c: K` is a base-relative TOP OF RANGE (§9.6), so `K[cb := 0]` is the COUNT.
    `mxDescending[c: cb + W](W, base, stride, cb)` ⟶ `W`; `lookupPP[c: cb + 2^a - a - 1]` ⟶
    `2^a - a - 1`.  A unit with no record-base parameter has an absolute `c:` and is not
    delegable, so its width is its `c:` outright. -/
def bandWidthOf (rb : String → Option Nat) (d : GadgetDecl) : GExpr :=
  match rb d.name with
  | some p => (match d.params[p]? with
               | some v => normE (d.cwidth.subst [(v, .lit 0)])
               | none   => normE d.cwidth)
  | none   => normE d.cwidth

/-- ⚠⚠★★★ **DATA, NOT A CLOSURE — AND THAT IS THE WHOLE POINT, FOR THE SECOND TIME IN THIS FILE.**
    `recBaseRoundL`'s docstring records the first: a `let tbl := …; fun nm => …` is free to float
    the table INSIDE the lambda, so every lookup recomputes it.  Written as a closure, this table
    made `CainXu2026.prog` (62 gadgets, several calls per body) stop terminating — measured,
    >200 s against 1 s — because `callBand` looks the callee up once per CALL SITE.  A `List`
    cannot be re-derived by anyone. -/
abbrev BandTbl := List (String × Nat × List String × GExpr)

/-- Callee ⟶ (record-base parameter index, formals, band width). -/
def bandTableOf (gs : List GadgetDecl) (rb : String → Option Nat) : BandTbl :=
  gs.filterMap (fun d => (rb d.name).map (fun p => (d.name, p, d.params, bandWidthOf rb d)))

def bandOf (bt : BandTbl) (nm : String) : Option (Nat × List String × GExpr) :=
  (bt.find? (fun q => q.1 == nm)).map (fun q => q.2)

/-- ★★★ **THE CONSUMER RULE.**  A unit whose record band is based at a FORMAL it never writes —
    no literal `measure`, no record-bearing call, and at least one `when` — is a CONSUMER: it does
    not own its band, it READS one its caller already filled.  `Gidney2025.prog`'s
    `ventCorrectAt[c: mBase + stride*width](mBase, stride, width, tgtBase, tgtStride)` is the
    shape, and its own comment says so ("it writes nothing, so it is a CONSUMER and owns no
    slots").

    ⚠⚠ **THE DUAL IS WHAT KEEPS THIS FROM BEING A HOLE.**  Exempting a consumer's reads only moves
    the obligation; it does not discharge it.  So `uncoveredReads` treats a CALL TO A CONSUMER as a
    READ of the callee's whole band at the call site, checked against the CALLER's write bands.
    Dropping that half would let any dead read be laundered through a one-line wrapper. -/
def isConsumerBody (bt : BandTbl) (d : GadgetDecl) : Bool :=
  -- ★★ **"BASED AT A FORMAL" IS A CONJUNCT, NOT A DESCRIPTION.**  A caller can only thread a band
  --    into a unit that has a record-base PARAMETER to receive it, and `bandOf` isSome is exactly
  --    that (`recBaseTable` resolves the parameter INDEX or nothing).  Without this, a gadget
  --    reading a LITERAL `c[0]` — nothing to inherit, no caller could ever supply it — would be
  --    exempted as a consumer, which is `ParserCheck` §11b (B3) and a straight vacuity.
  (bandOf bt d.name).isSome
    && (recWrites d.body).isEmpty && !(recReads d.body).isEmpty
    && (callArgSites d.body).all (fun q => (bandOf bt (if isRev q.1 then dropRev q.1 else q.1)).isNone)

/-- The names of the file's CONSUMER gadgets.  ⚠ Computed against the FULL band table: a consumer
    by definition makes no record-bearing call, so this is a single pass, not a fixpoint. -/
def consumerNames (gs : List GadgetDecl) (bt : BandTbl) : List String :=
  gs.filterMap (fun d => if isConsumerBody bt d then some d.name else none)

/-- The band a CALL opens, with the callee's formals substituted by the call's arguments.
    ⚠ Returns `none` for a CONSUMER: a consumer writes nothing, so crediting its band as WRITTEN
    would be the exact vacuity this layer exists to close. -/
def callBand (bt : BandTbl) (cons : List String)
    (n : String) (args : List GExpr) : Option RecBand :=
  let key := if isRev n then dropRev n else n
  if cons.contains key then none else
  match bandOf bt key with
  | none => none
  | some (p, ps, wdt) =>
      match args[p]? with
      -- ⚠ BOTH FIELDS ARE STORED ALREADY NORMALISED.  `coverOf` compares a normalised read
      --   against them with RAW `==`; re-normalising a band base once per (band, read) pair is
      --   what made `CainXu2026.prog` — 61 gadgets with slot expressions hundreds of nodes
      --   deep — stop terminating.  Measured: >120 s, against 1 s before and after.
      | some a => some ⟨normE a, normE (wdt.subst (ps.zip args)), key⟩
      | none   => none

/-- ★★ **A LOOP'S BANDS, SWEPT.**  Trip `v` of `for lo ≤ v < hi` opens `[B(v), B(v)+W)`.  When
    `B` is affine in `v` with coefficient `c ≥ 1` and the width is exactly `c`, the trips TILE and
    the union is `[B(lo), B(lo) + c·(hi−lo))` — the shape `for 0 ≤ k < W: measure … ↦ c[cb+k]`
    satisfies, and `mxDescending`'s body is literally that.

    ⚠ `c = 0` means every trip opens the SAME band, so the union IS that band (and clause (1d-i)
    refuses the shape anyway).  Anything else returns `none` — claiming NOTHING is the safe
    direction for a WRITE set. -/
def sweepBand (v : String) (lo hi : GExpr) (bd : RecBand) : Option RecBand :=
  match affineIn v bd.base with
  | none        => none
  | some (c, k) =>
      if c == 0 then some bd
      else if normE bd.width == GExpr.lit c then
        -- ★ `k` FIRST: every `.prog` spells a running base `cb + …`, and `1 + cb` would not match
        --   it structurally.  `normE` has no commutativity.
        some ⟨normE (.add k (.mul (.lit c) lo)), normE (.mul (.lit c) (.sub hi lo)), bd.via⟩
      else none

/-- ★★★ **EVERY RECORD REGION A TERM OPENS — `measure` AND `.call` ALIKE.**  This is the `.call`
    arm clause (1b) and clause (1c) were missing, credited through the argument sitting at the
    callee's record-base parameter — exactly as `recOriginsX` (`:2028`) has done since
    2026-08-19.  Loops are SWEPT (`sweepBand`), so a band opened per trip becomes one region. -/
partial def recWriteBands (bt : BandTbl) (cons : List String) :
    Circ → List RecBand
  | .measure _ c => [⟨normE c, .lit 1, ""⟩]
  | .call n args _ => (callBand bt cons n args).toList
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => recWriteBands bt cons b
  | .seq a b | .ite _ a b => recWriteBands bt cons a ++ recWriteBands bt cons b
  | .forRange v lo hi b | .forRangeH v lo hi b =>
      (recWriteBands bt cons b).filterMap (sweepBand v lo hi)
  | .forRangeDown v hi b => (recWriteBands bt cons b).filterMap (sweepBand v (.lit 0) hi)
  | _ => []

/-- The same regions with the loop binders still IN SCOPE — no sweep.  Used only to seed a loop
    body with its own writes, which is how `firstUnwrittenRead` has always let trip `i` read what
    trip `i-1` wrote. -/
partial def recBandsHere (bt : BandTbl) (cons : List String) :
    Circ → List RecBand
  | .measure _ c => [⟨normE c, .lit 1, ""⟩]
  | .call n args _ => (callBand bt cons n args).toList
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => recBandsHere bt cons b
  | .seq a b | .ite _ a b => recBandsHere bt cons a ++ recBandsHere bt cons b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => recBandsHere bt cons b
  | _ => []

/-- Peel the trailing ℕ-subtractions off a read: `((b + δ) − y₁) − y₂` ⟶ core `b + δ`, subs
    `[y₁, y₂]`.  ⚠ NOT a rewrite: nothing is claimed about `b + (δ − y)`, which is FALSE in ℕ
    when `y > δ`.  The two halves are discharged separately below. -/
partial def peelSubs : GExpr → GExpr × List GExpr
  | .sub a b => let (c, ys) := peelSubs a; (c, ys ++ [b])
  | e        => (e, [])

/-- The offset of `e` over the base `b`, along the `+` SPINE — the same walk `basedAt` does, but
    returning the offset instead of a Bool.

    ⚠⚠ **BOTH ARGUMENTS MUST ALREADY BE `normE`-NORMALISED, AND THAT IS A PERFORMANCE CONTRACT,
    NOT A STYLE NOTE.**  The obvious spelling normalises each PREFIX of the spine as it walks,
    which is `O(size²)` on a left-nested `+` chain — and every running record base in the corpus
    is exactly such a chain.  `CainXu2026.prog` stopped terminating on it (>120 s, from 1 s).
    Normalising ONCE at the top is equivalent: `normE` maps `.add a b` to `.add (normE a)
    (normE b)` except when a side folds to `.lit 0`, and that only SHORTENS the spine. -/
partial def offsetOver (b : GExpr) (e : GExpr) : Option GExpr :=
  if e == b then some (.lit 0)
  else match e with
       | .add x y => (offsetOver b x).map (fun d => if d == GExpr.lit 0 then y else .add d y)
       | _        => none

/-- Recognize a relative address with interleaved additions and natural subtractions.
This is only a dependency test: subtraction can move the address below the base, so it
must never discharge containment. In particular, consumer endpoint construction adds a
width after the caller's subtractions and cannot use `peelSubs` alone. -/
partial def relativeSpine (b : GExpr) (e : GExpr) : Bool :=
  if e == b then true else
  match e with
  | .add x _ | .sub x _ => relativeSpine b x
  | _ => false

/-- ★ `v < min(x, y)` GIVES BOTH `v < x` AND `v < y`.  `min(a,b)` desugars to `.ifLt a b a b`
    (`parseIndexExpr`, `:763`), so this is a syntactic and ℕ-sound WIDENING of the binder table.
    ⚠ Applied only by the record clauses (`dischargeSlotR`), never by the wire clause: widening
    there would change `decided`/`obls` counts that other files pin. -/
def expandMinBinders (bs : List (String × GExpr)) : List (String × GExpr) :=
  bs.flatMap (fun (v, b) =>
    match b with
    | .ifLt x y a c => if a == x && c == y then [(v, b), (v, x), (v, y)] else [(v, b)]
    | _             => [(v, b)])

/-- Decide `d < W` for the record clauses: closed arithmetic first, then the affine discharger
    over the min-widened binder table. -/
def dischargeSlotR (bs : List (String × GExpr)) (d W : GExpr) : Bool :=
  if closedE d && closedE W then d.eval [] [] < W.eval [] []
  else (dischargeWire (expandMinBinders bs) d W).isSome

/-- Three-valued, because a read that cannot be PLACED and a read that cannot be DECIDED are
    different findings: the first is the dead branch clause (1b) exists to catch, the second is an
    obligation of the same kind the wire clause already returns. -/
inductive Cover where
  | yes
  | no
  | unknown
  deriving Repr, DecidableEq

/-- ★★★ **IS `r` IN `[base, base + width)`?**  Two shapes, and each half is ℕ-sound on its own:

    * `r = base + δ` on the `+` spine ⟹ need `δ < width`.
    * `r = (base + δ) − y` ⟹ **upper** `r ≤ base + δ < base + width` needs only `δ < width`, and
      **lower** `r ≥ base` needs `y ≤ δ`, discharged as `y < δ + 1`.  This is what admits
      `gQftMeasure`'s `c[cb + u − d]` under `1 ≤ d < min(g, u+1)` without any ℕ-subtraction rule.

    ⚠ More than one subtrahend returns `unknown`: the sum would have to be bounded and `normE`
    cannot form it.

    ⚠ `r` MUST ARRIVE `normE`-NORMALISED (`coverBy` does it once) — see `offsetOver`. -/
def coverOf (bs : List (String × GExpr)) (bd : RecBand) (r : GExpr) : Cover :=
  let (core, ys) := peelSubs r
  match offsetOver bd.base core with
  | none =>
      if !relativeSpine bd.base core then .no
      else if closedE r && closedE bd.base && closedE bd.width then
        if bd.base.eval [] [] ≤ r.eval [] [] &&
            r.eval [] [] < bd.base.eval [] [] + bd.width.eval [] [] then .yes else .no
      else .unknown
  | some d =>
      -- ★★ A CLOSED OFFSET AGAINST A CLOSED WIDTH IS **DECIDED**, in BOTH directions.  This is
      --    what keeps the repair from being a weakening: `wr(cb)` opens one slot and `c[cb+500]`
      --    is 500 past its end, so the band REFUTES the read rather than merely failing to
      --    support it.  A `basedAt`-style spine test could only say "same base" and had to admit
      --    it — that was a documented hole (`ParserCheck` §11b (A4)) and it is closed here.
      let inRange : Cover :=
        if closedE d && closedE bd.width then
          (if d.eval [] [] < bd.width.eval [] [] then .yes else .no)
        else if (dischargeWire (expandMinBinders bs) d bd.width).isSome then .yes
        else .unknown
      match inRange with
      | .no      => .no
      | .unknown => .unknown
      | .yes     => match ys with
        | []  => .yes
        | [y] => if dischargeSlotR bs y (normE (.add d (.lit 1))) then .yes else .unknown
        | _   => .unknown

/-- The verdict of the whole write set on one read: `yes` if ANY band covers it, `unknown` if any
    band could and none does, `no` only when NO band even shares its spine.  Short-circuits on
    the first `yes` — the write set grows with the term and `coverOf` is not free. -/
def coverBy (bs : List (String × GExpr)) (wr : List RecBand) (r0 : GExpr) : Cover :=
  let r := normE r0
  let rec go : List RecBand → Bool → Cover
    | [],       su => if su then .unknown else .no
    | bd :: bs', su =>
        match coverOf bs bd r with
        | .yes     => .yes
        | .unknown => go bs' true
        | .no      => go bs' su
  go wr false

/-- ★★★★★ **THE CONSUMER DUAL, AT ONE CALL SITE.**  Exempting a CONSUMER's reads only MOVES the
    obligation — so a call to a consumer is itself a READ here, of the callee's whole band
    `[a, a + w)` with the callee's formals substituted by this call's arguments.  Both endpoints
    are checked against the CALLER's write set; a symbolic containment becomes an obligation, the
    same as any other undecided offset.

    ⚠ Without this, any dead read could be laundered through a one-line wrapper gadget.  A call to
    a NON-consumer reads nothing (its band is a WRITE, credited by `callBand`). -/
def uncoveredCallReads (bt : BandTbl)
    (cons : List String) (bs : List (String × GExpr)) (wr : List RecBand)
    (n : String) (args : List GExpr) : List (GExpr × Bool) :=
  let key := if isRev n then dropRev n else n
  if !(cons.contains key) then [] else
  match bandOf bt key with
  | none => []
  | some (p, ps, wdt) =>
      match args[p]? with
      | none   => []
      | some a =>
          let w  := normE (wdt.subst (ps.zip args))
          -- the band's LAST slot is `a + w - 1`; covering both endpoints covers the run between
          let hi := normE (.sub (.add a w) (.lit 1))
          (match coverBy bs wr a with
           | .yes => [] | .unknown => [(a, true)] | .no => [(a, false)])
          ++ (match coverBy bs wr hi with
              | .yes => [] | .unknown => [(hi, true)] | .no => [(hi, false)])

/-- ★★★ **CLAUSE (1b), WITH THE `.call` ARM.**  Walks the term in EXECUTION ORDER carrying the
    regions opened so far and returns every `when c[k]:` the write set does not cover, tagged with
    WHY: `false` = no band shares its spine (a genuinely dead branch — the finding clause (1b) has
    always made), `true` = a band could cover it but the offset is symbolic and undischarged (an
    obligation, reported as such).

    ★ THE CONSUMER DUAL lives on the `.call` arm: a call to a CONSUMER is a READ of the callee's
    whole band, checked against THIS unit's write set, so the obligation is TRANSFERRED and never
    dropped.

    ⚠ **RETURNS THE REGIONS IT OPENED ALONGSIDE THE READS, AND THAT IS WHY.**  The obvious
    spelling calls `recWriteBands` on the left half at every `.seq` node, which re-walks the whole
    prefix once per statement — `O(n²)` traversals, each substituting and normalising expressions
    hundreds of nodes deep.  Threading the regions out of the SAME traversal makes it one pass. -/
partial def uncoveredReadsB (bt : BandTbl) (cons : List String)
    (bs : List (String × GExpr)) (wr : List RecBand) : Circ → List (GExpr × Bool) × List RecBand
  | .measure _ c => ([], [⟨normE c, .lit 1, ""⟩])
  | .cif c b =>
      let here := match coverBy bs wr c with
        | .yes => [] | .unknown => [(c, true)] | .no => [(c, false)]
      let (rs, bds) := uncoveredReadsB bt cons bs wr b
      (here ++ rs, bds)
  -- ★ a record parity reads `c[k(v)]` for every `v < n`: the read is checked with `v` bound.
  | .cifPar v n c _ b =>
      let here := match coverBy ((v, n) :: bs) wr c with
        | .yes => [] | .unknown => [(c, true)] | .no => [(c, false)]
      let (rs, bds) := uncoveredReadsB bt cons bs wr b
      (here ++ rs, bds)
  | .seq a b =>
      let (ra, ba) := uncoveredReadsB bt cons bs wr a
      let (rb, bb) := uncoveredReadsB bt cons bs (wr ++ ba) b
      (ra ++ rb, ba ++ bb)
  | .ite _ a b =>
      let (ra, ba) := uncoveredReadsB bt cons bs wr a
      let (rb, bb) := uncoveredReadsB bt cons bs wr b
      (ra ++ rb, ba ++ bb)
  | .ctrl _ b | .embed _ b => uncoveredReadsB bt cons bs wr b
  -- a loop's body may read what an EARLIER TRIP wrote, so its own regions are in scope with the
  -- binder still bound; what leaves the loop is the SWEPT union.
  | .forRange v lo hi b | .forRangeH v lo hi b =>
      let bh := recBandsHere bt cons b
      let (rs, _) := uncoveredReadsB bt cons ((v, hi) :: bs) (wr ++ bh) b
      (rs, bh.filterMap (sweepBand v lo hi))
  | .forRangeDown v hi b =>
      let bh := recBandsHere bt cons b
      let (rs, _) := uncoveredReadsB bt cons ((v, hi) :: bs) (wr ++ bh) b
      (rs, bh.filterMap (sweepBand v (.lit 0) hi))
  | .call n args _ =>
      (uncoveredCallReads bt cons bs wr n args, (callBand bt cons n args).toList)
  | _ => ([], [])

/-- ★★★ **CLAUSE (1b) AT A UNIT.**  The uncovered reads of a body, under no binders and an empty
    write set.  ★ THE OBLIGATION IS THE PARSE: this is what `checkFile` calls. -/
def uncoveredReads (bt : BandTbl) (cons : List String)
    (body : Circ) : List (GExpr × Bool) :=
  (uncoveredReadsB bt cons [] [] body).1

/-- ★ THE CHECK.  Returns the residual report, or the first refusal.

    Three things are decided here and nothing is assumed:
      1. every call resolves against the file's own gadgets, at the right arity;
      2. no body has more measurement sites than its `c:` declares;
      3. every wire expression is compared with the enclosing `q:` — decided when both are closed,
         RETURNED as an obligation otherwise. -/
def checkFile (f : ProgFile) : Except Err CheckReport := do
  let defined := f.gadgets.map (fun d => (d.name, d.params.length))
  -- ── (0) ★★★ THE SPEC BLOCKS.  Scope FIRST, because an unbound name in a `requires` is not an
  --      error downstream: `GExpr.eval` reads it as 0 and the precondition becomes unsatisfiable.
  if f.params.contains dimVar then throw .specDimDeclared
  -- ── (0a) ★★★ THE `define` TABLE — `SpecTem/GRAMMAR.md` §5, and it comes FIRST because a
  --      `define` is expanded into every `requires` that calls it: a bad table is a bad spec
  --      everywhere, and diagnosing it at the call site would name the wrong line.
  for d in f.defines do
    -- ⚠⚠ SKIP A BODY THAT ALREADY CARRIES THE PLACEHOLDER.  A `define` whose own body recorded a
    --   refusal (a self-call, a forward reference, a bad arity) was expanded to `#define`, which is
    --   a FREE NAME — so the scope clause below would fire on it and report `specDefineFreeName`
    --   for what is really `specDefineRecursive`.  Skipping here, and throwing the RECORDED
    --   refusal at (0b), is what makes each of these clauses attributable to its own fixture.
    if (d.body.freeVars []).contains defineErrVar then continue
    if (f.defines.filter (fun e => e.name == d.name)).length > 1 then
      -- ⚠ THE `f(0,…)` / `f(k+1,…)` PAIR LANDS HERE TOO, and `specDefineRecursive` below is the
      --   accurate diagnosis of it — so the non-identifier formal is checked FIRST.
      match d.formals.find? (fun x => !isIdent x) with
      | some _ => throw (.specDefineRecursive d.name)
      | none   => throw (.specDefineDuplicate d.name)
    -- a formal that is not a NAME is §5's recursive shape (`f(0, …)`, `f(k+1, …)`)
    match d.formals.find? (fun x => !isIdent x) with
    | some _ => throw (.specDefineRecursive d.name)
    | none   => pure ()
    -- ⚠ SHADOWING IS NOT SILENT.  A formal spelled like a `params`/`arrays` entry, like the
    --   reserved `dim`, or like another formal of the same `define`, has two readings that both
    --   type-check and denote different numbers (`GRAMMAR.md` §4 makes the point for gadgets).
    for x in d.formals do
      if x == dimVar || f.params.contains x || f.arrays.contains x
         || (d.formals.filter (fun y => y == x)).length > 1 then
        throw (.specDefineShadowsParam d.name x)
    -- ★★★ SCOPE: A BODY MAY NAME ONLY ITS OWN FORMALS.  Earlier `define`s are already EXPANDED
    --   away by the parser, so they leave no free name; a `params` entry is deliberately NOT in
    --   scope (see `Err.specDefineFreeName`), and neither is `dim`.
    match d.body.freeVars d.formals with
    | n :: _ => throw (.specDefineFreeName d.name n)
    | []     => pure ()
    -- an array read has no `ArrEnv` supplier, exactly as in a `requires` (`specArrayRead`)
    -- ★ …with the same exception, for the same reason: `recRegsArr` is the reserved key a
    --   `c[band]` reads, not a name the file could have declared.
    match d.body.arrSyms.filter (· != recRegsArr) with
    | n :: _ => throw (.specDefineFreeName d.name (n ++ "[…]"))
    | []     => pure ()
  -- ── (0b) ★★★ THE CALL-SITE REFUSALS THE PARSER RECORDED.  See the `Err` header (§1c) for why
  --      they arrive here rather than as a `parseFile` string: `"parse error"` names no clause.
  match f.defineErrs with
  | e :: _ => throw e
  | []     => pure ()
  for s in f.specs do
    if (f.specs.filter (fun t => t.unit == s.unit)).length > 1 then
      throw (.specDuplicateUnit s.unit)
    -- `GRAMMAR.md` §4: gadget formals are a binder and scope over that gadget's `spec`.
    -- ★ THE PROGRAM'S UNIT NAME IS `f.progName`, NOT THE LITERAL `"program"`.  It defaults to
    --   `"program"`, so the anonymous form is the same test it always was; a NAMED program is now
    --   nameable by its `spec` block, which is what `GRAMMAR.md` §9.1 rules.
    let formals : List String :=
      if f.programs.any (fun d => d.name == s.unit) then []
      else match f.gadgets.find? (fun d => d.name == s.unit) with
           | some d => d.params
           | none   => []
    unless (f.programs.any (fun d => d.name == s.unit))
             || (f.gadgets.any (fun d => d.name == s.unit)) do
      throw (.specUnknownUnit s.unit)
    -- ⚠⚠ TOLERATE THE PLACEHOLDER, exactly as (0a) does for a `define` body.  This reader SKIPS
    --   every `define` body by design, so a `requires` that CALLS a declared `define` carries
    --   `#define` here.  That is not a free name in the file — it is this reader saying "not my
    --   column".  The spec column's one reader is `QParamParser`, which resolves the call properly
    --   and is what `qparmspec_def` binds.  Without this, `parseChecked` refused EVERY program file
    --   whose precondition calls a `define` — `Lookup` and `Shor` both, and a one-`define`
    --   file reproduces it.  A genuinely unbound name is still refused, because it is not `#define`.
    -- ★ THE BLOCK'S OWN PREFIX BINDERS ARE IN SCOPE, exactly as `GRAMMAR.md` §4's binder
    --   table says: a quantifier binds over the block it heads.
    match (s.requires.freeVars (dimVar :: f.params ++ formals ++ s.binders)).filter (· != defineErrVar) with
    | n :: _ => throw (.specFreeName s.unit n)
    | []     => pure ()
    -- ★ AN ARRAY READ IS ADMITTED EXACTLY WHEN THE FILE DECLARES THE ARRAY.  A declared name is
    --   what a consumer's `ArrEnv` can be keyed to (`Exercise/Spec/Lookup.lean`'s `lookupAenv`
    --   supplies `"T"`, matching `arrays T`); an UNDECLARED one has no supplier and `.idx` would
    --   silently read `0`, which is the `specFreeName` vacuity again.
    --   ★ THE RESERVED RECORD SUPPLIER IS NOT AN ARRAY PARAMETER.  A `c[band]` read (§7) reports
    --     `GateLang.recRegsArr` from `arrSyms` — it must, or `gexpr_eval_congr` would be false of
    --     that arm — but it is a RESERVED key a consumer binds (`GateLang.recRegsEnv`), exactly as
    --     `dim` is a reserved variable this same check binds two lines above.  `#` is unforgeable
    --     in a surface identifier, so nothing a file writes can reach this filter.
    match (s.requires.arrSyms.filter (· != recRegsArr)).find? (fun n => !f.arrays.contains n) with
    | some n => throw (.specArrayRead s.unit n)
    | none   => pure ()
  let mut decided := 0
  let mut obls : List WireObligation := []
  let mut placed := 0
  let mut atId := 0
  let mut blocks := 0
  -- the program is checked too, under its own `qubits` / `records`
  let recBase := recBaseTable f.gadgets
  -- §7c: the record-band table and the CONSUMER set, built once for the whole file.
  let bandTbl := bandTableOf f.gadgets recBase
  let consumers := consumerNames f.gadgets bandTbl
  let units : List (String × GExpr × GExpr × Circ × RecBase) :=
    (f.gadgets.map (fun d => (d.name, d.width, d.cwidth, d.body, recBaseOf recBase d)))
      -- ★ the program is listed under ITS OWN NAME, so a width/slot refusal names the unit the
      --   author wrote rather than the generic word `program`.
      -- ★ EVERY program, each under ITS OWN name and base — not just the first.
      ++ f.programs.map (fun d => (d.name, d.qubits, d.records, d.body, RecBase.at d.qubits))
  for (nm, w, cw, body, ownBase) in units do
    -- (1) calls: the callee must exist, at the right arity, and the PLACEMENT is tallied
    for (callee0, got, m) in callSites body do
      -- ★ a REVERSED call (`uncompute g(…)`) names `!rev!g`; it resolves against `g`.
      let callee := if isRev callee0 then dropRev callee0 else callee0
      match defined.find? (fun p => p.1 == callee) with
      | none => throw (.unknownGadget nm callee)
      | some (_, expected) =>
          if expected != got then throw (.gadgetArity nm callee expected got)
      -- ★★★ AND THIS IS THE CHECK `Circ.inv` COULD NOT HAVE.  `Circ.reverse` cannot produce the
      -- adjoint of an `Rz`: `diag(1, e^{−iπ/2^k})` has a FIXED sign and no `Rz` denotes its
      -- conjugate, so reversing a region containing one silently yields the WRONG circuit.
      -- `Circ.reverseOk` says so, and at a CALL the checker can close over the callee's body
      -- TRANSITIVELY — which is precisely what an `inv` node over an arbitrary term could not do,
      -- because at a symbolic `n` it could not know what the term would become.
      if isRev callee0 then
        if !(reverseClosureOk f.gadgets 32 callee) then
          throw (.irreversible nm callee)
      if m.isId then atId := atId + 1 else placed := placed + 1
    -- (1b) ★★★ THE CLASSICAL REGISTER DISCIPLINE.  Both clauses exist because a record write is
    --      an XOR against a slot that starts at 0 (`GateLangLower.lean`, `.measure` arm): one
    --      write assigns, two cancel, and a read with no write is dead.
    let wrs := recWrites body
    for k in wrs do
      if (wrs.filter (fun e => e == k)).length > 1 then throw (.slotWrittenTwice nm k)
    -- ★★★★★ **THE `.call` ARM — §7c.**  `firstUnwrittenRead` compared a read with `wr.contains`,
    --      raw structural equality against this unit's OWN literal `measure` slots, so a `when`
    --      on a DELEGATED band was refused however it was spelled.  `uncoveredReads` credits the
    --      callee's region through the argument at its record-base parameter, exactly as
    --      `recOriginsX` (`:2028`) has since 2026-08-19, and returns a VERDICT per read:
    --        `false` — no write band even shares the read's `+` spine.  That is the dead branch
    --                  clause (1b) has always caught, and it still refuses it.
    --        `true`  — a band could cover it but the offset is symbolic and undischarged.  Filed
    --                  as an obligation, the same treatment the wire clause gives `wire < W`.
    --      ⚠ NOT A WEAKENING OF THE CLOSED CASE: `dischargeSlotR` decides closed offsets against
    --      closed widths numerically, so every refusal that was decidable before is decidable now.
    -- ★★★★★ THE CONSUMER RULE.  A unit that writes NOTHING and reads a band based at one of its
    --      own formals does not own that band — its caller does.  Its reads are therefore not
    --      checked HERE; they are checked at every CALL SITE by `uncoveredCallReads`, which is
    --      the DUAL and is what makes this a TRANSFER rather than an exemption.
    unless consumers.contains nm do
      for (k, sym) in uncoveredReads bandTbl consumers body do
        if !sym then throw (.slotReadBeforeWrite nm k)
        else obls := obls ++ [{ gadget := nm, wire := k, width := cw, binders := [] }]
    -- (1c) ★★★ FIRST COME, FIRST SERVE.  Consecutive slots differ by exactly one.  Compared
    --      through `normE`, so `cb+i+1` and `cb+(i+1)` are the same slot and a genuine gap is not
    --      hidden by a spelling.
    let ordered := slotsInOrder body
    -- ★ FIRST COME, FIRST SERVE STARTS AT ZERO.  Consecutiveness alone let a unit begin at 8.
    match ordered.head? with
    | some first =>
        -- strip the unit's OWN base, the same way the width comparison does: the program's
        -- slots carry `qubits + k`, a gadget's carry `k` outright.
        let f0 := match first, cw with
          | .add b1 e1, .add b2 _ => if b1 == b2 then e1 else first
          | _, _ => first
        if closedE f0 && f0.eval [] [] != 0 then throw (.slotsDoNotStartAtZero nm f0)
    | none => pure ()
    -- ★★★★★ **(1c) NOW RUNS OVER REGIONS, NOT POINTS — §7c.**  `slotsInOrder` had no `.call` arm,
    --      so a callee-owned band was an invisible GAP and two literal `measure`s straddling one
    --      were required to differ by `+1`.  That is the half of the joint unsatisfiability
    --      (1b)'s repair does NOT cover, and `gLoop4Step` is the witness: `lookupPP` +
    --      `gidneyCompare` own `(2^w4−w4)+f+1` slots between its two literal regions.
    --      A region's successor must start where it ENDS (`base + width`), and a `measure` is a
    --      region of width `1` — so on a unit that delegates nothing this is the OLD rule,
    --      character for character.
    let regions := recBandsHere bandTbl consumers body
    for (a, b) in regions.zip (regions.drop 1) do
      let want := normE (.add a.base a.width)
      -- ⚠ AN EXACT COLLISION IS NOT AN ORDERING FAULT, AND (1d-ii) OWNS IT.  `rel(4); rel(4)`
      --   now has two REGIONS at the same base, which this clause would report as
      --   `slotOutOfOrder` — a true but WRONGLY-ATTRIBUTED refusal, and `ParserCheck` §11's
      --   control demands `recOriginsCollide`.  Skipping identical bases here leaves the
      --   diagnosis to the clause that names it.  ★ Nothing escapes: a duplicated `measure` is
      --   `slotWrittenTwice` (above) and a duplicated CALL is `recOriginsCollide` (below).
      if normE b.base == a.base then pure ()
      else if normE b.base != want then
        -- ⚠ REFUSE ONLY WHAT IS DECIDED.  Both endpoints closed ⟹ arithmetic, and every refusal
        --   the point-wise rule used to make is one of these (a literal `measure` chain has
        --   `width = 1` throughout).  A symbolic straddle is left alone rather than refused,
        --   because `normE` COLLECTS NO LINEAR COMBINATION: `…+2·ell+1+ell+1` and `…+3·ell+2`
        --   denote the same slot and it cannot see it.  ★ That is strictly MORE detection than
        --   before, where a call contributed nothing at all — never a false refusal.
        if closedE want && closedE b.base then throw (.slotOutOfOrder nm want b.base)
        else if a.via.isEmpty && b.via.isEmpty then throw (.slotOutOfOrder nm want b.base)
    -- (1d) ★★★ THE RECORD BASE IS ANCHORED, ACROSS CALLS -- which (1c) structurally COULD NOT
    --      do, because `slotsInOrder` has no `.call` arm.  Ordered AFTER (1c) so that §9's
    --      control stays attributable to `slotsDoNotStartAtZero`: on an input both clauses can
    --      see, the older and narrower one must be the one that fires.
    let origs := recOriginsX recBase [] [] [] body
    -- (1d-0) ★★★★★ A UNIT THAT OWNS RECORDS MUST DECLARE A CLASSICAL WIDTH — 2026-08-19.
    --        `Err.undeclaredRecords` existed but was reachable only through `measSites`, which
    --        has no `.call` arm; so `gidneyMeasReverse[q: 3·n](n, cb)` — responsible for all `n`
    --        record slots and declaring NO `c:` at all — passed.  `c:` DEFAULTS to `0`
    --        (`parseGadgetHead`), so omission was legal by construction for every DELEGATING
    --        unit.  ⚠ The test is SYNTACTIC (`cw == .lit 0`) rather than `closedE`-guarded,
    --        because the honest declarations here are symbolic (`c: cb+n`) and a value test
    --        would skip exactly the units that need it.
    unless origs.isEmpty do
      if cw == .lit 0 then throw (.undeclaredRecords nm (measSites body + origs.length))
    -- (1d-i) ★★★★★★ AN ORIGIN UNDER A LOOP MUST BE INDEXED BY THAT LOOP.  `for 0 <= i < n:
    --        measure i -> c[0]` used to pass EVERY clause — `recWrites` sees one site, so
    --        `slotWrittenTwice` cannot fire — while writing one record bit `n` times.  This is
    --        the clause that makes `slotsInOrder`'s "trip `i` writes slot `i`" a checked fact
    --        instead of an assumption, and it closes the SAME hole under `forRangeDown`.
    for o in origs do
      for v in o.loops do
        unless (o.e.freeVars []).contains v do
          throw (.recOriginLoopInvariant nm v o.e)
    -- (1d-ii) ★★★★★ TWO ORIGINS THAT CAN BOTH RUN AND NAME THE SAME SLOT COLLIDE.  Compared on
    --        `normE` of the UNSUBSTITUTED expression, so `g(cb+k)` twice inside one loop counts;
    --        skipped across `.ite` arms, which are alternatives.  ⚠ Collisions only — see
    --        `Err.recOriginsCollide` for why the partition itself is out of reach.
    for i in List.range origs.length do
      for j in List.range origs.length do
        if i < j then
          match origs[i]?, origs[j]? with
          | some o, some o' =>
              if sameBranch o.path o'.path && normE o.e == normE o'.e then
                throw (.recOriginsCollide nm (normE o.e))
          | _, _ => pure ()
    -- (1d-iii) THE BASE ITSELF.  ★ `firstOriginsX` yields one candidate per executable branch, so
    --        a compile-time `if` no longer hides its else-arm's opening slot behind the then-arm's.
    match origs with
    | [] => pure ()
    | _ =>
        match ownBase with
        | .ambiguous => throw (.recBaseAmbiguous nm)
        | .literal =>
            for o in firstOriginsX recBase [] [] body do
              let first := normE (o.e.subst o.bs)
              unless first == .lit 0 do throw (.recBaseDoesNotStartAtBase nm first (.lit 0))
        | .at b0 =>
            let b := normE b0
            for o in origs do
              unless basedAt b o.e do throw (.recBaseNotOwn nm o.e b)
            for o in firstOriginsX recBase [] [] body do
              let first := normE (o.e.subst o.bs)
              unless first == b do throw (.recBaseDoesNotStartAtBase nm first b)
    blocks := blocks + embedSites body
    -- (2) records: a body that measures must DECLARE a classical width, and a closed declaration
    --     must cover the sites.  `c:` defaults to `0`, so without the first clause a program that
    --     measures would pass by saying nothing.
    let sites := measSites body
    if closedE cw then
      let k := cw.eval [] []
      if 0 < sites && k == 0 then throw (.undeclaredRecords nm sites)
      if k < sites then throw (.tooManyRecords nm k sites)
    -- (2b) ★★★ SLOTS, AGAINST THE DECLARED CLASSICAL WIDTH — the same treatment wires get.
    for (bs, slot0) in slotExprsB [] body do
      -- ★ compare LOCAL index against LOCAL width: both carry the same base, so strip it.
      let (slot, cwL) := match slot0, cw with
        | .add b1 e1, .add b2 e2 => if b1 == b2 then (e1, e2) else (slot0, cw)
        | _, _ => (slot0, cw)
      let cw := cwL
      if closedE slot && closedE cw then
        let sv := slot.eval [] []
        let dv := cw.eval [] []
        if sv < dv then decided := decided + 1
        else throw (.slotOutOfWidth nm slot cw sv dv)
      else if (dischargeWire bs slot cw).isSome then
        decided := decided + 1
      else if closedE cw then
        -- ★★★ A CLOSED WIDTH ADMITS NO OBLIGATION.  `c: 1` says there is exactly ONE slot; a slot
        -- expression that cannot be shown below it is WRONG, not deferred.  Deferring it is what
        -- let `measurePhase[c: 1]` write `c[rec+i]` for `i < n` — the check fired and then filed
        -- the violation as future work.  A symbolic WIDTH still yields an obligation (below),
        -- because there the bound genuinely depends on a parameter.
        throw (.slotOutOfWidth nm slot cw 0 (cw.eval [] []))
      else
        obls := obls ++ [{ gadget := nm, wire := slot, width := cw, binders := bs }]
    -- (3) wires, UNDER THE BINDERS IN SCOPE
    for (bs, wire) in wireExprsB recBase [] body do
      if closedE wire && closedE w then
        let wv := wire.eval [] []
        let dv := w.eval [] []
        if wv < dv then decided := decided + 1
        else throw (.wireOutOfWidth nm wire w wv dv)
      else if (dischargeWire bs wire w).isSome then
        decided := decided + 1
      else
        obls := obls ++ [{ gadget := nm, wire := wire, width := w, binders := bs }]
  return { decided := decided, obligations := obls, placed := placed, atIdentity := atId
         , blocks := blocks }

/-- Convenience: parse and check in one step. -/
def parseChecked (src : String) : Except String ProgFile := do
  let f ← parseFile src
  -- ★★★ SURFACE -> PHYSICAL for the program's record-base arguments (§9.6).  It happens HERE
  -- and not in `parseFile` because it needs `recBaseTable`, a FIXPOINT over the gadget list
  -- that cannot be computed until every gadget is read.  `parseChecked` is documented above
  -- as the only door into this tree, so no consumer sees the unresolved form.
  let f := resolveRecArgs f
  match checkFile f with
  | .error e => throw e.pretty
  | .ok _    => return f

/-! ## §8 `seq` normalisation

`Circ.seq` associativity is the one thing no printer/parser pair can recover: a chain prints flat.
`nSeq` is the right-nested normal form both sides are compared under. -/

/-- Right-nested append.  Structural on the first argument. -/
def appendSeqS : Circ → Circ → Circ
  | .seq x y, z => .seq x (appendSeqS y z)
  | x,        z => .seq x z

/-- ⚠ THIS MUST NOT BE `partial`.  A `partial def` is opaque to the kernel, so **no theorem about
    it closes by `rfl`** — and `Exercise/ProgramsQ.lean` §2's five gadget-agreement theorems are
    exactly `nSeq d.body == nSeq e.body := rfl`.  Measured: with `nSeq` partial they fail with
    "Not a definitional equality". Written structurally, via `appendSeqS`. -/
def nSeq : Circ → Circ
  | .seq a b => appendSeqS (nSeq a) (nSeq b)
  | .cif c b => .cif c (nSeq b)
  | .cifPar v n c q b => .cifPar v n c q (nSeq b)
  | .ctrl c b => .ctrl c (nSeq b)
  | .embed o b => .embed o (nSeq b)
  | .ite p a b => .ite p (nSeq a) (nSeq b)
  | .forRange v lo hi b => .forRange v lo hi (nSeq b)
  | .forRangeH v lo hi b => .forRangeH v lo hi (nSeq b)
  | .forRangeDown v hi b => .forRangeDown v hi (nSeq b)
  | c => c

end Exercise.Parser

-- reparse-2026-08-29
