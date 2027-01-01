import FormalRV.QParamSpec.Parser.Expressions

/-!
# Statements, headers and the declarations beside circuits

The statement parser `parseBlock`, in which a block opens with a trailing `:`; the gadget and
program headers (`parseGadgetHead`), named map definitions (`parseMapDef`), and `spec` blocks
(`takeIndented`, `parseSpecBlock`), whose `assumes` and `ensures` lines are read by
`QParamParser.parseAssertion` rather than a second reader.
-/

namespace FormalRV.QParamSpec.ProgParser

open FormalRV.QParam.GateLang
open FormalRV.QParamSpec.Core (normE)
open FormalRV.QParamSpec.Core (SProp SpecDecl)

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! ## §5 Statements

One block rule: a block opens with a trailing `:` and nothing else. -/

/-- Net unclosed `(`/`[`/`{` on a line. -/
private def netOpen (s : String) : Int :=
  s.toList.foldl (fun acc ch =>
    if ch == '(' || ch == '[' || ch == '{' then acc + 1
    else if ch == ')' || ch == ']' || ch == '}' then acc - 1
    else acc) 0

/-- The head of a loop: its variable and its bounds. -/
inductive LoopHead
  | up (v : String) (lo hi : GExpr)
  | headFirst (v : String) (lo hi : GExpr)
  | down (v : String) (hi : GExpr)

/-- The variable of a loop. -/
def LoopHead.binder : LoopHead → String
  | .up v _ _ | .headFirst v _ _ | .down v _ => v

/-- Read `lo ≤ v < hi`, `lo ≤ v < hi headfirst` or `hi > v ≥ 0`. A first bound `lo < v` is
`lo + 1 ≤ v`. -/
def parseLoop (text : String) : Except String LoopHead := do
  let t := ((text.replace "≤" "<=").replace "≥" ">=").trimAscii.copy
  let malformed :=
    s!"malformed loop: `for {text}`  (expected `for lo ≤ v < hi:` or `for hi > v ≥ 0:`)"
  let name (v : String) : Except String String := do
    let v := v.trimAscii.copy
    unless isIdent v do throw s!"`{v}` is not a name a loop variable may take: `for {text}`"
    return v
  if t.endsWith ">= 0" then
    let some (hi, v) := splitOutside ">" (drpR t 4) | throw malformed
    return .down (← name v) (← parseExpr hi)
  let headFirst := t.endsWith " headfirst"
  let some (lo, upper) := splitOutside "<" (if headFirst then drpR t 10 else t) | throw malformed
  let closed := upper.startsWith "="
  let some (v, hi) := splitOutside "<" (if closed then drp upper 1 else upper) | throw malformed
  let v ← name v
  let lo ← parseExpr lo
  let lo := if closed then lo else .add lo (.lit 1)
  let hi ← parseExpr hi
  return if headFirst then .headFirst v lo hi else .up v lo hi

/-- **A wrapped statement - the one rule that makes it decidable.**

A statement whose brackets are still open cannot have ended, so the next line continues it.  That
is the whole rule, and it is why continuation is unambiguous even though blocks are delimited by
Indentation: a nested block is only ever opened by a line ending in `:`, and such a line is
bracket-balanced.  No text can be read both ways.

Without it the two largest corpus files do not parse.  `GE2021.prog` and `Gidney2025.prog`
call gadgets with fifteen-odd arguments and wrap them; the continuation line is indented further
than the call, so the reader met it as a nested block (`unparseable statement: gLoop3(...`).  The
`params` header had the same disease and was fixed corpus-side by repeating the keyword; a
statement has no keyword to repeat, so the rule has to live here. -/
partial def joinOpenBrackets (t : String) (rest : List String) : String × List String :=
  if netOpen t ≤ 0 then (t, rest)
  else match rest with
    | []      => (t, [])          -- unterminated: hand on so the real parser names the fault
    | l :: ls => joinOpenBrackets (t ++ " " ++ (stripComment l).trimAscii.copy) ls

/-- Does this line open a new top-level unit?  The guard that stops `joinHeaderLine` from
    swallowing the rest of the file when a header is genuinely malformed. -/
def opensUnit (t : String) : Bool :=
  t.startsWith "gadget " || t.startsWith "program" || t.startsWith "spec "

/-- A block header that wraps over several lines. It ends with `:`, and its parts (`[widths]`,
`(formals)`, `:`) may each stand on a line of their own, as in `ventCorrectAt` of `Gidney2025.prog`.
So balanced brackets alone do not show that a header is complete. -/
partial def joinHeaderLine (t : String) (rest : List String) : String × List String :=
  if netOpen t ≤ 0 && t.endsWith ":" then (t, rest)
  else match rest with
    | []      => (t, [])
    | l :: ls =>
        let nxt := (stripComment l).trimAscii.copy
        if nxt.isEmpty then joinHeaderLine t ls
        else if opensUnit nxt then (t, l :: ls)
        else joinHeaderLine (t ++ " " ++ nxt) ls

/-- Drop the lines that hold nothing but spaces and a comment. -/
def dropBlank (ls : List String) : List String :=
  ls.dropWhile (fun l => (stripComment l).trimAscii.copy.isEmpty)

/-- The lines of a header without their comments. A line whose brackets are open takes the next one.
-/
partial def logicalLines (ls : List String) : List String :=
  match dropBlank ls with
  | [] => []
  | l :: rest =>
      let (t, rest) := joinOpenBrackets (stripComment l).trimAscii.copy rest
      t :: logicalLines rest

/-- The statements that stand deeper than column `outer`. The first one fixes their column. -/
partial def parseBlock (maps : List MapDef) (outer : Nat) (ls : List String) :
    Except String (Circ × List String) :=
  match dropBlank ls with
  | [] => return (Circ.skip, [])
  | l :: rest => if indentOf l ≤ outer then return (Circ.skip, l :: rest)
                 else statements maps outer (indentOf l) (l :: rest)
where
  statements (maps : List MapDef) (outer column : Nat) (ls : List String) :
      Except String (Circ × List String) := do
    match dropBlank ls with
    | [] => return (Circ.skip, [])
    | l :: rest =>
      if indentOf l ≤ outer then return (Circ.skip, l :: rest)
      let t := (stripComment l).trimAscii.copy
      unless indentOf l == column do
        throw s!"this line starts after {indentOf l} spaces and the lines above it after \
                 {column}: {t}"
      let (t, rest) := joinOpenBrackets t rest
      let (stmt, rem) ← parseOne maps column t rest
      let (more, rem') ← statements maps outer column rem
      return (if more == Circ.skip then stmt else Circ.seq stmt more, rem')
  parseOne (maps : List MapDef) (column : Nat) (t : String) (rest : List String) :
      Except String (Circ × List String) := do
    --block forms
    if t.endsWith ":" then
      let head := (drpR t 1).trimAscii.copy
      let (inner, rem) ← parseBlock maps column rest
      if inner == Circ.skip then throw s!"`{head}` has no statements: indent them under it"
      -- `when c[k]:` — the runtime branch, on a named classical register slot.
      -- `Circ.cif` reads `St.c` — the classical array, disjoint from `St.q` (`GateLang.lean`
      -- §`runAt`) — so the slot is a register index.
      -- `when ⊕ v < n . (c[k] ∧ P):` — the record-parity guard
      --   (`docs/design/RECORD_PARITY_GUARD.md` §2).  Runs the body once iff
      --   `⊕_{v<n} (c[k(v)] ∧ P(v)) = 1`.  `Circ.cifPar`'s meaning is per record, which is that
      --   parity exactly when the body is an involution that does not read `v` — so the body is
      --   restricted to one `X`, `Z`, `CX` or `CZ` not mentioning `v`, and a negated predicate
      --   (`GPred` has no negation) is refused rather than approximated.
      if head.startsWith "when ⊕" then
        match splitOutside "." (drp head 6) with
        | some (bnd, guard) =>
            let some (v, n) := splitOutside "<" bnd
              | throw s!"a record parity binds `v < n`: `when ⊕ v < n . (c[k] ∧ P):`, got `{head}`"
            let vn := v.trimAscii.copy
            unless isIdent vn do throw s!"a record parity needs a binder: {head}"
            let nE ← parseExpr n
            let guard := guard.trimAscii.copy
            let g :=
              if guard.startsWith "(" && guard.endsWith ")" then drpR (drp guard 1) 1 else guard
            let (slotS, predS) := (splitOutside "∧" g).getD (g, "")
            let slot ← parseSlot slotS
            let pr ← if predS.isEmpty then pure (GPred.nonzero (.lit 1)) else do
              let (pr, neg) ← parsePred predS
              if neg then throw s!"the condition of a parity cannot be negated: `{predS}`"
              pure pr
            let involutive := match inner with
              | .X _ | .CX _ _ | .Rz _ (.lit 0) | .ctrl _ (.Rz _ (.lit 0)) => true
              | _ => false
            unless involutive do
              throw s!"under a parity stands one `X`, `Z`, `CX` or `CZ`: `{head}`"
            if (inner.freeVars []).contains vn then
              throw s!"the gate under `{head}` reads `{vn}`, but it is applied once for the whole \
                       parity"
            return (Circ.cifPar vn nE slot pr inner, rem)
        | none => throw s!"malformed record parity: {head}"
      if head.startsWith "when " then
        return (Circ.cif (← parseSlot (drp head 5)) inner, rem)
      -- `when` without a record slot is an error that names the right form.
      if head.startsWith "when" && !(head.startsWith "when c[") then
        throw s!"`when` reads a CLASSICAL REGISTER SLOT — write `when c[k]:`, not `{head}`"
      -- `ctrl q:` — quantum control.
      if head.startsWith "ctrl " then
        return (Circ.ctrl (← parseExpr (drp head 5)) inner, rem)
      -- There is no `inv:` block. Reversal is a property of a call, `uncompute g(...) @ m(...)`
      -- (below). `Circ.reverse` does not give the adjoint of an `Rz`, so what is reversed must pass
      -- `reverseOk`, and on a call the checker can follow the callee's body.
      if head == "inv" then
        throw "`inv:` is gone — reverse a CALL instead: `uncompute g(args) @ m(args)`"
      -- A placed block is not syntax. `@ map` is a postfix on a gadget call (`GRAMMAR.md` §9.5) and
      -- not a header over a region. To place a region at `base`:
      --     a call keeps its arguments and takes the map      `g(args) @ shift(base)`
      --     a gate adds the offset to each of its wires       `CX(base+a, base+b)`
      --     a record slot is not shifted -- a placement addresses qubits, and the `c` register
      --       is global (`Circ.place`'s `.measure`/`.cif` arms leave it alone).
      if head.startsWith "@ " then
        throw s!"a block has no placement: `{head}`.  Place each call (`g(args) @ shift(base)`) \
                 and add the offset to the wires of each gate (`CX(base + a, base + b)`); a \
                 record slot is not shifted"
      if head.startsWith "for " then
        let loop ← parseLoop (drp head 4)
        if loop.binder.startsWith "__" then
          throw s!"names that begin with `__` are the compiler's: {head}"
        return (match loop with
          | .up v lo hi => Circ.forRange v lo hi inner
          | .headFirst v lo hi => Circ.forRangeH v lo hi inner
          | .down v hi => Circ.forRangeDown v hi inner, rem)
      -- `if p:` with an optional `else:` at the same indent.  `if not p:` swaps the branches.
      if head.startsWith "if " then
        let (p, neg) ← parsePred (drp head 3)
        let mk (a b : Circ) := if neg then Circ.ite p b a else Circ.ite p a b
        match dropBlank rem with
        | e :: rest' =>
            if indentOf e == column && (stripComment e).trimAscii.copy == "else:" then
              let (elseC, rem') ← parseBlock maps column rest'
              if elseC == Circ.skip then throw s!"the `else` of `{head}` has no statements"
              return (mk inner elseC, rem')
            else return (mk inner Circ.skip, rem)
        | [] => return (mk inner Circ.skip, rem)
      throw s!"unknown block header: {head}"
    --leaf forms
    -- `measure q -> c[k]` — both indices are written.  Which qubit is measured, and which
    -- classical register slot stores the outcome.  Neither is inferred and neither is optional.
    if t.startsWith "measure " then
      let body := (drp t 8).trimAscii.copy
      -- `GRAMMAR.md`: the measure arrow is `↦`.
      match (body.replace "↦" "->").splitOn "->" with
      | [qs, cs] => return (Circ.measure (← parseExpr qs.trimAscii.copy)
        (← parseSlot cs.trimAscii.copy), rest)
      | _ =>
        throw s!"`measure` needs a wire and a record slot: `measure {body} ↦ c[k]`"
    -- `g(args) @ map(margs)` — a placed call.  The placement is mandatory (see the leaf-form
    -- refusal at the end of this function): a call with no `@` says nothing about which of the
    -- caller's wires the callee's local wires land on, which is the whole question a call raises.
    if let some (callPart, k) := splitOutside "@" t then
      let callPart := callPart.trimAscii.copy
      unless callPart.endsWith ")" do throw s!"malformed placed call: {t}"
      let m ← useMap maps k
      -- `uncompute g(args) @ m(args)` — the call, run backwards.  This is the only way to
      -- reverse anything, and it is a modifier on a call rather than a block or a node because
      -- the direction then rides on the callee's name (`!rev!g`) and is resolved where the body
      -- arrives.  See `GateLang.lean` §7c for why that ordering is the only correct one.
      let (callPart, rev) :=
        if callPart.startsWith "uncompute " then ((drp callPart 10).trimAscii.copy, true)
        else (callPart, false)
      match callPart.splitOn "(" with
      | nm :: restParts =>
          let inside := drpR (String.intercalate "(" restParts) 1
          let nm := nm.trimAscii.copy
          if rev then return (Circ.callRev nm (← argsOf inside) m, rest)
          -- A shift becomes `embed`. `@ shift(b)` on a call places the callee at offset `b`, which
          -- is what `Circ.embed b` is. `Circ.instantiate` would use `Circ.place` for a call with a
          -- map, which distributes the offset into every leaf. The result means the same but has
          -- another structure, so proofs that name the wrapper would not apply, and `place` can
          -- refuse, which leaves the call in place. `@ id()` stays a plain call, and so does a map
          -- that is not a shift.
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
          let nm := nm.trimAscii.copy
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
          -- A gadget call without a placement is refused: `@ map` cannot be omitted anywhere
          --   when calling a gadget (`GRAMMAR.md` §9.2, mandatory placement).
          --
          --   A bare `g(args)` does not say which of the caller's wires the callee's local wires
          --   land on — the one question a call raises.  There is no default: silently supplying
          --   `MapExpr.idM` would make an unwritten placement an unchecked one, and a mis-landing
          --   would look like a correct program.
          throw s!"a gadget call needs a PLACEMENT — write `{nm}(…) @ id()`, or the map that says \
                   where the callee's wires land.  `@ map` is mandatory (`GRAMMAR.md` §9.2): a \
                   bare call says nothing about which of this unit's wires the callee occupies, \
                   and there is no silent default.  Got: {t}"
      | _ => throw s!"malformed invocation: {t}"
    throw s!"unparseable statement: {t}"

/-! ## §6 The file -/

/-- `gadget name[q: W, c: K](p₁, …, pₖ):` — the header line.  `c:` defaults to `0`. -/
def parseGadgetHead (t : String) : Except String (String × List String × GExpr × GExpr) := do
  let t := (drpR (drp t 7).trimAscii.copy 1).trimAscii.copy          -- after "gadget ", before ":"
  -- Split at the `(` that follows the `]`, not the first one.  A width expression may contain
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
      let params := splitCommas (drpR ps.trimAscii.copy 1)
      let decl := decl.trimAscii.copy
      unless decl.endsWith "]" do
        throw s!"gadget `{decl}` has no width declaration — write `gadget {decl}[q: <expr>](…):`"
      match decl.splitOn "[" with
      | [nm, fields] =>
          let mut w : Option GExpr := none
          let mut c : GExpr := .lit 0
          for fld in splitCommas (drpR fields 1) do
            if fld.startsWith "q:" then w := some (← parseExpr (drp fld 2))
            -- `c: K` is based the same way the slots are, so the range check compares like with
            --   like.  The author writes the local count `K`; the term carries `#rec + K`, and
            --   `slot < width` reduces to `k < K` in the unit's own 0-based namespace.
            else if fld.startsWith "c:" then
              c := .add (.var recBaseVar) (← parseExpr (drp fld 2))
            else throw s!"unknown gadget field `{fld}` (expected `q:` or `c:`)"
          let nm := nm.trimAscii.copy
          for x in nm :: params do unless isIdent x do throw s!"`{x}` is not a name: {t}"
          match w with
          | none    => throw s!"gadget `{nm}` declares no `q:` width"
          | some wE => return (nm, params, wE, c)
      | _ => throw s!"malformed gadget declaration: {decl}"
  | none => throw s!"malformed gadget header: {t}"

/-- `map name(p₁, …, pₖ)(v) = <expr>` or `map name(p₁, …) = [e₁, …, eₘ]`.

    The binder is renamed to `GateLang.idxVar` (`#i`) here.  A map body is a function of the
    local wire, and `MapExpr.apply` substitutes `#i`; `#i` cannot be written in a `.prog` file
    (`parseExpr`'s atom rule admits only alphanumerics and `_`), so the binder name in the source
    is arbitrary and unforgeable at the same time. -/
def parseMapDef (t : String) : Except String MapDef := do
  match (drp t 4).splitOn "=" with
  | [lhs, rhs] =>
      let lhs := lhs.trimAscii.copy
      let rhs := rhs.trimAscii.copy
      -- the generator form ends in a `(v)` binder; the table form has none
      let (headPart, binder) :=
        if lhs.endsWith ")" then
          match lhs.splitOn "(" with
          | parts@(_ :: _ :: _ :: _) =>
              -- `nm(p…)(v)` — three or more parts after splitting on '('
              let last := parts[parts.length - 1]!
              (String.intercalate "(" (parts.take (parts.length - 1)),
                some (drpR last 1).trimAscii.copy)
          | _ => (lhs, none)
        else (lhs, none)
      match headPart.splitOn "(" with
      | [nm, ps] =>
          let name := nm.trimAscii.copy
          let params := splitCommas (drpR ps.trimAscii.copy 1)
          if let some v := binder then
            let e ← parseExpr rhs
            return { name := name, params := params, body := .gen (e.subst [(v, .var idxVar)]) }
          else
            unless rhs.startsWith "[" && rhs.endsWith "]" do
              throw s!"map `{name}` has no `(i)` binder, so its body must be a table `[…]`: {rhs}"
            return { name := name, params := params,
                     body := .table (← (splitCommas (drpR (drp rhs 1) 1)).mapM parseExpr) }
      | _ => throw s!"malformed map header: {lhs}"
  | _ => throw s!"malformed map definition (expected one `=`): {t}"

/-! ### A `spec` block

`parseBlock` is `Circ`-valued and cannot be reused: a spec block's lines are not statements.
Rather than widen its return type — which would put a spec-shaped hole in every circuit arm — the
lines are collected here and read separately.  This is the only generic line collector in the file
and it exists for exactly that reason. -/

/-- Take the indented lines, stopping at the first line that is not.  Blank and
    comment-only lines are dropped (they belong to neither side). -/
def takeIndented : List String → List String × List String
  | [] => ([], [])
  | l :: rest =>
      let body := stripComment l
      if body.trimAscii.copy.isEmpty then takeIndented rest
      else if indentOf body == 0 then ([], l :: rest)
      else
        let (inner, rem) := takeIndented rest
        (body.trimAscii.copy :: inner, rem)

/-- The `GRAMMAR.md` §7 lines this reader still does not read.  They are skipped here only
    because `QParamParser` owns them (see the arm in `parseSpecBlock`).

    `assumes` and `ensures` are not in this list: they are read by `QParamParser.parseAssertion`, so
    a malformed assertion is an error. -/
private def specLinesNotYet : List String := ["outcomes", "resource", "∀", "∃"]

/-- **The names a `∀`/`∃` prefix line binds.**  A spec block may open with its binders on
their own line — `∀ i < P + 1 . ∀ y < 2^m . ∀ x0 < 2^D .` — and that prefix scopes over the whole
triple, `requires` included.  The line is skipped as a spec line (`specLinesNotYet`), so without
this its names were simply lost and the precondition read them as free, i.e. as `0`.

Each fragment is the text after a `∀`/`∃`, and the name runs up to the bound (`<`) or, for an
unbounded amplitude binder like `∀α .`, up to the separating `.`. -/
private def prefixBinders (t : String) : List String :=
  let frags := (t.splitOn "∀").flatMap (fun u => u.splitOn "∃")
  frags.filterMap (fun frag =>
    let nm := (String.ofList
      (frag.trimAscii.copy.toList.takeWhile (fun c => c != '<' && c != '.'))).trimAscii.copy
    if nm.isEmpty then none else some nm)

/-! ### `assumes` / `ensures` — read by `QParamParser`, not by a second reader

§6's state language (`Band` / `Writer` / `Ket` / `Assertion`) has exactly one reader in this tree,
`FormalRV/QParamSpec/QParam/QParamParser.lean`, and these three helpers call it.  Nothing below
defines a band, a writer or a ket: the AST is `QParamAst`'s and the parse is `parseAssertion`'s. -/

/-- The index space a band names.  A one-line destructor, not a new notion — `Band` carries the
    `Space` in every constructor and `Band.wires` already branches on it. -/
private def bandSpace : FormalRV.QParamSpec.Band → FormalRV.QParamSpec.Space
  | .range   sp _ _   => sp
  | .strided sp _ _ _ => sp
  | .one     sp _     => sp
  | .mapped  sp _ _ _ => sp

private def writerOverC : FormalRV.QParamSpec.Writer → Bool
  | .ketE _ b     => bandSpace b == .c
  | .ketConst _ b => bandSpace b == .c
  | .ketPlus b    => bandSpace b == .c
  | .ketMinus b   => bandSpace b == .c
  | .tensor l r   => writerOverC l || writerOverC r

private def ketOverC : FormalRV.QParamSpec.Ket → Bool
  | .w x            => writerOverC x
  | .smul _ k       => ketOverC k
  | .sum _ _ k      => ketOverC k
  | .tensorIx _ _ k => ketOverC k
  | .add l r        => ketOverC l || ketOverC r
  | .ampAt _ _      => false

/-- **One `assumes` / `ensures` line, parsed and checked.**

The `Assertion` itself is discarded: `SpecDecl` (`Core/SpecAst.lean`) has no place for a ket, and
the spec reader keeps it (`QParamParser.SpecBlock.assumes`). What this function adds is the refusal
of a line that does not parse, or that parses into an assertion the grammar bans.

`|v⟩_c[…]` is banned (`GRAMMAR.md` §7): a record is not a quantum state, so what it holds is written
as an equation (`∧ c[lo, hi) = e`, `Assertion.creg`) and not as a ket. -/
private def readAssertionLine (amps : List String) (unit kw body : String) :
    Except String Unit := do
  let pc : FormalRV.QParamSpec.Parser.PCtx := { amps := amps }
  match FormalRV.QParamSpec.Parser.parseAssertion pc body with
  | .error e => throw s!"spec `{unit}`: `{kw}` does not parse (`GRAMMAR.md` §6): {e}"
  | .ok a => do
      if kw != "ensures" && a.err.isSome then
        throw "approximation belongs to `ensures`; approximate `assumes` has no input semantics"
      if ketOverC a.ket then
        throw <|
          s!"spec `{unit}`: `{kw}` writes a KET over the CLASSICAL band — `|…⟩_c[…]` is BANNED "
          ++ "(`GRAMMAR.md` §7; `QParamAst.lean` `Assertion.creg`).  A record is not a quantum "
          ++ "state: say what it HOLDS with an EQUATION, `∧ c[lo, hi) = e`, and keep the ket over "
          ++ s!"`q[…]`.  Got: {body.trimAscii.copy}"
      else pure ()

/-- Read the body of one `spec <unit>:` block of a file that declares `defines` and `amps`. -/
def parseSpecBlock (defines amps : List String) (unit : String) (ls : List String) :
    Except String SpecDecl := do
  let mut req : Option SProp := none
  let mut bnds : List String := []
  let mut canGive := false
  let mut sawEnsures := false
  let mut sawGiven := false
  let mut approximateEnsures := false
  -- Fold wrapped lines first.  The corpus wraps a `requires` across lines with a leading `∧`
  --   (`Grover`, `Lookup`, `Shor`).  `QParamParser.logicalLines` folds continuations for
  --   the spec reader; this reader had none, so `∧ 1 ≤ W` hit `unknown spec line`.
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
      req := some (← parseSProp defines (drp t 9))
    else if t == "requires" then
      throw s!"spec `{unit}`: `requires` with no proposition"
    -- The two §6 lines, read by `QParamParser.parseAssertion`.  Their failure is a parse
    --   Refusal of the whole file, not a recorded `Err`: an assertion that does not parse is not a
    --   weaker spec, it is a spec whose text nobody has read.
    else if t.startsWith "assumes" then
      readAssertionLine amps unit "assumes" (drp t 7)
    else if t.startsWith "ensures" then
      if sawEnsures then throw s!"spec `{unit}`: duplicate ensures"
      readAssertionLine amps unit "ensures" (drp t 7)
      match FormalRV.QParamSpec.Parser.parseAssertion { amps := amps } (drp t 7) with
      | .error e => throw e
      | .ok post => approximateEnsures := post.err.isSome
      sawEnsures := true
      canGive := true
    else if t.startsWith "given" then
      if sawGiven then throw s!"spec `{unit}`: duplicate given"
      if !canGive then throw s!"spec `{unit}`: given must follow ensures"
      if approximateEnsures then throw "conditional ensures must be exact"
      match FormalRV.QParamSpec.Parser.parseGiven { amps := amps } (drp t 5) with
      | .error e => throw e
      | .ok _ => pure ()
      sawGiven := true
      canGive := false
    else
      match specLinesNotYet.find? (fun k => t.startsWith k) with
      -- These lines are skipped here. `QParamParser` reads them, and `QParamMeaning` gives them
      -- their meaning.
      | some _ =>
          -- a `∀`/`∃` prefix still binds, even though this reader stores only `requires`.
          if t.startsWith "∀" || t.startsWith "∃" then bnds := bnds ++ prefixBinders t
          inSkipped := true
      | none   =>
          if inSkipped then pure ()
          else throw s!"spec `{unit}`: unknown spec line: {t}"
  match req with
  | none   => throw s!"spec `{unit}`: no `requires` line"
  | some r => return { unit := unit, requires := r, binders := bnds }

end FormalRV.QParamSpec.ProgParser
