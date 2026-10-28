import FormalRV.QParamSpec.Parser.Expressions

/-!
# Statements and the file reader

The statement parser `parseBlock`, in which a block opens with a trailing `:`; the gadget and
program headers (`parseGadgetHead`), named map definitions, `spec` blocks, `define` declarations,
the `assumes` and `ensures` lines (read by `QParamParser.parseAssertion`, not by a second reader),
and the whole-file reader `parseFile`.
-/

namespace Exercise.Parser

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.Core (normE)
open FormalRV.QParamSpec.Core (CmpOp SProp SpecDecl DefBody DefineDecl dimVar)

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! ## §5 Statements

ONE block rule: a block opens with a trailing `:` and nothing else.  The previous grammar had
TWO openers (`:` and ` do`), and testing only for `:` silently dropped every loop into the leaf
path — a defect its own acceptance harness caught, on 3 of 5 files. -/

/-- Net unclosed `(`/`[` on a line. -/
private def netOpen (s : String) : Int :=
  s.toList.foldl (fun acc ch =>
    if ch == '(' || ch == '[' then acc + 1
    else if ch == ')' || ch == ']' then acc - 1
    else acc) 0

/-- **A WRAPPED STATEMENT - THE ONE RULE THAT MAKES IT DECIDABLE.**

A statement whose brackets are still OPEN cannot have ended, so the next line continues it.  That
is the whole rule, and it is why continuation is unambiguous even though blocks are delimited by
INDENTATION: a nested block is only ever opened by a line ending in `:`, and such a line is
bracket-balanced.  No text can be read both ways.

WITHOUT IT THE TWO LARGEST CORPUS FILES DO NOT PARSE.  `GE2021.prog` and `Gidney2025.prog`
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

/-- **A WRAPPED BLOCK HEADER.**  Brackets alone are not enough: a `gadget`/`program` header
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
      -- `when c[k]:` — THE RUNTIME BRANCH, ON A NAMED CLASSICAL REGISTER SLOT.
      -- It used to be `when q:`, taking a WIRE, with a header comment explaining that the record
      -- and the qubit are the same index.  That was true of the rail but it made the surface
      -- SILENT about the thing a reader most needs to know: which stored bit is being tested.
      -- `Circ.cif` reads `St.c` — the CLASSICAL array, disjoint from `St.q` (`GateLang.lean`
      -- §`runAt`) — so the slot really is a register index, and now it is written as one.
      -- `when ⊕ v < n . (c[k] ∧ P):` — THE RECORD-PARITY GUARD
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
      -- `inv:` IS GONE, AND SO IS THE BLOCK FORM.  Reversal is now a property of a CALL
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
      -- A placed block is not syntax.  `@ map` is a postfix on a gadget call (`GRAMMAR.md`:
      -- "`f(a) @ id()` is `(f(a)) @ (id())`"), never a prefix header over a region, so this
      -- production refuses it.
      --
      -- To place a region at `base` without a new construct:
      --     a call keeps its arguments and takes the map      `g(args) @ shift(base)`
      --     a gate adds the offset to each of its wires       `CX(base+a, base+b)`
      --     a record slot is not shifted -- a placement addresses qubits, and the `c` register
      --       is global (`Circ.place`'s `.measure`/`.cif` arms leave it alone).
      if head.startsWith "@ " then
        throw ("a placed BLOCK is not syntax: `@ map` is a POSTFIX on a gadget call. Put the map on the call (`g(args) @ shift(base)`) and add the offset to each gate wire (`CX(base+a, base+b)`); record slots are NOT shifted. Got: " ++ head)
      -- `for lo <= v < hi:` / `for lo < v < hi:` / `for lo <= v < hi headfirst:`
      --                    / `for hi > v >= 0:`
      if head.startsWith "for " then
        let d := (drp head 4).trim
        -- `GRAMMAR.md:540`: "Both are now the Unicode form: `for 0 ≤ i < n:`".  The splitter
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
            -- `lo < v < hi` is SUGAR for `(lo+1) <= v < hi`, and it is desugared HERE so the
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
    -- `measure q -> c[k]` — BOTH INDICES ARE WRITTEN.  Which qubit is measured, and which
    -- classical register slot stores the outcome.  Neither is inferred and neither is optional.
    if t.startsWith "measure " then
      let body := (drp t 8).trim
      -- `GRAMMAR.md:540`: the measure arrow is `↦`.
      match (body.replace "↦" "->").splitOn "->" with
      | [qs, cs] => return (Circ.measure (← parseExpr qs.trim) (← parseSlot cs.trim), rest)
      | _ =>
        throw s!"`measure` must say where the outcome goes — write `measure {body} -> c[k]`.                   The qubit and the classical slot are different indices and the program must                  name both."
    -- `g(args) @ map(margs)` — a PLACED CALL.  THE PLACEMENT IS MANDATORY (see the leaf-form
    -- refusal at the end of this function): a call with no `@` says nothing about which of the
    -- caller's wires the callee's local wires land on, which is the whole question a call raises.
    if let some k := (t.splitOn " @ ")[1]? then
      let callPart := ((t.splitOn " @ ")[0]!).trim
      let m ← useMap maps k
      -- `uncompute g(args) @ m(args)` — THE CALL, RUN BACKWARDS.  This is the ONLY way to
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
          -- **A PURE SHIFT DESUGARS TO `embed`, AND THAT IS THE CANONICAL FORM.**
          --
          -- `@ shift(b)` on a call means "place the callee at offset `b`" -- which is exactly what
          -- `Circ.embed b` is, and `embed` is the node every rail already handles: `toGate?` shifts
          -- at its own `.embed` arm, `toBaseCom`/`runAt`/`denote` agree on it, and the proofs
          -- `show` it (`Audit/Vanilla/Proof.lean` `modMulMCP_toGate`).
          --
          -- WITHOUT THIS THE ELABORATION SILENTLY CHANGES SHAPE.  `Circ.instantiate`'s `.call`
          -- arm is `(Circ.place m body).getD (.call n args m)`: `place` DISTRIBUTES the offset into
          -- every leaf where `embed` WRAPS.  The two agree semantically but not structurally, so
          -- routing a shift through `place` breaks every `show` that names the wrapper -- and
          -- worse, `place` can REFUSE, in which case `.getD` quietly leaves the call un-inlined.
          --
          -- `@ id()` is NOT a shift and stays a plain call: `embed 0` would be noise.  A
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
  let t := (drpR (drp t 7).trim 1).trim          -- after "gadget ", before ":"
  -- SPLIT AT THE `(` THAT FOLLOWS THE `]`, NOT THE FIRST ONE.  A width expression may contain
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
            -- `c: K` IS BASED THE SAME WAY THE SLOTS ARE, so the range check compares like with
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

    THE BINDER IS RENAMED TO `GateLang.idxVar` (`#i`) HERE.  A map body is a function of the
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

`parseBlock` is `Circ`-valued and cannot be reused: a spec block's lines are not statements.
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

/-- The `GRAMMAR.md` §7 lines this reader still does not read.  They are SKIPPED here only
    because `QParamParser` owns them (see the arm in `parseSpecBlock`).

    **`assumes` AND `ensures` ARE NO LONGER IN THIS LIST.**  They carry §6's state language, and
    §6 already has a reader — `QParamParser.parseAssertion`.  Skipping them here meant a malformed
    assertion in a shipped `.prog` was invisible on the PROGRAM rail: the file parsed clean with the
    line dropped, which is precisely the "a spec that promises less than it appears to" vacuity this
    list was written to prevent. -/
private def specLinesNotYet : List String := ["outcomes", "resource", "∀", "∃"]

/-! ### A `define` declaration — `SpecTem/GRAMMAR.md` §5 -/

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

/-- `define f(x, …) = e` — ONE DECLARATION.

    **THE SPLIT IS AT THE `=` AFTER THE HEADER'S `)`, NOT AT THE FIRST `=`.**  A body is very
    often a proposition and a proposition very often contains `=`:
    `define Order(a, r, N) = 0 < r ∧ a^(r) mod N = 1 ∧ …` has three of them.  Splitting on the
    first `=` after the formals is what keeps the body whole.

    **WHICH KIND OF BODY IS DECIDED BY READING IT, AND THE TIE IS BROKEN BY REFUSALS.**
    `GRAMMAR.md` §5 lists arithmetic and propositional bodies in one production and gives no
    marker, so the body is parsed as a proposition first and as arithmetic second.  A BARE CALL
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
  -- §5's AMPLITUDE-RETURNING form `define l1Update(n, s, α)(x) = …` needs `amps`, which PHASE 1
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

/-- **THE NAMES A `∀`/`∃` PREFIX LINE BINDS.**  A spec block may open with its binders on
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

/-! ### `assumes` / `ensures` — read by `QParamParser`, not by a second reader

§6's state language (`Band` / `Writer` / `Ket` / `Assertion`) has exactly one reader in this tree,
`FormalRV/QParamSpec/QParamParser.lean`, and these three helpers CALL it.  Nothing below defines a
band, a writer or a ket: the AST is `QParamAst`'s and the parse is `parseAssertion`'s. -/

/-- The index space a band names.  A one-line destructor, not a new notion — `Band` carries the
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

/-- **ONE `assumes` / `ensures` LINE, PARSED AND CHECKED.**

The `Assertion` is DISCARDED on purpose: `Core/SpecAst.lean`'s `SpecDecl` has three fields
(`unit`, `requires`, `binders`) and no place to put a ket, and inventing one here would put a
half-read spec column on the PROGRAM rail beside the fully-read one on the SPEC rail
(`QParamParser.SpecBlock.assumes`).  What is bought is the REFUSAL: a line that does not parse, or
that parses into an assertion the grammar bans, now stops the file instead of being skipped.

**`|v⟩_c[…]` IS BANNED AND WAS ACCEPTED BY EVERY READER IN THE TREE.**  `QParamAst.lean:59`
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
  -- FOLD WRAPPED LINES FIRST.  The corpus wraps a `requires` across lines with a leading `∧`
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
    -- THE TWO §6 LINES, READ BY `QParamParser.parseAssertion`.  Their failure is a PARSE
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
      -- SKIPPED, AND SAFE ONLY BECAUSE ANOTHER READER NOW OWNS THEM.  This arm used to THROW,
      --   with the correct reasoning that "a dropped line is a spec that claims less than it
      --   appears to".  That held while NOTHING read the four lines.  `QParamParser` now reads all
      --   five columns (6/6 corpus files, 75/75 blocks) and `QParamMeaning` gives them meaning on
      --   the canonical rail, so refusing here instead stops the shipped `.prog` files from ever
      --   CARRYING them — the opposite of the intent.
      | some _ =>
          -- a `∀`/`∃` PREFIX still BINDS, even though this reader stores only `requires`.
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
  -- PRE-SCAN THE `define` NAMES.  `GRAMMAR.md` §5 admits calls to EARLIER `define`s only,
  -- and the table below is therefore built as a PREFIX.  Knowing all the names in advance is what
  -- lets a call to a LATER one be reported as an ORDERING error (`specDefineForwardRef`) instead
  -- of as "undeclared" — two different fixes, and the message has to name the right one.
  let mut defNames : List String := []
  for l in lines do
    let t := (stripComment l).trim
    -- `program <name>[…]` IS THE GRAMMAR'S FORM (`GRAMMAR.md:518`: "program blocks are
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
  -- TRUE WHILE THE CURRENT LOGICAL HEADER LINE IS A `define`/`amps` THIS READER SKIPS.
  --   `QParamParser` owns the `define` column now; this reader keeps `requires` only.
  let mut inSkipped := false
  for l in lines do
    let t := (stripComment l).trim
    -- `program <name>[…]` IS THE GRAMMAR'S FORM (`GRAMMAR.md:518`: "program blocks are
    --   NAMED, and the name binds the spec").  Matching only `program[` walked pass 1 past a named
    --   header into the body — `unknown header line: program shor[q: rec + m, c: m]:`.
    if t.startsWith "program[" || t.startsWith "program " || t.startsWith "gadget " then break
    -- ACCUMULATE, not replace: with `use` a file legitimately sees TWO `params` lines (the
    --   used file's and its own).  Assigning dropped the first, so `DJ.prog` lost
    --   `primer`'s `theta, phaseNum, phaseDen`.
    if t.startsWith "params "  then
      inSkipped := false
      f := { f with params  := f.params ++ (splitCommas (drp t 7)).filter (fun x => !f.params.contains x) }
    -- `code` / `witness` — THE PROGRAM'S OWN COMPILATION TARGET AND ITS OWN LEGAL
    --   PARAMETER SETTING.  THEY WERE READABLE ONLY IN THE `.qppm` AND WRITABLE NOWHERE.
    --   16 of the 22 shipped artifacts open with `code surface d=3`; no `.prog` declared it,
    --   so the artifact carried a fact its source did not and could not be the compilation of
    --   it — `progc --check` reported 16 DIFFERS whose entire divergence was that prologue.
    --   The artifact's own comment states the rule this arm implements: *"Declared by the
    --   SOURCE, not by the invocation."*
    --   SKIPPED HERE, NOT PARSED, exactly as `define`/`amps` are: this reader builds a
    --   `Circ`, and neither declaration is part of one.  They are carried to the artifact by
    --   the emitter, which copies the source's preamble verbatim.  Refusing them (the old
    --   behaviour, via the `unknown header line` fall-through) made every `.prog` that
    --   declares its own code UNPARSEABLE, which is why the declaration lived only downstream.
    else if t.startsWith "code " || t.startsWith "witness " then
      inSkipped := false
    else if t.startsWith "arrays "  then
      inSkipped := false
      f := { f with arrays  := f.arrays ++ (splitCommas (drp t 7)).filter (fun x => !f.arrays.contains x) }
    -- A `define` SEES ONLY THE `define`s ABOVE IT (`f.defines`), and its refusals ACCUMULATE
    --   into `f.defineErrs` rather than being thrown — see the `Err` §1c header.
    -- **SKIPPED, NOT PARSED.**  This reader's `GExpr` has no `Σ`, no `sqrt`, no `⊕`, and its
    --   only conditional tests `<` — the corpus `define`s use every one of them, so PARSING them
    --   could only ever REFUSE (`define binom`, `define bit` did exactly that).  The column is
    --   read by `QParamParser`/`qparmspec_defs`; the call site is still refused loudly by
    --   `Err.specDefineNotRead`, so nothing is dropped silently.
    else if t.startsWith "define " then
      inSkipped := true
    -- `amps` IS STILL SKIPPED AS A `Circ` DECLARATION, BUT ITS NAMES ARE NOW KEPT — see
    --   `ProgFile.amps`.  Seven corpus files declare `amps α`, and `primer.prog` (which the
    --   others `use`) is one of them.
    else if t.startsWith "amps " then
      inSkipped := true
      let ns := FormalRV.QParamSpec.QParamSpec.Parser.parseNameList (drp t 5)
      f := { f with amps := f.amps ++ ns.filter (fun x => !f.amps.contains x) }
    else if t.startsWith "map "     then
      inSkipped := false
      f := { f with maps := f.maps ++ [← parseMapDef t] }
    -- THE OLD HEADER LINES ARE GONE.  A program declares its widths in the SAME BRACKET FORM
    -- as a gadget (`program[q: …, c: …]:`), because it IS one — `checkFile` puts it through the
    -- identical width and slot checks, and two spellings for one declaration is one too many.
    else if t.startsWith "qubits " || t.startsWith "records " then
      throw s!"`qubits`/`records` header lines are gone — declare them like a gadget: \
               `program[q: <expr>, c: <expr>]:`"
    -- **A `spec` BLOCK IN HEADER POSITION IS REFUSED — IT USED TO VANISH.**
    --   Pass 2 begins at `lines.drop nHdr`, i.e. at the FIRST `gadget`/`program` line, so a
    --   `spec <unit>:` written ABOVE that line can never be read.  It was not refused either: the
    --   fall-through below is guarded by `!inSkipped`, and ANY preceding `define`/`amps` latches
    --   that flag TRUE.  The file therefore parsed CLEAN with the whole block GONE — a spec that
    --   claims nothing, silently.
    --   The five shipped files escaped by ACCIDENT OF ORDERING, not by design: each happens to
    --   end its header with a `map` line, which clears the flag.  The design corpus is already in
    --   the vulnerable shape — `DJ`, `Grover`, `MeasAdder` and `Lookup` all end their
    --   headers with a `define`.  Tested by `ParserCheck.lean`'s header-spec control, which
    --   discriminates: the vulnerable shape must REFUSE and the legal placement must still be
    --   ACCEPTED *with its spec present*.
    else if t.startsWith "spec " then
      throw s!"a `spec` block must come AFTER the unit it is about — this one sits in the HEADER, \
               above the first `gadget`/`program` line, where the reader would never see it.  \
               Move it below its unit; got: {t}"
    -- a WRAPPED `define` continues onto the next line; `inSkipped` is that rule.
    else if !t.isEmpty && !inSkipped then throw s!"unknown header line: {t}"
    nHdr := nHdr + 1
  ls := lines.drop nHdr
  -- ── pass 2: gadget blocks, then the program ──
  let mut sawProgram := false
  while !ls.isEmpty do
    match ls with
    | [] => break
    | l :: rest =>
      -- A BLOCK HEADER WRAPS TOO, and pass 2 does not go through `parseBlock`.
      let t0 := (stripComment l).trim
      let (t, rest) :=
        if opensUnit t0 then joinHeaderLine t0 rest else joinOpenBrackets t0 rest
      if t.isEmpty then ls := rest
      else if t.startsWith "program " then
        -- NAMED PROGRAM.  Same bracket reader as a gadget; the name binds the spec block.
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
        -- ACCUMULATED, NOT ASSIGNED.  A second block used to REPLACE the first silently
        --   (`GE2021.prog` declares two).  `programs` keeps them all; the legacy
        --   `prog`/`qubits`/`records`/`progName` fields are set from the FIRST, below.
        if (f.programs.any (fun d => d.name == nm)) then
          throw s!"`program {nm}[…]:` is declared twice — unit names are unique within a file"
        f := { f with programs := f.programs ++ [{ name := nm, qubits := w, records := cw,
                                                   body := c }] }
        sawProgram := true
        ls := rem
      else if t.startsWith "program[" then
        -- THE SAME BRACKET READER AS A GADGET.  `parseGadgetHead` wants a `gadget NAME[…](…):`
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
      -- A `spec <unit>:` BLOCK.  It may appear before or after the unit it is about; the
      -- unit's EXISTENCE is checked once the whole file is read (`checkFile`, §7), so a spec on a
      -- gadget declared further down is legal and a spec on a name nothing declares is REFUSED.
      else if t.startsWith "spec " then
        unless t.endsWith ":" do
          throw s!"a spec block opens `spec <unit>:` — the colon is the block opener; got: {t}"
        let unit := (drpR (drp t 5) 1).trim
        if unit.isEmpty then throw "a `spec` block must name its unit: `spec <unit>:`"
        let (inner, rem) := takeIndented 1 rest
        if inner.isEmpty then throw s!"spec `{unit}`: the block is empty"
        -- `self := ""` — a `requires` is not inside any `define`, so EVERY declared `define` is
        --   "earlier" and none of them can be a self-call.
        let ctx : DefCtx := { defs := f.defines, allNames := defNames, self := ""
                            , unit := "spec " ++ unit }
        let (sd, errs) ← (parseSpecBlock ctx f.amps unit inner).run f.defineErrs
        f := { f with specs := f.specs ++ [sd], defineErrs := errs }
        ls := rem
      else throw s!"expected `gadget …:`, `spec …:` or `program[q: …, c: …]:`, got: {t}"
  -- A file of SHARED CELLS has no program, and `GRAMMAR.md` names `primer.prog` as
  --   exactly that ("which every other file `use`s").  Demanding a program refused it.
  unless sawProgram || !f.gadgets.isEmpty do
    throw "no `program[q: …, c: …]:` section, and no `gadget` either — the file declares nothing"
  -- RESOLVE THE RECORD BASE, ONCE, NOW THAT THE PROGRAM'S QUBIT WIDTH IS KNOWN.
  -- Slots are written 0-based and private (`c[0]`, `c[i]`); the physical record wire is
  -- `<program qubits> + k`, disjoint from the data band by construction.  Doing it here rather
  -- than at each `c[…]` is what lets a GADGET body — parsed before `program[q: …]` is seen — use
  -- the same 0-based spelling as the program.
  -- THE BASE RESOLVES DIFFERENTLY FOR THE PROGRAM AND FOR A GADGET, and the asymmetry is the
  -- encapsulation:
  --   * THE PROGRAM owns the device, so its `c[k]` is the physical record wire `qubits + k`.
  --     Records sit immediately above the data band, disjoint by construction.
  --   * A GADGET is SHARED — the same library entry is inlined into programs of different widths —
  --     so it cannot know any program's `qubits`.  Its `c[k]` is `k` in its OWN 0-based namespace,
  --     and a gadget instantiated more than once takes an explicit base PARAMETER, which the
  --     caller supplies.  That is allocation, and it is the caller's job.
  -- EACH PROGRAM RESOLVES ITS OWN BASE.  `c[k]` is wire `<that program's qubits> + k`, and
  -- with two programs in one file the two bases genuinely differ, so the substitution is per
  -- program rather than once over a single `prog`.
  f := { f with programs := f.programs.map (fun (d : ProgramDecl) =>
                  { d with body    := d.body.substE [(recBaseVar, d.qubits)]
                         , records := d.records.subst [(recBaseVar, d.qubits)] })
              , gadgets := f.gadgets.map (fun d =>
                  { d with body := dropRecBase d.body, cwidth := dropRecBaseE d.cwidth }) }
  -- THE LEGACY FIELDS ARE THE FIRST PROGRAM.  Every consumer that reads `f.prog` predates
  -- multi-program files and means "the program"; on the single-program files that is exactly what
  -- it still is, and on `GE2021.prog` it is `ge2021Ideal`, the one its `spec` calls the
  -- headline.  `f.programs` is the complete list and is what `checkFile` walks.
  match f.programs.head? with
  | none   => return f
  | some d => return { f with prog := d.body, qubits := d.qubits, records := d.records
                            , progName := d.name }

end Exercise.Parser
