/- ⚠⚠ TRANSITION SCAFFOLDING — THE OLD `.qprog` PARSER, KEPT ONLY LONG ENOUGH TO PROVE THE
   NEW `.prog` FILES PARSE TO THE SAME `Circ`.  Deleted in the same series of commits.
   Do not import this from anything except `Exercise/Programs.lean`. -/
/-
  Exercise.Parser — A PARSER FOR THE `.qprog` SURFACE SYNTAX.
  ══════════════════════════════════════════════════════════
  Reads the pretty-printed format back into the EXISTING `Circ`. It defines **no new syntax and
  no new semantics**: its codomain is the shipped AST, so every parsed program travels the one
  canonical proof path. (`scripts/check_semantics_rails.py` sees a `String → Except String Circ`,
  not a `Circ → anything`, so this is not a rail.)

  ## The correctness property, and why it is stated on TEXT

  `Circ.pretty` is **lossy on two axes**, by inspection of `Circ.render`:
    * `.call n args` and `.prim n args` both render as `n(args)`;
    * `.forRange v lo hi b` and `.forRangeH v lo hi b` render identically
      (`for v in lo ..< hi do`), differing only in `seq` ASSOCIATION.
  So `parse ∘ pretty = id` is FALSE on `Circ` and no amount of parser cleverness fixes it —
  the information is not in the text. Two consequences, both deliberate:

    1. The `.qprog` HEADER carries what the body cannot: `params`, `arrays`, and the
       `calls` / `prims` split. That is why the header exists.
    2. The property we verify is the TEXT round-trip
           `pretty (parse t) = t`     for well-formed `t`
       which is exactly "the file says what the AST means". Combined with the header's
       call/prim declaration, the AST is then pinned uniquely.

  ⚠ `forRange` is chosen for the `for … in … ..< … do` form. An exercise proved
  `forRange` and `forRangeH` have the SAME unitary and the SAME cost (differing only by `seq`
  association), so the choice is semantically immaterial — but it IS a choice, recorded here
  rather than left implicit.

  Errors are `Except String`: a malformed file is REFUSED, never silently reinterpreted. That
  is the same discipline the language's own `W` conditions demand of arity and scope.
-/
import FormalRV.Shor.Program.GateLang

namespace Exercise.LegacyParser

open FormalRV.Shor.Program.GateLang

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! ## §0 String helpers

⚠ In this Lean (4.29.1) `String.drop`/`dropRight` return a `String.Slice`, so chained `String`
calls do not type-check. These wrappers reconvert once, keeping the grammar below readable.
`String.trim` still returns a `String` (deprecated in favour of `trimAscii`, same behaviour here). -/

private def drp (s : String) (n : Nat) : String := (s.drop n).toString
private def drpR (s : String) (n : Nat) : String := (s.dropEnd n).toString

/-! ## §1 Tokens and the header -/

/-- What a `.qprog` header declares. Carries exactly the information `Circ.pretty` loses. -/
structure Header where
  params : List String := []
  arrays : List String := []
  calls  : List String := []
  prims  : List String := []
  deriving Repr, Inhabited

private def splitCommas (s : String) : List String :=
  (s.splitOn ",").map String.trim |>.filter (· ≠ "")

private def stripComment (l : String) : String :=
  match (l.splitOn "#") with
  | []      => ""
  | h :: _  => h

/-- Indentation depth in units of two spaces. -/
private def indentOf (l : String) : Nat :=
  (l.length - ((l.dropWhile (· == ' ')).toString).length) / 2

/-! ## §2 Index expressions — the inverse of `GExpr.prettyP`

    Precedence, lowest first: `+`/`-`, then `·`/`/`/`mod`, then `^`, then atoms.
    `a^(b)` and `x[i]` are the bracketed forms; `π` never appears in an index. -/

private partial def parseExpr (s : String) : Except String GExpr :=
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
            -- not a leading sign, and not the '-' inside '..<' etc.
            if i > 0 then
              return some (String.mk (cs.take i), op, String.mk (cs.drop (i + ol)))
    return none
  addLevel (s : String) : Except String GExpr := do
    match splitTop s ["+", "-"] with
    | some (l, "+", r) => return .add (← addLevel l.trim) (← mulLevel r.trim)
    | some (l, "-", r) => return .sub (← addLevel l.trim) (← mulLevel r.trim)
    | _ => mulLevel s
  mulLevel (s : String) : Except String GExpr := do
    match splitTop s ["·", " mod ", "/"] with
    | some (l, "·", r)     => return .mul (← mulLevel l.trim) (← powLevel r.trim)
    | some (l, " mod ", r) => return .mod (← mulLevel l.trim) (← powLevel r.trim)
    | some (l, "/", r)     => return .div (← mulLevel l.trim) (← powLevel r.trim)
    | _ => powLevel s
  powLevel (s : String) : Except String GExpr := do
    match splitTop s ["^"] with
    | some (l, _, r) =>
        let r := r.trim
        let inner := if r.startsWith "(" && r.endsWith ")"
                     then drpR (drp r 1) 1 else r
        return .pow (← atom l.trim) (← addLevel inner.trim)
    | _ => atom s
  atom (s : String) : Except String GExpr := do
    let s := s.trim
    if s.isEmpty then throw "empty index expression"
    if s.startsWith "(" && s.endsWith ")" then return ← addLevel (drpR (drp s 1) 1)
    -- array index `T[i]`
    if s.endsWith "]" then
      match s.splitOn "[" with
      | [nm, rest] => return .idx nm.trim (← addLevel ((drpR rest 1)))
      | _ => throw s!"malformed array index: {s}"
    if s.all Char.isDigit then
      return .lit s.toNat!
    if s.all (fun c => c.isAlphanum || c == '_') then return .var s
    throw s!"unparseable index expression: {s}"

/-! ## §3 Predicates — the inverse of `GPred.pretty` -/

private def parsePred (s : String) : Except String GPred := do
  let s := s.trim
  if s.endsWith "≠ 0" then
    return .nonzero (← parseExpr ((drpR s 3)))
  if s.endsWith "= 0" then
    return .isZero (← parseExpr ((drpR s 3)))
  if s.startsWith "bit " then
    match ((drp s 4)).splitOn " of " with
    | [n, c] => return .testBit (← parseExpr c) (← parseExpr n)
    | _ => throw s!"malformed testBit predicate: {s}"
  throw s!"unparseable predicate: {s}"

/-! ## §4 Statements -/

private def argsOf (inside : String) : Except String (List GExpr) :=
  (splitCommas inside).mapM parseExpr

/-- Parse a block at indent `ind` from `ls`, returning the circuit and the unconsumed lines. -/
private partial def parseBlock (hdr : Header) (ind : Nat) :
    List String → Except String (Circ × List String)
  | [] => return (Circ.skip, [])
  | ls@(l :: rest) => do
    let body := stripComment l
    if body.trim.isEmpty then return ← parseBlock hdr ind rest
    if indentOf body < ind then return (Circ.skip, ls)
    let t := body.trim
    let (stmt, rem) ← parseOne hdr ind t rest
    let (more, rem') ← parseBlock hdr ind rem
    return (if more == Circ.skip then stmt else Circ.seq stmt more, rem')
where
  parseOne (hdr : Header) (ind : Nat) (t : String) (rest : List String) :
      Except String (Circ × List String) := do
    -- block forms.  ⚠ TWO opening tokens, not one: `:` opens `if`/`unless`/`reverse`/
    -- `controlled by`/`at offset`/`else`, and ` do` opens the three loop forms.  Testing only
    -- for `:` silently drops every loop into the leaf path — which is exactly what the
    -- acceptance harness caught (3 of 5 files, all on `for … do`).
    if t.endsWith ":" || t.endsWith " do" then
      let head := if t.endsWith ":" then drpR t 1 else t
      let (inner, rem) ← parseBlock hdr (ind + 1) rest
      if head.startsWith "if c[" then
        return (Circ.cif (← parseExpr (drpR (drp head 5) 1)) inner, rem)
      if head == "reverse" then return (Circ.inv inner, rem)
      if head.startsWith "controlled by qubit " then
        return (Circ.ctrl (← parseExpr ((drp head 20))) inner, rem)
      if head.startsWith "at offset " then
        return (Circ.embed (← parseExpr ((drp head 10))) inner, rem)
      if head.startsWith "unless " then
        return (Circ.ite (← parsePred ((drp head 7))) Circ.skip inner, rem)
      if head.startsWith "if " then
        -- optional `else:` at the same indent
        let p ← parsePred ((drp head 3))
        match rem with
        | e :: rest' =>
            let eb := stripComment e
            if indentOf eb == ind && eb.trim == "else:" then
              let (elseC, rem') ← parseBlock hdr (ind + 1) rest'
              return (Circ.ite p inner elseC, rem')
            else return (Circ.ite p inner Circ.skip, rem)
        | [] => return (Circ.ite p inner Circ.skip, rem)
      -- `forH` = `forRangeH` (head-nested); must precede the `for ` test.
      if head.startsWith "forH " then
        let d := drp head 5
        match (d.splitOn " in ") with
        | [vname, i] =>
            match (i.splitOn " ..< ") with
            | [lo, hiDo] =>
                let hi := ((hiDo.replace " do" "")).trim
                return (Circ.forRangeH vname.trim (← parseExpr lo) (← parseExpr hi) inner, rem)
            | _ => throw s!"malformed forH-range: {head}"
        | _ => throw s!"malformed forH-range: {head}"
      if head.startsWith "for " then
        let d := (drp head 4)
        if let some i := (d.splitOn " in ")[1]? then
          let vname := ((d.splitOn " in ")[0]!).trim
          match (i.splitOn " ..< ") with
          | [lo, hiDo] =>
              let hi := (hiDo.replace " do" "").trim
              return (Circ.forRange vname (← parseExpr lo) (← parseExpr hi) inner, rem)
          | _ => throw s!"malformed for-range: {head}"
        else
          -- `for v = hi-1 down to 0 do`
          match (d.splitOn " = ") with
          | [vname, r] =>
              let hi := ((r.splitOn "-1 down to 0")[0]!).trim
              return (Circ.forRangeDown vname.trim (← parseExpr hi) inner, rem)
          | _ => throw s!"malformed for-down: {head}"
      throw s!"unknown block header: {head}"
    -- leaf forms
    if t.startsWith "measure(" then
      match ((drp t 8)).splitOn ") → c[" with
      | [q, c] => return (Circ.measure (← parseExpr q) (← parseExpr ((drpR c 1))), rest)
      | _ => throw s!"malformed measure: {t}"
    if t.endsWith ")" then
      match t.splitOn "(" with
      | nm :: restParts =>
          let inside := drpR (String.intercalate "(" restParts) 1
          let nm := nm.trim
          if nm == "X"  then return (Circ.X  (← parseExpr inside), rest)
          if nm == "H"  then return (Circ.H  (← parseExpr inside), rest)
          if nm == "CX" then
            match ← argsOf inside with
            | [a, b] => return (Circ.CX a b, rest)
            | _ => throw s!"CX needs 2 arguments: {t}"
          if nm == "CCX" then
            match ← argsOf inside with
            | [a, b, c] => return (Circ.CCX a b c, rest)
            | _ => throw s!"CCX needs 3 arguments: {t}"
          if nm == "Rz" then
            match (inside.splitOn ", -π/2^") with
            | [q, k] => return (Circ.Rz (← parseExpr q) (← parseExpr k), rest)
            | _ => throw s!"malformed Rz (expected `Rz(q, -π/2^k)`): {t}"
          -- a named invocation: the HEADER decides call vs prim (pretty-print loses this)
          let args ← argsOf inside
          if hdr.prims.contains nm then return (Circ.prim nm args, rest)
          if hdr.calls.contains nm then return (Circ.call nm args MapExpr.idM, rest)
          throw s!"`{nm}` is invoked but declared in neither `calls` nor `prims`"
      | _ => throw s!"malformed invocation: {t}"
    throw s!"unparseable statement: {t}"

/-! ## §5 The file — header, GADGET DEFINITIONS, then the program

⚠ A `.qprog` file is SELF-CONTAINED: every name the program calls is DEFINED in the same file as a
`gadget` block, so reading one file tells you exactly what circuit runs. Nothing is deferred to an
external environment. `parseFile` therefore returns a `GadgetEnv` as well as the program — together
they are everything needed to elaborate.

    gadget nparH(n, base):
      for i in 0 ..< n do
        H(base+i)

The `calls` header line stays as the DECLARATION (it is what distinguishes `call` from `prim` in the
body, which the printer cannot); the `gadget` blocks are the DEFINITIONS. A declared call with no
definition is REFUSED — an unknown gadget elaborates to itself silently, which is precisely the
defect this format exists to exclude. -/

/-- Parse one `gadget name(p₁, …, pₖ):` header line. -/
private def parseGadgetHead (t : String) : Except String (String × List String) := do
  match (drp t 7).splitOn "(" with       -- after "gadget "
  | [nm, rest] => return (nm.trim, splitCommas (drpR rest.trim 2))   -- drop the trailing "):"
  | _ => throw s!"malformed gadget header: {t}"

/-- Parse a whole `.qprog` file: header, gadget definitions, then `program` and its body. -/
partial def parseFile (src : String) : Except String (Header × GadgetEnv × Circ) := do
  let lines := (src.splitOn "\n").map (fun l => l.replace "\r" "")
  -- pass 1 — the header, i.e. everything before the first `gadget` or `program`
  let mut hdr : Header := {}
  let mut nHdr := 0
  for l in lines do
    let t := (stripComment l).trim
    if t == "program" || t.startsWith "gadget " then break
    if t.startsWith "params " then hdr := { hdr with params := splitCommas (drp t 7) }
    else if t.startsWith "arrays " then hdr := { hdr with arrays := splitCommas (drp t 7) }
    else if t.startsWith "calls "  then hdr := { hdr with calls  := splitCommas (drp t 6) }
    else if t.startsWith "prims "  then hdr := { hdr with prims  := splitCommas (drp t 6) }
    else if !t.isEmpty then throw s!"unexpected header line: {t}"
    nHdr := nHdr + 1
  -- pass 2 — gadget blocks, then the program
  let rec go (ls : List String) (env : GadgetEnv) : Except String (GadgetEnv × Circ) := do
    match ls.dropWhile (fun l => (stripComment l).trim.isEmpty) with
    | [] => throw "missing `program` keyword"
    | l :: tail =>
        let t := (stripComment l).trim
        if t == "program" then
          let (c, leftover) ← parseBlock hdr 0 tail
          if leftover.any (fun x => !(stripComment x).trim.isEmpty) then
            throw "trailing lines after the program body"
          return (env, c)
        else if t.startsWith "gadget " then
          let (nm, ps) ← parseGadgetHead t
          let (body, leftover) ← parseBlock hdr 1 tail
          go leftover (env ++ [{ name := nm, params := ps, doc := "", body := body }])
        else throw s!"expected `gadget …:` or `program`, got: {t}"
  let (env, c) ← go (lines.drop nHdr) []
  -- ⚠ SELF-CONTAINMENT: every declared call must be defined HERE.
  for nm in hdr.calls do
    if !(env.any (fun d => d.name == nm)) then
      throw s!"`{nm}` is declared in `calls` but has no `gadget` block in this file"
  return (hdr, env, c)

/-- Parse, keeping the environment and the program — everything needed to elaborate. -/
def parse (src : String) : Except String (GadgetEnv × Circ) := do
  let (_, env, c) ← parseFile src
  return (env, c)

/-! ## §6 THE ROUND-TRIP CHECK — the parser's correctness property, as a runnable oracle

⚠ Stated on TEXT (`pretty (parse t) = t`), not on ASTs, because `pretty` is lossy on
`call`/`prim` and on `forRange`/`forRangeH` (see the header). This is an `IO` check for the
`.qprog` files; the corresponding Lean-level theorem for a parsed program is stated in the
per-exercise proof files against the canonical `Exercise.Programs` term. -/

/-! ### `seq`-association normalisation

`Circ.render` FLATTENS `.seq` (`render (seq a b) = render a ++ render b`), so association is
invisible in the text and a parser cannot recover it. It is also semantically immaterial:
`c_eval (useq a b) = c_eval b ∘ c_eval a` is associative and `cost` is additive. But it is a real
difference in the AST — e.g. a named sub-term that is itself a `seq` (`groverChain ⨾ x` builds
`seq (seq _ _) x`) versus a parser's right-nested spine.

`normSeq` puts every `seq` chain in canonical RIGHT-nested form, recursively through every block
constructor. It is a `Circ → Circ` transformation (not a semantics — no rail), and it is exactly
the equivalence the surface syntax can express. -/

private partial def appendSeq : Circ → Circ → Circ
  | .seq x y, z => .seq x (appendSeq y z)
  | x,        z => .seq x z

/-- Canonical right-nested form of every `seq` chain, recursively. -/
partial def normSeq : Circ → Circ
  | .seq a b              => appendSeq (normSeq a) (normSeq b)
  | .cif c b              => .cif c (normSeq b)
  | .ctrl q b             => .ctrl q (normSeq b)
  | .embed o b            => .embed o (normSeq b)
  | .inv b                => .inv (normSeq b)
  | .ite p a b            => .ite p (normSeq a) (normSeq b)
  | .forRange v lo hi b   => .forRange v lo hi (normSeq b)
  | .forRangeH v lo hi b  => .forRangeH v lo hi (normSeq b)
  | .forRangeDown v hi b  => .forRangeDown v hi (normSeq b)
  | c                     => c

/-- Text round-trip of the PROGRAM body (the part after `program`).
    Gadget bodies are round-tripped by `Exercise/ParserCheck.lean`, which compares each parsed
    definition against the canonical `GadgetEnv` entry — a stronger check than text alone. -/
def roundTrips (src : String) : Except String Bool := do
  let (_, _, c) ← parseFile src
  -- compare against the program body only (header, gadget blocks and comments are not `pretty`)
  let bodyLines :=
    ((src.splitOn "\n").map (fun l => l.replace "\r" "")).dropWhile
      (fun l => (stripComment l).trim != "program") |>.drop 1
  let kept := bodyLines.filter (fun l => !(stripComment l).trim.isEmpty)
  let body := String.intercalate "\n" (kept.map (fun l => (stripComment l).trimRight))
  return (Circ.pretty c).trim == body.trim

end Exercise.LegacyParser
