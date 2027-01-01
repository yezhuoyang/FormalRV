import FormalRV.QParamSpec.Parser.Declarations

/-!
# The expression parsers

The arithmetic parser `parseExpr`, the one parser of `GExpr`; the spec propositions `parseSProp`
over the same arithmetic; the predicate parser `parsePred`, which realises `not` by swapping
branches; and the parse of a wire map at a use site against the file's map table (`useMap`).
-/

namespace FormalRV.QParamSpec.ProgParser

open FormalRV.QParam.GateLang
open FormalRV.QParamSpec.Core (normE)
open FormalRV.QParamSpec.Core (SProp dimVar)

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! ## §1 Names and calls -/

/-- The variable that stands for the call of a `define` in a `requires`. `GExpr` has no node for
such a call (`GRAMMAR.md` §5), which `QParamParser` resolves, so a `requires` with this variable
must not be evaluated. `#` opens a comment: no file can write the name. -/
def calledDefine : String := "#define"

/-- Is this a name the grammar admits (`GRAMMAR.md` §4)? -/
def isIdent (s : String) : Bool :=
  !s.isEmpty && s.all (fun c => c.isAlphanum || c == '_')
    && (s.toList.head?).any (fun c => c.isAlpha || c == '_')

/-- Read `name(a₁, …, aₖ)` — the one call form of the spec language — as its callee and its
    unparsed arguments.  The `(` must be matched by the final `)`, or `f(a)+g(b)` (which the
    operator levels have already split, but a future one might not) would read as a call to `f`. -/
private def asCall (s : String) : Option (String × List String) := Id.run do
  let s := s.trimAscii.copy
  unless s.endsWith ")" do return none
  let cs := s.toList
  match (cs.zipIdx.filter (fun p => p.1 == '(')).head?.map Prod.snd with
  | none   => return none
  | some i =>
      let nm := String.ofList (cs.take i)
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
      return some (nm, splitCommas (String.ofList (cs.drop (i + 1) |>.dropLast)))

/-- May `c` stand in a name? -/
def nameChar (c : Char) : Bool := c.isAlphanum || c == '_'

/-- The text before and after the first `op` of `s` that stands outside brackets and outside an
inner `if … then … else`. A word such as `then` is found only as a whole word. -/
def splitOutside (op s : String) : Option (String × String) := Id.run do
  let cs := s.toList
  let mut depth : Nat := 0
  let mut inner : Nat := 0
  let mut before : Char := ' '
  let mut i : Nat := 0
  for c in cs do
    let stands (w : String) : Bool :=
      let after := cs.drop i
      w.toList.isPrefixOf after && (!w.toList.all nameChar ||
        (!nameChar before && !(after.drop w.length).head?.any nameChar))
    if c == '(' || c == '[' then depth := depth + 1
    else if c == ')' || c == ']' then depth := depth - 1
    else if depth == 0 then
      if inner == 0 && stands op then
        return some (String.ofList (cs.take i), String.ofList (cs.drop (i + op.length)))
      if stands "if" then inner := inner + 1
      else if stands "else" then inner := inner - 1
    before := c
    i := i + 1
  return none

/-- Split on the first top-level occurrence of any operator in `ops`, scanning left to right.
    `parseExpr`'s `splitTop` scans in reverse, which is what makes its operators left-associative.
    The scan direction is the only difference, and it is what makes these right-associative. -/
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
        if i + ol ≤ n && (String.ofList (cs.drop i |>.take ol)) == op then
          return some (String.ofList (cs.take i), op, String.ofList (cs.drop (i + ol)))
    i := i + 1
  return none

/-! ## §2 Index expressions

    Precedence, lowest first: `+`/`-`, then `·`/`/`/`mod`, then `^`, then atoms.
    `a^(b)` and `x[i]` are the bracketed forms. -/

/-- The one arithmetic parser. `defines` are the names of the `define`s of the file, which a
specification may call, or `none` in a program, which may call none (`GRAMMAR.md` §9.3). -/
partial def parseExprIn (defines : Option (List String)) (s : String) : Except String GExpr :=
  addLevel s.trimAscii.copy
where
  /-- Split on the last top-level occurrence of any operator in `ops` (left-assoc). What follows an
  unbracketed `if` belongs to its `else` branch, so the scan ends before it. -/
  splitTop (s : String) (ops : List String) : Option (String × String × String) := Id.run do
    let cs := s.toList
    let stop := match splitOutside "if" s with
      | some (l, _) => l.length
      | none => cs.length
    let mut depth := 0
    let mut i := cs.length
    for c in cs.reverse do
      i := i - 1
      if c == ')' || c == ']' then depth := depth + 1
      else if c == '(' || c == '[' then depth := depth - 1
      else if depth == 0 && i < stop then
        for op in ops do
          let ol := op.length
          if i + ol ≤ cs.length && (String.ofList (cs.drop i |>.take ol)) == op then
            -- This scan runs right to left, so on `(W-1-j) // segLen` it reaches the second
            --   slash first and leaves `(W-1-j) /`, which splits again into an empty right side.
            let secondSlash := op == "/" && i > 0 && (cs.drop (i-1)).head? == some '/'
            if i > 0 && !secondSlash then
              return some (String.ofList (cs.take i), op, String.ofList (cs.drop (i + ol)))
    return none
  addLevel (s : String) : Except String GExpr := do
    match splitTop s ["+", "-"] with
    | some (l, "+", r) => return .add (← addLevel l.trimAscii.copy) (← mulLevel r.trimAscii.copy)
    | some (l, "-", r) => return .sub (← addLevel l.trimAscii.copy) (← mulLevel r.trimAscii.copy)
    | _ => mulLevel s
  mulLevel (s : String) : Except String GExpr := do
    -- `//` must precede `/`: `GRAMMAR.md` §1 defines floor division, and `GExpr.div` is
    --   ℕ-floor division, so it needs no constructor — only to be seen first.
    -- `%` is listed without spaces, like `*`, because a program may write `numMults%2`.
    match splitTop s ["·", "*", " mod ", "%", "//", "/"] with
    | some (l, "·", r)     =>
      return .mul (← mulLevel l.trimAscii.copy) (← powLevel r.trimAscii.copy)
    -- `*` and `%` are the ASCII spellings the shipped files use (`program[q: 3*n]`,
    --   `(a * ainv) % N`).
    | some (l, "*", r)     =>
      return .mul (← mulLevel l.trimAscii.copy) (← powLevel r.trimAscii.copy)
    | some (l, "%", r)     =>
      return .mod (← mulLevel l.trimAscii.copy) (← powLevel r.trimAscii.copy)
    | some (l, " mod ", r) =>
      return .mod (← mulLevel l.trimAscii.copy) (← powLevel r.trimAscii.copy)
    | some (l, "//", r)    =>
      return .div (← mulLevel l.trimAscii.copy) (← powLevel r.trimAscii.copy)
    | some (l, "/", r)     =>
      return .div (← mulLevel l.trimAscii.copy) (← powLevel r.trimAscii.copy)
    | _ => powLevel s
  powLevel (s : String) : Except String GExpr := do
    if let some ("", rest) := splitOutside "if" s then return ← conditional rest
    match splitFirstTop s ["^"] with
    | some (l, _, r) =>
        return .pow (← atom l.trimAscii.copy) (← addLevel r.trimAscii.copy)
    | _ => atom s
  /-- `x < y then a else b`, after its `if`: the one conditional of an index, as in
  `map bands(n, anc)(i) = if i < n then i else anc + (i - n)`. -/
  conditional (s : String) : Except String GExpr := do
    let some (test, arms) := splitOutside "then" s
      | throw s!"a conditional is `if x < y then a else b`: {s}"
    let some (x, y) := splitOutside "<" test
      | throw s!"a conditional's test must be `x < y`: {test.trimAscii.copy}"
    let some (a, b) := splitOutside "else" arms | throw s!"conditional has no `else`: {s}"
    return .ifLt (← addLevel x.trimAscii.copy) (← addLevel y.trimAscii.copy)
      (← addLevel a.trimAscii.copy) (← addLevel b.trimAscii.copy)
  atom (s : String) : Except String GExpr := do
    let s := s.trimAscii.copy
    if s.isEmpty then throw "empty index expression"
    if s.startsWith "(" && s.endsWith ")" then return ← addLevel (drpR (drp s 1) 1)
    -- `max(a, b)` and `min(a, b)` are conditionals; any other call is one of a `define`.
    if let some (nm, args) := asCall s then
      let args ← args.mapM addLevel
      match nm, args with
      | "max", [a, b] => return .ifLt a b b a
      | "min", [a, b] => return .ifLt a b a b
      | "max", _ | "min", _ => throw s!"`{nm}` takes exactly two arguments: {s}"
      | _, _ =>
        let some defines := defines
          | throw s!"`{nm}(…)`: a program or a wire index calls no function (`GRAMMAR.md` \
                     §9.3).  Compute the value in the `spec` and pass it as a parameter"
        unless defines.contains nm do throw s!"`{nm}(…)`: no `define` has this name"
        return .var calledDefine
    -- `c[band]` as a value (`GRAMMAR.md` §1): in a `requires` it speaks about records that another
    -- unit has written. Its three forms are one node, `GExpr.recBand`: `c[lo, hi)`,
    -- `c[lo, hi : stride)` and `c[e]`, the band of one slot. A program has no such values: there
    -- `c[i]` is read by `parseSlot`.
    if defines.isSome && s.startsWith "c[" && (s.endsWith ")" || s.endsWith "]") then
      let inner := drpR (drp s 2) 1
      if s.endsWith "]" then
        let e ← addLevel inner.trimAscii.copy
        return .recBand e (.add e (.lit 1)) (.lit 1)
      else
        match splitCommas inner with
        | [a, b] =>
            match splitTop b [":"] with
            | some (hi, _, st) =>
                return .recBand (← addLevel a.trimAscii.copy) (← addLevel hi.trimAscii.copy)
                  (← addLevel st.trimAscii.copy)
            | none =>
                return .recBand (← addLevel a.trimAscii.copy) (← addLevel b.trimAscii.copy) (.lit 1)
        | _ => throw s!"a band of records is `c[lo, hi)`, `c[lo, hi : stride)` or `c[e]`: {s}"
    if s.endsWith "]" then
      let array := String.ofList (s.toList.takeWhile (· != '['))
      unless isIdent array.trimAscii.copy do throw s!"malformed array index: {s}"
      return .idx array.trimAscii.copy
        (← addLevel (drpR (drp s (array.length + 1)) 1).trimAscii.copy)
    if s.all Char.isDigit then
      return .lit s.toNat!
    if isIdent s then return .var s
    throw s!"unparseable index expression: {s}"

/-- The arithmetic of a program: wires, widths, arguments and slots. -/
def parseExpr (s : String) : Except String GExpr := parseExprIn none s

/-! ## §2b Spec propositions (`GRAMMAR.md` §2 and §3)

The arithmetic inside a comparison is parsed by `parseExprIn`, into the same `GExpr` that a wire
index is written in.

Precedence, loosest first:
      `∀ v < e .` / `∃ v < e .`   body extends maximally right  (level 15)
      `↔`   non-associative                                     (level 14)
      `→`   right-associative                                   (level 13)
      `∨`   right-associative here                            (level 12)
      `∧`   right-associative here                            (level 11)
      `¬`   prefix                                              (level 10)
      comparisons, non-associative                              (level 9)

`∧` and `∨` associate to the right, as they do in Lean, so `obtain ⟨h₁, h₂, h₃⟩` takes a parsed
precondition apart clause by clause.

The Unicode spelling is canonical, and `FormalRV/QParamSpec/Show.lean` prints it. The ASCII forms
`and or not -> <-> <= >= !=` are also accepted on input, because the program part of these files
accepts ASCII. -/

/-- The six comparisons, longest spelling first so `<=` is never read as `<` followed by `=`. -/
private def cmpOps : List (String × Core.CmpOp) :=
  [("<=", .le), (">=", .ge), ("!=", .ne), ("≤", .le), ("≥", .ge), ("≠", .ne),
   ("=", .eq), ("<", .lt), (">", .gt)]

/-- The single top-level comparison of an atom, if there is one. -/
private def splitCmp (s : String) : Option (String × Core.CmpOp × String) := Id.run do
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
        if i + ol ≤ n && (String.ofList (cs.drop i |>.take ol)) == op then
          return some (String.ofList (cs.take i), k, String.ofList (cs.drop (i + ol)))
    i := i + 1
  return none

private def hasShift (s : String) : Bool := (s.splitOn ">>").length > 1

/-- **A specification proposition, from text.**  Total, `Except`-valued, and it refuses: there
    is no arm that returns `SProp.tt` on input it did not understand, because a `requires` that
    silently weakens to `True` is a spec that claims nothing while looking like it claims
    something. -/
partial def parseSProp (defines : List String) (s : String) : Except String SProp :=
  topLevel s.trimAscii.copy
where
  /-- Quantifiers sit at level 15 — their body extends maximally right — so they are recognised
      before any connective is split off. -/
  topLevel (s : String) : Except String SProp := do
    let s := s.trimAscii.copy
    if s.startsWith "∀" || s.startsWith "∃" then quant s else iffLevel s
  quant (s : String) : Except String SProp := do
    let isAll := s.startsWith "∀"
    let rest := (drp s 1).trimAscii.copy
    match splitFirstTop rest [" . "] with
    | none => throw s!"a bounded quantifier is `∀ v < e . P` (note the spaced `.`); got: {s}"
    | some (hd, _, body) =>
        match splitFirstTop hd.trimAscii.copy ["<"] with
        | none => throw s!"a quantifier must be BOUNDED — `∀ v < e . P`; got: {s}"
        | some (v, _, b) =>
            let v := v.trimAscii.copy
            unless v.all (fun c => c.isAlphanum || c == '_') && !v.isEmpty do
              throw s!"`{v}` is not a variable name"
            if v == dimVar then
              throw s!"`{dimVar}` is RESERVED (the ambient device width) and may not be a binder"
            let bnd ← parseExprIn (some defines) b.trimAscii.copy
            let inner ← topLevel body
            return if isAll then .allLt v bnd inner else .exLt v bnd inner
  iffLevel (s : String) : Except String SProp := do
    match splitFirstTop s ["↔", "<->"] with
    | some (l, _, r) =>
        if (splitFirstTop r ["↔", "<->"]).isSome then
          throw s!"`↔` is NON-associative — parenthesise: {s}"
        return .iff (← impLevel l.trimAscii.copy) (← impLevel r.trimAscii.copy)
    | none => impLevel s
  impLevel (s : String) : Except String SProp := do
    match splitFirstTop s ["→", "->"] with
    | some (l, _, r) => return .imp (← orLevel l.trimAscii.copy) (← impLevel r.trimAscii.copy)
    | none => orLevel s
  orLevel (s : String) : Except String SProp := do
    match splitFirstTop s ["∨", " or "] with
    | some (l, _, r) => return .or (← andLevel l.trimAscii.copy) (← orLevel r.trimAscii.copy)
    | none => andLevel s
  andLevel (s : String) : Except String SProp := do
    match splitFirstTop s ["∧", " and "] with
    | some (l, _, r) => return .and (← notLevel l.trimAscii.copy) (← andLevel r.trimAscii.copy)
    | none => notLevel s
  notLevel (s : String) : Except String SProp := do
    let s := s.trimAscii.copy
    if s.startsWith "¬" then return .not (← notLevel (drp s 1))
    if s.startsWith "not " then return .not (← notLevel (drp s 4))
    atom s
  atom (s : String) : Except String SProp := do
    let s := s.trimAscii.copy
    if s.isEmpty then throw "empty proposition"
    if s == "true"  then return .tt
    if s == "false" then return .ff
    if s.startsWith "∀" || s.startsWith "∃" then return ← quant s
    if hasShift s then
      throw s!"`>>` is not readable in a spec yet — `GRAMMAR.md` §1 makes it `a // 2^k`, and \
               `GExpr` has no exact `//`.  Write the division explicitly: {s}"
    match splitCmp s with
    | some (l, op, r) =>
        return .cmp op (← parseExprIn (some defines) l.trimAscii.copy)
          (← parseExprIn (some defines) r.trimAscii.copy)
    | none =>
        -- A parenthesised sub-proposition.  The bracket test is only reached when there is no
        -- top-level comparison, so `(a) < (b)` cannot be mis-stripped into `a) < (b`.
        if s.startsWith "(" && s.endsWith ")" then return ← topLevel (drpR (drp s 1) 1)
        -- The call of a `define` whose value is a proposition.
        if (asCall s).isSome then
          let call ← parseExprIn (some defines) s
          return .cmp .ne call call
        throw s!"unparseable proposition: {s}  (expected a comparison, a connective, `true`, \
                 `false`, or `∀ v < e . P`)"

/-- The reserved record base. The slots of a unit start at `0`, and `c[k]` is read as
`recBaseVar + k`. A record lives on a wire above the wires of the program (`Com` has no classical
store), and the number of those is known once the whole file is read: `enterWidth` puts it in the
place of `recBaseVar`. -/
def recBaseVar : String := "#rec"

/-- Rename the loops whose variable is one of `names`, if `reading` is none or the loop reads it.
The new names are those of `compiler/lib/prog_to_qppm/circ_subst.ml`. -/
def renameLoops (names : List String) (reading : Option String := none) : Circ → Circ
  | .forRange v lo hi b =>
      let b := renameLoops names reading b
      let w := fresh v (b.freeVars [])
      .forRange w lo hi (enter v w b)
  | .forRangeH v lo hi b =>
      let b := renameLoops names reading b
      let w := fresh v (b.freeVars [])
      .forRangeH w lo hi (enter v w b)
  | .forRangeDown v hi b =>
      let b := renameLoops names reading b
      let w := fresh v (b.freeVars [])
      .forRangeDown w hi (enter v w b)
  | .cifPar v n c q b =>
      let b := renameLoops names reading b
      let w := fresh v (c.freeVars [] ++ q.freeVars [] ++ b.freeVars [])
      if w == v then .cifPar v n c q b
      else .cifPar w n (c.subst [(v, .var w)]) (q.subst [(v, .var w)]) (b.substE [(v, .var w)])
  | .seq a b     => .seq (renameLoops names reading a) (renameLoops names reading b)
  | .ite p a b   => .ite p (renameLoops names reading a) (renameLoops names reading b)
  | .cif c b     => .cif c (renameLoops names reading b)
  | .ctrl q b    => .ctrl q (renameLoops names reading b)
  | .embed o b   => .embed o (renameLoops names reading b)
  | c            => c
where
  /-- The name of a loop over `v` whose body reads `read`. -/
  fresh (v : String) (read : List String) : String :=
    if names.contains v && reading.all read.contains then
      let taken := names ++ read
      let candidates := ("__" ++ v) :: (List.range taken.length).map (fun i => s!"__{v}_{i + 1}")
      (candidates.find? (!taken.contains ·)).getD v
    else v
  enter (v w : String) (b : Circ) : Circ := if w == v then b else b.substE [(v, .var w)]

/-- Put `width`, the number of wires of a program, in the place of `recBaseVar`. In a loop whose
variable has the name of a parameter in `width`, that parameter is hidden, so such a loop gets
another name first. -/
def enterWidth (width : GExpr) (c : Circ) : Circ :=
  (renameLoops (width.freeVars []) recBaseVar c).substE [(recBaseVar, width)]

/-- Remove the record-base node from every slot, for a gadget — whose namespace is 0-based, so the
    base is not `0`, it is absent.  Substituting `0` would leave `0 + e`, which is a different
    `GExpr` from `e` and so a different `Circ`; the frozen library entries carry `e`. -/
partial def dropRecBase : Circ → Circ
  | .measure q c => .measure q (match c with | .add (.var v) e => if v == recBaseVar then e else c
                                             | _ => c)
  | .cif c b     => .cif (match c with | .add (.var v) e => if v == recBaseVar then e else c
                                       | _ => c) (dropRecBase b)
  | .cifPar x n c q b => .cifPar x n
    (match c with | .add (.var v) e => if v == recBaseVar then e else c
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

/-- **A classical register slot: `c[k]`.**  The one place the surface may name the classical
    index space, and the only form accepted after `measure … ->` and after `when`.

    `k` is 0-based and local.  The register is private to the unit and `c: K` is that unit's own
    width, so a gadget never has to know what its caller measured.  A base parameter appears in a
    `.prog` file only where a gadget is instantiated more than once (MeasAdder's `n` release cells,
    Lookup's recursion) — there it is allocation, not layout, and the program passes `0`.

    The bracket is not an array read.  `parseExpr` turns any `nm[i]` into `GExpr.idx nm i`, the
    array-parameter form (`LookupLegacy.prog` uses a genuine one).  Parsing slots here,
    positionally, rather than through `parseExpr` is what keeps the two apart: `c[k]` is a register
    address in exactly two syntactic positions and an ordinary array read nowhere. -/
def parseSlot (s : String) : Except String GExpr := do
  let t := s.trimAscii.copy
  if !(t.startsWith "c[" && t.endsWith "]") then
    throw s!"expected a classical register slot `c[k]`, got `{t}`"
  return .add (.var recBaseVar) (← parseExpr (drpR (drp t 2) 1))

def argsOf (inside : String) : Except String (List GExpr) :=
  (splitCommas inside).mapM parseExpr

/-! ## §3 Predicates — with a real `not`

`GPred` has three constructors and no negation, so `not` is realised by swapping the branches of
the `Circ.ite` it guards (`if not p: a else: b` ⟹ `ite p b a`).  That is why `parsePred` returns a
polarity bit rather than a negated predicate: the language gains `not` without `GPred` gaining a
constructor, and `unless` disappears as a keyword. -/

/-- `(e >> k) % 2`, the bit `k` of `e`, where `>>` is a right shift: `.testBit` has the same meaning
(`Nat.testBit_eq_decide_div_mod_eq`). -/
private def bitTest (s : String) : Except String (Option (GExpr × GExpr)) := do
  let some (shifted, two) := splitOutside "%" s | return none
  let shifted := shifted.trimAscii.copy
  unless two.trimAscii.copy == "2" && shifted.startsWith "(" && shifted.endsWith ")" do return none
  let some (e, k) := splitOutside ">>" (drpR (drp shifted 1) 1) | return none
  return some (← parseExpr e, ← parseExpr k)

/-- A condition and whether it is negated: a comparison of two numbers, or a bit `(e >> k) % 2 = 1`.
`GPred` has no comparison of two numbers. Subtraction stops at zero, so `a < b` is `b - a ≠ 0`, as
in the OCaml compiler (`condition` in `compiler/lib/syntax/prog_parser.ml`). -/
partial def parsePred (s : String) : Except String (GPred × Bool) := do
  let s := s.trimAscii.copy
  if s.startsWith "not " then
    let (p, n) ← parsePred (drp s 4)
    return (p, !n)
  let some (l, op, r) := splitCmp s
    | throw s!"unparseable condition: {s}  (expected a comparison of two numbers, \
               `(e >> k) % 2 = 1`, or `not` before one of them)"
  if let some (e, k) ← bitTest l then
    match op, r.trimAscii.copy with
    | .eq, "1" | .ne, "0" => return (.testBit e k, false)
    | .eq, "0" | .ne, "1" => return (.testBit e k, true)
    | _, _ => throw s!"a bit is compared with `= 1` or `= 0`: {s}"
  let a ← parseExpr l
  let b ← parseExpr r
  let difference : GExpr := if b == .lit 0 then a else .add (.sub a b) (.sub b a)
  return (match op with
    | .eq => .isZero difference
    | .ne => .nonzero difference
    | .lt => .nonzero (.sub b a)
    | .gt => .nonzero (.sub a b)
    | .le => .isZero (.sub a b)
    | .ge => .isZero (.sub b a), false)

/-! ## §4 Wire maps at a use site -/

/-- The reserved local index of a map body. -/
def idxV : GExpr := .var idxVar

/-- Parse a map use, `name(a₁, …, aₖ)`, against the file's map table. -/
def useMap (maps : List MapDef) (t : String) : Except String MapExpr := do
  let t := t.trimAscii.copy
  unless t.endsWith ")" do throw s!"malformed placement: {t}  (expected `name(args)`)"
  match t.splitOn "(" with
  | nm :: restParts =>
      let inside := drpR (String.intercalate "(" restParts) 1
      let nm := nm.trimAscii.copy
      let args ← argsOf inside
      match maps.find? (fun m => m.name == nm) with
      | none   => throw s!"unknown map `{nm}` — declare it with `map {nm}(...)(i) = ...`"
      | some m =>
          if m.params.length != args.length then
            throw s!"map `{nm}` expects {m.params.length} argument(s), got {args.length}"
          else
            -- `MapExpr.subst` filters `#i` out of the substitution, so the local index can
            --   never be captured by an argument that happens to be named `#i`.
            -- And the result is normalised.  `Exercise.Core.normE` is ℕ-sound
            --   (`normE_eval`: it changes no value in any environment), and it is what makes
            --   `@ shift(0)` and `@ id()` the same term — `0 + #i` folds to `#i`, which is
            --   `MapExpr.idM` exactly.  Without it a placement at offset zero would be a
            --   different circuit from no placement at all, which is false and would have
            --   forced every "placed at 0" call to be written the other way.
            return normM (m.body.subst (m.params.zip args))
  | _ => throw s!"malformed placement: {t}"
where
  normM : MapExpr → MapExpr
    | .gen e    => .gen (normE e)
    | .table es => .table (es.map normE)

end FormalRV.QParamSpec.ProgParser
