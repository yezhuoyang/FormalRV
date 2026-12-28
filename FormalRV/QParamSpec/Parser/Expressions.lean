import FormalRV.QParamSpec.Parser.Declarations

/-!
# The `define` macro and the expression parsers

The functions that expand a non-recursive `define` by substitution at each call (`DefCtx`,
`expandCallE`, `expandCallP`); the arithmetic parser `parseExpr`, the one parser of `GExpr`; the
spec propositions `parseSProp` over the same arithmetic; the predicate parser `parsePred`, which
realises `not` by swapping branches; and the parse of a wire map at a use site against the file's
map table (`useMap`).
-/

namespace FormalRV.QParamSpec.ProgParser

open FormalRV.QParam.GateLang
open FormalRV.QParamSpec.Core (normE)
open FormalRV.QParamSpec.Core (CmpOp SProp SpecDecl DefBody DefineDecl dimVar)

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! ## §1c `define` as a macro

`GRAMMAR.md` §5 gives `define f(x, …) = e`. The functions below expand a call by substituting its
arguments in the body, so `SProp` needs no constructor for a call. A recursive `define` cannot be
expanded this way and is refused by name (`Err.specDefineRecursive`).

`parseFile` skips the bodies of `define`s, so in this reader the table `DefCtx.defs` is empty. A
call to a declared `define` is accepted and stored as the placeholder `#define`. `QParamParser` is
the reader that resolves it.

Expansion can fail, on an unknown callee, a wrong arity or a wrong kind. The spec-side parser is
therefore `Except String` over a `List Err` of recorded refusals. A refused call is noted and
becomes the placeholder, and `checkFile` throws the first refusal recorded, so the message names the
clause that failed. The program dialect runs `parseExprIn` at `ctx = none`, where a call is an error
and nothing is recorded. -/

/-- The spec-side parser's monad: the ordinary `Except String` of the rest of the file, over the
    list of recorded define refusals. -/
abbrev ExpM := StateT (List Err) (Except String)

/-- Record a refusal instead of throwing it.  See the §1c header for why. -/
private def note (e : Err) : ExpM Unit := modify (fun es => es ++ [e])

/-- The placeholder for a call that is refused or not expanded. `#` opens a comment in this grammar,
so no `.prog` file can write this name. -/
def defineErrVar : String := "#define"

/-- The placeholder in proposition position, `#define ≠ #define`, which is false. -/
private def defineErrProp : SProp := .cmp .ne (.var defineErrVar) (.var defineErrVar)

/-- What a call site is expanded against.  `defs` is the earlier `define`s only — that prefix
    is what `GRAMMAR.md` §5's "calls only to earlier `define`s" means operationally, and it is
    the whole termination argument.  `allNames` is every `define` name in the file, and exists only
    so a call to a later one is diagnosed as an ordering error rather than as "undeclared". -/
structure DefCtx where
  /-- The `define`s declared strictly before this point, in order. -/
  defs     : List DefineDecl
  /-- Every `define` name the file declares. -/
  allNames : List String
  /-- The `define` whose body is being read, or `""` inside a `requires`. -/
  self     : String := ""
  /-- What to name in a message: `spec <unit>` or `define <name>`. -/
  unit     : String

/-- Split a comma list at depth 0 only.  `splitCommas` is a naive `String.splitOn ","` and tears
    `f(g(a, b), c)` in half; a `define` call's arguments are the first place this surface nests
    parentheses inside a comma list, so it needs a depth-aware split. -/
def splitTopCommas (s : String) : List String := Id.run do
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
      out := out ++ [String.ofList cur]
      cur := []
    else
      cur := cur ++ [c]
  out := out ++ [String.ofList cur]
  return (out.map (·.trimAscii.copy)).filter (· ≠ "")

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
      return some (nm, splitTopCommas (String.ofList (cs.drop (i + 1) |>.dropLast)))

/-- Resolve a call against the table in scope.  A refusal is recorded and `none` returned. -/
private def resolveCall (c : DefCtx) (nm : String) (argc : Nat) : ExpM (Option DefineDecl) := do
  if !c.self.isEmpty && nm == c.self then
    note (.specDefineRecursive nm)
    return none
  match c.defs.find? (fun d => d.name == nm) with
  | none =>
      if c.allNames.contains nm then
        -- Not a forward reference: `c.defs` is always empty in this reader.  The header loop
        --   skips every `define` body by design (its `GExpr` has no `Σ`, no `sqrt`, no `⊕`), so a
        --   call from a `requires` to a name the file declares lands in this branch (e.g.
        --   `Lookup`'s `posSeg`, `Shor`'s `BasicSetting`) and is accepted here.  The spec column
        --   has one reader — `QParamParser` — and it resolves these names; this reader owns the
        --   circuit.  An undeclared name is refused below, so a typo is still caught.
        if c.self.isEmpty then pure () else note (.specDefineForwardRef c.self nm)
      else
        note (.specDefineUnknown c.unit nm)
      return none
  | some d =>
      if d.formals.length != argc then
        note (.specDefineArity c.unit nm d.formals.length argc)
        return none
      return some d

/-- Expand a call in arithmetic position.  `GExpr.subst` is unconditionally capture-free —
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

/-- Expand a call in proposition position, through the capture-avoiding `SProp.substE`
(`Core/SpecAst.lean` §4b), which renames the `∀` and `∃` binders of the body when they would capture
an argument. -/
private def expandCallP (c : DefCtx) (nm : String) (args : List GExpr) : ExpM SProp := do
  match ← resolveCall c nm args.length with
  | none   => return defineErrProp
  | some d =>
      match d.body with
      | .prop p => return p.substE (d.formals.zip args)
      | .expr _ =>
          note (.specDefineKind c.unit nm true)
          return defineErrProp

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

/-- The one arithmetic parser, at a `define` context.  `ctx = none` is the program dialect,
    where `GRAMMAR.md` §9.3 forbids a spec function, so nothing is recorded;
    `ctx = some c` is the spec dialect, where `f(…)` expands.  `parseExpr` below is this function at
    `none`. -/
partial def parseExprIn (ctx : Option DefCtx) (s : String) : ExpM GExpr :=
  addLevel s.trimAscii.copy
where
  /-- Split on the last top-level occurrence of any operator in `ops` (left-assoc). -/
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
          if i + ol ≤ cs.length && (String.ofList (cs.drop i |>.take ol)) == op then
            -- This scan runs right to left, so on `(W-1-j) // segLen` it reaches the second
            --   slash first and leaves `(W-1-j) /`, which splits again into an empty right side.
            let secondSlash := op == "/" && i > 0 && (cs.drop (i-1)).head? == some '/'
            if i > 0 && !secondSlash then
              return some (String.ofList (cs.take i), op, String.ofList (cs.drop (i + ol)))
    return none
  addLevel (s : String) : ExpM GExpr := do
    -- The conditional is checked **before** the `+`/`-` split, and it has to be.
    --   `splitTop` is depth-aware, so it never cuts inside brackets — but once the bracket rule
    --   has stripped an `(if …)` and re-entered here, the body is bare, and a `-` in either arm is
    --   then a top-level operator.  `if w1 < m-j·w1 then w1 else m-j·w1` was split at `m-j` into
    --   `if w1 < m` and `j·w1 then …`, and the conditional arm below reported "malformed
    --   conditional: if w1 < m" — an error naming a string the author never wrote.
    --   Measured on `Gidney2025.prog`'s `cxCascade((if w1 < m-j·w1 then w1 else m-j·w1), …)`.
    if s.trimAscii.copy.startsWith "if " then powLevel s.trimAscii.copy else
    match splitTop s ["+", "-"] with
    | some (l, "+", r) => return .add (← addLevel l.trimAscii.copy) (← mulLevel r.trimAscii.copy)
    | some (l, "-", r) => return .sub (← addLevel l.trimAscii.copy) (← mulLevel r.trimAscii.copy)
    | _ => mulLevel s
  mulLevel (s : String) : ExpM GExpr := do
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
  powLevel (s : String) : ExpM GExpr := do
    match splitFirstTop s ["^"] with
    | some (l, _, r) =>
        return .pow (← atom l.trimAscii.copy) (← addLevel r.trimAscii.copy)
    | _ => atom s
  atom (s : String) : ExpM GExpr := do
    let s := s.trimAscii.copy
    if s.isEmpty then throw "empty index expression"
    -- `if x < y then a else b` — the one conditional, and it exists for the multi-band wire map
    --   (`map bands(n, anc)(i) = if i < n then i else anc + (i - n)`).  Always parenthesised by
    --   the printer, so this arm sees it already stripped by the bracket rule below.
    if s.startsWith "if " then
      match (drp s 3).splitOn " then " with
      | [cond, rest] =>
          match cond.splitOn " < " with
          | [x, y] =>
              match rest.splitOn " else " with
              | [a, b] => return .ifLt (← addLevel x.trimAscii.copy) (← addLevel y.trimAscii.copy)
                                       (← addLevel a.trimAscii.copy) (← addLevel b.trimAscii.copy)
              | _ => throw s!"conditional has no `else`: {s}"
          | _ => throw s!"a conditional's test must be `x < y`: {cond}"
      | _ => throw s!"malformed conditional (expected `if x < y then a else b`): {s}"
    if s.startsWith "(" && s.endsWith ")" then return ← addLevel (drpR (drp s 1) 1)
    -- A `define` call in arithmetic position (`GRAMMAR.md` §5). In the program dialect
    -- (`ctx = none`) it is refused, because §9.3 allows no spec function in a program body.
    -- `max(a,b)` and `min(a,b)` become `GExpr.ifLt`. Unlike a call to a `define`, they are allowed
    -- in a wire index.
    if let some (nm, argsS) := asCall s then
      if nm == "max" || nm == "min" then
        match argsS with
        | [x, y] =>
            let a ← addLevel x.trimAscii.copy
            let b ← addLevel y.trimAscii.copy
            return if nm == "max" then .ifLt a b b a else .ifLt a b a b
        | _ => throw s!"`{nm}` takes exactly two arguments: {s}"
    if let some (nm, argsS) := asCall s then
      match ctx with
      | none =>
          throw s!"`{nm}(…)`: a `define` is a SPEC function and may not appear in a program body \
                   or a wire index (`GRAMMAR.md` §9.3) — compute the value in the \
                   `spec` and pass it as a parameter"
      | some c =>
          let args ← argsS.mapM (fun a => addLevel a.trimAscii.copy)
          return ← expandCallE c nm args
    -- `c[band]` as a value (`GRAMMAR.md` §1): in `requires` it speaks about records that another
    -- unit has written. Its three forms are one node (`GExpr.recBand`):
    --     `c[lo, hi)`        contiguous, stride `1`
    --     `c[lo, hi : s)`    strided — `Gidney2025` writes `c[mBase, mBase+stride*w : stride)`
    --     `c[e]`             one slot, i.e. `lo = e`, `hi = e+1`, stride `1`
    --   **It does not fire in the program dialect** (`ctx = none`).  §9.3 keeps a value that
    --     must be computed out of a circuit, a record slot in a body is parsed positionally by
    --     `parseSlot` and never through this reader, and a program-side `c[i]` that really is an
    --     array read must go on reading as one.  So the program dialect falls through to the
    --     Array-read arm below, byte-for-byte as before — no `.prog` changes meaning.
    --   It does not collide with the array-read arm either: `c` is not a declarable array name,
    --     it is §6's classical band space (the corpus's array declarations are `T`, `Tbar`,
    --     `Tanf`, `Pmod`, `Pm1`, `U`, `V` — checked file-wide), and the band forms `c[lo, hi)` /
    --     `c[lo, hi : s)` end in `)`, which no array read ever does.
    --   The commas and operators inside the bracket are safe: `splitTop` counts `[`/`]` with
    --     `(`/`)`, so `c[a, b + c*d : e)` reaches `atom` whole rather than being cut at its `+`.
    if ctx.isSome && s.startsWith "c[" && (s.endsWith ")" || s.endsWith "]") then
      let inner := drpR (drp s 2) 1
      if s.endsWith "]" then
        let e ← addLevel inner.trimAscii.copy
        return .recBand e (.add e (.lit 1)) (.lit 1)
      else
        match splitTopCommas inner with
        | [a, b] =>
            match splitTop b [":"] with
            | some (hi, _, st) =>
                return .recBand (← addLevel a.trimAscii.copy) (← addLevel hi.trimAscii.copy)
                  (← addLevel st.trimAscii.copy)
            | none =>
                return .recBand (← addLevel a.trimAscii.copy) (← addLevel b.trimAscii.copy) (.lit 1)
        | _ => throw s!"a record band needs `lo, hi` between its brackets                         (`GRAMMAR.md` §6: `c[lo,hi)`, `c[lo,hi : s)`, `c[e]`): {s}"
    if s.endsWith "]" then
      match s.splitOn "[" with
      | [nm, rest] => return .idx nm.trimAscii.copy (← addLevel ((drpR rest 1)))
      | _ => throw s!"malformed array index: {s}"
    if s.all Char.isDigit then
      return .lit s.toNat!
    if s.all (fun c => c.isAlphanum || c == '_') then return .var s
    throw s!"unparseable index expression: {s}"

/-- The arithmetic of the program dialect: wire indices, widths, arguments and slots. `run' []`
discards the recorded refusals. This is sound because nothing is recorded at `ctx = none`, where a
call throws. -/
def parseExpr (s : String) : Except String GExpr := (parseExprIn none s).run' []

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
partial def parseSProp (ctx : DefCtx) (s : String) : ExpM SProp :=
  topLevel s.trimAscii.copy
where
  /-- Quantifiers sit at level 15 — their body extends maximally right — so they are recognised
      before any connective is split off. -/
  topLevel (s : String) : ExpM SProp := do
    let s := s.trimAscii.copy
    if s.startsWith "∀" || s.startsWith "∃" then quant s else iffLevel s
  quant (s : String) : ExpM SProp := do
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
            let bnd ← parseExprIn (some ctx) b.trimAscii.copy
            let inner ← topLevel body
            return if isAll then .allLt v bnd inner else .exLt v bnd inner
  iffLevel (s : String) : ExpM SProp := do
    match splitFirstTop s ["↔", "<->"] with
    | some (l, _, r) =>
        if (splitFirstTop r ["↔", "<->"]).isSome then
          throw s!"`↔` is NON-associative — parenthesise: {s}"
        return .iff (← impLevel l.trimAscii.copy) (← impLevel r.trimAscii.copy)
    | none => impLevel s
  impLevel (s : String) : ExpM SProp := do
    match splitFirstTop s ["→", "->"] with
    | some (l, _, r) => return .imp (← orLevel l.trimAscii.copy) (← impLevel r.trimAscii.copy)
    | none => orLevel s
  orLevel (s : String) : ExpM SProp := do
    match splitFirstTop s ["∨", " or "] with
    | some (l, _, r) => return .or (← andLevel l.trimAscii.copy) (← orLevel r.trimAscii.copy)
    | none => andLevel s
  andLevel (s : String) : ExpM SProp := do
    match splitFirstTop s ["∧", " and "] with
    | some (l, _, r) => return .and (← notLevel l.trimAscii.copy) (← andLevel r.trimAscii.copy)
    | none => notLevel s
  notLevel (s : String) : ExpM SProp := do
    let s := s.trimAscii.copy
    if s.startsWith "¬" then return .not (← notLevel (drp s 1))
    if s.startsWith "not " then return .not (← notLevel (drp s 4))
    atom s
  atom (s : String) : ExpM SProp := do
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
        return .cmp op (← parseExprIn (some ctx) l.trimAscii.copy)
          (← parseExprIn (some ctx) r.trimAscii.copy)
    | none =>
        -- A parenthesised sub-proposition.  The bracket test is only reached when there is no
        -- top-level comparison, so `(a) < (b)` cannot be mis-stripped into `a) < (b`.
        if s.startsWith "(" && s.endsWith ")" then return ← topLevel (drpR (drp s 1) 1)
        -- A `define` call in proposition position — `GRAMMAR.md` §5's
        --   `Order(a, r, N)`, expanded here (§1c).  It is reached only when there is no
        --   top-level comparison, so `f(x) = 1` still parses as the comparison it is, with the
        --   call expanded inside its left operand by `parseExprIn`.
        if let some (nm, argsS) := asCall s then
          let args ← argsS.mapM (fun a => parseExprIn (some ctx) a.trimAscii.copy)
          return ← expandCallP ctx nm args
        throw s!"unparseable proposition: {s}             (expected a comparison, a connective, `true`/`false`, or `∀ v < e . P`)"

/-- The reserved record base.  A slot index is written 0-based and private — `c[0]`, `c[i]` —
    and resolves to `recBaseVar + k`, where `recBaseVar` is substituted with the PROGRAM's declared
    qubit width once the whole file is parsed (`program[q: …]` comes last, so it is not known while
    a gadget body is being read).  Same device as `GateLang.idxVar` for map bodies.

    Why a base at all, when the author never writes one: the record lives on a wire
    (`Com` has no classical store), so slot `0` must not be qubit `0`.  Resolving the base here is
    what lets the surface say `c[0]` and the term still name a wire disjoint from the data. -/
def recBaseVar : String := "#rec"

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

/-- `(predicate, negated?)`. -/
partial def parsePred (s : String) : Except String (GPred × Bool) := do
  -- The surface syntax is Unicode (`GRAMMAR.md`), and the arms below test the ASCII form (`!= 0`).
  let s := ((s.trimAscii.copy.replace "≠" "!=").replace "≤" "<=").replace "≥" ">="
  if s.startsWith "not " then
    let (p, n) ← parsePred (drp s 4)
    return (p, !n)
  -- `(e >> k) % 2 = 1` is the bit test. `>>` is a right shift and `% 2` takes the low bit, so
  -- `(5 >> 2) % 2 = 1` tests the bit worth 4 in `0b101`. It is parsed as `.testBit`, which has the
  -- same meaning (`Nat.testBit_eq_decide_div_mod_eq`).
  if s.endsWith "% 2 = 1" then
    match (drpR s 7).trimAscii.copy with
    | body =>
      let inner := if body.startsWith "(" && body.endsWith ")" then drpR (drp body 1) 1 else body
      match inner.splitOn ">>" with
      | [e, k] => return (.testBit (← parseExpr e.trimAscii.copy) (← parseExpr k.trimAscii.copy),
        false)
      | _ => throw s!"a bit test is `(e >> k) % 2 = 1`; got `{s}`"
  if s.endsWith "% 2 = 0" then
    match (drpR s 7).trimAscii.copy with
    | body =>
      let inner := if body.startsWith "(" && body.endsWith ")" then drpR (drp body 1) 1 else body
      match inner.splitOn ">>" with
      | [e, k] => return (.testBit (← parseExpr e.trimAscii.copy) (← parseExpr k.trimAscii.copy),
        true)
      | _ => throw s!"a bit test is `(e >> k) % 2 = 0`; got `{s}`"
  if s.endsWith "!= 0" then return (.nonzero (← parseExpr ((drpR s 4))), false)
  if s.endsWith "= 0"  then return (.isZero  (← parseExpr ((drpR s 3))), false)
  if s.startsWith "bit " then
    throw s!"`bit k of e` is gone — it did not say which end `k` counts from.  Write the              arithmetic: `(e >> k) % 2 = 1`, where `>>` is a RIGHT shift, so `k = 0` is the              least significant bit."
  throw s!"unparseable predicate: {s}             (expected `(e >> k) % 2 = 1`, `e = 0`, `e != 0`, or `not p`)"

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
