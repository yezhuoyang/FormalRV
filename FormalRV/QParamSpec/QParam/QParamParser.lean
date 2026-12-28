import FormalRV.QParamSpec.QParam.QParamAst

/-!
# Parser for the spec language

This module is layer 3 of the spec language: it parses the concrete syntax of `GRAMMAR.md` into the
types of `QParamExpr` and `QParamAst`. It parses expressions by precedence, loosest first
(`parseExpr`), propositions (`parseProp`), refusing banned tokens (`checkBanned`), then bands,
writers and kets (`parseBand`, `parseWriter`, `parseKet`), the surface lines (`parseResource`,
`parseAssertion`, `parseOutcomes`), multi-line logical lines, declarations, spec blocks and
recursive `define` pairs, and whole files.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.QParamSpec.Parser

open FormalRV.QParamSpec.QParamSpec

/-! ## §0 Splitting, depth-aware

Depth counts `(`, `[`, `{`.  A ket's `⟩` is not a bracket — `|e⟩_q[a,b)` closes with `)` from the
band, and the `|` … `⟩` pair is handled by the atom reader, not by depth. -/

private def isOpen (c : Char) : Bool := c == '(' || c == '[' || c == '{'
private def isClose (c : Char) : Bool := c == ')' || c == ']' || c == '}'

/-- Does `s` contain `tok` at depth 0, and where? Returns every such index.

**A ket is a depth region.**  `|acc + lookup4Val(…)⟩_q[…]` and `|cst*x%2^bits⟩_q[…]` carry `+`
and `*` inside the ket, and `|` … `⟩` are not brackets — so without this the ket-level splitters
tear the ket in half and the failure surfaces as the misleading *"writer without `⟩`"*.  `|` opens
and `⟩` closes; neither appears anywhere else in the grammar (`∨` is the disjunction). -/
private def topOccurrences (s : String) (tok : String) : List Nat := Id.run do
  let cs := s.toList
  let tl := tok.toList
  let n := tl.length
  let mut depth : Nat := 0
  let mut ket : Nat := 0
  let mut out : List Nat := []
  let mut i : Nat := 0
  for c in cs do
    if c == '|' then ket := ket + 1
    else if c == '⟩' then ket := ket - 1
    else if isOpen c then depth := depth + 1
    else if isClose c then depth := depth - 1
    else if depth == 0 && ket == 0 then
      if (cs.drop i).take n == tl then out := out ++ [i]
    i := i + 1
  return out

/-- Every top-level `(index, token)` hit, with shorter tokens shadowed by longer ones.

**This shadowing is not an optimisation, it is the `//` bug.**  `topOccurrences "a // b" "/"`
returns both slashes, so a naive "last occurrence wins" split of `(n * (n - 1)) // 2` picks the
second `/`, leaving `(n * (n-1)) /` on the left — which then fails as an empty right operand.
`//` and `/` are different operators in §1 (floor vs exact), so mis-splitting them is not a parse
error, it is a silent change of meaning wherever both would parse.  An occurrence is dropped here
if any longer token in the same list covers its position. -/
private def topHits (s : String) (toks : List String) : List (Nat × String) := Id.run do
  let mut raw : List (Nat × String) := []
  for t in toks do
    for i in topOccurrences s t do
      raw := raw ++ [(i, t)]
  -- drop `(i, t)` when some longer `t'` occupies a span covering `i`
  return raw.filter (fun (i, t) =>
    !raw.any (fun (j, u) =>
      u.length > t.length && j ≤ i && i < j + u.length))

/-- Split at the last top-level occurrence — the shape a left-associative operator needs. -/
private def splitLast (s : String) (toks : List String) : Option (String × String × String) :=
  Id.run do
  let mut best : Option (Nat × String) := none
  for (i, t) in topHits s toks do
    match best with
    | none => best := some (i, t)
    | some (j, _) => if i > j then best := some (i, t)
  match best with
  | none => return none
  | some (i, t) =>
      let l := String.ofList (s.toList.take i)
      let r := String.ofList (s.toList.drop (i + t.length))
      return some (l, t, r)

/-- Split at the first top-level occurrence — the shape a right-associative operator needs. -/
private def splitFirst (s : String) (toks : List String) : Option (String × String × String) :=
  Id.run do
  let mut best : Option (Nat × String) := none
  for (i, t) in topHits s toks do
    match best with
    | none => best := some (i, t)
    | some (j, _) => if i < j then best := some (i, t)
  match best with
  | none => return none
  | some (i, t) =>
      let l := String.ofList (s.toList.take i)
      let r := String.ofList (s.toList.drop (i + t.length))
      return some (l, t, r)

private def splitTopCommas (s : String) : List String := Id.run do
  let mut depth : Nat := 0
  let mut cur : List Char := []
  let mut out : List String := []
  for c in s.toList do
    if isOpen c then depth := depth + 1; cur := cur ++ [c]
    else if isClose c then depth := depth - 1; cur := cur ++ [c]
    else if c == ',' && depth == 0 then out := out ++ [String.ofList cur]; cur := []
    else cur := cur ++ [c]
  out := out ++ [String.ofList cur]
  return (out.map (·.trimAscii.copy)).filter (· ≠ "")

/-- Is the whole string wrapped in one matching bracket pair? -/
private def fullyBracketed (s : String) (o c : Char) : Bool := Id.run do
  let cs := s.toList
  if cs.isEmpty then return false
  if cs.head! != o then return false
  let mut depth : Nat := 0
  let mut i : Nat := 0
  for ch in cs do
    if isOpen ch then depth := depth + 1
    else if isClose ch then
      depth := depth - 1
      if depth == 0 then return (i == cs.length - 1 && ch == c)
    i := i + 1
  return false

/-- **Non-ASCII letters are identifiers.**  `Char.isAlpha` is ASCII-only, so `α` — the amplitude
family five `QParamSpec` files declare with `amps α` — failed `isIdent` and every `α(y)` was an
unparseable atom.  §4 admits it as an ordinary declared name, so the class is widened rather than
special-cased.

**But a non-ASCII operator character must never be swallowed into a name.**

`isIdent` admits `c.val > 127` so that `α` can be a variable.  That admission is also how
`posStride·W` — a multiplication written with U+00B7 — passed as a single identifier: the parser
built `SExpr.var "posStride·W"`, `Ctx.lookupVar` returns `0` for an unknown name without failing,
and `FormalRV/Examples/Lookup/LookupLegacy.prog`'s clause `posBase + posStride·W ≤ ctrl` silently
became `posBase + 0 ≤ ctrl` — a strictly weaker precondition, with a green build and no error
anywhere.

The fix makes it loud, it does not add syntax.  These characters are rejected from identifiers,
so a spec line using one where the grammar spells `*` now fails to parse instead of quietly reading
a zero.  `GRAMMAR.md` §1 spells multiplication `*`, and the shipped file was corrected to match
— exactly as `MeasAdderLegacy.prog` and `ShorLegacy.prog` already were. -/
private def opOnlyChars : List Char :=
  ['·', '×', '⊗', '≤', '≥', '≠', '∧', '∨', '¬', '→', '↔', '∀', '∃',
   '⌊', '⌋', '⟨', '⟩', '∑', '∏', '√', '⊕', '∈', '≡', '≈', '∘']

def isIdent (s : String) : Bool :=
  !s.isEmpty
    && s.all (fun c =>
        (c.isAlphanum || c == '_' || c == '\'' || c.val > 127) && !(opOnlyChars.contains c))
    && (s.toList.head?).any (fun c =>
        (c.isAlpha || c == '_' || c.val > 127) && !(opOnlyChars.contains c))

/-- The amplitude families in scope, from the file's `amps` declaration.

Threaded, not guessed.  `α(e)` and `f(e)` are the same surface form, and only the `amps` header
distinguishes an amplitude application from a `define` call.  Reading it off the declaration is
what keeps `SExpr.amp` and `SExpr.app` from being decided by a heuristic about the shape of the
name — the two evaluate against different context fields (`Ctx.amps` vs `DefEnv`), so guessing
wrong is a silent change of meaning, not a parse error. -/
structure PCtx where
  amps : List String := []
  /-- The proposition-valued `define`s in scope, for parser-side expansion.
      They cannot be an interpreter arm: recursing into a looked-up body makes `SProp'.holds`
      well-founded rather than structural, and a well-founded `holds` does not reduce, so
      `obtain ⟨…⟩ := hw` fails on every parsed precondition.  §5 already expands numeric
      `define`s in the parser; this is the same rule applied to the propositional ones. -/
  pdefs : List (String × (List String × SProp')) := []
  deriving Inhabited

/-- `name(a₁, …, aₖ)` with the `(` matched by the final `)`. -/
private def asCall (s : String) : Option (String × List String) := Id.run do
  let s := s.trimAscii.copy
  match s.toList.findIdx? (· == '(') with
  | none => return none
  | some i =>
      let nm := (String.ofList (s.toList.take i)).trimAscii.copy
      if !isIdent nm then return none
      let rest := String.ofList (s.toList.drop i)
      if !fullyBracketed rest '(' ')' then return none
      let inner := String.ofList (rest.toList.drop 1 |>.dropLast)
      return some (nm, if inner.trimAscii.copy.isEmpty then [] else splitTopCommas inner)

/-- `f(a₁,…,aₙ)(x)` — a function-valued `define`, applied (§5).

A dedicated reader, not a `splitLast s [")("]`.  The token `)(` begins at a bracket character,
and `topOccurrences` consumes brackets in its depth arm before it ever tests for a token — so a
depth-aware split can never see it.  This finds the first `(`, walks to its match, and requires the
very next character to open the second list and the string to end at its close. -/
private def asCallFun (s : String) : Option (String × List String × String) := Id.run do
  let s := s.trimAscii.copy
  let cs := s.toList
  match cs.findIdx? (· == '(') with
  | none => return none
  | some i =>
      let nm := (String.ofList (cs.take i)).trimAscii.copy
      if !isIdent nm then return none
      -- walk to the `)` matching the `(` at `i`
      let mut depth : Nat := 0
      let mut j : Nat := i
      let mut close : Option Nat := none
      for c in cs.drop i do
        if c == '(' then depth := depth + 1
        else if c == ')' then
          depth := depth - 1
          if depth == 0 then close := some j; break
        j := j + 1
      match close with
      | none => return none
      | some k =>
          let rest := cs.drop (k + 1)
          if !(rest.head? == some '(' && rest.getLast? == some ')') then return none
          let args := String.ofList (cs.drop (i + 1) |>.take (k - i - 1))
          let x := String.ofList (rest.drop 1 |>.dropLast)
          return some (nm, (if args.trimAscii.copy.isEmpty then [] else splitTopCommas args), x)

/-- `name[i]` — an array-valued parameter. -/
private def asIndex (s : String) : Option (String × String) := Id.run do
  let s := s.trimAscii.copy
  match s.toList.findIdx? (· == '[') with
  | none => return none
  | some i =>
      let nm := (String.ofList (s.toList.take i)).trimAscii.copy
      if !isIdent nm then return none
      let rest := String.ofList (s.toList.drop i)
      if !fullyBracketed rest '[' ']' then return none
      return some (nm, (String.ofList (rest.toList.drop 1 |>.dropLast)))

/-! ## §1 The expression parser — levels 15 down to 1 -/

/-- Order matters in every list below: the longer token first, or `//` is shredded by `/`. -/
private def mulToks : List String := ["*", "//", "/", "%"]
private def addToks : List String := ["+", "-"]

mutual

/-- Level 15 → 1.  The entry point. -/
partial def parseExpr (pc : PCtx) (s : String) : Except String SExpr := do
  let s := s.trimAscii.copy
  if s.isEmpty then throw "empty expression"
  -- level 15: binders and `if`, bodies extend maximally right
  if s.startsWith "Σ" then
    let body := String.ofList (s.toList.drop "Σ".length)
    let (v, bd, rest) ← parseBinderHead pc body
    return .sum v bd (← parseExpr pc rest)
  if s.startsWith "Π" then
    let body := String.ofList (s.toList.drop "Π".length)
    let (v, bd, rest) ← parseBinderHead pc body
    return .prod v bd (← parseExpr pc rest)
  if s.startsWith "if " then
    match splitFirst s [" then "] with
    | none => throw s!"`if` without `then`: {s}"
    | some (cnd, _, rest0) =>
      match splitFirst rest0 [" else "] with
      | none => throw s!"`if … then` without `else`: {s}"
      | some (a, _, b) =>
        let cndS := String.ofList (cnd.toList.drop 3)
        match ← parseCmpOnly pc cndS with
        | (op, l, r) => return .iteCmp op l r (← parseExpr pc a) (← parseExpr pc b)
  -- level 7: ⊕ (left)
  match splitLast s ["⊕"] with
  | some (l, _, r) => return .xor (← parseExpr pc l) (← parseExpr pc r)
  | none => pure ()
  -- level 6: >> (left)
  match splitLast s [">>"] with
  | some (l, _, r) => return .shr (← parseExpr pc l) (← parseExpr pc r)
  | none => pure ()
  -- level 5: + - (left).  a leading `-` is unary (level 3), not a split point.
  match splitLast s addToks with
  | some (l, t, r) =>
      if l.trimAscii.copy.isEmpty then
        if t == "-" then return .neg (← parseExpr pc r) else throw s!"leading `+`: {s}"
      else if t == "+" then return .add (← parseExpr pc l) (← parseExpr pc r)
      else return .sub (← parseExpr pc l) (← parseExpr pc r)
  | none => pure ()
  -- level 4: * / // % (left)
  match splitLast s mulToks with
  | some (l, t, r) =>
      let a ← parseExpr pc l; let b ← parseExpr pc r
      if t == "*" then return .mul a b
      else if t == "//" then return .fdiv a b
      else if t == "/" then return .div a b
      else return .mod a b
  | none => pure ()
  -- level 3: unary -
  if s.startsWith "-" then return .neg (← parseExpr pc (String.ofList (s.toList.drop 1)))
  -- level 2: ^ (right)
  match splitFirst s ["^"] with
  | some (l, _, r) => return .pow (← parseExpr pc l) (← parseExpr pc r)
  | none => pure ()
  -- level 1: atoms
  parseAtom pc s

/-- `v < e . rest` — the binder head shared by `Σ`, `Π`, `∀`, `∃`. -/
partial def parseBinderHead (pc : PCtx) (s : String) : Except String (String × SExpr × String) := do
  match splitFirst s ["<"] with
  | none => throw s!"binder without `<`: {s}"
  | some (v, _, rest) =>
    match splitFirst rest ["."] with
    | none => throw s!"binder without `.`: {s}"
    | some (bd, _, body) => return (v.trimAscii.copy, ← parseExpr pc bd, body)

/-- A bare comparison, for an `if` condition. -/
partial def parseCmpOnly (pc : PCtx) (s : String) : Except String (CmpOp × SExpr × SExpr) := do
  let table : List (String × CmpOp) :=
    [("≠", .ne), ("≤", .le), ("≥", .ge), ("=", .eq), ("<", .lt), (">", .gt)]
  match splitFirst s (table.map (·.1)) with
  | none => throw s!"`if` condition is not a comparison: {s}"
  | some (l, t, r) =>
    match table.find? (·.1 == t) with
    | none => throw s!"unknown comparison {t}"
    | some (_, op) => return (op, ← parseExpr pc l, ← parseExpr pc r)

partial def parseAtom (pc : PCtx) (s : String) : Except String SExpr := do
  let s := s.trimAscii.copy
  if fullyBracketed s '(' ')' then
    return ← parseExpr pc (String.ofList (s.toList.drop 1 |>.dropLast))
  if s == "pi" then return .pi
  if s == "ι" then return .iota
  match s.toNat? with
  | some n => return .lit n
  | none => pure ()
  -- the real and integer leaves, and `ω`
  match asCall s with
  | some (f, args) =>
      let ps ← args.mapM (parseExpr pc)
      match f, ps with
      | "sqrt",  [a]    => return .sqrt a
      | "log2",  [a]    => return .log2 a
      | "exp",   [a]    => return .exp a
      | "sin",   [a]    => return .sin a
      | "cos",   [a]    => return .cos a
      | "isqrt", [a]    => return .isqrt a
      | "ilog2", [a]    => return .ilog2 a
      | "floor", [a]    => return .floorE a
      | "max",   [a, b] => return .max a b
      | "min",   [a, b] => return .min a b
      | "ω",     [a, b] => return .omega a b
      -- a declared amplitude family, not a `define` call — see `PCtx`
      | _, [a]          => if pc.amps.contains f then return .amp f a
                           else return .app f ps
      | _, _            => return .app f ps
  | none => pure ()
  -- `sqrt e` / `ilog2 e` also appear without parentheses (§1 writes them as leaves)
  for (kw, mk) in [("sqrt ", SExpr.sqrt), ("log2 ", SExpr.log2), ("exp ", SExpr.exp),
                   ("sin ", SExpr.sin), ("cos ", SExpr.cos), ("isqrt ", SExpr.isqrt),
                   ("ilog2 ", SExpr.ilog2), ("floor ", SExpr.floorE)] do
    if s.startsWith kw then
      return mk (← parseExpr pc (String.ofList (s.toList.drop kw.length)))
  -- `f(a₁,…,aₙ)(x)` — a function-valued `define`, applied (§5; `grvMark(s, α)(x)`).
  match asCallFun s with
  | some (f, args, x) =>
      return .appFun f (← args.mapM (parseExpr pc)) (← parseExpr pc x)
  | none => pure ()
  -- a band read as a value — `c[lo, hi)` / `c[lo, hi : st)` / `c[e]` (§6, LSB-first).
  -- Must precede `asIndex`: `c[k]` is otherwise read as an array parameter named `c`, which
  -- evaluates against `Ctx.arrs` instead of the register and silently yields 0.
  if s.startsWith "q[" || s.startsWith "c[" then
    let sp := if s.startsWith "q[" then Space.q else Space.c
    let rest := String.ofList (s.toList.drop 2)
    let closing := rest.toList.getLast?
    let inner := String.ofList (rest.toList.dropLast)
    if closing == some ']' then
      let e ← parseExpr pc inner
      return .bandRead sp e (.add e (.lit 1)) (.lit 1)
    if closing == some ')' then
      match splitTopCommas inner with
      | [a, b] =>
          match splitLast b [":"] with
          | some (hi, _, st) =>
              return .bandRead sp (← parseExpr pc a) (← parseExpr pc hi) (← parseExpr pc st)
          | none => return .bandRead sp (← parseExpr pc a) (← parseExpr pc b) (.lit 1)
      | _ => throw s!"band interval needs `lo, hi`: {inner}"
  match asIndex s with
  | some (nm, i) => return .idx nm (← parseExpr pc i)
  | none => pure ()
  if isIdent s then return .var s
  throw s!"cannot parse atom: {s}"

end

/-! ## §2 The logic parser — levels 14 down to 9 -/

mutual

partial def parseProp (pc : PCtx) (s : String) : Except String SProp' := do
  let s := s.trimAscii.copy
  if s.isEmpty then throw "empty proposition"
  -- level 15: the two bounded quantifiers and `∀α`
  if s.startsWith "∀" then
    let body := (String.ofList (s.toList.drop "∀".length)).trimAscii.copy
    -- `∀α . P` — an amplitude binder, no bound
    match splitFirst body ["."] with
    | some (v, _, rest) =>
        if (topOccurrences v "<").isEmpty then
          return .allAmp v.trimAscii.copy (← parseProp pc rest)
        else
          let (nm, bd, rest') ← parseBinderHead pc body
          return .allLt nm bd (← parseProp pc rest')
    | none => throw s!"`∀` without `.`: {s}"
  if s.startsWith "∃" then
    let (nm, bd, rest) ← parseBinderHead pc (String.ofList (s.toList.drop "∃".length))
    return .exLt nm bd (← parseProp pc rest)
  -- level 14: ↔ (non-assoc)
  match splitFirst s ["↔"] with
  | some (l, _, r) => return .iff (← parseProp pc l) (← parseProp pc r)
  | none => pure ()
  -- level 13: → (right)
  match splitFirst s ["→"] with
  | some (l, _, r) => return .imp (← parseProp pc l) (← parseProp pc r)
  | none => pure ()
  -- level 12: ∨ (right — §3)
  match splitFirst s ["∨"] with
  | some (l, _, r) => return .or (← parseProp pc l) (← parseProp pc r)
  | none => pure ()
  -- level 11: ∧ (right — §3, and this is load-bearing for `obtain ⟨h₁,…,h₅⟩`)
  match splitFirst s ["∧"] with
  | some (l, _, r) => return .and (← parseProp pc l) (← parseProp pc r)
  | none => pure ()
  -- level 10: ¬
  if s.startsWith "¬" then return .not (← parseProp pc (String.ofList (s.toList.drop "¬".length)))
  if fullyBracketed s '(' ')' then
    return ← parseProp pc (String.ofList (s.toList.drop 1 |>.dropLast))
  -- a bare call in proposition position is a proposition-valued `define` (§5), and it is
  -- Expanded here rather than deferred to the interpreter — see `PCtx.pdefs`.
  -- Tried before the comparisons: a call is not a comparison, so reaching `parseCmpOnly`
  -- first reports the misleading "not a comparison" rather than the real shape.
  match asCall s with
  | some (f, rawArgs) =>
      match pc.pdefs.find? (fun q => q.1 == f) with
      | some (_, (ps, body)) =>
          if ps.length != rawArgs.length then
            throw s!"`{f}` takes {ps.length} arguments but is applied to {rawArgs.length}"
          let args ← rawArgs.mapM (parseExpr pc)
          -- substitute parameters simultaneously-in-effect by folding, innermost-first
          return (ps.zip args).foldl (fun acc pa => acc.subst 200 pa.1 pa.2) body
      | none =>
          throw s!"`{f}` is applied as a proposition but no proposition-valued `define {f}`                    is in scope (numeric `define`s cannot be used as propositions)"
  | none => pure ()
  -- level 9: the comparisons, non-associative
  let (op, l, r) ← parseCmpOnly pc s
  return .cmp op l r

end

/-! ## §3 Anti-vacuity — the parser must refuse what the grammar bans

A parser that silently accepts a banned spelling is worse than one that cannot read it: the
file then means something the author did not write.  These are the banned spellings this layer
can see. -/

/-- `GRAMMAR.md` bans the ASCII spellings outright. -/
def bannedTokens : List (String × String) :=
  [ ("<=", "ASCII <= (use ≤)"), (">=", "ASCII >= (use ≥)"), ("!=", "ASCII != (use ≠)")
  , ("->", "ASCII -> (use ↦ in measure, → in logic)"),
    ("•", "`•` is deleted — scalar-times-ket is `*`") ]

def checkBanned (s : String) : Except String Unit := do
  for (t, why) in bannedTokens do
    if !(topOccurrences s t).isEmpty then throw s!"banned token `{t}`: {why}"
  return ()


/-! ## §4 Kets, bands and writers — `GRAMMAR.md` §6

A band closes with `)` when it is an interval (`q[0, n)`) and with `]` when it is a single wire
(`q[ctl]`).  That asymmetry is the grammar's half-open-interval notation, not a typo, so the reader
below dispatches on the closing bracket. -/

/-- `_q[…)` / `_q[…]` / `_c[…]` → a `Band`. -/
def parseBand (pc : PCtx) (s : String) : Except String Band := do
  let s := s.trimAscii.copy
  let s := if s.startsWith "_" then (String.ofList (s.toList.drop 1)) else s
  let (sp, rest) ←
    if s.startsWith "q[" then pure (Space.q, (String.ofList (s.toList.drop 2)))
    else if s.startsWith "c[" then pure (Space.c, (String.ofList (s.toList.drop 2)))
    else throw s!"band must start `q[` or `c[`: {s}"
  let closing := rest.toList.getLast?
  let inner := String.ofList (rest.toList.dropLast)
  match closing with
  | some ']' =>
      if inner.trimAscii.copy.startsWith "map " then
        let body := String.ofList (inner.trimAscii.copy.toList.drop 4)
        let (index, count, position) ← parseBinderHead pc body
        if !isIdent index then throw s!"invalid mapped-band index: {index}"
        return .mapped sp index count (← parseExpr pc position)
      return .one sp (← parseExpr pc inner)
  | some ')' =>
      -- `lo, hi` or `lo, hi : s`
      match splitTopCommas inner with
      | [a, b] =>
          match splitLast b [":"] with
          | some (hi, _, st) => return .strided sp (← parseExpr pc a) (← parseExpr pc hi)
                                                   (← parseExpr pc st)
          | none => return .range sp (← parseExpr pc a) (← parseExpr pc b)
      | _ => throw s!"band interval needs `lo, hi`: {inner}"
  | _ => throw s!"unterminated band: {s}"

/-- `|e⟩_band`, `|0⟩_band`, `|1⟩_band`, `|+⟩_band`, `|−⟩_band` — one writer atom. -/
def parseWriterAtom (pc : PCtx) (s : String) : Except String Writer := do
  let s := s.trimAscii.copy
  if !s.startsWith "|" then throw s!"writer must start `|`: {s}"
  let body := String.ofList (s.toList.drop 1)
  -- a plain scan, not `splitFirst`: `topOccurrences` now treats `⟩` as a depth closer, so it
  -- would never report the very token this reader is looking for.  A ket's content cannot itself
  -- contain a ket (§6), so the first `⟩` is the right one.
  match body.splitOn "⟩" with
  | [] => throw s!"writer without `⟩`: {s}"
  | [_] => throw s!"writer without `⟩`: {s}"
  | content :: rest =>
      let bandS := "⟩".intercalate rest
      let _ := bandS
      let b ← parseBand pc bandS
      -- **A ket over a classical band is banned — §6:245 and §7:281.**  `GRAMMAR.md`:
      --   *"Kets range over qubit bands only.  `|ψ⟩_c[…]` is illegal — it treats classical bits
      --   as qubits."*  23 sites once did this and were repaired; the ban was never enforced, and
      --   `Gidney2025`'s `ventCorrectAt` was still built on it with a green build, because
      --   `Parser.lean` skipped `assumes` entirely and this reader accepted it.
      --   ⇒ the check belongs here, at the one place every writer is built, so it covers
      --   `assumes`, `ensures` and any future writer position at once.
      match b with
      | .range .c _ _ | .strided .c _ _ _ | .one .c _ | .mapped .c _ _ _ =>
          throw s!"ket over a CLASSICAL band is illegal (§6/§7 — kets range over qubit bands \
only): {s}.  A record is not a quantum state.  A record ALREADY WRITTEN belongs in `requires` as \
a value (`c[lo, hi) = e`); a MEASUREMENT OUTCOME belongs on `outcomes` (`Pr[ c[lo, hi) = e ] = 1`); \
and `|0⟩_c[…]` in `assumes` is redundant — records are 0 by convention at entry."
      | _ => pure ()
      let c := content.trimAscii.copy
      -- `|+⟩`/`|−⟩` are primitive writers (§6), not sugar for a `ket`.
      if c == "+" then return .ketPlus b
      if c == "−" || c == "-" then return .ketMinus b
      if c == "0" then return .ketConst false b
      if c == "1" then return .ketConst true b
      return .ketE (← parseExpr pc c) b

/-- A `⊗` chain — level 8, left-associative, and legal between writers only (§6). -/
partial def parseWriter (pc : PCtx) (s : String) : Except String Writer := do
  let s := s.trimAscii.copy
  if fullyBracketed s '(' ')' then
    return ← parseWriter pc (String.ofList (s.toList.drop 1 |>.dropLast))
  match splitLast s ["⊗"] with
  | some (l, _, r) => return .tensor (← parseWriter pc l) (← parseWriter pc r)
  | none => parseWriterAtom pc s

/-- `ket ::= writer | e * ket | Σ v < e . ket | ⊗ v < e . ket | ket + ket | α(e)` -/
partial def parseKet (pc : PCtx) (s : String) : Except String Ket := do
  let s := s.trimAscii.copy
  if s.isEmpty then throw "empty ket"
  if s.startsWith "Σ" then
    let (v, bd, rest) ← parseBinderHead pc (String.ofList (s.toList.drop "Σ".length))
    return .sum v bd (← parseKet pc rest)
  -- `⊗ v < e . ket` — the indexed tensor.  Checked before the writer parser, which is what
  -- splits a binary `A ⊗ B`.  The two are unambiguous by position: a binary tensor never starts
  -- with `⊗`, and a binder always does, so no existing `⊗` changes meaning.
  if s.startsWith "⊗" then
    let (v, bd, rest) ← parseBinderHead pc (String.ofList (s.toList.drop "⊗".length))
    return .tensorIx v bd (← parseKet pc rest)
  if fullyBracketed s '(' ')' then
    return ← parseKet pc (String.ofList (s.toList.drop 1 |>.dropLast))
  -- `ket + ket` (left).  a `+` inside a band or a scalar is bracketed, so top-level only.
  match splitLast s ["+"] with
  | some (l, _, r) => return .add (← parseKet pc l) (← parseKet pc r)
  | none => pure ()
  -- `e * ket` — the scalar is on the left (§3: `•` is deleted, scalar-times-ket is `*`)
  match splitFirst s ["*"] with
  | some (l, _, r) => return .smul (← parseExpr pc l) (← parseKet pc r)
  | none => pure ()
  return .w (← parseWriter pc s)

/-! ## §5 The five surface lines — `GRAMMAR.md` §7 -/

def resKeyOf : String → Except String ResKey
  | "toffoli"   => .ok .toffoli
  | "t"         => .ok .t
  | "clifford"  => .ok .clifford
  | "rot"       => .ok .rot
  | "meas"      => .ok .meas
  | "depth"     => .ok .depth
  | "toffdepth" => .ok .toffdepth
  | "width"     => .ok .width
  | "ops"       => .ok .ops
  | "qubits"    => .ok .qubits
  | k           => .error s!"unknown resource key `{k}` (§7 fixes the ten)"

/-- `resource { k: e, … }` -/
def parseResource (pc : PCtx) (s : String) : Except String Resource := do
  let s := s.trimAscii.copy
  let inner ←
    if fullyBracketed s '{' '}' then pure (String.ofList (s.toList.drop 1 |>.dropLast))
    else throw s!"resource must be braced: {s}"
  (splitTopCommas inner).mapM (fun kv =>
    match splitFirst kv [":"] with
    | none => throw s!"resource entry needs `key: expr`: {kv}"
    | some (k, _, v) => do
        let key ← resKeyOf k.trimAscii.copy
        return (key, ← parseExpr pc v))

/-- peel the classical conjuncts off the right of an assertion body.

`{{ |u⟩_q[…] ∧ c[cb, cb+W) = u }}` — the quantum half stays a ket, the record half is an equation.
A record must never be written `|v⟩_c[…]`; see `Assertion.creg`. -/
private partial def peelCreg (pc : PCtx) :
    String → List (Band × SExpr) → Except String (String × List (Band × SExpr)) :=
  fun t acc =>
    match splitLast t ["∧"] with
    | some (l, _, r) =>
        let r := r.trimAscii.copy
        if r.startsWith "c[" then
          match splitLast r ["="] with
          | some (bs, _, es) => do
              let b ← parseBand pc bs
              let e ← parseExpr pc es
              peelCreg pc l ((b, e) :: acc)
          | none => pure (t, acc)
        else pure (t, acc)
    | none => pure (t, acc)

/-- Shared source/PPM quantum suffix reader. It retains the expression and its original text,
and refuses duplicate, malformed or empty annotations before any assertion is interpreted. -/
def splitQuantumError (pc : PCtx) (s : String) :
    Except String (String × Option SExpr × Option String) := do
  if (s.splitOn "within ||.||").length == 1 then return (s, none, none)
  match s.splitOn "within ||.|| <=" with
  | [before, after] =>
      let text := after.trimAscii.toString
      if text.isEmpty then throw "empty quantum budget"
      let error ← parseExpr pc (text.replace "·" "*")
      return (before.trimAsciiEnd.toString, some error, some text)
  | _ => throw "expected one `within ||.|| <= E` suffix"

/-- `{{ ket }}` · `{{ ket ∧ c[lo, hi) = e ∧ … }}` -/
def parseAssertion (pc : PCtx) (s : String) : Except String Assertion := do
  -- The existing AST already carries `err`; retain the suffix on the source rail too.
  let (s, error, _) ← splitQuantumError pc s
  let s := s.trimAscii.copy
  if !(s.startsWith "{{" && s.endsWith "}}") then
    throw s!"assertion must be doubly braced (§6 `assert ::= .. ket ..`): {s}"
  let body := String.ofList (s.toList.drop 2 |>.dropLast |>.dropLast)
  let (ketStr, cs) ← peelCreg pc body []
  return { ket := ← parseKet pc ketStr, err := error, creg := cs }

/-- `outcomes none` · `outcomes Pr[ … ] ⋈ e` -/
partial def parseOutcomes (pc : PCtx) (s : String) : Except String Outcomes := do
  let s := s.trimAscii.copy
  if s == "none" then return .none
  -- a conjunction of probability claims (§7) — split before reading `Pr[`
  match splitFirst s ["∧"] with
  | some (l, _, r) => return .and (← parseOutcomes pc l) (← parseOutcomes pc r)
  | none => pure ()
  if !s.startsWith "Pr[" then throw s!"outcomes must be `none` or `Pr[ … ]`: {s}"
  -- The third instance of one root cause.  `]` is a depth closer, so `splitFirst rest ["]"]`
  -- can never see it — the same reason `⟩` and `)(` needed dedicated readers.  Walk to the
  -- bracket that matches the `Pr[`, counting `)` and `]` alike (a band closes with `)`).
  let rest := String.ofList (s.toList.drop 3)
  let ev := Id.run do
    let mut depth : Nat := 0
    let mut acc : List Char := []
    for c in rest.toList do
      if isOpen c then depth := depth + 1; acc := acc ++ [c]
      else if isClose c then
        if depth == 0 then break else depth := depth - 1; acc := acc ++ [c]
      else acc := acc ++ [c]
    return String.ofList acc
  let tail := String.ofList (rest.toList.drop (ev.toList.length + 1))
  match (some (ev, "]", tail) : Option (String × String × String)) with
  | none => throw s!"`Pr[` without `]`: {s}"
  | some (ev, _, tail) =>
      let table : List (String × CmpOp) :=
        [("≠", .ne), ("≤", .le), ("≥", .ge), ("=", .eq), ("<", .lt), (">", .gt)]
      match splitFirst tail (table.map (·.1)) with
      | none => throw s!"`Pr[ … ]` without a comparison: {s}"
      | some (_, t, bnd) =>
        match table.find? (·.1 == t) with
        | none => throw s!"unknown comparison {t}"
        | some (_, op) =>
          -- `Pr[ c[a,b) = e ]` (a band read-off) or `Pr[ P ]` (a parsed predicate)
          match splitFirst ev ["="] with
          | some (bandS, _, valS) =>
              if bandS.trimAscii.copy.startsWith "c[" then
                return .prCmp (← parseBand pc bandS) (← parseExpr pc valS) op (← parseExpr pc bnd)
              else
                return .prPred (← parseProp pc ev) op (← parseExpr pc bnd)
          | none => return .prPred (← parseProp pc ev) op (← parseExpr pc bnd)


/-! ## §6 Logical lines — the multi-line reader

**Every surface line in the corpus can continue onto the next physical line**, and the five
keywords are the only things that start a new one.  `Shor.prog:80-81` writes

```
    outcomes   Pr[ rFound(c[0, m), m, r, a, N) ]
                 ≥ (4 * exp(-2)) / (pi^2 * (ilog2 N)^4)
```

so a line-scoped reader sees `Pr[ … ]` with no comparison and reports a parse error for a file that
is perfectly well-formed.  Joining is therefore part of the grammar, not a convenience. -/

/-- Drop a `#` comment.  Only outside a string; the corpus has no string literals, so a plain
    scan is sound here and the assumption is recorded rather than hidden. -/
def stripComment (s : String) : String :=
  match s.splitOn "#" with
  | []      => s
  | h :: _  => h

def indentOf (s : String) : Nat := (s.toList.takeWhile (· == ' ')).length

/-- The keywords that begin a logical line inside a `spec` block. -/
def specKeywords : List String :=
  ["requires", "assumes", "ensures", "given", "outcomes", "resource"]

/-- Join continuation lines: a line starts a new logical line iff it opens with one of `heads`
    (at any indent) — everything else is glued to the previous one. -/
def logicalLines (heads : List String) (ls : List String) : List String := Id.run do
  let mut out : List String := []
  let mut cur : String := ""
  for raw in ls do
    let l := (stripComment raw).trimAsciiEnd.copy
    if l.trimAscii.copy.isEmpty then continue
    if heads.any (fun h => l.trimAscii.copy.startsWith h) then
      if !cur.trimAscii.copy.isEmpty then out := out ++ [cur]
      cur := l.trimAscii.copy
    else
      cur := cur ++ " " ++ l.trimAscii.copy
  if !cur.trimAscii.copy.isEmpty then out := out ++ [cur]
  return out

/-! ## §7 Declarations — `GRAMMAR.md` §4, §5 and §9.1 -/

/-- `params a, b, c` / `amps α` — a comma- or space-separated name list. -/
def parseNameList (s : String) : List String :=
  ((s.splitOn ",").flatMap (fun t => t.trimAscii.copy.splitOn " ")).map (·.trimAscii.copy)
    |>.filter (fun t => !t.isEmpty)

/-- `define f(a,…) = e` · `define f(a,…)(x) = e` · a recursive pair `f(0,…)` / `f(k+1,…)`.

A recursive `define` is two source lines for one function (`zeroBits(0,s)` and
`zeroBits(k+1,s)`), and the corpus has 26 of them.  They are returned separately here and folded
into a single `Defn` by `collectDefines`, because the base case must become the `iteCmp` guard of
the step case — a pair kept apart would evaluate to the step case at `0` and diverge. -/
structure RawDefine where
  name    : String
  args    : List String
  second  : List String
  body    : String
  deriving Inhabited

def parseDefineHead (s : String) : Except String (RawDefine) := do
  let s := s.trimAscii.copy
  if !s.startsWith "define" then throw s!"not a define: {s}"
  let rest := (String.ofList (s.toList.drop 6)).trimAscii.copy
  match splitFirst rest ["="] with
  | none => throw s!"define without `=`: {s}"
  | some (lhs, _, body) =>
      match asCallFun lhs with
      | some (nm, args, x) => return { name := nm, args := args, second := [x], body := body.trimAscii.copy }
      | none =>
        match asCall lhs with
        | some (nm, args) => return { name := nm, args := args, second := [], body := body.trimAscii.copy }
        | none => throw s!"define head is not a call: {lhs}"

/-! ## §8 Spec blocks — `GRAMMAR.md` §7 -/

/-- Read the `∀ v < e .` / `∀α .` prefix binders a spec block may open with, returning them and
    the remainder of the text. -/
partial def peelBinders (pc : PCtx) (s : String)
    : Except String (List (String × Option SExpr) × String) := do
  let s := s.trimAscii.copy
  if !s.startsWith "∀" then return ([], s)
  let body := (String.ofList (s.toList.drop "∀".length)).trimAscii.copy
  match splitFirst body ["."] with
  | none => throw s!"binder without `.`: {s}"
  | some (v, _, rest) =>
      if (topOccurrences v "<").isEmpty then
        -- `∀α .` — an amplitude binder
        let (bs, tail) ← peelBinders pc rest
        return ((v.trimAscii.copy, none) :: bs, tail)
      else
        let (nm, bd, rest') ← parseBinderHead pc body
        let (bs, tail) ← peelBinders pc rest'
        return ((nm, some bd) :: bs, tail)

/-- Read the record equation following an exact ensures assertion. -/
def parseGiven (pc : PCtx) (s : String) : Except String (Band × SExpr) := do
  match splitFirst s ["="] with
  | none => throw "given needs a classical band equality"
  | some (lhs, _, rhs) =>
      let band ← parseBand pc lhs
      match band with
      | .one .c _ | .range .c _ _ | .strided .c _ _ _ | .mapped .c _ _ _ => pure ()
      | _ => throw "given must select a classical band"
      return (band, ← parseExpr pc rhs)

/-- **A whole `spec` block.**  `unit` plus the five lines, with the prefix binders peeled. -/
def parseSpecBlock (pc : PCtx) (unit : String) (bodyLines : List String)
    : Except String SpecBlock := do
  let ls := logicalLines (specKeywords ++ ["∀", "∃"]) bodyLines
  -- the binder prefix may sit on its own logical line, or lead the `requires` line
  let mut binders : List (String × Option SExpr) := []
  let mut req : Option SProp' := none
  let mut asm : Option Assertion := none
  let mut ens : Option Assertion := none
  let mut given : Option (Band × SExpr) := none
  let mut canGive := false
  let mut outc : Outcomes := .none
  let mut res : Resource := []
  for l in ls do
    let (bs, rest) ← peelBinders pc l
    binders := binders ++ bs
    let t := rest.trimAscii.copy
    if t.isEmpty then continue
    if !t.startsWith "given" && !t.startsWith "ensures" then canGive := false
    if t.startsWith "requires" then
      req := some (← parseProp pc (String.ofList (t.toList.drop 8)))
    else if t.startsWith "assumes" then
      let pre ← parseAssertion pc (String.ofList (t.toList.drop 7))
      if pre.err.isSome then
        throw "approximation belongs to `ensures`; approximate `assumes` has no input semantics"
      asm := some pre
    else if t.startsWith "ensures" then
      if ens.isSome then throw s!"spec `{unit}`: duplicate ensures"
      ens := some (← parseAssertion pc (String.ofList (t.toList.drop 7)))
      canGive := true
    else if t.startsWith "given" then
      if given.isSome then throw s!"spec `{unit}`: duplicate given"
      if !canGive then throw s!"spec `{unit}`: given must follow ensures"
      match ens with
      | some post =>
          if post.err.isSome then throw "conditional ensures must be exact"
      | none => throw "given has no ensures assertion"
      given := some (← parseGiven pc (String.ofList (t.toList.drop 5)))
      canGive := false
    else if t.startsWith "outcomes" then
      outc := ← parseOutcomes pc (String.ofList (t.toList.drop 8))
    else if t.startsWith "resource" then
      res := ← parseResource pc (String.ofList (t.toList.drop 8))
    else
      throw s!"spec `{unit}`: unknown spec line: {t}"
  match req with
  | none => throw s!"spec `{unit}`: no `requires` line"
  | some r =>
      return { unit := unit, binders := binders, requires := r
             , assumes := asm, ensures := ens, outcomes := outc, resource := res, given := given }


/-! ## §8b Folding a recursive `define` pair into one function

**26 of the corpus's 280 `define`s are two source lines for one function** —
`zeroBits(0, s) = 0` and `zeroBits(k+1, s) = zeroBits(k, s) + …`.  Parsing them as two entries is
not merely incomplete: whichever landed second would win the name lookup, so a call at `0` would
take the step case and recurse to fuel exhaustion, silently yielding `0`.  The base case must
become the step case's guard.

The fold, at recursion position `i` with step binder `k`:

    f(p₀,…,pₙ)  =  if pᵢ = 0  then  base[…]  else  step[k := pᵢ - 1]

The substitution is what makes it correct — the step body says `zeroBits(k, s)` meaning "at the
predecessor", and after folding `k` names the full argument. -/

/-- Is this argument the literal `0`? -/
private def isZeroArg (a : String) : Bool := a.trimAscii.copy == "0"

/-- Is this argument of the form `v + 1`?  Returns the binder `v`. -/
private def succArg (a : String) : Option String :=
  match splitLast a.trimAscii.copy ["+"] with
  | some (v, _, r) => if r.trimAscii.copy == "1" && isIdent v.trimAscii.copy then some
    v.trimAscii.copy else none
  | none => none

/-- Fold a file's `define` lines into the two environments the interpreter takes.
    Per file, never global: `rev` is `rev(w, x) = revBits(w,w,x)` in `Shor.prog` and
    `rev(x, n) = Σ i < n . bit(x,i)*2^(n-1-i)` in `GE2021.prog` — the same name with its two
    arguments swapped.  A global environment would silently read one file's calls with the other
    file's convention. -/
def collectDefines (pc0 : PCtx) (raws : List RawDefine) : Except String (DefEnv × PDefEnv) := do
  let names := raws.map (·.name) |>.eraseDups
  let mut de : DefEnv := []
  let mut pde : PDefEnv := []
  -- Accumulating, in file order.  `BasicSetting` calls `Order`, so a prop-define must see the
  -- ones declared before it; §5's "total functional language" is declare-before-use, and this is
  -- what makes a single forward pass sound.
  let mut pc : PCtx := pc0
  for nm in names do
    let group := raws.filter (·.name == nm)
    match group with
    | [d] =>
        -- an ordinary define: numeric if it parses as an expression, else propositional
        match parseExpr pc d.body with
        | .ok e => de := de ++ [(nm, { params := d.args.map (·.trimAscii.copy)
                                     , second := d.second.map (·.trimAscii.copy), body := e })]
        | .error _ =>
            let body ← parseProp pc d.body
            pde := pde ++ [(nm, (d.args.map (·.trimAscii.copy), body))]
            pc := { pc with pdefs := pde }
    | [a, b] =>
        -- a recursive pair: find the one position where one side is `0` and the other is `v+1`
        let n := a.args.length
        let idxs := (List.range n).filter (fun i =>
          match a.args[i]?, b.args[i]? with
          | some x, some y => (isZeroArg x && (succArg y).isSome)
                              || (isZeroArg y && (succArg x).isSome)
          | _, _ => false)
        match idxs with
        | [i] =>
            let (base, step) := if isZeroArg (a.args[i]!) then (a, b) else (b, a)
            let k := (succArg (step.args[i]!)).get!
            let params := (step.args.map (·.trimAscii.copy)).set i k
            let baseE ← parseExpr pc base.body
            let stepE ← parseExpr pc step.body
            -- `step[k := k - 1]`: the step body's `k` meant the predecessor
            let stepE' := SExpr.subst 200 k (.sub (.var k) (.lit 1)) stepE
            de := de ++ [(nm, { params := params, second := []
                              , body := .iteCmp .eq (.var k) (.lit 0) baseE stepE' })]
        | _ =>
            -- two lines, no recursion position: a duplicate declaration (`bit` is declared once
            -- per file by design, §1).  Keep the first and require the bodies to agree.
            if a.body.trimAscii.copy != b.body.trimAscii.copy then
              throw s!"`define {nm}` is declared twice with DIFFERENT bodies and is not a                        recursive pair: `{a.body}` vs `{b.body}`"
            match parseExpr pc a.body with
            | .ok e => de := de ++ [(nm,
              { params := a.args.map (·.trimAscii.copy), second := [], body := e })]
            | .error _ =>
                let body ← parseProp pc a.body
                pde := pde ++ [(nm, (a.args.map (·.trimAscii.copy), body))]
                pc := { pc with pdefs := pde }
    | _ => throw s!"`define {nm}` has {group.length} declarations; expected 1 (plain) or 2 (recursive)"
  return (de, pde)

/-! ## §9 The file harness — `GRAMMAR.md`'s "the files"

This reads the spec half of a `.prog` file: `params`, `amps`, `define`, and every `spec` block.
The program half (§9's gate/statement sublanguage) is `FormalRV/QParamSpec/Parser.lean`'s and is not
re-implemented here — merging the two readers is the consolidation step, and doing it before the
spec half is complete would leave two live spec parsers, which is the thing being removed. -/

/-- A file's spec half. -/
structure SpecFile where
  amps    : List String
  params  : List String
  defines : List RawDefine
  /-- **The folded `define` table** — the value-level environment `collectDefines` computes.

  Consumers evaluate against it.  Against `de := []`, `SExpr.evalF`'s `.app` arm is
  `| none => 0` (`QParamExpr.lean`), and `parseAtom` emits `.app f ps` for any name without
  checking it is declared, so `outcomes Pr[ c[0,n) = s ] = groverProb(n,k)` would parse cleanly and
  mean `Pr[…] = 0` — with no error and no warning. -/
  defenv  : DefEnv
  /-- The proposition-valued `define`s.  These are expanded at parse time (§8b), so unlike
      `defenv` they never need to reach Lean — which is why a missing value-level half would go
      unnoticed. -/
  pdefenv : PDefEnv
  specs   : List SpecBlock
  deriving Inhabited

/-- Is this line the head of a `spec X:` block? -/
private def specHead (l : String) : Option String :=
  let t := l.trimAscii.copy
  if t.startsWith "spec " then
    some (((String.ofList (t.toList.drop 5)).trimAscii.copy.dropEnd 1).copy |>.trimAscii.copy)
  else none

/-- **The unit's declared qubit width — where the record band starts.**

A `.prog` unit declares its widths on its own header line:

    program[q: rec + n, c: n]:
    gadget unaryQROMCoh[q: posBase + posStride*W, c: cb+2^d-1](d, W, …):

`c[j]` is wire `q + j` (records are 0-based and private; wires and slots share one index space).
So the `q:` expression is the record base, and it is in the file — which is the only acceptable
source for it.

This reader exists because the alternative is a guess.  Computing `Ctx.recBase` as
`toN (lookupVar "rec")` is wrong for DJ (`q: rec + n`) and would be wrong for every gadget
whose width is not literally a variable called `rec`.
It adds no syntax — the declaration line exists in every shipped file and
`FormalRV/QParamSpec/Parser.lean` reads it. This reader only makes the spec side see it too. -/
def parseQWidth (pc : PCtx) (unit : String) (raw : List String) : Option SExpr := do
  -- **The third spelling is the grammar's named program, and omitting it fails silently.**
  -- `GRAMMAR.md` §9.1 writes a program as `program <name>[q: …, c: …]:`, and the corpus uses it
  -- (`FormalRV/Examples/DJ/DJ.prog:7` is `program dj[q: n + 1, c: n]:`).  Matching only
  -- `<unit>[` and `gadget <unit>[` misses it, and the miss is an `Option` — so the `dj` unit, the
  -- headline unit of `DJ.prog`, would come back `qWidth = none`, which `Ctx.recBase` reads as 0,
  -- putting the record band on top of the data band.  No error, a wrong number.
  let hit ← raw.find? (fun l =>
    let t := (stripComment l).trimAscii.copy
    (t.startsWith (unit ++ "["))
      || (t.startsWith ("gadget " ++ unit ++ "["))
      || (t.startsWith ("program " ++ unit ++ "[")))
  let t := (stripComment hit).trimAscii.copy
  let afterBracket := (t.toList.drop ((t.splitOn "[").headD "").length).drop 1
  let inner := String.ofList (afterBracket.takeWhile (fun c => c != ']'))
  let fields := splitTopCommas inner
  let qf ← fields.find? (fun f => f.trimAscii.copy.startsWith "q:")
  (parseExpr pc ((String.ofList (qf.trimAscii.copy.toList.drop 2)).trimAscii.copy)).toOption

/-- Parse the spec half of a whole `.prog` file. -/
def parseSpecFile (txt : String) : Except String SpecFile := do
  let raw := (txt.splitOn "\n")
  -- pass 1: the header declarations, which fix the `PCtx`
  let mut amps : List String := []
  let mut params : List String := []
  for l in raw do
    let t := (stripComment l).trimAscii.copy
    if t.startsWith "params" then params := params ++ parseNameList (String.ofList (t.toList.drop 6))
    if t.startsWith "amps"   then amps   := amps   ++ parseNameList (String.ofList (t.toList.drop 4))
  -- placeholder; the real `PCtx` is built after the defines are folded, because a `requires`
  -- may apply a proposition-valued `define` and the parser expands it on the spot.
  let pcHead : PCtx := { amps := amps }
  -- pass 2: `define`s (joined, since a define body may continue onto the next line).
  -- Every header keyword ends a define.  `use` hoists the used file's header above the using
  --   file's, so a used file's last `define` is followed directly by the using file's first
  --   header line; without `code` here, `cuccaro.prog`'s `cmpGE` would swallow `modmult.prog`'s
  --   `code surface d=3` and the whole file would be refused.
  let defLines := logicalLines ["define", "params", "amps", "map", "gadget", "program", "spec", "use",
    "code", "codes", "witness", "arrays", "noise", "machine"] raw
  let mut defs : List RawDefine := []
  for l in defLines do
    if l.trimAscii.copy.startsWith "define" then defs := defs ++ [← parseDefineHead l]
  -- **Both halves are kept.**  `de` is the value-level table; see `SpecFile.defenv`.
  let (de, pde) ← collectDefines pcHead defs
  let pc : PCtx := { amps := amps, pdefs := pde }
  -- pass 3: the `spec` blocks — a block runs to the next unindented line
  let mut specs : List SpecBlock := []
  let mut i : Nat := 0
  let arr := raw.toArray
  while h : i < arr.size do
    match specHead arr[i] with
    | none => i := i + 1
    | some unit =>
        let mut body : List String := []
        let mut j := i + 1
        while hj : j < arr.size do
          let l := arr[j]
          -- A comment does not end a block.  `stripComment` is applied here and not only in
          -- `logicalLines`, because a `#` at column 0 between two spec lines would otherwise
          -- Truncate the block silently — `FormalRV/Examples/DJ/DJLegacy.prog` has exactly that
          -- shape, and the columns after the comment were being dropped without any error.
          if (stripComment l).trimAscii.copy.isEmpty then j := j + 1; continue
          if indentOf l == 0 then break
          body := body ++ [l]
          j := j + 1
        let blk ← parseSpecBlock pc unit body
        specs := specs ++ [{ blk with qWidth := parseQWidth pc unit raw }]
        i := j
  return { amps := amps, params := params, defines := defs
         , defenv := de, pdefenv := pde, specs := specs }

end FormalRV.QParamSpec.QParamSpec.Parser
