import FormalRV.Compile.Artifact.ArtifactIndexParse
import FormalRV.Compile.Artifact.SourceFileEquality

/-!
# Total reader for the QPPM/QEC artifact surface

This module is a total reader for a restricted, information-bearing QPPM/QEC surface: `source` reads
a source file and `target` a QEC file. It preserves parameter expressions and ascending loops, and
refuses unsupported forms. It constructs ASTs directly from the artifact's lines; no OCaml-exported
AST is an input, and resource-only legacy projections and partial string parsers are not used. The
accepted QEC measurement protocol spells out its allocation, `|+>` preparation, named merge, parent
extraction, decoded records and split. The reader also parses the `noise` block (`readNoise`), and
`toSource_correct` shows that converting an index expression to source syntax preserves its value.
-/

namespace FormalRV.Compile.ArtifactRead

open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.QParamQEC (parseIdxChars)
open FormalRV.QParamPPM
open FormalRV.Shor.Program.GateLang (GExpr GPred)
open FormalRV.Shor.Program.GateLang (MapExpr idxVar)
open FormalRV.PPM.Prog (PKind)

def trim (s : List Char) : List Char :=
  ((s.dropWhile ArtifactSurface.whitespace).reverse.dropWhile ArtifactSurface.whitespace).reverse
def equal (a b : String) : Bool := a.toList == b.toList
def same (a : List Char) (b : String) : Bool := a == b.toList
def consumePrefix (p : String) (s : List Char) : Option (List Char) :=
  if p.toList.isPrefixOf s then some (s.drop p.toList.length) else none
def suffix (p : String) (s : List Char) : Option (List Char) :=
  if p.toList.reverse.isPrefixOf s.reverse then
    some (s.reverse.drop p.toList.length).reverse else none

def cutChars (delimiter : List Char) (acc input : List Char) :
    Option (List Char × List Char) :=
  List.rec (motive := fun _ ↦ List Char → Option (List Char × List Char))
    (fun _ ↦ none)
    (fun c cs tail acc ↦ if delimiter.isPrefixOf (c :: cs) then
      some (acc.reverse, ((c :: cs).drop delimiter.length)) else tail (c :: acc)) input acc
def cut (delimiter : String) (s : List Char) : Option (List Char × List Char) :=
  cutChars delimiter.toList [] s

def splitChars (delimiter : Char) (input : List Char) : List (List Char) :=
  List.rec (motive := fun _ ↦ List (List Char)) [[]]
    (fun c _ rows ↦ if c == delimiter then [] :: rows else
      match rows with
      | [] => [[c]]
      | first :: rest => (c :: first) :: rest) input
def splitTopChars (delimiter : Char) (s : List Char) : List (List Char) :=
  let result := s.foldl (fun (state : Nat × Nat × List Char × List (List Char)) c ↦
    let (parens, brackets, current, parts) := state
    if c == delimiter && parens == 0 && brackets == 0 then
      (0, 0, [], current.reverse :: parts)
    else
      (if c == '(' then parens + 1 else if c == ')' then parens - 1 else parens,
       if c == '[' then brackets + 1 else if c == ']' then brackets - 1 else brackets,
       c :: current, parts)) (0, 0, [], [])
  (result.2.2.1.reverse :: result.2.2.2).reverse

def pieces (delimiter : Char) (s : List Char) : List (List Char) :=
  ((splitTopChars delimiter s).map trim).filter (fun s ↦ !s.isEmpty)

def nat (s : List Char) : Option Nat :=
  let cs := (trim s)
  if cs.isEmpty || !cs.all Char.isDigit then none
  else some (cs.foldl (fun value digit ↦ 10 * value + (digit.toNat - '0'.toNat)) 0)

def betweenAux (opening closing : Char) (depth : Nat) (acc input : List Char) :
    Option (List Char × List Char) :=
  List.rec (motive := fun _ ↦ Nat → List Char → Option (List Char × List Char))
    (fun _ _ ↦ none)
    (fun c cs tail depth acc ↦
      if c == closing && depth == 0 then some (acc.reverse, cs)
      else if c == opening then tail (depth + 1) (c :: acc)
      else if c == closing then tail (depth - 1) (c :: acc)
      else tail depth (c :: acc)) input depth acc
def between (opening closing : Char) (s : List Char) : Option (List Char × List Char) :=
  match (trim s) with
  | c :: cs => if c == opening then betweenAux opening closing 0 [] cs else none
  | [] => none

def cutBalanced (delimiter : Char) (parens brackets : Nat) (acc input : List Char) :
    Option (List Char × List Char) :=
  List.rec (motive := fun _ ↦ Nat → Nat → List Char → Option (List Char × List Char))
    (fun _ _ _ ↦ none)
    (fun c cs tail parens brackets acc ↦
      if c == delimiter && parens == 0 && brackets == 0 then
        some (acc.reverse, cs)
      else tail
        (if c == '(' then parens + 1 else if c == ')' then parens - 1 else parens)
        (if c == '[' then brackets + 1 else if c == ']' then brackets - 1 else brackets)
        (c :: acc)) input parens brackets acc

def readBand (s : List Char) : Option (Band × List Char) := do
  let s ← consumePrefix "[" (trim s)
  let (lo, rest) ← cutBalanced ',' 0 0 [] s
  let (hi, rest) ← cutBalanced ')' 0 0 [] rest
  return (⟨← parseIdxChars (trim lo), ← parseIdxChars (trim hi)⟩, trim rest)

def readKind : Char → Option PKind | 'X' => some .x | 'Y' => some .y | 'Z' => some .z | _ => none
def readAddress (s : List Char) : Option SAddr := do
  let chars := (trim s)
  let family := chars.takeWhile (· != '[')
  let (block, rest) ← between '[' ']' (chars.drop family.length)
  let (logical, rest) ← between '[' ']' rest
  if !(trim rest).isEmpty then none else
    return ⟨String.ofList family, ← parseIdxChars (trim block), ← parseIdxChars (trim logical)⟩

def readTarget : Nat → List Char → Option LTarget
  | 0, _ => none
  | fuel + 1, s => do
      let s := trim s
      if s.isEmpty then return []
      let c :: chars := s | none
      let k ← readKind c
      let (inside, rest) ← between '[' ']' chars
      let a ← readAddress inside
      let tail ← readTarget fuel rest
      return ⟨a.fam, a.blk, a.log, k, 0⟩ :: tail

-- QEC-only resource maxima are explicitly outside the source expression language.
def toSource : IdxExpr → Option GExpr
  | .lit n => some (.lit n) | .var n => some (.var n)
  | .add a b => do return .add (← toSource a) (← toSource b)
  | .sub a b => do return .sub (← toSource a) (← toSource b)
  | .mul a b => do return .mul (← toSource a) (← toSource b)
  | .pow a b => do return .pow (← toSource a) (← toSource b)
  | .div a b => do return .div (← toSource a) (← toSource b)
  | .mod a b => do return .mod (← toSource a) (← toSource b)
  | .arr n i => do return .idx n (← toSource i)
  | .tableMax _ _ => none
  | .ifLt _ _ _ _ => none
  | .recBand _ _ _ => none

-- Split only outside indices and parentheses. The native source grammar uses the first
-- separator for conditionals/powers and the last for left-associated arithmetic.
def cutSourceOp (ops : List String) (last : Bool) (input : List Char) :
    Option (List Char × String × List Char) :=
  List.rec (motive := fun _ ↦ Nat → Nat → List Char →
      Option (List Char × String × List Char) → Option (List Char × String × List Char))
    (fun _ _ _ best ↦ best)
    (fun c cs tail parens brackets acc best ↦
      let op := if parens == 0 && brackets == 0 then ops.find? (fun op ↦
        op.toList.isPrefixOf (c :: cs) &&
          !(equal op "/" && (acc.head? == some '/' || cs.head? == some '/')))
        else none
      let next := tail
        (if c == '(' then parens + 1 else if c == ')' then parens - 1 else parens)
        (if c == '[' then brackets + 1 else if c == ']' then brackets - 1 else brackets)
        (c :: acc)
      match op with
      | some op =>
          let found := some (acc.reverse, op, (c :: cs).drop op.toList.length)
          if last then next found else found
      | none => next best) input 0 0 [] none

def sourceExprFuel : Nat → List Char → Option GExpr
  | 0, _ => none
  | fuel + 1, input => do
      let s := trim input
      -- Keep the established arithmetic reader as the common path.
      if let some result := (parseIdxChars s).bind toSource then return result
      if let some body := consumePrefix "if " s then
        let (condition, _, rest) ← cutSourceOp [" then "] false body
        let (yes, _, no) ← cutSourceOp [" else "] false rest
        let (x, _, y) ← cutSourceOp [" < "] false condition
        return .ifLt (← sourceExprFuel fuel x) (← sourceExprFuel fuel y)
          (← sourceExprFuel fuel yes) (← sourceExprFuel fuel no)
      else if let some (a, op, b) := cutSourceOp ["+", "-"] true s then
        let a ← sourceExprFuel fuel a
        let b ← sourceExprFuel fuel b
        return if equal op "+" then .add a b else .sub a b
      else if let some (a, op, b) := cutSourceOp ["*", "·", " mod ", "//", "/"] true s then
        let a ← sourceExprFuel fuel a
        let b ← sourceExprFuel fuel b
        return if equal op " mod " then .mod a b
          else if equal op "//" || equal op "/" then .div a b else .mul a b
      else if let some (a, _, b) := cutSourceOp ["^"] false s then
        return .pow (← sourceExprFuel fuel a) (← sourceExprFuel fuel b)
      else if let some (inside, rest) := between '(' ')' s then
        if !(trim rest).isEmpty then none else sourceExprFuel fuel inside
      else
        let name := s.takeWhile (· != '[')
        let .var nameValue ← parseIdxChars (trim name) | none
        let (index, rest) ← between '[' ']' (s.drop name.length)
        if !(trim rest).isEmpty then none else
          return .idx nameValue (← sourceExprFuel fuel index)

def sourceExpr (s : List Char) : Option GExpr := sourceExprFuel (s.length + 1) s

def readSourceBand (s : List Char) : Option (GExpr × GExpr × List Char) := do
  let s ← consumePrefix "[" (trim s)
  let (lo, rest) ← cutBalanced ',' 0 0 [] s
  let (hi, rest) ← cutBalanced ')' 0 0 [] rest
  return (← sourceExpr lo, ← sourceExpr hi, trim rest)

def readSourceTarget : Nat → List Char → Option (List PFactorS)
  | 0, _ => none
  | fuel + 1, s => do
      let s := trim s
      if s.isEmpty then return []
      let c :: chars := s | none
      let k ← readKind c
      let rest := trim chars
      let register := rest.takeWhile (· != '[')
      let reg ← if same register "data" || same register "q" then some PReg.q
        else if same register "ancilla" || same register "anc" then some PReg.anc else none
      let (i, rest) ← between '[' ']' (rest.drop register.length)
      return ⟨← sourceExpr i, k, reg⟩ :: (← readSourceTarget fuel rest)

def readSlot (s : List Char) : Option CSite := do
  let c :: chars := (trim s) | none
  let reg ← match c with | 'c' => some FormalRV.QParamPPM.CReg.c | 'm' => some .m | _ => none
  let (i, rest) ← between '[' ']' chars
  if !(trim rest).isEmpty then none else return ⟨← sourceExpr i, reg⟩

abbrev Lines := List (Nat × List Char)
def lines (text : String) : Lines := (ArtifactSurface.significantChars text).map fun cs ↦
  let n := (cs.takeWhile (· == ' ')).length
  (n, cs.drop n)
def sourceSeq : List QParamPPMAST → QParamPPMAST
  | [] => .nop | [p] => p | p :: ps => .app p (sourceSeq ps)
def targetSeq : List Prog → Prog
  | [] => .skip | [p] => p | p :: ps => .seq p (targetSeq ps)
def readFor (text : List Char) : Option (String × IdxExpr × IdxExpr) := do
  let text ← consumePrefix "for " text >>= suffix ":"
  let (lo, rest) ← cut " <= " text
  let (binder, hi) ← cut " < " rest
  return (String.ofList (trim binder), ← parseIdxChars (trim lo), ← parseIdxChars (trim hi))

def readSourceMap (text : List Char) : Option MapExpr := do
  if same (trim text) "id()" then return MapExpr.idM
  let rest ← consumePrefix "shift" (trim text)
  let (offset, rest) ← between '(' ')' rest
  if !(trim rest).isEmpty then none else
    return .gen (.add (← sourceExpr offset) (.var idxVar))

/-- A gadget name: an identifier under at most two of the prefixes the front end generates,
`!rev!` for a reversed gadget and `!ctl!` for a controlled twin (`Ctrl_elim`). -/
def readSourceNameFuel : Nat → List Char → Option String
  | 0, _ => none
  | fuel + 1, text =>
      let text := trim text
      if let some rest := consumePrefix "!rev!" text then
        (readSourceNameFuel fuel rest).map ("!rev!" ++ ·)
      else if let some rest := consumePrefix "!ctl!" text then
        (readSourceNameFuel fuel rest).map ("!ctl!" ++ ·)
      else match parseIdxChars text with
        | some (.var name) => some name
        | _ => none

def readSourceName (text : List Char) : Option String := readSourceNameFuel 3 text

def readCallName (text : List Char) : Option String :=
  if let some rest := consumePrefix "uncompute " (trim text) then
    (readSourceName rest).map ("!rev!" ++ ·)
  else readSourceName text

def readSourceCall (text : List Char) : Option QParamPPMAST := do
  let (name, rest) ← cut "(" text
  let name ← readCallName name
  let (arguments, rest) ← between '(' ')' ('(' :: rest)
  let arguments ← if (trim arguments).isEmpty then some [] else
    (splitTopChars ',' arguments).mapM sourceExpr
  let placement ← if (trim rest).isEmpty then some MapExpr.idM else do
    let rest ← consumePrefix "@" (trim rest)
    readSourceMap (trim rest)
  return .call name arguments placement

def readSourceGadget (text : List Char) : Option (String × List String) := do
  let rest ← consumePrefix "gadget " text
  let (name, rest) ← cut "(" rest
  let name ← readSourceName name
  let (parameters, rest) ← between '(' ')' ('(' :: rest)
  if !same (trim rest) ":" then none else do
    let parameters ← if (trim parameters).isEmpty then some [] else
      (splitTopChars ',' parameters).mapM fun parameter ↦ do
        let .var name ← parseIdxChars (trim parameter) | none
        return name
    return (name, parameters)

def readRotationHeader (text : List Char) : Option (Bool × IdxExpr × List Char) := do
  let rest ← consumePrefix "ppmrot" text
  let (angle, rest) ← between '(' ')' rest
  let (negative, angle) := match trim angle with
    | '-' :: body => (true, trim body)
    | body => (false, body)
  let exponent ← consumePrefix "pi/2^" angle
  return (negative, ← parseIdxChars (trim exponent), trim rest)

def readSourceRotation (text : List Char) : Option QParamPPMAST := do
  let rest ← consumePrefix "ppmrot" text
  let (angle, rest) ← between '(' ')' rest
  let (negative, angle) := match trim angle with
    | '-' :: body => (true, trim body)
    | body => (false, body)
  let exponent ← consumePrefix "pi/2^" angle >>= sourceExpr
  let (axis, _, rest) ← cutSourceOp [" with "] false rest
  let factors ← readSourceTarget (axis.length + 1) axis
  if factors.isEmpty then none else do
    let (magic, _, rest) ← cutSourceOp [" magic states "] false rest
    let rest ← consumePrefix "ancilla" (trim rest) <|> consumePrefix "anc" (trim rest)
    let (ancLo, ancHi, rest) ← readSourceBand rest
    let rest ← consumePrefix "c" rest
    let (bitLo, bitHi, rest) ← readSourceBand rest
    if !rest.isEmpty then none else
      return .ppmRot negative factors exponent (← sourceExpr magic) ancLo ancHi bitLo bitHi

def readSourceLeaf (text : List Char) : Option QParamPPMAST := do
  if same text "skip" then return .nop
  else if (consumePrefix "ppmrot(" text).isSome then readSourceRotation text
  else if let some rest := consumePrefix "measure " text then
    let (axis, dst) ← cut " -> " rest
    let fs ← readSourceTarget (axis.length + 1) axis
    let slot ← readSlot dst
    return .measP fs slot
  else if let some rest := consumePrefix "frame " text then
    return .frameP (← readSourceTarget (rest.length + 1) rest)
  else if let some rest := consumePrefix "prepare " text then
    let (kind, rest) ← cut " -> " rest
    let rest ← consumePrefix "ancilla" rest <|> consumePrefix "anc" rest
    let species ← if same kind "|T>" then some MagicSpecies.tState
      else if same kind "|CCZ>" then some .cczState
      else if same kind "|Y+>" then some .yState else none
    let (index, rest) ← between '[' ']' rest
    if !(trim rest).isEmpty then none else return .prepMagic species (← sourceExpr index)
  else readSourceCall text

def readSourcePredicate : Nat → List Char → Option (GPred × Bool)
  | 0, _ => none
  | fuel + 1, text => do
      let text := trim text
      if let some rest := consumePrefix "not " text then
        let (p, neg) ← readSourcePredicate fuel rest
        return (p, !neg)
      else if let some (rest, neg) :=
          (suffix "% 2 = 1" text).map (·, false) <|>
          (suffix "% 2 = 0" text).map (·, true) then
        let rest := trim rest
        let inside ← if rest.head? == some '(' then do
            let (inside, tail) ← between '(' ')' rest
            if !(trim tail).isEmpty then none else some inside
          else some rest
        let (value, index) ← cut ">>" inside
        return (.testBit (← sourceExpr value) (← sourceExpr index), neg)
      else if let some rest := suffix "!= 0" text then
        return (.nonzero (← sourceExpr rest), false)
      else if let some rest := suffix "≠ 0" text then
        return (.nonzero (← sourceExpr rest), false)
      else if let some rest := suffix "= 0" text then
        return (.isZero (← sourceExpr rest), false)
      else none

def readSourceFor (text : List Char) : Option (QParamPPMAST → QParamPPMAST) := do
  if let some header := consumePrefix "for " text >>= suffix " >= 0:" then
    let (hi, _, name) ← cutSourceOp [">"] false header
    let .var name ← parseIdxChars (trim name) | none
    return .forRangeDown name (← sourceExpr hi)
  else
    let text ← consumePrefix "for " text
    let (headfirst, header) ←
      (suffix " headfirst:" text).map (true, ·) <|> (suffix ":" text).map (false, ·)
    let (lo, _, rest) ← cutSourceOp ["<="] false header
    let (name, _, hi) ← cutSourceOp ["<"] false rest
    let .var name ← parseIdxChars (trim name) | none
    let lo ← sourceExpr lo
    let hi ← sourceExpr hi
    return if headfirst then .forRangeH name lo hi else .forRange name lo hi

def readSourceBlock : Nat → Nat → Lines → Option (List QParamPPMAST × Lines)
  | 0, _, _ => none
  | fuel + 1, ind, input => do
      match input with
      | [] => return ([], [])
      | (depth, text) :: rest =>
        if depth < ind then return ([], input)
        if depth != ind then none else do
          let step : Option (QParamPPMAST × Lines) :=
            if let some loop := readSourceFor text then do
              let (items, remaining) ← readSourceBlock fuel (ind + 2) rest
              if items.isEmpty then none else
                return (loop (sourceSeq items), remaining)
            else if let some header := consumePrefix "if " text >>= suffix ":" then do
              let (predicate, neg) ← readSourcePredicate (header.length + 1) header
              let (yes, remaining) ← readSourceBlock fuel (ind + 2) rest
              if yes.isEmpty then none else do
                let (no, remaining) ← match remaining with
                  | (level, marker) :: tail =>
                      if level == ind && same marker "else:" then do
                        let (items, remaining) ← readSourceBlock fuel (ind + 2) tail
                        if items.isEmpty then none else some (sourceSeq items, remaining)
                      else some (.nop, remaining)
                  | [] => some (.nop, [])
                return ((if neg then QParamPPMAST.ite predicate no (sourceSeq yes)
                  else .ite predicate (sourceSeq yes) no), remaining)
            else if let some header := consumePrefix "@ shift" text then do
              let (offset, ending) ← between '(' ')' header
              if !same (trim ending) ":" then none else do
                let (items, remaining) ← readSourceBlock fuel (ind + 2) rest
                if items.isEmpty then none else
                  return (QParamPPMAST.embed (← sourceExpr offset) (sourceSeq items), remaining)
            else if let some cond := consumePrefix "when " text then do
              let slot ← suffix ":" cond >>= readSlot
              let (items, remaining) ← readSourceBlock fuel (ind + 2) rest
              if items.isEmpty then none else return (QParamPPMAST.cond slot (sourceSeq items),
                remaining)
            else return (← readSourceLeaf text, rest)
          let (body, rest) ← step
          let (more, remaining) ← readSourceBlock fuel ind rest
          return (body :: more, remaining)

def readCodeSites : Nat → List Char → Option (List (Nat × PKind))
  | 0, _ => none
  | fuel + 1, text => do
      let c :: cs := (trim text) | none
      let kind ← readKind c
      let (index, rest) ← between '[' ']' (cs)
      let index ← nat index
      if (trim rest).isEmpty then return [(index, kind)]
      return (index, kind) :: (← readCodeSites fuel rest)

/-- A row exactly as the printer writes it: an optional leading `-`, then `<L>[<q>]` factors
with any letters. No `+` is accepted, since none is ever printed. -/
def readCodeOperator (fuel : Nat) (text : List Char) : Option CodeOper := do
  let (negative, body) := match trim text with
    | '-' :: rest => (true, rest)
    | t => (false, t)
  return ⟨negative, ← readCodeSites fuel body⟩

def readCodeRows : Nat → CodeBlock → Lines → Option (CodeBlock × Lines)
  | 0, _, _ => none
  | fuel + 1, code, input => do
      match input with
      | [] => return (code, [])
      | (ind, text) :: rest =>
        if ind < 4 then return (code, input)
        if ind != 4 then none else do
          if let some op := consumePrefix "stab " text then
            readCodeRows fuel { code with stabs := code.stabs ++
              [← readCodeOperator (op.length + 1) op] } rest
          else if let some row := consumePrefix "logX" text then
            let (i, op) ← between '[' ']' row
            if (← nat i) != code.logX.length then none else
              readCodeRows fuel { code with logX := code.logX ++
                [← readCodeOperator (op.length + 1) op] } rest
          else if let some row := consumePrefix "logZ" text then
            let (i, op) ← between '[' ']' row
            if (← nat i) != code.logZ.length then none else
              readCodeRows fuel { code with logZ := code.logZ ++
                [← readCodeOperator (op.length + 1) op] } rest
          else if let some row := consumePrefix "phase " text then
            -- `phase <name> every <period> checks [lo,hi)` (YOKED_COLD_STORAGE_PROPOSAL.md, P1)
            let (name, row) ← cut " every " row
            let (period, range) ← cut " checks " row
            let name := trim name
            if name.isEmpty || name.contains ' ' then none else
              let range ← consumePrefix "[" (trim range) >>= suffix ")"
              let [lo, hi] := splitChars ',' range | none
              readCodeRows fuel { code with phases := code.phases ++
                [⟨String.ofList name, ← parseIdxChars (trim period), ← nat lo, ← nat hi⟩] } rest
          else if let some row := consumePrefix "gate " text then
            -- `gate <name> layer <op> ... [relabel <i>,...]`, an op `G[q]` or `G[q,r]`
            -- (docs/design/TRANSVERSAL_GATES.md)
            let (row, relabel) ← match cut " relabel " row with
              | some (r, l) => do
                  let ns ← (splitChars ',' l).mapM nat
                  pure (r, some ns)
              | none => pure (row, none)
            let (name, ops) ← cut " layer " row
            let name := trim name
            if name.isEmpty || name.contains ' ' then none else
              let ops ← (pieces ' ' ops).mapM fun w ↦ do
                let g := w.takeWhile (· != '[')
                let (args, tail) ← between '[' ']' (w.drop g.length)
                if g.isEmpty || !(trim tail).isEmpty then none else
                  pure (String.ofList g, ← (splitChars ',' args).mapM nat)
              readCodeRows fuel { code with gates := code.gates ++
                [⟨String.ofList name, ops, relabel⟩] } rest
          else none

def readCodeHeader (text : List Char) : Option CodeBlock := do
  let (name, dims) ← cut " [[" text
  let dims ← suffix "]]:" dims
  let [n, k, d] := pieces ',' dims | none
  return ⟨String.ofList (trim name), ← nat n, ← nat k, ← nat d, [], [], [], [], []⟩

/-- A source's `codes:` block: user code declarations only, no merged descriptors. -/
def readCodeDecls : Nat → List CodeBlock → Lines → Option (List CodeBlock × Lines)
  | 0, _, _ => none
  | fuel + 1, acc, input => do
      match input with
      | [] => return (acc, [])
      | (ind, text) :: rest =>
        if ind == 0 then return (acc, input)
        if ind != 2 then none else do
          let code ← readCodeHeader text
          let (code, remaining) ← readCodeRows fuel code rest
          readCodeDecls fuel (acc ++ [code]) remaining

def readWitness (text : List Char) : Option (List (String × Nat)) :=
  (pieces ',' text).mapM fun entry ↦ do
    let (name, value) ← cut "=" entry
    return (String.ofList (trim name), ← nat value)

/-! ### The `noise` block

The counts are printed by `compiler/lib/prog_to_qppm/noise_count.ml`: levels 1 atoms, 2 `^` (right),
4 `* // %` (left), 5 `+ -` (left); `if` and `Σ` take atoms and appear bare only at the top of an
expression. The reader parses exactly that grammar. -/

inductive NoiseTok where
  | num (n : Nat)
  | word (s : String)
  | sym (s : String)
  deriving DecidableEq, Repr

def noiseWordStart (c : Char) : Bool := c.isAlpha || c == '_'
def noiseWordChar (c : Char) : Bool := c.isAlphanum || c == '_'

def noiseSpan (p : Char → Bool) : List Char → List Char × List Char
  | [] => ([], [])
  | c :: cs => if p c then let (a, b) := noiseSpan p cs; (c :: a, b) else ([], c :: cs)

def noiseTokens : Nat → List Char → Option (List NoiseTok)
  | 0, _ => none
  | _ + 1, [] => some []
  | fuel + 1, c :: cs =>
      if c == ' ' then noiseTokens fuel cs
      else if c.isDigit then
        let (ds, rest) := noiseSpan Char.isDigit (c :: cs)
        return .num (ds.foldl (fun n d ↦ 10 * n + (d.toNat - '0'.toNat)) 0) ::
          (← noiseTokens fuel rest)
      else if noiseWordStart c then
        let (w, rest) := noiseSpan noiseWordChar (c :: cs)
        return .word (String.ofList w) :: (← noiseTokens fuel rest)
      else if c == '/' then
        match cs with
        | '/' :: rest => return .sym "//" :: (← noiseTokens fuel rest)
        | _ => none
      else if "+-*%^()[],<=≠.Σ".toList.contains c then
        return .sym (String.singleton c) :: (← noiseTokens fuel cs)
      else none

mutual
/-- `if`, `Σ`, or a `+ -` chain. -/
def noiseExprP : Nat → List NoiseTok → Option (NoiseExpr × List NoiseTok)
  | 0, _ => none
  | f + 1, .word "if" :: ts => do
      let (l, ts) ← noiseAtomP f ts
      let (op, ts) ← match ts with
        | .sym "=" :: ts => some (NoiseCmp.eq, ts)
        | .sym "≠" :: ts => some (NoiseCmp.ne, ts)
        | .sym "<" :: ts => some (NoiseCmp.lt, ts)
        | _ => none
      let (r, ts) ← noiseAtomP f ts
      let .word "then" :: ts := ts | none
      let (a, ts) ← noiseAtomP f ts
      let .word "else" :: ts := ts | none
      let (b, ts) ← noiseAtomP f ts
      return (.ite op l r a b, ts)
  | f + 1, .sym "Σ" :: .word v :: .sym "<" :: ts => do
      let (bd, ts) ← noiseAtomP f ts
      let .sym "." :: ts := ts | none
      let (body, ts) ← noiseAtomP f ts
      return (.sum v bd body, ts)
  | f + 1, ts => do
      let (a, ts) ← noiseMulP f ts
      noiseAddRest f a ts
/-- The rest of a left-associated `+ -` chain. -/
def noiseAddRest : Nat → NoiseExpr → List NoiseTok → Option (NoiseExpr × List NoiseTok)
  | 0, _, _ => none
  | f + 1, acc, .sym "+" :: ts => do
      let (b, ts) ← noiseMulP f ts
      noiseAddRest f (.add acc b) ts
  | f + 1, acc, .sym "-" :: ts => do
      let (b, ts) ← noiseMulP f ts
      noiseAddRest f (.sub acc b) ts
  | _ + 1, acc, ts => some (acc, ts)
/-- A left-associated `* // %` chain. -/
def noiseMulP : Nat → List NoiseTok → Option (NoiseExpr × List NoiseTok)
  | 0, _ => none
  | f + 1, ts => do
      let (a, ts) ← noisePowP f ts
      noiseMulRest f a ts
def noiseMulRest : Nat → NoiseExpr → List NoiseTok → Option (NoiseExpr × List NoiseTok)
  | 0, _, _ => none
  | f + 1, acc, .sym "*" :: ts => do
      let (b, ts) ← noisePowP f ts
      noiseMulRest f (.mul acc b) ts
  | f + 1, acc, .sym "//" :: ts => do
      let (b, ts) ← noisePowP f ts
      noiseMulRest f (.fdiv acc b) ts
  | f + 1, acc, .sym "%" :: ts => do
      let (b, ts) ← noisePowP f ts
      noiseMulRest f (.mod acc b) ts
  | _ + 1, acc, ts => some (acc, ts)
/-- `a^b`, right-associated. -/
def noisePowP : Nat → List NoiseTok → Option (NoiseExpr × List NoiseTok)
  | 0, _ => none
  | f + 1, ts => do
      let (a, ts) ← noiseAtomP f ts
      match ts with
      | .sym "^" :: ts => do
          let (b, ts) ← noisePowP f ts
          return (.pow a b, ts)
      | _ => return (a, ts)
/-- A numeral, a name, a table entry, a call, `max(a, b)`, or a parenthesised expression. -/
def noiseAtomP : Nat → List NoiseTok → Option (NoiseExpr × List NoiseTok)
  | 0, _ => none
  | _ + 1, .num n :: ts => some (.lit n, ts)
  | f + 1, .sym "(" :: ts => do
      let (e, ts) ← noiseExprP f ts
      let .sym ")" :: ts := ts | none
      return (e, ts)
  | f + 1, .word "max" :: .sym "(" :: ts => do
      let (a, ts) ← noiseExprP f ts
      let .sym "," :: ts := ts | none
      let (b, ts) ← noiseExprP f ts
      let .sym ")" :: ts := ts | none
      return (.max a b, ts)
  | f + 1, .word t :: .sym "[" :: ts => do
      let (i, ts) ← noiseExprP f ts
      let .sym "]" :: ts := ts | none
      return (.idx t i, ts)
  | _ + 1, .word g :: .sym "(" :: .sym ")" :: ts => some (.app g .nil, ts)
  | f + 1, .word g :: .sym "(" :: ts => do
      let (args, ts) ← noiseArgsP f ts
      return (.app g args, ts)
  | _ + 1, .word x :: ts =>
      if x == "if" || x == "then" || x == "else" || x == "max" then none else some (.var x, ts)
  | _ + 1, _ => none
/-- Call arguments after `(`, through the closing `)`. -/
def noiseArgsP : Nat → List NoiseTok → Option (NoiseArgs × List NoiseTok)
  | 0, _ => none
  | f + 1, ts => do
      let (a, ts) ← noiseExprP f ts
      match ts with
      | .sym "," :: ts => do
          let (rest, ts) ← noiseArgsP f ts
          return (.cons a rest, ts)
      | .sym ")" :: ts => return (.cons a .nil, ts)
      | _ => none
end

/-- A whole count expression; every token is consumed. A token costs at most one unit of fuel
per level, so eight per token suffice. -/
def noiseExpr (s : List Char) : Option NoiseExpr := do
  let ts ← noiseTokens (s.length + 1) s
  let (e, rest) ← noiseExprP (8 * (ts.length + 1)) ts
  if rest.isEmpty then some e else none

def noiseIdent (s : List Char) : Bool :=
  match s with
  | c :: cs => noiseWordStart c && cs.all noiseWordChar
  | [] => false

/-- A kind of location a rate covers: `measure`, `gate`, `frame`, `idle`, or `prepare |ψ>`. -/
def noiseKind (k : List Char) : Bool :=
  same k "measure" || same k "gate" || same k "frame" || same k "idle" ||
    match consumePrefix "prepare |" k >>= suffix ">" with
    | some state => !state.isEmpty
    | none => false

/-- `kinds : Φ~ = N∘Φ, ||(N - id)(ρ)||_1 <= 2·p·tr(ρ)` (a step followed by its noise),
`idle : ||(N - id)(ρ)||_1 <= 2·p·tr(ρ)` (the noise of an idle location), or `kinds : Φ~ = Φ`.
The idle form is for the kind `idle` alone, the step form for the others. -/
def readNoiseRate (line : List Char) : Option NoiseRate := do
  let (kinds, bound) ← cut ":" line
  let kinds := pieces ',' kinds
  if kinds.isEmpty || !kinds.all noiseKind then none else
  let bound := trim bound
  let isIdle := kinds.any (same · "idle")
  let b ← if same bound "Φ~ = Φ" then (if isIdle then none else some NoiseBound.exact) else
    match consumePrefix "Φ~ = N∘Φ, " bound with
    | some rest => do
        let p ← consumePrefix "||(N - id)(ρ)||_1 <= 2·" rest >>= suffix "·tr(ρ)"
        if noiseIdent p && !isIdle then some (NoiseBound.rate (String.ofList p)) else none
    | none => do
        let p ← consumePrefix "||(N - id)(ρ)||_1 <= 2·" bound >>= suffix "·tr(ρ)"
        if noiseIdent p && kinds.length == 1 && isIdle then
          some (NoiseBound.rate (String.ofList p))
        else none
  return ⟨kinds.map String.ofList, b⟩

/-- `name(p, …) = body`. -/
def readNoiseCount (line : List Char) : Option NoiseCount := do
  let (head, body) ← cut " = " line
  let (name, params) ← cut "(" (trim head)
  let params ← suffix ")" params
  let params := pieces ',' params
  if !noiseIdent name || !params.all noiseIdent then none else
  return ⟨String.ofList name, params.map String.ofList, ← noiseExpr (trim body)⟩

/-- The block's lines, the `noise` keyword dropped: rate lines, `N_L = …`, `N_T = …`, `N_I = …`,
then the count functions, each named once.  The idle bound is kept as the first count, `N_I`,
with no parameters. -/
def readNoise (ls : List (List Char)) : Option NoiseDecl := do
  let (rateLines, rest) := ls.span fun l ↦ (consumePrefix "N_L = " l).isNone
  let rates ← rateLines.mapM readNoiseRate
  if rates.isEmpty then none else
  let nl :: nt :: ni :: countLines := rest | none
  let nL ← consumePrefix "N_L = " nl >>= noiseExpr
  let nT ← consumePrefix "N_T = " nt >>= noiseExpr
  let nI ← consumePrefix "N_I = " ni >>= noiseExpr
  -- A paper program's fault-free obligations (`faults`, `success`, `shots`) follow `N_I`; the
  -- program does not read them, `QParamSpecPPM/Surface/NoiseSurface.lean` parses them.
  let countLines := match countLines with
    | f :: s :: sh :: more =>
        if (consumePrefix "faults " f).isSome && (consumePrefix "success " s).isSome &&
            (consumePrefix "shots " sh).isSome then more else countLines
    | _ => countLines
  let counts ← countLines.mapM readNoiseCount
  let names := "N_I" :: counts.map (·.name)
  if names.eraseDups.length != names.length then none else
  return ⟨rates, nL, nT, ⟨"N_I", [], nI⟩ :: counts⟩

def readSourceHeaders : Nat → SourceFile → Lines → Option SourceFile
  | 0, _, _ => none
  | _ + 1, f, [] => if f.gadgets.isEmpty then none else some f
  | fuel + 1, f, input => do
      let (0, text) :: rest := input | none
      if let some code := consumePrefix "code " text then
        if f.codeDecl.isSome then none else do
        let (name, d) ← match pieces ' ' code with
          | [name] => some (name, 3)
          | [name, distance] => do
            let d ← consumePrefix "d=" distance >>= nat
            if d == 0 then none else some (name, d)
          | _ => none
        readSourceHeaders fuel { f with codeDecl := some (String.ofList name, d) } rest
      else if same text "codes:" then
        let (codes, remaining) ← readCodeDecls fuel [] rest
        if codes.isEmpty then none else
        readSourceHeaders fuel { f with codes := f.codes ++ codes } remaining
      else if let some ps := consumePrefix "params " text then
        readSourceHeaders fuel { f with params := (pieces ',' ps).map String.ofList } rest
      else if let some ws := consumePrefix "witness " text then
        readSourceHeaders fuel { f with witnessDecl := some (← readWitness ws) } rest
      else if let some first := consumePrefix "noise " text then
        if f.noise.isSome then none else do
          -- The block continues on the indented lines below the keyword.
          let block := (rest.takeWhile fun line ↦ line.1 != 0).map fun line ↦ trim line.2
          let noise ← readNoise (trim first :: block)
          readSourceHeaders fuel { f with noise := some noise }
            (rest.dropWhile fun line ↦ line.1 != 0)
      else if (consumePrefix "amps " text).isSome || (consumePrefix "define " text).isSome then
        -- Like the native parser, these source-specification declarations have no
        -- executable AST field. An unsupported function in an index still fails sourceExpr.
        -- A declaration continues on the indented lines below it.
        readSourceHeaders fuel f (rest.dropWhile fun line ↦ line.1 != 0)
      else if let some (name, parameters) := readSourceGadget text then
        if f.gadgets.any (fun g ↦ equal g.name name) then none else do
          let (body, remaining) ← readSourceBlock fuel 2 rest
          if body.isEmpty then none else
            readSourceHeaders fuel
              { f with gadgets := f.gadgets ++ [⟨name, parameters, sourceSeq body⟩] } remaining
      else if let some header := consumePrefix "program" text then
        let (fields, tail) ← between '[' ']' header
        if !same (trim tail) ":" then none else do
          let [q, c] := pieces ',' fields | none
          let q ← consumePrefix "q:" q >>= sourceExpr
          let c ← consumePrefix "c:" c >>= sourceExpr
          let (body, remaining) ← readSourceBlock fuel 2 rest
          if body.isEmpty || !remaining.isEmpty then none else
            return { f with progQubits := some q, progBits := some c, progBody := some (sourceSeq body) }
      else none

/-- Source specification blocks belong to the separate specification language, not the
executable AST. Match the native parser's indentation boundary; a following top-level
instruction is retained and must be parsed. No specification is assumed or certified here. -/
def executableLines : Bool → Lines → Lines
  | _, [] => []
  | inSpec, (indentation, text) :: rest =>
      if indentation == 0 then
        if (consumePrefix "spec " text).isSome && (suffix ":" text).isSome then
          executableLines true rest
        else (indentation, text) :: executableLines false rest
      else if inSpec then executableLines true rest
      else (indentation, text) :: executableLines false rest

def source (text : String) : Option SourceFile :=
  let ls := executableLines false (lines text)
  readSourceHeaders (ls.length + 1) ⟨[], [], none, none, none, none, none, [], none⟩ ls

def readMerged (text : List Char) : Option (String × String × Nat) := do
  let (name, rest) ← cut " = canonical_product base=" text
  let (base, rest) ← cut " factors=" rest
  let (factors, specification) ← cut " " rest
  let decl := (String.ofList (trim name), String.ofList (trim base), ← nat factors)
  -- One literal avoids constructing/encoding a long printer output during kernel reduction.
  if same specification "requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z" then
    return decl
  else none

def readCodes : Nat → File → Lines → Option (File × Lines)
  | 0, _, _ => none
  | fuel + 1, f, input => do
      match input with
      | [] => none
      | (ind, text) :: rest =>
        if ind == 0 then return (f, input)
        if ind != 2 then none else do
          if let some code := readCodeHeader text then
            let (code, remaining) ← readCodeRows fuel code rest
            readCodes fuel { f with codes := f.codes ++ [code] } remaining
          else
            let decl ← readMerged text
            readCodes fuel { f with mergedDecls := f.mergedDecls ++ [decl] } rest

/-- The open merges: name, printed target, and the `fuse-fanout` family the merge also ranges over
(which the paired extraction covers). -/
abbrev Parents := List (String × LTarget × Option Fan)

/-- The `fuse-fanout` part of a merge target, `PROD v from lo to hi if mask . F`: the binder a
plain identifier, three index expressions and one factor. Anything else is refused. -/
def readFan (text : List Char) : Option Fan := do
  let (binder, rest) ← cut " from " text
  let (lo, rest) ← cut " to " rest
  let (hi, rest) ← cut " if " rest
  let (mask, factor) ← cut " . " rest
  let binder := trim binder
  if binder.isEmpty || !binder.all (fun c ↦ c.isAlphanum || c == '_') then none else
  let [f] ← readTarget (factor.length + 1) factor | none
  return ⟨String.ofList binder, ← parseIdxChars (trim lo), ← parseIdxChars (trim hi),
    ← parseIdxChars (trim mask), f⟩

/-- A merge target: its fixed factors, then optionally ` * PROD …` (`readFan`). A malformed
`PROD` refuses the line. -/
def readMergeAxis (text : List Char) : Option (LTarget × Option Fan) :=
  match cut " * PROD " text with
  | none => do return (← readTarget (text.length + 1) text, none)
  | some (fixed, prod) => do
      let axis ← readTarget (fixed.length + 1) fixed
      return (axis, some (← readFan prod))

def readRecord (text : List Char) : Option ((FormalRV.QParamQEC.Syntax.CReg × Band) × List Char) :=
  do
  if let some rest := consumePrefix "c" (trim text) then
    let (b, tail) ← readBand rest
    return ((.cRec, b), tail)
  else
    let rest ← consumePrefix "syndrome" (trim text)
    let (b, tail) ← readBand rest
    return ((.cSyn, b), tail)

/-- A cell of the source record register, `source c[i]` or `source m[i]`: its register and
source index, then what follows. -/
def readSourceCell (text : List Char) :
    Option ((FormalRV.QParamPPM.CReg × IdxExpr) × List Char) := do
  let rest ← consumePrefix "source " (trim text)
  let c :: chars := rest | none
  let reg ← match c with | 'c' => some FormalRV.QParamPPM.CReg.c | 'm' => some .m | _ => none
  let chars ← consumePrefix "[" chars
  let (i, tail) ← cutBalanced ']' 0 0 [] chars
  return ((reg, ← parseIdxChars (trim i)), trim tail)

/-- One selector without negation: a merge's parity, a source record register cell, or a record
band. -/
def readPlainSelector (depth : Nat) (text : List Char) : Option (CSel × List Char) :=
  if let some rest := consumePrefix "seam" text then some (CSel.seam, rest)
  else if (consumePrefix "source " (trim text)).isSome then do
    let ((reg, idx), rest) ← readSourceCell text
    some (CSel.src reg idx, rest)
  else do
    let ((reg, band), rest) ← readRecord text
    some (CSel.bits reg band depth, rest)

/-- One selector, `¬` before it for its negation (never `¬¬`: the selector after `¬` is plain). -/
def readSelector (depth : Nat) (text : List Char) : Option (CSel × List Char) :=
  if let some rest := consumePrefix "¬" (trim text) then do
    let (s, rest) ← readPlainSelector depth (trim rest)
    some (CSel.not s, rest)
  else readPlainSelector depth text

def readTargetLeafWithFamilies (families : List String) (depth : Nat) (parents : Parents)
    (text : List Char) : Option (Stmt × Parents) := do
  if (consumePrefix "ppmrot(" text).isSome then
    let (negative, exponent, rest) ← readRotationHeader text
    let (axis, rest) ← cut " with " rest
    let factors ← readTarget (axis.length + 1) axis
    if factors.isEmpty then none else do
      let (magic, rest) ← cut " magic states rounds=" rest
      let (rounds, rest) ← cut " ancilla" rest
      let (ancilla, rest) ← readBand rest
      let rest ← consumePrefix "c" rest
      let (bits, rest) ← readBand rest
      let rest ← consumePrefix "requires=commuting_factors(P) commuting=" rest
      let commuting ← if same rest "proved" then some true
        else if same rest "required" then some false else none
      return (.ppmRot ⟨negative, commuting, factors, exponent, ← parseIdxChars (trim magic),
        ancilla, bits, ← parseIdxChars (trim rounds)⟩, parents)
  else if let some rest := consumePrefix "alloc ancilla" text then
    let (b, tail) ← readBand rest
    if !tail.isEmpty then none else return (.alloc .phys b, parents)
  else if let some rest := consumePrefix "alloc LogicalAncilla" text then
    let (b, tail) ← readBand rest
    if !tail.isEmpty then none else return (.alloc .logical b, parents)
  else if let some rest := consumePrefix "prepare |+> -> ancilla" text then
    let (b, tail) ← readBand rest
    if !tail.isEmpty then none else return (.prepPlus b, parents)
  else if let some rest := consumePrefix "prepare |Y+> -> LogicalAncilla" text then
    let (b, tail) ← readBand rest
    if !tail.isEmpty then none else return (.prepState .yPlus b, parents)
  else if let some rest := consumePrefix "prepare |+> -> LogicalAncilla" text then
    let (b, tail) ← readBand rest
    if !tail.isEmpty then none else return (.prepState .plus b, parents)
  else if let some (count, rest) := cut " magic " text then
    let (kind, rest) ← cut " -> LogicalAncilla" rest
    let kind ← if same kind "|T>" then some MagicKind.tState
      else if same kind "|CCZ>" then some .cczState
      else if same kind "|AutoCCZ>" then some .autoCczState else none
    let (b, tail) ← readBand rest
    if !tail.isEmpty then none else
      return (.magic kind (← parseIdxChars (trim count)) (some b), parents)
  else if let some (named, rest) := cut " = merge " text then
    let [ty, name] := pieces ' ' named | none
    let ty := String.ofList ty
    let name := String.ofList name
    let (axis, rest) ← cut " with ancilla" rest
    let (axis, fan) ← readMergeAxis axis
    let (anc, rest) ← readBand rest
    let rest ← consumePrefix "checks ancilla" rest
    let (checks, rest) ← readBand rest
    let rest ← consumePrefix "-> c" rest
    let (out, rest) ← readBand rest
    let comm ← if same rest "commuting=proved" then some true
      else if same rest "commuting=required" then some false else none
    if parents.any (fun pair ↦ equal pair.1 name) then none else
      return (.mergeOp axis (some ⟨ty, name, anc, checks, out, comm, fan⟩), (name, axis, fan) ::
        parents)
  else if let some rest := consumePrefix "extract " text then
    let (addr, rest) ← cut " rounds=" rest
    let addr ← readAddress addr
    let (axis, efan) ← match parents.find? (fun pair ↦ equal pair.1 addr.fam) with
      | some (_, axis, fan) => some (axis, fan)
      | none => if families.any (equal · addr.fam) then
          some ([⟨addr.fam, addr.blk, addr.log, .z, depth⟩], none) else none
    let (rounds, rest) ← cut " using ancilla" rest
    let rounds ← parseIdxChars (trim rounds)
    let (anc, rest) ← readBand rest
    let rest ← consumePrefix "-> syndrome" rest
    let (dst, rest) ← readBand rest
    if !rest.isEmpty then none else
      return (.extract rounds (some ⟨addr, dst, axis.length, some anc, some axis, efan⟩), parents)
  else if let some rest := consumePrefix "decode rounds=" text then
    let (rounds, record) ← cut " " rest
    let (record, rest) ← readRecord record
    if !rest.isEmpty then none else
      return (.decode (← parseIdxChars (trim rounds)) (some record), parents)
  else if let some (axis, name) := cut " = split " text then
    let name := String.ofList name
    if !parents.any (fun pair ↦ equal pair.1 name) then none else
      return (.split (some ⟨name, ← readTarget (axis.length + 1) axis⟩), parents)
  else if (consumePrefix "source " text).isSome then
    let ((reg, idx), rest) ← readSourceCell text
    let rest ← consumePrefix "<- " rest
    let (sel, tail) ← readSelector depth rest
    if !(trim tail).isEmpty then none else return (.storeSrc reg idx sel, parents)
  else if let some rest := consumePrefix "transversal " text then
    -- `transversal G F[e1] F[e2]` or `transversal G F[e]` (docs/design/TRANSVERSAL_GATES.md)
    let gate :: blocks := pieces ' ' rest | none
    let block (b : List Char) : Option LFactor := do
      let family := b.takeWhile (· != '[')
      let (index, tail) ← between '[' ']' (b.drop family.length)
      if family.isEmpty || !(trim tail).isEmpty then none else
        return ⟨String.ofList family, ← parseIdxChars (trim index), .lit 0, .z, 0⟩
    let bs ← blocks.mapM block
    let g := String.ofList gate
    let arity := if g = "CX" ∨ g = "CZ" ∨ g = "XCX" then 2
      else if g = "H" ∨ g = "S" ∨ g = "Sdg" then 1 else 0
    if arity = 0 || bs.length != arity then none else return (.transversal g bs, parents)
  else if let some rest := consumePrefix "measure " text then
    -- a destructive readout of one logical factor (docs/design/QPPM_TO_QEC_PASSES.md §8.10)
    let (axis, rest) ← cut " -> c" rest
    let [f] ← readTarget (axis.length + 1) axis | none
    let (b, tail) ← readBand rest
    if !tail.isEmpty then none else return (.measLogical f b, parents)
  else if let some rest := consumePrefix "frame on " text then
    -- `frame on ¬s ...`: the frame under the negation of the plain selector `s`
    let (neg, rest) := match consumePrefix "¬" rest with
      | some r => (true, trim r)
      | none => (false, rest)
    let wrap : CSel → CSel := fun s ↦ if neg then .not s else s
    if (consumePrefix "source " rest).isSome then
      let ((reg, idx), rest) ← readSourceCell rest
      return (.condFrame [wrap (.src reg idx)] (← readTarget (rest.length + 1) rest), parents)
    else
      let ((reg, band), rest) ← readRecord rest
      return (.condFrame [wrap (.bits reg band depth)] (← readTarget (rest.length + 1) rest),
        parents)
  else if let some rest := consumePrefix "frame " text then
    return (.frame (← readTarget (rest.length + 1) rest), parents)
  else none

def readTargetLeaf (depth : Nat) (parents : Parents) (text : List Char) : Option (Stmt × Parents) :=
  readTargetLeafWithFamilies [] depth parents text

/-- Selector commas are outside record bands; splitting on every comma would corrupt a band.
Depth counts loop binders, so a runtime guard does not increment it. -/
def readSelectors : Nat → Nat → List Char → Option (List CSel)
  | 0, _, _ => none
  | fuel + 1, depth, text => do
      let (sel, rest) ← readSelector depth text
      let rest := trim rest
      if rest.isEmpty then return [sel] else do
        let rest ← consumePrefix "," rest
        return sel :: (← readSelectors fuel depth (trim rest))

/-- Calls retain every scalar/family argument; binding and recursion are checked separately. -/
def readTargetCall (text : List Char) : Option Prog := do
  let (name, rest) ← cut "(" text
  let name ← readCallName name
  let (args, rest) ← between '(' ')' ('(' :: rest)
  if !(trim rest).isEmpty then none else
    return .call name (← if (trim args).isEmpty then some [] else
      (splitTopChars ',' args).mapM (fun arg ↦ parseIdxChars (trim arg)))

def readTargetBlockWithFamilies (families : List String) :
    Nat → Nat → Nat → Parents → Lines → Option (List Prog × Parents × Lines)
  | 0, _, _, _, _ => none
  | fuel + 1, ind, depth, parents, input => do
      match input with
      | [] => return ([], parents, [])
      | (indentation, text) :: rest =>
        if indentation < ind then return ([], parents, input)
        if indentation != ind then none else do
          let step : Option (Prog × Parents × Lines) :=
            if same text "skip" then some (.skip, parents, rest)
            else if let some (v, lo, hi) := readFor text then do
              let (items, _, remaining) ←
                readTargetBlockWithFamilies families fuel (ind + 2) (depth + 1) parents rest
              if items.isEmpty then none else return (Prog.forRange v lo hi (targetSeq items),
                parents, remaining)
            else if let some selectorText := consumePrefix "when " text then do
              let selectorText ← suffix ":" selectorText
              let selectors ← readSelectors (selectorText.length + 1) depth selectorText
              let (items, _, remaining) ←
                readTargetBlockWithFamilies families fuel (ind + 2) depth parents rest
              if items.isEmpty then none else return (Prog.guard selectors (targetSeq items),
                parents, remaining)
            else if let some (statement, nextParents) :=
                readTargetLeafWithFamilies families depth parents text then
              some (Prog.stmt statement, nextParents, rest)
            else do
              return (← readTargetCall text, parents, rest)
          let (body, parents, rest) ← step
          let (more, parents, remaining) ←
            readTargetBlockWithFamilies families fuel ind depth parents rest
          return (body :: more, parents, remaining)

def readTargetBlock := readTargetBlockWithFamilies []

def readFormal (text : List Char) : Option Formal := do
  if let some (.var name) := parseIdxChars (trim text) then return .idx name
  let (name, rest) ← cut "[" text
  let (count, rest) ← between '[' ']' ('[' :: rest)
  let family := trim rest
  if family.isEmpty then none else return .fam (String.ofList (trim name)) (← parseIdxChars (trim count)) (String.ofList family)

/-- One optional `name: expr` field of a header, in the printers' order. -/
def readHeaderField (name : String) : List (List Char) → Option (Option IdxExpr × List (List Char))
  | [] => some (none, [])
  | field :: rest =>
      match consumePrefix name field with
      | some value => do return (some (← parseIdxChars (trim value)), rest)
      | none => some (none, field :: rest)

def readProgramHeader (text : List Char) (f : File) : Option File := do
  let header ← consumePrefix "program" text
  let (fields, rest) ← between '[' ']' header
  -- Both printers omit a total the program does not declare (a gadget library has no data).
  let (q, fields) ← readHeaderField "LogicData:" (pieces ',' fields)
  let (c, fields) ← readHeaderField "c:" fields
  let (anc, fields) ← readHeaderField "ancilla:" fields
  if !fields.isEmpty then none else
  let (formals, rest) ← between '(' ')' rest
  let formals ← (pieces ',' formals).mapM readFormal
  if !same (trim rest) ":" then none else
    return { f with
      progQ := q
      progC := c
      progAnc := anc
      progFormals := formals
      ftotals := ⟨c.getD (.lit 0), anc.getD (.lit 0), q.getD (.lit 0)⟩ }

def readResource (text : List Char) : Option (List (String × Nat)) := do
  let rest ← consumePrefix "resource {" text >>= suffix "}"
  (pieces ',' rest).mapM fun field ↦ do
    let (name, value) ← cut ":" field
    return (String.ofList (trim name), ← nat value)

def readGadgetHeader (text : List Char) (f : File) : Option Gadget := do
  let rest ← consumePrefix "gadget " text
  let (name, rest) ← cut "[" rest
  let name ← readSourceName name
  let header ← readProgramHeader ("program[".toList ++ rest) f
  return ⟨name, header.progFormals, .skip, header.ftotals, []⟩

def resourceMatches (text : List Char) (f : File) : Bool :=
  match readResource text with
  | none => false
  | some fields =>
    let total (name : String) := ArtifactSurface.count name f.body +
      (f.gadgets.map fun g ↦ ArtifactSurface.count name g.gbody).sum
    -- `transversals` stands last, and only when nonzero (`Qec_print.counts_pretty`)
    let names := ["merges", "extracts", "decodes", "allocs", "magic", "frames", "ppmrots",
      "log_meas", "calls", "loops", "guards", "preps"] ++
      (if total "transversals" > 0 then ["transversals"] else [])
    fields.length == names.length && (fields.zip names).all fun (field, name) ↦
      equal field.1 name && field.2 == ArtifactSurface.count name f.body +
        (f.gadgets.map fun g ↦ ArtifactSurface.count name g.gbody).sum

def readTargetHeaders : Nat → File → Lines → Option File
  | 0, _, _ => none
  | fuel + 1, f, input => do
      let (0, text) :: rest := input | none
      if let some ps := consumePrefix "params " text then
        readTargetHeaders fuel { f with params := (pieces ',' ps).map String.ofList } rest
      else if let some ws := consumePrefix "witness " text then
        readTargetHeaders fuel { f with witness := ← readWitness ws } rest
      else if same text "codes:" then
        let (f, rest) ← readCodes fuel f rest
        readTargetHeaders fuel f rest
      else if (consumePrefix "gadget " text).isSome then do
        let gadget ← readGadgetHeader text f
        if f.gadgets.any (fun g ↦ equal g.gname gadget.gname) then none else do
          let families := gadget.gformals.filterMap fun formal ↦ match formal with
            | .fam _ _ name => some name | .idx _ => none
          let (body, _, remaining) ← readTargetBlockWithFamilies families fuel 2 0 [] rest
          if body.isEmpty then none else
            readTargetHeaders fuel { f with gadgets := f.gadgets ++
              [{ gadget with gbody := targetSeq body }] } remaining
      else do
        let f ← readProgramHeader text f
        let families := f.progFormals.filterMap fun formal ↦ match formal with
          | .fam _ _ name => some name
          | .idx _ => none
        let (body, _, remaining) ← readTargetBlockWithFamilies families fuel 2 0 [] rest
        let f := { f with body := targetSeq body }
        if body.isEmpty then none else
          match remaining with
          | [] => some f
          | [(0, resource)] => if resourceMatches resource f then some f else none
          | _ => none

def target (text : String) : Option File :=
  let ls := lines text
  readTargetHeaders (ls.length + 1)
    ⟨[], [], [], [], [], [], none, none, none, .skip, ⟨.lit 0, .lit 0, .lit 0⟩⟩ ls

/-- The reader's source/index conversion preserves every arithmetic and array value, including
natural subtraction and division by zero. Parameters remain arbitrary. -/
theorem toSource_correct (e : IdxExpr) (vars : List (String × Nat))
    (arrays : FormalRV.Symbolic.ArrEnv) (source : GExpr) (accepted : toSource e = some source) :
    source.eval vars arrays = e.eval
      (fun name ↦ ((vars.find? (fun pair ↦ pair.1 == name)).map Prod.snd).getD 0) arrays := by
  induction e generalizing source with
  | lit n | var n => cases Option.some.inj accepted; rfl
  | tableMax name bound ih => cases accepted
  | ifLt _ _ _ _ _ _ _ _ => cases accepted
  | recBand _ _ _ _ _ _ => cases accepted
  | idx name index ih =>
      cases he : toSource index with
      | none => simp [toSource, he] at accepted
      | some result =>
          simp [toSource, he] at accepted
          subst source
          simp only [nexpr_eval, ih result he]
          cases arrays.find? (fun pair ↦ pair.1 == name) <;> simp
  | add a b ia ib | sub a b ia ib | mul a b ia ib
  | pow a b ia ib | div a b ia ib | mod a b ia ib =>
      cases ha : toSource a with
      | none => simp [toSource, ha] at accepted
      | some left =>
          cases hb : toSource b with
          | none => simp [toSource, ha, hb] at accepted
          | some right =>
              simp [toSource, ha, hb] at accepted
              subst source
              simp only [nexpr_eval, ia left ha, ib right hb]

#verify_clean toSource_correct

end FormalRV.Compile.ArtifactRead
