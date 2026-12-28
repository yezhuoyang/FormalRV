import FormalRV.QParamPPM.Parser

/-!
# Whole-file reader for `.qppm` programs

This module parses `.qppm` text into a `QppmFile` (`parseFile`), with block structure by indentation
using the same `indentOf` as the `.prog` reader. It reads statements (`parseStmt`), loops
(`parseFor`), calls (`parseCall`), blocks (`parseBlock`) and the program header (`parseProgHeader`),
so that QParamPPM's `measure` and `frame` leaves sit inside QParam's `for` and `@ shift` structure.
The spec block is kept as the text on disk.
-/

namespace FormalRV.QParamPPM.Parser

open FormalRV.QParam.GateLang FormalRV.QParamPPM
open FormalRV.PPM.Prog

/-- A classical bit, in either register: `c[e]` the source program's records, `m[e]` the PPM
measurement outcomes.  Two registers, so a gadget never has to know the program's record width
in order to avoid colliding with it. -/
def parseSlot (s : String) : Except String CSite := do
  let t := s.trimAscii.copy
  if t.startsWith "c[" && t.endsWith "]" then
    return ⟨← parseExpr ((t.drop 2).toString.dropEnd 1).copy, .c⟩
  else if t.startsWith "m[" && t.endsWith "]" then
    return ⟨← parseExpr ((t.drop 2).toString.dropEnd 1).copy, .m⟩
  else .error s!"expected `c[index]` or `m[index]` in `{s}`"

/-- `for 0 <= i < n:` → `(var, lo, hi)`. -/
def parseFor (l : String) : Except String (String × GExpr × GExpr) := do
  let t := (((l.drop 4).toString.trimAscii.copy).dropEnd 1).copy
  match t.splitOn "<=" with
  | [lo, rest] =>
      -- Split on the **first** `<` and rejoin the rest.  `splitOn "<"` cuts at every one, and an
      --   upper bound may contain one: `GExpr.ifLt` prints `(if x < y then a else b)`.  Written as
      --   `[v, hi]` the bound `i < (if w1 < m then …)` yielded three parts, so `hi` was the
      --   fragment `(if w1 ` and the expression reader failed on "malformed conditional".
      --   Same defect class as `parseCall` splitting on every `(`.
      match rest.splitOn "<" with
      | v :: hiParts@(_ :: _) =>
          return (v.trimAscii.copy, ← parseExpr lo, ← parseExpr (String.intercalate "<" hiParts))
      | _ => .error s!"expected `for lo <= v < hi:` in `{l}`"
  | _ => .error s!"expected `for lo <= v < hi:` in `{l}`"

/-- Right-nested sequencing. -/
def seqAll : List Body → Body
  | []      => .nop
  | [b]     => b
  | b :: bs => .app b (seqAll bs)

/-- Lines are `(lineNo, indent, text)`.  A block is every line strictly deeper than `ind`. -/
abbrev Lines := List (Nat × Nat × String)

mutual

/-- Parse one statement, given the lines that follow it (its body, if it has one). -/
partial def parseStmt (ln ind : Nat) (l : String) (rest : Lines) :
    Except String (Body × Lines) := do
  if l.startsWith "measure " then
    match (l.drop 8).toString.splitOn "->" with
    | [p, dst] => return (← measStmt (← parsePauli p) (← parseSlot dst), rest)
    | _ => .error s!"line {ln}: expected `measure <P> -> c[e]` or `-> m[e]`"
  -- `frame(pi/2^e) <P>` — a Clifford frame update.  Tested before `frame `, since `frame(` does
  --   not start with `frame ` but a careless reorder would still shadow it.
  else if l.startsWith "frame(" then
    -- The angle's own parentheses must be matched, not split on.  `rzRotSym` builds
    --   `exp = k+1`, so a folded exponent prints as `frame(pi/2^(0+2)) Z q[0]` and `splitOn ")"`
    --   cuts at the inner `)`, leaving the angle `pi/2^(0+2` -- "unparseable index expression: (0".
    --   The ninth occurrence of this defect class here (`parseCall` on `(`, `parseFor` on `<`,
    --   `ppmrot` on `)`), and the round-trip caught it the first time it ran.
    let afterOpen := (l.drop 6).toString
    let closeAt : Option Nat := Id.run do
      let mut depth := 0
      for (c, i) in afterOpen.toList.zipIdx do
        if c == '(' then depth := depth + 1
        else if c == ')' then
          if depth == 0 then return some i else depth := depth - 1
      return none
    match closeAt with
    | none => .error s!"line {ln}: `frame(` has no matching `)`"
    | some ci =>
        let pauli := String.ofList (afterOpen.toList.drop (ci + 1))
        let a := (String.ofList (afterOpen.toList.take ci)).trimAscii.copy
        let (neg, body) := if a.startsWith "-" then (true, (a.drop 1).toString) else (false, a)
        if !body.startsWith "pi/2^" then
          .error s!"line {ln}: expected `frame(pi/2^e) <P>`, got angle `{a}`"
        else do
          let e ← parseExpr (body.drop 5).toString
          let P ← parsePauli pauli
          if P.isEmpty then .error s!"line {ln}: `frame(…)` needs at least one Pauli factor"
          else return (.frameC ⟨neg, e, P⟩, rest)
  else if l.startsWith "frame " then
    return (← frameStmt (← parsePauli (l.drop 6).toString), rest)
  -- The two leaves below are tested before the gadget-call branch, which matches anything
  --   ending in `)`.
  else if l.startsWith "gate " then
    -- Operands name their register: `gate CX q[a], q[b]`.  The bare `gate CX[a,b]` form is refused.
    match (l.drop 5).toString.trimAscii.copy.splitOn " " with
    | nm :: opParts@(_ :: _) =>
        let ops := ((String.intercalate " " opParts).splitOn ",").map (·.trimAscii.copy)
        let es ← (ops.filter (fun a => !a.isEmpty)).mapM (fun o =>
          if o.startsWith "q[" && o.endsWith "]" then parseExpr ((o.drop 2).toString.dropEnd 1).copy
          else .error s!"line {ln}: gate operand must be `q[index]`, got `{o}`")
        return (← gateStmt nm.trimAscii.copy es, rest)
    | _ => .error s!"line {ln}: expected `gate X q[i]`, `gate CX q[a], q[b]` or `gate CCX q[a], q[b], q[c]`"
  -- `ppmrot <P> by pi/2^e costs { t: _, clifford: _, qubits: _, cbits: _ }`
  --   A rotation whose angle is a parameter has no fixed Clifford+T sequence -- the T-count
  --   depends on the exponent -- so it declares its cost instead of pretending to a circuit.
  --   Tested before `rot `, which is a prefix of it.
  -- `ppmrot([-]pi/2^e) <P> with <m> magic states anc[lo,hi) c[lo,hi)`
  --   A rotation whose angle is a parameter has no fixed Clifford+T sequence, so it names its
  --   Resource instead of pretending to a circuit -- and it names sites, not counts: which ancilla
  --   qubits and which classical bits, in the half-open form `.qec` writes for `alloc anc[0,5)`.
  --   The gate count is deliberately absent: it follows from the angle and the magic count.
  --     The sites do not follow from anything, which is why they must be written.
  else if l.startsWith "ppmrot(" then
    -- The angle's own parentheses must be matched, not split on.  `splitOn ")"` would cut
    --   `ppmrot(pi/2^(0+2))` at the inner `)`, leaving the angle as `pi/2^(0+2` and the reader
    --   failing on "unparseable index expression: (0".  Same defect class as `parseCall` splitting
    --   on every `(` and `parseFor` on every `<`.
    let afterOpen := (l.drop 7).toString
    let closeAt : Option Nat := Id.run do
      let mut depth := 0
      for (c, i) in afterOpen.toList.zipIdx do
        if c == '(' then depth := depth + 1
        else if c == ')' then
          if depth == 0 then return some i else depth := depth - 1
      return none
    match closeAt with
    | none => .error s!"line {ln}: `ppmrot(` has no matching `)`"
    | some ci =>
      let angS := String.ofList (afterOpen.toList.take ci)
      let restParts : List String := [String.ofList (afterOpen.toList.drop (ci + 1))]
      let a := angS.trimAscii.copy
      -- The sign is a prefix test, never a search.  14 of the corpus's 19 `ppmrot`
      --   exponents contain their own `-` (`pi/2^(g-i-1+1)`, `pi/2^(m·wExp+i-u+2)`); anything that
      --   looks for a `-` anywhere in the angle reads a subtraction as the rotation's direction
      --   and silently inverts it.  Same shape as the `frameC`/`rot` readers.
      let (neg, body) := if a.startsWith
        "-" then (true, (a.drop 1).toString.trimAscii.copy) else (false, a)
      if !body.startsWith "pi/2^" then
        .error s!"line {ln}: expected `ppmrot([-]pi/2^e) <P> with <m> magic states anc[lo,hi) c[lo,hi)`, got angle `{a}`"
      else
        let e ← parseExpr (body.drop 5).toString
        match (String.intercalate ")" restParts).splitOn " with " with
        | [pauli, res] =>
          match res.trimAscii.copy.splitOn " magic states " with
          | [mS, sites] =>
            let m ← parseExpr mS
            let parts := (sites.trimAscii.copy.splitOn " ").filter
              (fun x => !x.trimAscii.copy.isEmpty)
            match parts with
            | [ancS, cS] =>
              let range (nm tag : String) : Except String (GExpr × GExpr) := do
                let x := nm.trimAscii.copy
                if !(x.startsWith (tag ++ "[") && x.endsWith ")") then
                  .error s!"line {ln}: expected `{tag}[lo,hi)`, got `{x}`"
                else match ((x.drop (tag.length + 1)).toString.dropEnd 1).copy.splitOn "," with
                  | [lo, hi] => return (← parseExpr lo, ← parseExpr hi)
                  | _ => .error s!"line {ln}: `{tag}[lo,hi)` needs two bounds, got `{x}`"
              let (al, ah) ← range ancS "anc"
              let (cl, ch) ← range cS "c"
              let P ← parsePauli pauli
              if P.isEmpty then .error s!"line {ln}: `ppmrot` needs at least one Pauli factor"
              else return (.ppmRot neg P e m al ah cl ch, rest)
            | _ => .error s!"line {ln}: expected `anc[lo,hi) c[lo,hi)` after `magic states`"
          | _ => .error s!"line {ln}: expected `<m> magic states anc[lo,hi) c[lo,hi)` after `with`"
        | _ => .error s!"line {ln}: a `ppmrot` must say `with <m> magic states anc[lo,hi) c[lo,hi)`"
  else if l.startsWith "rot " then
    match (l.drop 4).toString.splitOn " by " with
    | [pauli, ang] =>
        let a := ang.trimAscii.copy
        let (neg, a) := if a.startsWith
          "-" then (true, (a.drop 1).toString.trimAscii.copy) else (false, a)
        if !a.startsWith "pi/2^" then
          .error s!"line {ln}: expected `rot <P> by [-]pi/2^e`, got angle `{a}`"
        else
          let e ← parseExpr (a.drop 5).toString
          return (← rotStmt neg e (← parsePauli pauli), rest)
    | _ => .error s!"line {ln}: expected `rot <P> by [-]pi/2^e`"
  -- `prepare |T> -> q[e]` / `prepare |CCZ> -> q[e]` -- the distilled resource, named.
  --   Clifford is free at this layer; the non-Clifford power enters only by consuming one of
  --   these, and a `T` with no `prepare` before it is a `T` nobody paid for.
  -- `|Y+>` is also spelt here and is **not** distilled.  It is the π/4 gadget's ancilla and a
  --   stabiliser state; it shares this production because the instruction that hands a resource
  --   state to a gadget is the same instruction, and `MagicSpecies.isMagic` -- not this parser --
  --   is what decides whether it costs anything.
  else if l.startsWith "prepare " then
    match (l.drop 8).toString.splitOn "->" with
    | [sp, dst] =>
        let spT := sp.trimAscii.copy
        -- `|AutoCCZ>` is a constructor of its own (nine sites), not a species.
        if spT == "|AutoCCZ>" then
          let d := dst.trimAscii.copy
          if !(d.startsWith "anc[" && d.endsWith "]") then
            .error s!"line {ln}: expected `prepare |AutoCCZ> -> anc[e]`"
          else return (.prepAutoCcz (← parseExpr ((d.drop 4).toString.dropEnd 1).copy), rest)
        else
        let species :=
          if spT == "|T>" then some MagicSpecies.tState
          else if spT == "|CCZ>" then some MagicSpecies.cczState
          else if spT == "|Y+>" then some MagicSpecies.yState
          else none
        match species with
        | none => .error s!"line {ln}: unknown resource species `{spT}` (|T>, |CCZ>, |AutoCCZ> or |Y+>)"
        | some sp2 =>
          let d := dst.trimAscii.copy
          -- `anc[e]`, not `q[e]`: a magic state is factory-supplied resource, never one of the
          --   program's own qubits, and only an `anc` site survives a call's `@ shift` unmoved.
          if !(d.startsWith "anc[" && d.endsWith "]") then
            .error s!"line {ln}: expected `prepare |T> -> anc[e]`"
          else return (.prepMagic sp2 (← parseExpr ((d.drop 4).toString.dropEnd 1).copy), rest)
    | _ => .error s!"line {ln}: expected `prepare |T> -> anc[e]`"
  -- A record parity: `parity m[d] <- ⊕ v < n . (c[e] ∧ P)` (`docs/design/RECORD_PARITY_GUARD.md`
  --   §4), the OCaml reader's production (`qppm_parse.ml`).  `v` is bound in the source site and
  --   the mask only.  Tested before the gadget-call branch, which matches anything ending in `)`.
  else if l.startsWith "parity " then
    let bad : String → Except String (Body × Lines) := fun why =>
      .error s!"line {ln}: expected `parity m[d] <- ⊕ v < n . (c[e] ∧ P)` ({why}), got `{l}`"
    match (l.drop 7).toString.splitOn " <- " with
    | [dstS, rhs] =>
      let r := rhs.trimAscii.copy
      if !r.startsWith "⊕" then bad "no ⊕" else
      match (r.drop 1).toString.splitOn " . " with
      | [range, term] =>
        -- split on the first `<` only: a count may print as `(if x < y then a else b)`
        match range.splitOn "<" with
        | v :: nParts@(_ :: _) =>
          let n := String.intercalate "<" nParts
          let t := term.trimAscii.copy
          let t := if t.startsWith "(" &&
            t.endsWith ")" then ((t.drop 1).toString.dropEnd 1).copy.trimAscii.copy
                   else t
          match t.splitOn " ∧ " with
          | [srcS, maskS] =>
            let (q, neg) ← FormalRV.QParamSpec.ProgParser.parsePred maskS.trimAscii.copy
            if neg then .error s!"line {ln}: a record-parity mask must be a positive predicate"
            else return (.parityC v.trimAscii.copy (← parseExpr n) (← parseSlot srcS) q
              (← parseSlot dstS), rest)
          | _ => bad "no ∧"
        | _ => bad "bad range"
      | _ => bad "no ` . `"
    | _ => bad "no ` <- `"
  -- The negated guard `when !m[k]:`.  Tested before `when `, which is a prefix of it.
  else if l.startsWith "when !" && l.endsWith ":" then
    let sel ← parseSlot ((l.drop 6).toString.dropEnd 1).copy
    let (body, rest') ← parseBlock ind rest
    if body.isEmpty then .error s!"line {ln}: `when !` has an empty body"
    else return (.condNot sel (seqAll body), rest')
  else if l.startsWith "when " && l.endsWith ":" then
    let sel ← parseSlot ((l.drop 5).toString.dropEnd 1).copy
    let (body, rest') ← parseBlock ind rest
    if body.isEmpty then .error s!"line {ln}: `when` has an empty body"
    else return (.cond sel (seqAll body), rest')
  else if l.startsWith "for " && l.endsWith ":" then
    -- All three loop forms, matching the `.prog` grammar exactly:
    --     for lo <= v < hi:              ascending          (QParamPPMAST.forRange)
    --     for lo <= v < hi headfirst:    ascending, `seq`-associated the other way (forRangeH)
    --     for hi > v >= 0:               descending         (QParamPPMAST.forRangeDown)
    -- Only the first had a production, so a program using `forRangeDown` could be built by
    --   `Circ.toQParamPPMAST` and not written down -- the same hole `gate`/`rot`/`ite` had.
    let d := ((l.drop 4).toString.trimAscii.copy.dropEnd 1).copy
    if d.endsWith ">= 0" then
      match (d.dropEnd 4).copy.splitOn ">" with
      | hi :: vParts@(_ :: _) =>
          let v := (String.intercalate ">" vParts).trimAscii.copy
          let hiE ← parseExpr hi
          let (body, rest') ← parseBlock ind rest
          if body.isEmpty then .error s!"line {ln}: `for` has an empty body"
          else return (.forRangeDown v hiE (seqAll body), rest')
      | _ => .error s!"line {ln}: expected `for hi > v >= 0:`"
    else
      let headFirst := d.endsWith " headfirst"
      let l' := if headFirst then "for " ++ (d.dropEnd 10).copy ++ ":" else l
      let (v, lo, hi) ← parseFor l'
      let (body, rest') ← parseBlock ind rest
      if body.isEmpty then .error s!"line {ln}: `for` has an empty body"
      else return (if headFirst then .forRangeH v lo hi (seqAll body)
                   else .forRange v lo hi (seqAll body), rest')
  -- `if <pred>:` with an optional `else:` at the same indent -- `QParamPPMAST.ite`, which also had
  --   no production.  `parsePred` is the `.prog` reader's, reused: one predicate grammar.
  else if l.startsWith "if " && l.endsWith ":" then
    let (p, neg) ← FormalRV.QParamSpec.ProgParser.parsePred ((l.drop 3).toString.dropEnd 1).copy
    let (thenB, rest') ← parseBlock ind rest
    if thenB.isEmpty then .error s!"line {ln}: `if` has an empty body" else
    match rest' with
    | (ln2, i2, l2) :: more =>
      if i2 == ind && l2.trimAscii.copy == "else:" then
        let (elseB, rest'') ← parseBlock ind more
        if elseB.isEmpty then .error s!"line {ln2}: `else` has an empty body"
        else return (if neg then .ite p (seqAll elseB) (seqAll thenB)
                     else .ite p (seqAll thenB) (seqAll elseB), rest'')
      else return (if neg then .ite p .nop (seqAll thenB) else .ite p (seqAll thenB) .nop, rest')
    | [] => return (if neg then .ite p .nop (seqAll thenB) else .ite p (seqAll thenB) .nop, rest')
  else if l.startsWith "@ shift(" && l.endsWith "):" then
    let off ← parseExpr ((l.drop 8).toString.dropEnd 2).copy
    let (body, rest') ← parseBlock ind rest
    if body.isEmpty then .error s!"line {ln}: `@ shift` has an empty body"
    else return (.embed off (seqAll body), rest')
  else if l.endsWith ")" && l.any (· == '(') then
    -- A gadget call: `name(a, b) @ id()` or bare `name(a, b)`.
    match l.splitOn "@" with
    | [callPart, mapPart] =>
        let m := mapPart.trimAscii.copy
        let mp : MapExpr ←
          if m == "id()" then pure MapExpr.idM
          else if m.startsWith "shift(" then do
            let e ← parseExpr ((m.drop 6).toString.dropEnd 1).copy
            pure (.gen (.add e (.var idxVar)))
          else throw (s!"line {ln}: unsupported call placement `{m}`; " ++
            "expected id() or shift(expression)")
        parseCall ln callPart mp rest
    | [callPart] => parseCall ln callPart MapExpr.idM rest
    | _ => .error s!"line {ln}: expected `name(args)` or `name(args) @ map`"
  else .error s!"line {ln}: unknown statement `{l}`"

/-- `name(a, b)` → a `QParamPPMAST.call`.

**The remaining lines must come back out.**  This returned `[]` — discarding every line after
the call in the same block — so a gadget call truncated its own block.  `parseBlock` then saw no
more input and stopped, and the statements that followed the call simply did not exist in the
parse.  All fourteen artifacts lost lines to this (`Gidney2025` 1158 → 1000), and the emitter's
gate could not see it: the dropped statements were inside gadget bodies, so `gadgets.length` was
still exactly right.  The round-trip check is what makes this class visible. -/
partial def parseCall (ln : Nat) (s : String) (m : MapExpr) (follow : Lines) :
    Except String (Body × Lines) := do
  -- Split on the **first** `(` only.  `splitOn "("` cuts at every one, so an argument that
  --   needs parentheses -- `(a + b)*c`, which `GExpr.pretty` emits whenever precedence demands --
  --   yielded three parts and the call was refused.  Found by the emitter parsing its own output.
  match s.trimAscii.copy.splitOn "(" with
  | nm :: rest@(_ :: _) =>
      let argsS := String.intercalate "(" rest
      let args := ((argsS.dropEnd 1).copy.splitOn ",").map (·.trimAscii.copy)
      let es ← (args.filter (fun a => !a.isEmpty)).mapM parseExpr
      let name := nm.trimAscii.copy
      let name := if name.startsWith "uncompute " then
        revPrefix ++ (name.drop 10).toString.trimAscii.copy else name
      return (.call name es m, follow)
  | _ => .error s!"line {ln}: expected `name(args)`"

/-- Every line strictly deeper than `ind`, as a list of statements. -/
partial def parseBlock (ind : Nat) : Lines → Except String (List Body × Lines)
  | [] => .ok ([], [])
  | ls@((ln, i, l) :: rest) =>
      if i <= ind then .ok ([], ls)
      else do
        let (s, rest') ← parseStmt ln i l rest
        let (more, rest'') ← parseBlock ind rest'
        .ok (s :: more, rest'')

end

/-- `program[q: e, c: e]:` → the two declared widths. -/
def parseProgHeader (l : String) : Except String (GExpr × GExpr) := do
  if !(l.startsWith "program[" && l.endsWith "]:") then
    .error s!"expected `program[q: …, c: …]:` in `{l}`"
  else
    let inner := ((l.drop 8).toString.dropEnd 2).copy
    let fields := (inner.splitOn ",").map (·.trimAscii.copy)
    let get (k : String) : Except String GExpr :=
      match fields.find? (fun f => f.startsWith (k ++ ":")) with
      | some f => parseExpr (f.drop (k.length + 1)).toString
      | none   => .error s!"`program[…]` is missing `{k}:`"
    return (← get "q", ← get "c")

/-- **The parse.** -/
def parseFile (src : String) : Except String QppmFile := do
  let ls := layout src
  -- The spec block is text, so it must be kept as **the text on disk**.  `layout` returns each
  --   line trimmed (it exists to serve the block reader, which wants the indent as a number), and
  --   the spec body was being stored from that — so every spec line came back with its indentation
  --   gone and the printer, which emits those lines verbatim, wrote a file differing from the one
  --   it read.  Reconstructing the indent from `indentOf` would not do either: that is
  --   `spaces / 2`, which truncates, so an odd indent could not come back.  The raw line can.
  let raw := (src.splitOn "\n").toArray
  let mut out : QppmFile := {}
  let mut i := 0
  let arr := ls.toArray
  while h : i < arr.size do
    let (ln, ind, l) := arr[i]
    if l.startsWith "params" then
      out := { out with params := ((l.drop 6).toString.splitOn ",").map (·.trimAscii.copy) }
      i := i + 1
    -- The `amps` line and the `define` table.  Without these two branches the reader
    --   Drops both — they fall through to the final `else i := i + 1` — and then every spec citing
    --   a declared name denotes the zero vector while the text gates stay green.  See
    --   `QppmFile.amps`/`.defines`.
    else if l.startsWith "amps" then
      out := { out with amps := (((l.drop 4).toString.splitOn ",").map (·.trimAscii.copy)).filter
                                  (fun x => !x.isEmpty) }
      i := i + 1
    else if l.startsWith "define" then
      -- A `define` body may wrap.  Continuations are every strictly-deeper line, and they are
      --   taken from `raw` so the indent survives — the printer emits these verbatim, so a trimmed
      --   continuation would round-trip to a different file.
      let cont := (ls.drop (i + 1)).takeWhile (fun (_, j, _) => j > ind)
      let head := if h : ln - 1 < raw.size then raw[ln - 1] else l
      let tail := cont.map (fun (n, _, t) => if h : n - 1 < raw.size then raw[n - 1] else t)
      out := { out with defines := out.defines ++ (head :: tail) }
      i := i + 1 + cont.length
    else if l.startsWith "program[" then
      let (q, c) ← parseProgHeader l
      let after := (ls.drop (i + 1)).dropWhile (fun (_, j, _) => j > ind)
      let (body, _) ← parseBlock ind (ls.drop (i + 1))
      if body.isEmpty then .error s!"line {ln}: `program` has an empty body"
      out := { out with qubits := q, cwidth := c, prog := seqAll body }
      -- advance past the program body only, not to end-of-file: a `spec` block follows it, and
      -- jumping to `arr.size` silently dropped every spec in the corpus.
      i := arr.size - after.length
    else if l.startsWith "gadget " && l.endsWith ":" then
      let hdr := (((l.drop 7).toString.trimAscii.copy).dropEnd 1).copy
      match hdr.splitOn "(" with
      | [nm, ps] =>
          if out.gadgets.any (fun g ↦ g.name == nm.trimAscii.copy) then
            throw s!"line {ln}: duplicate gadget declaration `{nm.trimAscii.copy}`"
          let params := (((ps.dropEnd 1).copy.splitOn ",").map (·.trimAscii.copy)).filter
            (fun x => !x.isEmpty)
          let after := (ls.drop (i + 1)).dropWhile (fun (_, j, _) => j > ind)
          let (body, _) ← parseBlock ind (ls.drop (i + 1))
          if body.isEmpty then .error s!"line {ln}: `gadget` has an empty body"
          out := { out with gadgets := out.gadgets ++ [⟨nm.trimAscii.copy, params, seqAll body⟩] }
          i := arr.size - after.length
      | _ => .error s!"line {ln}: expected `gadget name(params):`"
    else if l.startsWith "spec " && l.endsWith ":" then
      -- The spec block is captured as text here and interpreted by QParamSpecPPM.  The program
      -- reader must not know what a `resource` key means -- that is the spec language's job, and
      -- splitting them is what lets one spec reader serve more than one program surface.
      let body := (ls.drop (i + 1)).takeWhile (fun (_, j, _) => j > ind)
      -- Every block is kept, keyed by its unit.  Before this only `requires`/`resource` were
      --   picked out and the rest of the block was discarded, so a `.qppm` could not carry the
      --   `assumes`/`ensures`/`outcomes` a `.prog` spec has -- nor could it carry a second block
      --   at all: each one overwrote the file-level fields of the one before it.
      let unit := (((l.drop 5).toString.trimAscii.copy).dropEnd 1).copy
      -- keyed by `lineNo - 1`, since `layout` numbers from 1 and `raw` is 0-based.
      let bodyText := body.map (fun (n, _, t) => if h : n - 1 < raw.size then raw[n - 1] else t)
      out := { out with specs := out.specs ++ [(unit.trimAscii.copy, bodyText)] }
      for (_, _, sl) in body do
        if sl.startsWith "requires " then
          out := { out with requires? := some (sl.drop 9).toString.trimAscii.copy }
        else if sl.startsWith "resource " then
          let inner := (((sl.drop 9).toString.trimAscii.copy).dropEnd 1).copy |>.drop 1
          let kvs := ((inner.toString.splitOn ",").map (·.trimAscii.copy)).filterMap (fun kv =>
            match kv.splitOn ":" with
            | [k, v] => some (k.trimAscii.copy, v.trimAscii.copy)
            | _ => none)
          out := { out with resource? := some kvs }
      i := i + 1 + body.length
    else i := i + 1
  -- A file with no `program` block is a **library** — legal exactly when it defines gadgets.
  -- `cuccaro.prog`, `gidney.prog`, `modmult.prog` and `primer.prog` are four of the sixteen
  -- programs in the tree and none of them has a top-level program; they exist to be called.
  -- The emptiness check is kept, not dropped: a file with neither a program nor a gadget is
  -- still nothing at all, and that is the case this refusal was really guarding.
  if out.prog matches .nop then
    if out.gadgets.isEmpty then
      .error "no `program[…]:` section and no gadgets — the file defines nothing"
    else return out
  else return out

end FormalRV.QParamPPM.Parser
