/-
  FormalRV.QParamPPM.File
  ───────────────────────
  **THE WHOLE-FILE READER — `.qppm` text to a `QppmFile`.**

  Block structure is by INDENTATION, using the SAME `indentOf` the `.prog` reader uses.

      params  n, rec
      program[q: rec + n, c: n]:
        for 0 <= i < n:
          measure Z[i] -> c[i]
          when c[i]:
            frame X[i]

  ⚠ QParamPPM's LEAVES (`measure`/`frame`) over QParam's STRUCTURE (`for`/`@ shift`).  That split
  is the design: one grammar, different leaves.

  ⚠ No `sorry`, no `native_decide`.  The block reader is `partial`, so no termination obligation
  arises — the alternative was a fuel parameter that would silently truncate a deep program.
-/
import FormalRV.QParamPPM.Parser

namespace FormalRV.QParamPPM.Parser

open FormalRV.Shor.Program.GateLang FormalRV.Descent.CoherentPPM
open FormalRV.PPM.Prog FormalRV.QParamPPM

/-- `c[e]` → `e`. -/
def parseSlot (s : String) : Except String GExpr :=
  let t := s.trim
  if t.startsWith "c[" && t.endsWith "]" then parseExpr ((t.drop 2).toString.dropRight 1)
  else .error s!"expected `c[index]` in `{s}`"

/-- `for 0 <= i < n:` → `(var, lo, hi)`. -/
def parseFor (l : String) : Except String (String × GExpr × GExpr) := do
  let t := ((l.drop 4).toString.trim).dropRight 1
  match t.splitOn "<=" with
  | [lo, rest] =>
      match rest.splitOn "<" with
      | [v, hi] => return (v.trim, ← parseExpr lo, ← parseExpr hi)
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
    | _ => .error s!"line {ln}: expected `measure <P> -> c[e]`"
  else if l.startsWith "frame " then
    return (← frameStmt (← parsePauli (l.drop 6).toString), rest)
  else if l.startsWith "when " && l.endsWith ":" then
    let sel ← parseSlot ((l.drop 5).toString.dropRight 1)
    let (body, rest') ← parseBlock ind rest
    if body.isEmpty then .error s!"line {ln}: `when` has an empty body"
    else return (.cond sel (seqAll body), rest')
  else if l.startsWith "for " && l.endsWith ":" then
    let (v, lo, hi) ← parseFor l
    let (body, rest') ← parseBlock ind rest
    if body.isEmpty then .error s!"line {ln}: `for` has an empty body"
    else return (.forRange v lo hi (seqAll body), rest')
  else if l.startsWith "@ shift(" && l.endsWith "):" then
    let off ← parseExpr ((l.drop 8).toString.dropRight 2)
    let (body, rest') ← parseBlock ind rest
    if body.isEmpty then .error s!"line {ln}: `@ shift` has an empty body"
    else return (.embed off (seqAll body), rest')
  else if l.endsWith ")" && l.any (· == '(') then
    -- ★ A GADGET CALL: `name(a, b) @ id()` or bare `name(a, b)`.
    match l.splitOn "@" with
    | [callPart, mapPart] =>
        let m := mapPart.trim
        let mp : MapExpr :=
          if m.startsWith "shift(" then
            match parseExpr ((m.drop 6).toString.dropRight 1) with
            | .ok e => .gen (.add e (.var idxVar))
            | .error _ => MapExpr.idM
          else MapExpr.idM
        parseCall ln callPart mp
    | [callPart] => parseCall ln callPart MapExpr.idM
    | _ => .error s!"line {ln}: expected `name(args)` or `name(args) @ map`"
  else .error s!"line {ln}: unknown statement `{l}`"

/-- `name(a, b)` → a `PPMSymN.call`. -/
partial def parseCall (ln : Nat) (s : String) (m : MapExpr) : Except String (Body × Lines) := do
  match s.trim.splitOn "(" with
  | [nm, argsS] =>
      let args := ((argsS.dropRight 1).splitOn ",").map String.trim
      let es ← (args.filter (fun a => !a.isEmpty)).mapM parseExpr
      return (.call nm.trim es m, [])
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
    let inner := (l.drop 8).toString.dropRight 2
    let fields := (inner.splitOn ",").map String.trim
    let get (k : String) : Except String GExpr :=
      match fields.find? (fun f => f.startsWith (k ++ ":")) with
      | some f => parseExpr (f.drop (k.length + 1)).toString
      | none   => .error s!"`program[…]` is missing `{k}:`"
    return (← get "q", ← get "c")

/-- **THE PARSE.** -/
def parseFile (src : String) : Except String QppmFile := do
  let ls := layout src
  let mut out : QppmFile := {}
  let mut i := 0
  let arr := ls.toArray
  while h : i < arr.size do
    let (ln, ind, l) := arr[i]
    if l.startsWith "params" then
      out := { out with params := ((l.drop 6).toString.splitOn ",").map String.trim }
      i := i + 1
    else if l.startsWith "program[" then
      let (q, c) ← parseProgHeader l
      let after := (ls.drop (i + 1)).dropWhile (fun (_, j, _) => j > ind)
      let (body, _) ← parseBlock ind (ls.drop (i + 1))
      if body.isEmpty then .error s!"line {ln}: `program` has an empty body"
      out := { out with qubits := q, cwidth := c, prog := seqAll body }
      -- ⚠ advance past the program BODY only, not to end-of-file: a `spec` block follows it, and
      -- jumping to `arr.size` silently dropped every spec in the corpus.
      i := arr.size - after.length
    else if l.startsWith "gadget " && l.endsWith ":" then
      let hdr := ((l.drop 7).toString.trim).dropRight 1
      match hdr.splitOn "(" with
      | [nm, ps] =>
          let params := (((ps.dropRight 1).splitOn ",").map String.trim).filter (fun x => !x.isEmpty)
          let after := (ls.drop (i + 1)).dropWhile (fun (_, j, _) => j > ind)
          let (body, _) ← parseBlock ind (ls.drop (i + 1))
          if body.isEmpty then .error s!"line {ln}: `gadget` has an empty body"
          out := { out with gadgets := out.gadgets ++ [⟨nm.trim, params, seqAll body⟩] }
          i := arr.size - after.length
      | _ => .error s!"line {ln}: expected `gadget name(params):`"
    else if l.startsWith "spec " && l.endsWith ":" then
      -- ★ The spec block is captured as TEXT here and interpreted by QParamSpecPPM.  The program
      -- reader must not know what a `resource` key MEANS -- that is the spec language's job, and
      -- splitting them is what lets one spec reader serve more than one program surface.
      let body := (ls.drop (i + 1)).takeWhile (fun (_, j, _) => j > ind)
      for (_, _, sl) in body do
        if sl.startsWith "requires " then
          out := { out with requires? := some (sl.drop 9).toString.trim }
        else if sl.startsWith "resource " then
          let inner := ((sl.drop 9).toString.trim).dropRight 1 |>.drop 1
          let kvs := ((inner.toString.splitOn ",").map String.trim).filterMap (fun kv =>
            match kv.splitOn ":" with
            | [k, v] => some (k.trim, v.trim)
            | _ => none)
          out := { out with resource? := some kvs }
      i := i + 1 + body.length
    else i := i + 1
  if out.prog matches .nop then .error "no `program[…]:` section" else return out

end FormalRV.QParamPPM.Parser
