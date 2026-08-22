/-
  FormalRV.QEC.Surface.Parser
  ───────────────────────────
  **THE `.qec` READER — text in, `QecDecl` + `List QecStmtS` out.**

  ## The grammar, in full

      # comments run to end of line
      codes:
        P : 2 x rotatedSurface(3)      -- name : count x construction(arg)
        S : 1 x steane
      program:
        merge Z[P[0][0]] Z[P[1][0]] -> c[0]
        frameUpd X[P[1][0]]
        when c[0]: frameUpd Z[P[0][0]]

  An address is `family[block][logical]` — **the logical index is always written**, even at `k = 1`,
  because `ResourceModelPins.lp39_surgery_cost_is_logical_index_dependent` proves it selects a
  different cost inside one block.

  ## ⚠ THE CODE IS NAMED BY ITS CONSTRUCTION, NOT BY `(family, distance)`

  `rotatedSurface(3)` has `n = 9`; `surfaceHGP(3)` has `n = 13`.  Both are distance-3 surface codes,
  44% apart in qubit count.  A surface that accepted `surface(3)` would not determine
  `phys_qubits`, so `codeOfName` below takes the CONSTRUCTOR name and nothing else.

  ## Reuse, not a second loader

  Path → text is `QParamSpec.Core.SourceLoad`, whose header states it *"depends on NOTHING but `IO`
  and `String`, so it couples nothing"* and exists precisely so two rails share one file-inclusion
  meaning.  Writing a second loader here would be the duplication the one-home rule forbids.
  ⚠ It is in another agent's column; this module IMPORTS it and never edits it.

  ⚠ **THE STALENESS TRAP.**  Editing a `.qec` file changes nothing Lake tracks, so a build after
  such an edit REPLAYS.  After editing a `.qec`, make a content change to the `.lean` that reads it
  before believing any result, green or red.
-/
import FormalRV.QEC.Surface.Statements
import FormalRV.QParamSpec.Core.SourceLoad

namespace FormalRV.QEC.Surface.Parser

open FormalRV.QEC FormalRV.QEC.Parametric FormalRV.QEC.Surface QecDecl
open FormalRV.PPM.Prog

/-! ## §1. Lexical helpers. -/

/-- Strip a `#` comment and surrounding whitespace. -/
def clean (l : String) : String :=
  ((l.splitOn "#").headD "").trim

/-- Non-blank, comment-free lines, paired with their 1-based source line number. -/
def logicalLines (src : String) : List (Nat × String) :=
  (src.splitOn "\n").zipIdx.filterMap (fun (l, i) =>
    let c := clean l
    if c.isEmpty then none else some (i + 1, c))

/-- Drop the outermost `[` … `]` if present. -/
def unbracket (s : String) : String :=
  if s.startsWith "[" && s.endsWith "]" then ((s.drop 1).toString.dropRight 1) else s

/-! ## §2. Codes — `name : count x construction(arg)`.

⚠ The registry is CLOSED.  An unknown construction is a parse ERROR, never a default code: a
silently-substituted code would make every resource number wrong while the file still parsed. -/

/-- Resolve a construction name to its `CSSCode` and logical-qubit count `k`. -/
def codeOfName (nm : String) (arg : Nat) : Option (CSSCode × Nat) :=
  if nm == "rotatedSurface" then some (Codes.Surface.rotatedSurface arg, 1)
  else if nm == "steane" then some (steaneCSS, 1)
  else none

/-- Parse `rotatedSurface(3)` / `steane`. -/
def parseCode (s : String) : Option (CSSCode × Nat) :=
  match s.splitOn "(" with
  | [nm]       => codeOfName nm.trim 0
  | [nm, rest] => (rest.trim.dropRight 1).toNat?.bind (codeOfName nm.trim)
  | _          => none

/-- Parse one `codes:` line, e.g. `P : 2 x rotatedSurface(3)`. -/
def parseFamily (l : String) : Except String BlockFamily :=
  match l.splitOn ":" with
  | [nm, rhs] =>
      match rhs.trim.splitOn "x" with
      | [cnt, code] =>
          match cnt.trim.toNat?, parseCode code.trim with
          | some c, some (cd, k) => .ok ⟨nm.trim, c, cd, k⟩
          | none, _ => .error s!"bad count in `{l}`"
          | _, none => .error s!"unknown code construction in `{l}` — the registry is closed"
      | _ => .error s!"expected `count x construction` in `{l}`"
  | _ => .error s!"expected `name : count x construction` in `{l}`"

/-! ## §3. Addresses and factors. -/

/-- `P[0][1]` → `⟨"P", 0, 1⟩`. -/
def parseAddr (s : String) : Option Addr :=
  match s.trim.splitOn "[" with
  | [fam, b, l] =>
      match (b.dropRight 1).toNat?, (l.dropRight 1).toNat? with
      | some bi, some li => some ⟨fam.trim, bi, li⟩
      | _, _ => none
  | _ => none

/-- `Z[P[0][1]]` → `(PKind.z, ⟨"P",0,1⟩)`. -/
def parseFactor (s : String) : Option (PKind × Addr) :=
  let t := s.trim
  if t.isEmpty then none else
  let axis := if t.startsWith "X" then some PKind.x
              else if t.startsWith "Z" then some PKind.z
              else if t.startsWith "Y" then some PKind.y else none
  axis.bind (fun a => (parseAddr (unbracket (t.drop 1).toString)).map (fun ad => (a, ad)))

/-- Split a factor list `Z[..] Z[..]` on spaces, tolerating repeats. -/
def parseFactors (s : String) : Option (List (PKind × Addr)) :=
  ((s.trim.splitOn " ").filter (fun x => !x.trim.isEmpty)).mapM parseFactor

/-- Every factor of a merge shares one axis — the surface has no mixed-axis merge, and admitting
one silently would misprice it.  Returns the common axis. -/
def commonAxis : List (PKind × Addr) → Option (PKind × List Addr)
  | [] => none
  | (a, x) :: rest =>
      if rest.all (fun p => p.1 == a) then some (a, x :: rest.map Prod.snd) else none

/-! ## §4. Statements. -/

/-- Parse one `program:` line against the declaration. -/
def parseStmt (D : QecDecl) (l : String) : Except String QecStmtS :=
  let refuse (why : String) : Except String QecStmtS := .error s!"{why} in `{l}`"
  if l.startsWith "merge " then
    match (l.drop 6).toString.splitOn "->" with
    | [fs, dst] =>
        match parseFactors fs >>= commonAxis, (unbracket (dst.trim.drop 1).toString).toNat? with
        | some (ax, as), some d =>
            match mergeAt D ax as d with
            | some s => .ok s
            | none   => refuse "address out of range"
        | none, _ => refuse "bad or mixed-axis factor list"
        | _, none => refuse "bad outcome slot"
    | _ => refuse "expected `-> c[n]`"
  else if l.startsWith "frameUpd " then
    match parseFactors (l.drop 9).toString >>= commonAxis with
    | some (ax, as) =>
        match frameUpdAt D ax as with
        | some s => .ok s
        | none   => refuse "address out of range"
    | none => refuse "bad factor list"
  else if l.startsWith "when " then
    match (l.drop 5).toString.splitOn ":" with
    | [par, body] =>
        match (unbracket ((par.trim).drop 1).toString).toNat?, (body.trim.startsWith "frameUpd ") with
        | some p, true =>
            match parseFactors ((body.trim).drop 9).toString >>= commonAxis with
            | some (ax, as) =>
                match condFrameAt D [p] ax as with
                | some s => .ok s
                | none   => refuse "address out of range"
            | none => refuse "bad factor list"
        | _, _ => refuse "expected `when c[n]: frameUpd …`"
    | _ => refuse "expected `when c[n]: …`"
  else refuse "unknown statement"

/-! ## §5. The whole file. -/

/-- **THE PARSE.**  `codes:` then `program:`; anything else is refused. -/
def parseFile (src : String) : Except String (QecDecl × List QecStmtS) := do
  let ls := logicalLines src
  let mut fams : List BlockFamily := []
  let mut stmts : List QecStmtS := []
  let mut sect : String := ""
  for (n, l) in ls do
    if l == "codes:" then sect := "codes"
    else if l == "program:" then sect := "program"
    else if sect == "codes" then
      match parseFamily l with
      | .ok f => fams := fams ++ [f]
      | .error e => throw s!"line {n}: {e}"
    else if sect == "program" then
      match parseStmt ⟨fams⟩ l with
      | .ok s => stmts := stmts ++ [s]
      | .error e => throw s!"line {n}: {e}"
    else throw s!"line {n}: text before any section header — expected `codes:` or `program:`"
  if fams.isEmpty then throw "no `codes:` section — a .qec file must declare its code blocks"
  return (⟨fams⟩, stmts)

end FormalRV.QEC.Surface.Parser
