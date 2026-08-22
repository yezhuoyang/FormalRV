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
import FormalRV.QEC.Codes.LiftedProduct.LPSurgeryCostModel
import FormalRV.QParamSpec.Core.SourceLoad

namespace FormalRV.QEC.Surface.Parser

open FormalRV.QEC FormalRV.QEC.Parametric FormalRV.QEC.Kernel FormalRV.QEC.Surface QecDecl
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
  -- ★ A MULTI-LOGICAL BLOCK.  `lp39` is [[39,7,·]]: SEVEN logical qubits in ONE block, whose
  -- X-weights are [6,4,4,4,6,4,10].  It is in the registry precisely so the corpus can exercise
  -- "which logical qubit in which block" — the case a k=1 code cannot show.
  else if nm == "lp39" then some (Codes.LP.CostModel.lp39, 7)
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

/-- A classical range `c[lo,hi)` — where a seam's syndrome data is stored. -/
structure CRange where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

/-- `c[0,24)` → `⟨0,24⟩`. -/
def parseCRange (s : String) : Option CRange :=
  let t := s.trim
  if !(t.startsWith "c[" && t.endsWith ")") then none else
  match ((t.drop 2).dropRight 1).toString.splitOn "," with
  | [a, b] => match a.trim.toNat?, b.trim.toNat? with
              | some lo, some hi => if lo < hi then some ⟨lo, hi⟩ else none
              | _, _ => none
  | _ => none

/-- `rounds=3` → `3`. -/
def parseRounds (s : String) : Option Nat :=
  if s.trim.startsWith "rounds=" then (s.trim.drop 7).toString.toNat? else none

/-! ## §5. The whole file — and the two syndrome checks.

★★ **WHERE THE SYNDROME GOES IS EXPLICIT, AND CHECKED.**  `extract rounds=r -> c[lo,hi)` names the
classical bits the syndrome is written to, and `decode rounds=r c[lo,hi)` names the bits the decoder
reads.  Two conditions are enforced, and both are real:

1. **WIDTH.**  `hi − lo` must equal `r × checks(code)` — one bit per stabilizer check per round.
   `Kernel/Gadgets.lean:60` computes the same quantity as `r.eval env * P.checksPerRound k d`, so
   the number is not invented here.  A range of the wrong size is a parse error.
2. **DECODE READS WHAT EXTRACT WROTE.**  A `decode` must name the range of the `extract` before it.
   Decoding a range nobody wrote, or a different one, is a parse error — the file-level analogue of
   `Discipline.decodeBeforeFeedforward`, which forbids a conditional running on undecoded syndrome.

⚠ The range does NOT reach `KStmt`: it has no field for it, and widening `extract`/`decode` would
touch 39 files including the discipline and resource theorems.  So the range is CHECKED here and
returned alongside; it is not silently dropped, and the checks are what give it force.
-/

/-- **THE PARSE.**  `codes:` then `program:`; anything else is refused. -/
def parseFile (src : String) : Except String (QecDecl × List KStmt × List CRange) := do
  let ls := logicalLines src
  let mut fams : List BlockFamily := []
  let mut stmts : List KStmt := []
  let mut rngs : List CRange := []
  let mut sect : String := ""
  let mut seamChecks : Option Nat := none   -- checks/round of the code the open seam is on
  let mut lastExtract : Option CRange := none
  for (n, l) in ls do
    let fail (e : String) : Except String Unit := throw s!"line {n}: {e}"
    if l == "codes:" then sect := "codes"
    else if l == "program:" then sect := "program"
    else if sect == "codes" then
      match parseFamily l with
      | .ok f => fams := fams ++ [f]
      | .error e => fail e
    else if sect == "program" then
      let D : QecDecl := ⟨fams⟩
      if l.startsWith "merge " then
        match parseFactors (l.drop 6).toString >>= commonAxis with
        | some (ax, as) =>
            match mergeAt D ax as, as.head? >>= (fun a => QecDecl.codeOf D a) with
            | some st, some cd => stmts := stmts ++ [st]; seamChecks := some (checkCount cd)
            | _, _ => fail "address out of range"
        | none => fail "bad or mixed-axis factor list"
      else if l.startsWith "extract " then
        match (l.drop 8).toString.splitOn "->" with
        | [r, rng] =>
            match parseRounds r, parseCRange rng, seamChecks with
            | some rr, some cr, some ck =>
                if cr.hi - cr.lo != rr * ck then
                  fail s!"syndrome range c[{cr.lo},{cr.hi}) holds {cr.hi - cr.lo} bits but {rr} rounds x {ck} checks needs {rr * ck}"
                else
                  stmts := stmts ++ [extractK rr]; rngs := rngs ++ [cr]; lastExtract := some cr
            | _, _, none => fail "`extract` before any `merge` — no seam is open"
            | _, _, _ => fail "expected `extract rounds=n -> c[lo,hi)`"
        | _ => fail "expected `extract rounds=n -> c[lo,hi)`"
      else if l == "split" then stmts := stmts ++ [splitK]
      else if l.startsWith "decode " then
        let parts := ((l.drop 7).toString.splitOn " ").filter (fun x => !x.trim.isEmpty)
        match parts with
        | [r, rng] =>
            match parseRounds r, parseCRange rng with
            | some rr, some cr =>
                if lastExtract != some cr then
                  fail s!"`decode` reads c[{cr.lo},{cr.hi}) but the preceding `extract` wrote a different range (or none)"
                else stmts := stmts ++ [decodeK rr]
            | _, _ => fail "expected `decode rounds=n c[lo,hi)`"
        | _ => fail "expected `decode rounds=n c[lo,hi)`"
      else fail s!"unknown statement `{l}`"
    else fail "text before any section header — expected `codes:` or `program:`"
  if fams.isEmpty then throw "no `codes:` section — a .qec file must declare its code blocks"
  return (⟨fams⟩, stmts, rngs)

end FormalRV.QEC.Surface.Parser
