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
import FormalRV.QEC.CodeDimension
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

/-- Build the code named by a construction and a distance. -/
def codeOfName (nm : String) (d : Nat) : Option CSSCode :=
  if nm == "rotatedSurface" then some (Codes.Surface.rotatedSurface d)
  else if nm == "steane" then some steaneCSS
  else if nm == "lp39" then some Codes.LP.CostModel.lp39
  else none

/-- **`NAME[[n,k,d]]` — THE STANDARD CODE-PARAMETER NOTATION, AND IT IS CHECKED.**

The declared `n` and `k` are verified against the constructed code: `n` against `CSSCode.n`, `k`
against `CodeDimension.derivedK` (`n − rank hx − rank hz`).  A file that misstates either is
REFUSED, so `[[n,k,d]]` is a claim the parser holds you to rather than a comment.

⚠ **`d` IS NOT CHECKED.**  Computing a code distance is a minimum-weight search, far beyond what a
parser may do; for `rotatedSurface` it is the CONSTRUCTOR argument so it is true by construction,
but for `steane` and `lp39` it is taken on trust.  Write `?` where the distance is not established
— `lp39` is `[[39,7,?]]` in this tree, whose own header writes `[[39, 7, ·]]`. -/
def parseCode (s : String) : Except String (CSSCode × Nat) :=
  match s.trim.splitOn "[[" with
  | [nm, rest] =>
      let inner := (rest.trim.dropRight 2)
      match inner.splitOn "," with
      | [nS, kS, dS] =>
          match nS.trim.toNat?, kS.trim.toNat? with
          | some n, some k =>
              let d := (dS.trim.toNat?).getD 0     -- `?` ⇒ 0, unused except by rotatedSurface
              match codeOfName nm.trim d with
              | none => .error s!"unknown code construction `{nm.trim}` — the registry is closed"
              | some c =>
                  if c.n != n then
                    .error s!"declared [[{n},…]] but `{nm.trim}` has n = {c.n}"
                  else if FormalRV.QEC.derivedK c != k then
                    .error s!"declared [[…,{k},…]] but `{nm.trim}` has k = {FormalRV.QEC.derivedK c}"
                  else .ok (c, k)
          | _, _ => .error s!"expected [[n,k,d]] with numeric n and k in `{s}`"
      | _ => .error s!"expected [[n,k,d]] in `{s}`"
  | _ => .error s!"expected standard notation `name[[n,k,d]]` in `{s}`"

/-- Parse one `codes:` line, e.g. `P : 2 x rotatedSurface[[9,1,3]]`. -/
def parseFamily (l : String) : Except String BlockFamily :=
  match l.splitOn ":" with
  | [nm, rhs] =>
      match rhs.trim.splitOn "x" with
      | [cnt, code] =>
          match cnt.trim.toNat? with
          | none => .error s!"bad count in `{l}`"
          | some c => (parseCode code.trim).map (fun (cd, k) => ⟨nm.trim, c, cd, k⟩)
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
  let mut seamOpen : Bool := false          -- is a merge currently open?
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
            -- ⚠ A MERGE JOINS TWO OR MORE LOGICAL QUBITS.  `merge Z[M[0][0]]` is not a surgery —
            -- there is nothing to join to, and no seam is opened.  Refused, not silently accepted.
            if as.length < 2 then
              fail s!"`merge` needs TWO OR MORE logical qubits; got {as.length}. A single-operand merge opens no seam — for idle memory use `extract` alone"
            else match mergeAt D ax as with
              | some st => stmts := stmts ++ [st]; seamOpen := true
              | none    => fail "address out of range"
        | none => fail "bad or mixed-axis factor list"
      else if l.startsWith "extract " then
        -- `extract <addr> rounds=r -> c[lo,hi)` — WHICH patch is being extracted is explicit.
        -- ★ Extraction is per-PATCH: the address selects the block, and the syndrome covers ALL of
        --   that block's checks.  Idle patches extract too, which is why this needs no open seam.
        match (l.drop 8).toString.splitOn "->" with
        | [lhs, rng] =>
            match (lhs.trim.splitOn " ").filter (fun x => !x.trim.isEmpty) with
            | [tgt, r] =>
                match parseAddr tgt, parseRounds r, parseCRange rng with
                | some a, some rr, some cr =>
                    match QecDecl.codeOf D a with
                    | none => fail s!"`extract` names an address in no declared family"
                    | some cd =>
                        if !(QecDecl.addrOK D a) then fail "extract address out of range"
                        else if cr.hi - cr.lo != rr * checkCount cd then
                          fail s!"syndrome range c[{cr.lo},{cr.hi}) holds {cr.hi - cr.lo} bits but {rr} rounds x {checkCount cd} checks needs {rr * checkCount cd}"
                        else
                          stmts := stmts ++ [extractK rr]; rngs := rngs ++ [cr]
                          lastExtract := some cr
                | _, _, _ => fail "expected `extract addr rounds=n -> c[lo,hi)`"
            | _ => fail "expected `extract addr rounds=n -> c[lo,hi)`"
        | _ => fail "expected `extract addr rounds=n -> c[lo,hi)`"
      else if l == "split" then
        -- ⚠ `split` CLOSES a seam, so there must be one open.
        if !seamOpen then fail "`split` with no open seam — a `merge` must precede it"
        else stmts := stmts ++ [splitK]; seamOpen := false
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
