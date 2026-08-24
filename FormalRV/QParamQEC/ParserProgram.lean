/-
  FormalRV.QParamQEC.ParserProgram
  ──────────────────────────────────
  **THE `program[...]` SECTION — merge/split as first-class objects, with their ancillas.**

  Split out of `Parser.lean` so the lexical layer stays readable.

  ## The grammar this adds, and why each piece is load-bearing

      program[q: 2, c: 24, anc: 10]:
        alloc anc[0,10)
        rotatedSurface[[18,1,3]] T0 = merge Z[P[0][0]] Z[P[1][0]] with anc[0,10)
        extract T0[0][0] rounds=3 -> c[0,24)
        Z[P[0][0]] Z[P[1][0]] = split T0
        decode rounds=3 c[0,24)

  ★★ **A MERGE CREATES A NEW CODE BLOCK, AND IT CONSUMES ANCILLAS.**  Both were invisible in the
  earlier grammar: `merge` produced a statement and nothing else, so the merged code had no name,
  no parameters, and no cost.  Lattice surgery's ancilla region is not a rounding error — it is the
  reason surgery costs anything at all.

  **What is CHECKED:**

  1. `with anc[lo,hi)` must name a range that was `alloc`ed.  An unallocated ancilla range is
     exactly the silent free lunch this language exists to prevent.
  2. The merged block's declared `n` must equal **the sum of its operands' `n`** — a merge
     preserves data qubits; it neither creates nor destroys them.
  3. `split T` must name the OPEN merged block and yield exactly the operands that were merged.
  4. The `program[q:…, c:…, anc:…]` header must MATCH the body: `q` the logical qubits `codes:`
     declares, `c` the highest syndrome bit written, `anc` the total allocated.

  ⚠ **The merged block's `k` and `d` are NOT checked.**  A merged code's parameters need the merged
  stabilizer group, which this surface does not construct.  They are declared and carried, and a
  reader must treat them as the author's claim — unlike `n`, which is verified.
-/
import FormalRV.QParamQEC.Parser

namespace FormalRV.QParamQEC.Parser

open FormalRV.QEC FormalRV.QEC.Parametric FormalRV.QEC.Kernel FormalRV.QParamQEC QecDecl
open FormalRV.PPM.Prog

/-- The `program[q: .., c: .., anc: ..]` header — the resource the file DECLARES it uses. -/
structure Header where
  logical : Nat
  cbits   : Nat
  anc     : Nat
  deriving DecidableEq, Repr

/-- Parse `program[q: 2, c: 24, anc: 10]:`. -/
def parseHeader (l : String) : Option Header :=
  if !(l.startsWith "program[" && l.endsWith "]:") then none else
  let inner := (l.drop 8).toString.dropRight 2
  let fields := (inner.splitOn ",").map String.trim
  let get (k : String) : Option Nat :=
    (fields.find? (fun f => f.startsWith (k ++ ":"))).bind
      (fun f => (f.drop (k.length + 1)).toString.trim.toNat?)
  match get "q", get "c", get "anc" with
  | some q, some c, some a => some ⟨q, c, a⟩
  | _, _, _ => none

/-- **THE MERGED BLOCK'S PARAMETERS, DECLARED — because it cannot be CONSTRUCTED.**

A merged code is not in the registry and cannot be: two `rotatedSurface[[9,1,3]]` patches merge to
`n = 18`, and no `d` gives `rotatedSurface` 18 data qubits.  So the merged block's `[[n,k,d]]` is
read as a DECLARATION, and only `n` is verified — against the sum of the operands' data qubits.

⚠ Its CHECK COUNT is MODELLED as the sum of the operands' checks.  That is a first-order model, not
a derivation: a real merged code gains seam stabilizers and loses boundary ones.  Every syndrome
width taken on a merged block inherits that approximation, and this comment is the only warning a
reader gets — so it is stated here rather than buried. -/
def parseDeclaredParams (s : String) : Except String (String × Nat × Nat) :=
  match s.trim.splitOn "[[" with
  | [nm, rest] =>
      match (rest.trim.dropRight 2).splitOn "," with
      | [nS, kS, _] =>
          match nS.trim.toNat?, kS.trim.toNat? with
          | some n, some k => .ok (nm.trim, n, k)
          | _, _ => .error s!"expected [[n,k,d]] with numeric n and k in `{s}`"
      | _ => .error s!"expected [[n,k,d]] in `{s}`"
  | _ => .error s!"expected `name[[n,k,d]]` in `{s}`"

/-- `anc[0,10)` → a `CRange`.  Shares `parseCRange` by re-tagging the prefix, so there is one
range parser, not two. -/
def parseAncRange (s : String) : Option CRange :=
  let t := s.trim
  if t.startsWith "anc" then parseCRange ("c" ++ (t.drop 3).toString) else none

/-- **THE PARSE.** -/
def parseProgram (src : String) :
    Except String (QecDecl × List QECStmt × List CRange × Header) := do
  let ls := logicalLines src
  let mut fams : List BlockFamily := []
  let mut stmts : List QECStmt := []
  let mut rngs : List CRange := []
  let mut allocd : List CRange := []
  let mut ancTotal : Nat := 0
  let mut hdr : Option Header := none
  let mut sect : String := ""
  let mut openMerge : Option (String × List Addr × Nat) := none
  let mut lastExtract : Option CRange := none
  let mut cbitsHigh : Nat := 0
  for (ln, l) in ls do
    if l == "codes:" then sect := "codes"
    else if l.startsWith "program[" then
      match parseHeader l with
      | some h => hdr := some h; sect := "program"
      | none   => throw s!"line {ln}: expected `program[q: n, c: n, anc: n]:`"
    else if sect == "codes" then
      match parseFamily l with
      | .ok f => fams := fams ++ [f]
      | .error e => throw s!"line {ln}: {e}"
    else if sect == "program" then
      let D : QecDecl := ⟨fams⟩
      if l.startsWith "alloc anc" then
        match parseAncRange (l.drop 6).toString with
        | some r => allocd := allocd ++ [r]; ancTotal := ancTotal + (r.hi - r.lo)
        | none   => throw s!"line {ln}: expected `alloc anc[lo,hi)`"
      -- ★ `syscall magic |T> xN` / `syscall magic |CCZ> xN` — THE MAGIC DRAW.
      -- ⚠ Spelled exactly as `QECStmt.pretty` prints it, so the printed form is readable back.
      --   Before this production existed, `QECStmt.magic` was a node no `.qec` file could contain
      --   and `QECCost.magic` was a column that could only ever read 0.
      else if l.startsWith "syscall magic " then
        match ((l.drop 14).toString.splitOn " ").filter (fun x => !x.trim.isEmpty) with
        | [k, cnt] =>
          let kind : Option MagicKind :=
            if k.trim == "|T>" then some .tState
            else if k.trim == "|CCZ>" then some .cczState
            else none
          let n : Option Nat :=
            if cnt.trim.startsWith "x" then ((cnt.trim.drop 1).toString.trim).toNat? else none
          match kind, n with
          | some kk, some nn =>
            if nn == 0 then
              throw s!"line {ln}: `syscall magic` draws ZERO states — a draw of nothing is not a draw"
            else stmts := stmts ++ [magicStmt kk nn]
          | _, _ => throw s!"line {ln}: expected `syscall magic |T> xn` or `syscall magic |CCZ> xn`"
        | _ => throw s!"line {ln}: expected `syscall magic |T> xn` or `syscall magic |CCZ> xn`"
      else if l.startsWith "extract " then
        match (l.drop 8).toString.splitOn "->" with
        | [lhs, rng] =>
          match (lhs.trim.splitOn " ").filter (fun x => !x.trim.isEmpty) with
          | [tgt, r] =>
            match parseAddr tgt, parseRounds r, parseCRange rng with
            | some a, some rr, some cr =>
              let ck : Option Nat :=
                match QecDecl.codeOf D a with
                | some cd => if QecDecl.addrOK D a then some (checkCount cd) else none
                | none => match openMerge with
                          | some (nm, _, mc) => if a.family == nm then some mc else none
                          | none => none
              match ck with
              | none => throw s!"line {ln}: `extract` names `{a.family}`, which is neither a declared family nor the open merged block"
              | some c0 =>
                if cr.hi - cr.lo != rr * c0 then
                  throw s!"line {ln}: syndrome range holds {cr.hi - cr.lo} bits but {rr} rounds x {c0} checks needs {rr * c0}"
                else
                  stmts := stmts ++ [extractStmt rr]
                  rngs := rngs ++ [cr]
                  lastExtract := some cr
                  cbitsHigh := max cbitsHigh cr.hi
            | _, _, _ => throw s!"line {ln}: expected `extract addr rounds=n -> c[lo,hi)`"
          | _ => throw s!"line {ln}: expected `extract addr rounds=n -> c[lo,hi)`"
        | _ => throw s!"line {ln}: expected `extract addr rounds=n -> c[lo,hi)`"
      else if l.startsWith "decode " then
        match ((l.drop 7).toString.splitOn " ").filter (fun x => !x.trim.isEmpty) with
        | [r, rng] =>
          match parseRounds r, parseCRange rng with
          | some rr, some cr =>
            if lastExtract != some cr then
              throw s!"line {ln}: `decode` reads a range the preceding `extract` did not write"
            else stmts := stmts ++ [decodeStmt rr]
          | _, _ => throw s!"line {ln}: expected `decode rounds=n c[lo,hi)`"
        | _ => throw s!"line {ln}: expected `decode rounds=n c[lo,hi)`"
      else if (l.splitOn " = split ").length == 2 then
        match l.splitOn " = split " with
        | [lhsF, blk] =>
          match openMerge with
          | none => throw s!"line {ln}: `split {blk.trim}` with no open merged block"
          | some (nm, mergedAs, _) =>
            if blk.trim != nm then
              throw s!"line {ln}: `split {blk.trim}` but the open merged block is `{nm}`"
            else match parseFactors lhsF >>= commonAxis with
              | some (_, as) =>
                if as != mergedAs then
                  throw s!"line {ln}: `split` must yield exactly the operands that were merged"
                else
                  stmts := stmts ++ [splitStmt]
                  openMerge := none
              | none => throw s!"line {ln}: bad factor list on the left of `= split`"
        | _ => throw s!"line {ln}: expected `<factors> = split <block>`"
      else if (l.splitOn " = merge ").length == 2 then
        match l.splitOn " = merge " with
        | [decl, rhs] =>
          match (decl.trim.splitOn " ").filter (fun x => !x.trim.isEmpty) with
          | [ty, nm] =>
            match rhs.splitOn " with " with
            | [fs, ancS] =>
              match parseFactors fs >>= commonAxis, parseAncRange ancS with
              | some (ax, as), some ar =>
                if as.length < 2 then
                  throw s!"line {ln}: `merge` needs TWO OR MORE logical qubits; got {as.length}"
                else if !(allocd.contains ar) then
                  throw s!"line {ln}: `with anc[{ar.lo},{ar.hi})` names ancillas that were never `alloc`ed"
                else match parseDeclaredParams ty, mergeAt D ax as with
                  | .error e, _ => throw s!"line {ln}: {e}"
                  | _, none => throw s!"line {ln}: address out of range"
                  | .ok (_, mn, _), some st =>
                    -- ⚠ SUM OVER DISTINCT PATCHES, NOT OPERANDS.  An INTRA-block merge joins two
                    -- logical qubits of ONE block: the data qubits are counted once, because
                    -- merging two logicals inside a block adds no data.  Summing per operand
                    -- double-counted it, and the `n` check above is what caught that.
                    let patches := (as.map (fun a => (a.family, a.block))).eraseDups
                    let opCodes := patches.filterMap (fun (f, b) => QecDecl.codeOf D ⟨f, b, 0⟩)
                    let dataSum := (opCodes.map CSSCode.n).foldl (· + ·) 0
                    let checkSum := (opCodes.map checkCount).foldl (· + ·) 0
                    if mn != dataSum then
                      throw s!"line {ln}: merged block declared n = {mn} but its operands hold {dataSum} data qubits — a merge preserves data"
                    else
                      stmts := stmts ++ [st]
                      openMerge := some (nm.trim, as, checkSum)
              | _, _ => throw s!"line {ln}: expected `<factors> with anc[lo,hi)`"
            | _ => throw s!"line {ln}: expected `... with anc[lo,hi)`"
          | _ => throw s!"line {ln}: expected `<code[[n,k,d]]> <name> = merge ...`"
        | _ => throw s!"line {ln}: expected `<code[[n,k,d]]> <name> = merge ...`"
      -- ★★ A `resource` LINE IS SKIPPED HERE BECAUSE ANOTHER READER OWNS IT.
      --   `QParamSpecQEC.Spec.parseResource` reads the same file for it, exactly as the `.prog`
      --   rail splits `define`/`assumes` between two readers.  ⚠ SKIPPED IS NOT DROPPED: the
      --   spec layer refuses a file whose declared cost disagrees with the compiled one, and
      --   `resourceKeysPresent` refuses to call a file that declares NOTHING evidence.
      else if l.startsWith "resource" then pure ()
      else throw s!"line {ln}: unknown statement `{l}`"
    else throw s!"line {ln}: text before any section header"
  if fams.isEmpty then throw "no `codes:` section — a .qec file must declare its code blocks"
  match hdr with
  | none => throw "no `program[q:…, c:…, anc:…]:` header"
  | some h =>
    let qDecl := (fams.map (fun f => f.count * f.k)).foldl (· + ·) 0
    if h.logical != qDecl then
      throw s!"header says q: {h.logical} but `codes:` declares {qDecl} logical qubits"
    else if h.cbits != cbitsHigh then
      throw s!"header says c: {h.cbits} but the body writes syndrome up to bit {cbitsHigh}"
    else if h.anc != ancTotal then
      throw s!"header says anc: {h.anc} but the body allocates {ancTotal} ancilla qubits"
    else return (⟨fams⟩, stmts, rngs, h)

end FormalRV.QParamQEC.Parser
