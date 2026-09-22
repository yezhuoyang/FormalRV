/-
  FormalRV.QParamQEC.File
  ───────────────────────
  **THE PARAMETRIC `.qec` READER — text in, a `QECProg` out.  Loops stay loops.**

  `ParserProgram.parseProgram` reads a `.qec` into `List QECStmt`.  That single choice is what cost
  this layer everything: one layer down, `QECProg` (`QEC/Kernel/Syntax.lean:241`) has a real
  `forRange`, and `Kernel/Resource.lean` carries fifteen cost columns over it — `progCycles`,
  `progMerges`, `progMagic`, `progPeakTiles`, `progChecks`, … — each with an EXACT `sumOver`/
  `maxOver` loop arm, each proved.  A flat list cannot reach any of them, which is why
  `60_GE2021.qec` is 11,082 unrolled lines.

  This module is the reader that reaches them.

  ## ★★ ZERO NEW CONSTRUCTORS

  `QECProg` gains nothing.  `if` and a gadget `call` are DERIVED, not added:

  * **`if g:`** is `forRange` over a 0/1 bound.  `IdxExpr.sub` is `Nat` monus
    (`Parametric/Syntax.lean:58`), so `ltI x y = 1 - (1 - (y - x))` is an Iverson bracket in the
    arithmetic the type already has, and `cost (if g: A) = g * cost A` — EXACT, not a ceiling.
  * **`g(e₁,…,e_k)`** is `k` nested ONE-TRIP `forRange`s binding the formals, under `k` more that
    SNAPSHOT the arguments in the caller's scope first.  `sumOver s 1 f = f s`, so the cost of a
    call IS the cost of its body with the formals bound.  No inliner, no fuel, no substitution
    lemma, and nothing that can silently expand to `.skip`.

  ⚠ Adding constructors instead was the first design, and it was WRONG for a reason worth keeping:
  `ShorD25.Column` (`ShorD25.lean:359`) is a structure with fields `val`, `seq_add`, `loop_exact`
  **and nothing else**, so a new `QECProg` arm leaves every `Column` instance in the tree silently
  UNCONSTRAINED on that arm.  A constructor no `Column` law mentions is a node that may cost
  anything.  The blast radius was never churn; it was vacuity.

  ## The `#`-prefixed binder is UNWRITABLE, by construction

  Desugared binders are named `#g<line>`, `#a<line>$<k>`, …  `clean` strips everything from `#` to
  end of line, so **no source line can name one** and no user index can capture it.  Same device as
  `.qppm`'s `idxVar = "#i"`.

  ## ⚠ WHAT IS CHECKED AT A PARAMETER POINT, AND WHY IT MUST BE

  Under a loop, `c:`/`anc:` totals and address ranges are `IdxExpr`.  **Normalising two `IdxExpr`s
  to compare them is UNSOUND** — `.sub` is truncated, so `IdxExpr` is not a ring and `(a-b)+b ≠ a`
  whenever `b > a`.  So those checks are done by EVALUATION at the file's declared `witness` points.
  That is a spot-check and is written down as one; `≥ 1` point is a parse condition so it can never
  be vacuous, and the file names the points it is honest at.
-/
import FormalRV.QParamQEC.ParserProgram
import FormalRV.QParamQEC.IdxRead
-- ★ The COUNTED columns the `resource` obligation (§14b) compares against.  Imported explicitly:
--   the check must use the canonical columns, never a private re-count.
import FormalRV.QEC.Kernel.Resource
import FormalRV.QEC.Kernel.DecodeColumn
-- ★★ `ppmrank` — `dim⟨L⟩`, the HONEST operator count of a parallel seam.  A rank needs `GF2Rank`,
--   which `Kernel/Resource.lean` may not import (its documented invariant is `Kernel.Syntax` only),
--   so the column lives in `Semantics/BatchRank.lean` and is imported here.  Verified: no cycle.
import FormalRV.QEC.Semantics.BatchRank

namespace FormalRV.QParamQEC.File

open FormalRV.QEC FormalRV.QEC.Parametric FormalRV.QEC.Kernel FormalRV.QParamQEC QecDecl
open FormalRV.PPM.Prog FormalRV.QParamQEC.Parser

/-! ## §0. ★★ THE ONE SPLITTER — DEPTH-COUNTING, AND EVERY SPLIT IN THIS FILE USES IT.

⚠⚠ **A SEPARATOR INSIDE BRACKETS IS NOT A SEPARATOR — AND THAT IS TRUE OF THE SPACE, NOT JUST THE
COMMA.**  This file used to define a depth-counting splitter for `,` (because `witness n=2,
tSynth=[0,0,1]` and `when parity[c[i], c[j]]` carry commas that belong to a bracketed sub-term) and
then split on `" "` with `String.splitOn` at EIGHT sites.  The hazard is identical:

    decode  rounds=3   c[48*i, 48*i+48)

has a space after the comma, inside the range, so a plain space-split yields THREE tokens —
`rounds=3`, `c[48*i,`, `48*i+48)` — and the `decode` production, which expects two, refuses.

**That refused NINE of the ten hand-written `FormalRV/QEC/Examples`.**  And it refused the tenth,
`19_wrong_resource_control`, for the SAME reason — so the corpus's one NEGATIVE CONTROL was passing
while testing nothing: it is supposed to be refused because `extracts: 5` contradicts a loop that
extracts `r` times, and it was actually being refused for a space.  A control refused for the wrong
reason is indistinguishable from a control that works, and it stays that way until something else
starts passing.

★ So there is ONE splitter, it counts depth over `[` and `(`, and both the comma sites and the
whitespace sites call it.  A run of spaces yields empty pieces, which every caller already filters. -/

/-- Split `s` at occurrences of `sep` that are at BRACKET DEPTH ZERO.

⚠ `[`/`(` both open and `]`/`)` both close, deliberately: a half-open range is written `c[lo,hi)`,
opening with `[` and closing with `)`, and a splitter that insisted the kinds match would count it
as forever-open and never cut again. -/
def splitTop (sep : Char) (s : String) : List String :=
  let st := s.toList.foldl
    (fun (acc : List String × String × Nat) c =>
      let out := acc.1
      let cur := acc.2.1
      let d   := acc.2.2
      if c == '[' || c == '(' then (out, cur.push c, d + 1)
      else if c == ']' || c == ')' then (out, cur.push c, d - 1)
      else if c == sep && d == 0 then (out ++ [cur], "", d)
      else (out, cur.push c, d))
    ([], "", 0)
  (st.1 ++ [st.2.1]).map String.trim

/-- Top-level whitespace tokens: `splitTop ' '` with the empty pieces a run of spaces leaves
dropped.  This is what every `splitOn " "` in this file used to be. -/
def wsTop (s : String) : List String :=
  (splitTop ' ' s.trim).filter (fun x => !x.trim.isEmpty)

/-! ## §0c. ★★★ THE STABILIZER GROUP AND LOGICAL BASIS, WRITTEN DOWN.

**Owner, 2026-08-25:** *"design a syntax that allows the user to specify the Stabilizer group and
Logical basis of the code.  The syntax should be very basic Stabilizer with index, e.g. `X[1]Z[2]`."*

    codes:
      Surface [[9,1,3]]:
        stab    X[0]X[1]X[3]X[4]
        stab    Z[0]Z[1]Z[3]Z[4]
        logX[0] X[0]X[3]X[6]
        logZ[0] Z[0]Z[1]Z[2]

★ THE INDEX IS A **PHYSICAL QUBIT**, not `family[block][logical]`.  A stabilizer lives inside ONE
code block, so the two-level address the program surface uses has nothing to address here.

## ⚠⚠ WHY THIS IS NOT `CSSCode`

`CSSCode` is `n`, `hx`, `hz` — its generators are matrix ROWS, so each is pure-X or pure-Z.  The
owner's own example `X[1]Z[2]` is MIXED and no row can hold it.  A declared group is therefore its
own object, and CSS is the CHECKABLE SPECIAL CASE: when every generator is homogeneous, the
declaration can be compared against the registry's matrices.

## ★★ WHAT MAKES THIS A CLAIM RATHER THAN A COMMENT

A stabilizer group nobody checks is decoration, and this file has paid for decoration repeatedly.
`stabOK` refuses a declaration that is not a stabilizer group:

  · every index is `< n`;
  · generators COMMUTE pairwise — mixed factors make this a real symplectic test, not a formality;
  · every logical COMMUTES with every generator;
  · `logX[j]` ANTICOMMUTES with `logZ[j]`, and COMMUTES with `logZ[i]` for `i ≠ j` — this is what
    makes the pair a BASIS rather than two arbitrary operators;
  · exactly `k` of each logical are declared, and `n - k` generators.

⚠ INDEPENDENCE IS **NOT** CHECKED.  `n - k` generators that are not independent generate a smaller
group, and deciding that needs GF(2) rank over a symplectic representation this section does not
build.  The count is checked, the independence is not, and that is stated rather than implied. -/

/-- One Pauli factor on a PHYSICAL qubit — `X[1]`. -/
abbrev PFac := PKind × Nat

/-- A Pauli operator as written: `X[1]Z[2]`.  ⚠ NO SIGN.  `LTarget` has no sign either
(`PPM_TO_SURGERY.md` §4), so admitting one here would let a file state a phase nothing downstream
can carry. -/
abbrev PauliW := List PFac

/-- `X[1]Z[2]` → `[(x,1), (z,2)]`.  ⚠ TOTAL: a trailing or malformed factor is `none`, never a
silently shorter operator — a stabilizer missing a factor still commutes with plenty. -/
def parsePauliW (s : String) : Option PauliW :=
  let t := s.trim
  if t.isEmpty then none else
  -- ⚠ FUEL, and it is the STRING'S LENGTH — every factor consumes at least `P[` `]`, so the list
  --   cannot be longer than the input.  A structural recursion is not available here because the
  --   tail comes from `dropWhile`, which Lean cannot see as a subterm.
  let rec go : Nat → List Char → Option PauliW
    | 0, _ => none
    | _, [] => some []
    | f + 1, c :: rest =>
        let k : Option PKind :=
          if c == 'X' then some PKind.x else if c == 'Z' then some PKind.z
          else if c == 'Y' then some PKind.y else none
        match k with
        | none => none
        | some kind =>
          match rest with
          | '[' :: more =>
              let idxS := String.ofList (more.takeWhile (fun d => d != ']'))
              let after := more.dropWhile (fun d => d != ']')
              match idxS.toNat?, after with
              | some i, _ :: tl => (go f tl).map (fun r => (kind, i) :: r)
              | _, _ => none
          | _ => none
  go (t.length + 1) t.toList

/-- Do two Pauli operators commute?  ★ Count the positions where BOTH act and their kinds DIFFER;
they commute iff that count is even.  This is the symplectic form, and it is why a mixed generator
needs a real test rather than "same axis, therefore fine". -/
def commutes (a b : PauliW) : Bool :=
  ((a.filter (fun f => b.any (fun g => g.2 == f.2 && g.1 != f.1))).length) % 2 == 0

/-- One line of a `stab` block: `stab X[0]X[1]`, `logX[0] X[…]`, `logZ[0] Z[…]`. -/
inductive StabLine where
  | gen  (p : PauliW)
  | lx   (j : Nat) (p : PauliW)
  | lz   (j : Nat) (p : PauliW)

def parseStabLine (l : String) : Option StabLine :=
  let t := l.trim
  if t.startsWith "stab " then (parsePauliW ((t.drop 5).toString)).map StabLine.gen
  else
    let idxOf (kw : String) : Option (Nat × String) :=
      if !t.startsWith (kw ++ "[") then none else
      -- ⚠⚠ UP TO THE **FIRST** `]`, NOT `splitOn "]"`.  The body is a Pauli operator and is FULL of
      --   brackets — `logX[0] X[0]X[1]X[2]` splits into FIVE pieces, so the two-piece match failed
      --   and the whole block was refused with a message about its shape.  Fourth instance of this
      --   exact defect in this file (`parseRegDecl`, `splitProgHeader`, `parseRangeE`'s siblings).
      let rest := ((t.drop (kw.length + 1)).toString).toList
      let jS := String.ofList (rest.takeWhile (fun d => d != ']'))
      match jS.trim.toNat?, rest.dropWhile (fun d => d != ']') with
      | some j, _ :: tl => some (j, String.ofList tl)
      | _, _ => none
    match idxOf "logX" with
    | some (j, b) => (parsePauliW b).map (StabLine.lx j)
    | none =>
      match idxOf "logZ" with
      | some (j, b) => (parsePauliW b).map (StabLine.lz j)
      | none => none

/-- A code's declared group and logical basis. -/
structure StabDecl where
  stabs : List PauliW := []
  logX  : List (Nat × PauliW) := []
  logZ  : List (Nat × PauliW) := []

/-- Kind-blind support of a Pauli word as a bitmask over ONE block's physical qubits.  ⚠ UNION:
cancellation is invisible, so this OVER-approximates.  For a refusal criterion that is the safe
direction — it can only refuse more, never accept an overlap.  C12 is what covers the gap.

★ It lives HERE, beside `StabDecl`, and not beside its consumer in §9a, because `BasisMasks` below
is built at `resolveRegs` time — hundreds of lines before C11 ever runs. -/
def suppMask (p : PauliW) : Nat := p.foldl (fun m f => m ||| (1 <<< f.2)) 0

/-- **★★★ THE LOGICAL BASIS, REDUCED TO THE ONE THING A PHYSICAL-SUPPORT CHECK READS.**

For each axis, `(logical index, support MASK over the block's physical qubits)`.  That is the ENTIRE
content C11 (`obBatchDisjoint`) extracts from a `StabDecl`: `logRep` then `suppMask`, and nothing
else in this file ever looked at a register's basis.

⚠⚠ **WHY THIS IS A SEPARATE TYPE AND NOT JUST `StabDecl`, AND IT IS NOT AN OPTIMISATION.**

* A REGISTRY-supplied basis (§0d) is STORED as `Nat` bitsets — `LP20BasisImport.lean`'s
  `lp20Imported_lxBits` — so on that path the mask IS the datum.  Building `BasisMasks` from it is a
  `zipIdx`: MEASURED 5 ms for `lp20`'s 1224 logicals.  Decoding the same basis into `PauliW`
  (`List (PKind × Nat)`, mean weight 411) costs 16.7 s and 1.37M cons cells, EVERY TIME
  `resolveRegs` runs — once per gadget signature plus once for the program, so ~2.5 min for an
  eight-gadget file, for identical data.  Lean is call-by-value and there is no memo table here, so
  that cost is not avoidable by hoisting into a `def` unless the `def` is nullary and unconditional,
  which would make EVERY importer pay it.  The mask form removes the question.
* It is also FASTER where the basis is written by hand, for free: C11 at seam width `t = 64` costs
  257 ms through `PauliW` and 1 ms on the masks (MEASURED, 250×).  At Cain–Xu's `t ≈ 894`, per
  obligation per unrolled witness environment, and `envCap` admits 4096 environments — so this is
  load-bearing at paper scale, not a nicety.
* And it is LOSSLESS on what C11 consumes: `suppMask (wordOfBits kd n m) = m` was MEASURED for all
  1224 `lp20` logX and all 1224 logZ.  ⚠ The decode is the LOSSY direction, not this one — a
  `PauliW` built by `(List.range n).filterMap …` silently drops a bit at index ≥ n.

⚠ The GROUP does not come along, and it is not missing: `FamilyE.code : CSSCode` already carries
`hx`/`hz`, which is what `obMergedN` and the resource columns read.  `StabDecl` survives untouched
as the DECLARED, `stabOK`-checked object on `CodeType`, and `Render` still prints from it. -/
structure BasisMasks where
  /-- `logX[j]`'s physical support, as a bitmask.  ⚠ Positional entry `(j, mask)`, NOT an array
  indexed by `j`: a written block may declare its logicals in any order. -/
  x : List (Nat × Nat) := []
  /-- `logZ[j]`'s physical support, as a bitmask. -/
  z : List (Nat × Nat) := []

/-- A WRITTEN block's basis, as masks.  ⚠ Runs only on a block `stabOK` has already accepted, so
every index is `< n` and the two lists are exactly `0 … k−1`. -/
def BasisMasks.ofDecl (d : StabDecl) : BasisMasks :=
  ⟨d.logX.map (fun p => (p.1, suppMask p.2)), d.logZ.map (fun p => (p.1, suppMask p.2))⟩

/-- The support of the DECLARED representative of `axis` on logical `j`.

⚠ `none` must REFUSE, and it is REACHABLE: `stabOK` checks the LENGTH of `logX`/`logZ` against `k`
and — before the index-set clause was added — not that the written indices are a permutation of
`0 … k−1`, so a lookup here can genuinely fail.  Any caller treating "no representative" as "empty
support" would silently call an overlapping pair DISJOINT.

★ The `.y` arm ORs the two masks, which is exactly what the `PauliW` form did: `logRep`'s `.y` arm
returned `px ++ pz`, whose `suppMask` is `maskX ||| maskZ`. -/
def BasisMasks.rep (b : BasisMasks) (ax : PKind) (j : Nat) : Option Nat :=
  match ax with
  | .x => (b.x.find? (fun p => p.1 == j)).map Prod.snd
  | .z => (b.z.find? (fun p => p.1 == j)).map Prod.snd
  | .y => do let mx ← (b.x.find? (fun p => p.1 == j)).map Prod.snd
             let mz ← (b.z.find? (fun p => p.1 == j)).map Prod.snd
             pure (mx ||| mz)

/-- **A DECLARED GROUP AS A `CSSCode`, when every generator is homogeneous.**

★ This is what makes the syntax USEFUL rather than documentary: a type the registry does not build
becomes usable the moment the file says what it IS.  `Repetition [[3,1,1]]` with `Z[0]Z[1]`,
`Z[1]Z[2]` is a real code and can now back a register.

⚠ `none` for a MIXED generator, and that is not a gap to paper over: `CSSCode`'s generators are
matrix ROWS, so a row is pure-X or pure-Z by construction.  A mixed group is still CHECKED by
`stabOK` and still carried; what it cannot do is become a `CSSCode`.  Refusing is the honest answer
— inventing an `hx`/`hz` pair for `X[1]Z[2]` would put a DIFFERENT code into the file. -/
def cssOfDecl (n : Nat) (d : StabDecl) : Option CSSCode :=
  let row (p : PauliW) : List Bool := (List.range n).map (fun i => p.any (fun f => f.2 == i))
  let homo (k : PKind) (p : PauliW) : Bool := p.all (fun f => f.1 == k)
  if d.stabs.any (fun p => !(homo PKind.x p) && !(homo PKind.z p)) then none
  else some ⟨n, (d.stabs.filter (homo PKind.x)).map row, (d.stabs.filter (homo PKind.z)).map row⟩

/-- **★★ A DECLARED GROUP MUST MATCH THE CONSTRUCTED ONE.**

This is the anti-vacuity for the whole feature.  Where the registry BUILDS the code, the file's
block and the construction are two independent statements of the same object — so they are compared,
generator by generator, as sets of supports.  A block that agreed with nothing would be a comment
with a keyword in front of it.

⚠ Compared as SETS: `hx`/`hz` fix an order the file has no reason to reproduce, and demanding one
would make a correct declaration fail for the order it was written in. -/
def declMatchesCode (ty : String) (c : CSSCode) (d : StabDecl) : Option String :=
  let suppOf (v : List Bool) : List Nat :=
    v.zipIdx.filterMap (fun p => if p.1 then some p.2 else none)
  let want : List (PKind × List Nat) :=
    c.hx.map (fun r => (PKind.x, suppOf r)) ++ c.hz.map (fun r => (PKind.z, suppOf r))
  let got : List (PKind × List Nat) :=
    d.stabs.map (fun p =>
      ((p.head?.map Prod.fst).getD PKind.z, (p.map Prod.snd)))
  let norm (x : PKind × List Nat) : PKind × List Nat := (x.1, x.2.mergeSort (· ≤ ·))
  let w := want.map norm
  let g := got.map norm
  match w.find? (fun x => !g.contains x) with
  | some x => some s!"`{ty}`: the registry builds a generator the block does not declare — {(match x.1 with | PKind.x => "X" | PKind.z => "Z" | PKind.y => "Y")} on {x.2}"
  | none =>
    match g.find? (fun x => !w.contains x) with
    | some x => some s!"`{ty}`: the block declares a generator the registry does not build — {(match x.1 with | PKind.x => "X" | PKind.z => "Z" | PKind.y => "Y")} on {x.2}"
    | none => none

/-- A Pauli word as a symplectic bit-vector, packed into ONE `Nat`: bit `i` is the `X` part on
qubit `i`, bit `n + i` the `Z` part.  A `Y` sets both — which is what makes the packing faithful. -/
def symVec (n : Nat) (p : PauliW) : Nat :=
  p.foldl (fun acc f =>
    match f.1 with
    | PKind.x => acc ||| (1 <<< f.2)
    | PKind.z => acc ||| (1 <<< (n + f.2))
    | PKind.y => acc ||| (1 <<< f.2) ||| (1 <<< (n + f.2))) 0

/-- GF(2) rank by XOR-basis insertion.  The basis is kept sorted by pivot DESCENDING with distinct
pivots, so reducing a new row against it in one pass IS Gaussian elimination: `xor w b` can only
disturb bits at or below `b`'s pivot, and those pivots are still ahead of us. -/
def gf2Rank (rows : List Nat) : Nat :=
  (rows.foldl (fun basis v =>
    let w := basis.foldl (fun w b => if b != 0 && w.testBit (Nat.log2 b) then w ^^^ b else w) v
    if w == 0 then basis
    else (w :: basis).mergeSort (fun a b => Nat.log2 b ≤ Nat.log2 a)) []).length

/-! ### §0c′.  **DERIVING a declaration from a construction.**

`declMatchesCode` checks a written block against the registry.  This is the other direction: given a
`CSSCode`, produce the block a file would have to write.  The COMPILER needs it — a `.qec` it emits
must now declare the codes it uses, and pasting a group in by hand is exactly the unchecked data
this rail exists to keep out.

★ The logical basis is COMPUTED, not read off the construction: `X̄` spans `ker Hz` modulo the rows
of `Hx`, `Z̄` spans `ker Hx` modulo `Hz`, and the two are then put into symplectic correspondence by
Gram–Schmidt so that `⟨X̄ᵢ, Z̄ⱼ⟩ = δᵢⱼ`.  ⚠ Without that last step the two lists are bases of the
right quotients and NOTHING MORE — `stabOK`'s basis condition rejects them, correctly. -/

/-- Population count, fuel-bounded on the bit width — the physical WEIGHT of a packed support. -/
def popCountN : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | f + 1, x => (x % 2) + popCountN f (x / 2)

/-- Parity of the population count — the GF(2) symplectic form on two CSS supports. -/
def popPar : Nat → Nat → Bool
  | 0, _ => false
  | _ + 1, 0 => false
  | f + 1, x => Bool.xor (x % 2 == 1) (popPar f (x / 2))

/-- Reduce `v` against a basis held with distinct pivots, DESCENDING. -/
def redVec (basis : List Nat) (v : Nat) : Nat :=
  basis.foldl (fun w b => if b != 0 && w.testBit (Nat.log2 b) then w ^^^ b else w) v

/-- Insert a reduced non-zero row, keeping the pivot order the reduction relies on. -/
def insVec (basis : List Nat) (w : Nat) : List Nat :=
  (w :: basis).mergeSort (fun a b => Nat.log2 b ≤ Nat.log2 a)

/-- Row space of `rows`, as a pivot basis. -/
def spanOf (rows : List Nat) : List Nat :=
  rows.foldl (fun bs v => let w := redVec bs v; if w == 0 then bs else insVec bs w) []

/-- Kernel of the matrix whose rows are `rows`, bitmasks over `n` columns.

The elimination runs on the COLUMNS, each tagged with the unit vector it came from: a combination of
columns that reduces to zero is exactly a vector the matrix kills, and its tag is that vector. -/
def kernelOf (n : Nat) (rows : List Nat) : List Nat :=
  let cols : List (Nat × Nat) :=
    (List.range n).map (fun j =>
      (rows.zipIdx.foldl (fun acc p => if p.1.testBit j then acc ||| (1 <<< p.2) else acc) 0,
       1 <<< j))
  (cols.foldl (fun (st : List (Nat × Nat) × List Nat) c =>
      let r := st.1.foldl (fun w b =>
                 if b.1 != 0 && w.1.testBit (Nat.log2 b.1) then (w.1 ^^^ b.1, w.2 ^^^ b.2) else w) c
      if r.1 == 0 then (st.1, st.2 ++ [r.2])
      else ((r :: st.1).mergeSort (fun a b => Nat.log2 b.1 ≤ Nat.log2 a.1), st.2))
    ([], [])).2

/-- Representatives of `ker` modulo `span`, in the order met. -/
def quotOf (ker span : List Nat) : List Nat :=
  (ker.foldl (fun (st : List Nat × List Nat) v =>
      let w := redVec st.1 v
      if w == 0 then st else (insVec st.1 w, st.2 ++ [v]))
    (spanOf span, [])).2

/-- Symplectic Gram–Schmidt: rewrite `xs`/`zs` so that `⟨xᵢ, zⱼ⟩ = δᵢⱼ`.

`none` when no partner exists for some `xᵢ`, which cannot happen for a genuine CSS code — saying so
beats returning lists that quietly fail `stabOK` with a message about the wrong thing. -/
def pairUp (fuel : Nat) (xs0 zs0 : List Nat) : Option (List Nat × List Nat) :=
  let k := xs0.length
  (List.range k).foldl (fun st i =>
    match st with
    | none => none
    | some (xs, zs) =>
      match xs[i]? with
      | none => none
      | some xi =>
        match (List.range k).find? (fun j =>
                i ≤ j && (zs[j]?.map (fun zj => popPar fuel (xi &&& zj))).getD false) with
        | none => none
        | some j =>
          let zi := zs[j]!
          -- ★ the partner moves to slot `i`; every later step leaves slots `< i` alone
          let zs := (zs.set j (zs[i]!)).set i zi
          let xs' := (List.range k).map (fun a =>
            let xa := xs[a]!
            if a != i && popPar fuel (xa &&& zi) then xa ^^^ xi else xa)
          let zs' := (List.range k).map (fun b =>
            let zb := zs[b]!
            if b != i && popPar fuel (xi &&& zb) then zb ^^^ zi else zb)
          some (xs', zs')) (some (xs0, zs0))

/-- **THE BLOCK A FILE MUST WRITE FOR `c`.**  `none` only when the pairing fails. -/
def declOfCode (c : CSSCode) : Option StabDecl :=
  let n := c.n
  let mask (v : List Bool) : Nat :=
    v.zipIdx.foldl (fun acc p => if p.1 then acc ||| (1 <<< p.2) else acc) 0
  let hx := c.hx.map mask
  let hz := c.hz.map mask
  let lx := quotOf (kernelOf n hz) hx
  let lz := quotOf (kernelOf n hx) hz
  if lx.length != lz.length then none else
  match pairUp (n + 1) lx lz with
  | none => none
  | some (lx, lz) =>
    let word (kd : PKind) (m : Nat) : PauliW :=
      (List.range n).filterMap (fun i => if m.testBit i then some (kd, i) else none)
    some { stabs := c.hx.map (fun r => word PKind.x (mask r))
                 ++ c.hz.map (fun r => word PKind.z (mask r)),
           logX  := lx.zipIdx.map (fun p => (p.2, word PKind.x p.1)),
           logZ  := lz.zipIdx.map (fun p => (p.2, word PKind.z p.1)) }

/-- **THE GROUP CHECK.**  `none` is acceptance.

⚠⚠ **THE SIZE TEST IS ON RANK, NOT LENGTH.**  It began as `stabs.length == n - k`, which demands a
*minimal* generating set — and that is wrong for exactly the family this repository targets:
`LP39`'s construction ships **36 checks of GF(2) rank 32**, so a length test refuses the real code
while accepting any 32 rows that happen to be miscopied.  Redundant generators are not a defect in
an LDPC code; they are how it decodes.  Rank accepts the redundancy and still pins the group. -/
def stabOK (ty : String) (n k : Nat) (d : StabDecl) : Option String :=
  let allOps := d.stabs ++ d.logX.map Prod.snd ++ d.logZ.map Prod.snd
  if allOps.any (fun o => o.any (fun f => f.2 ≥ n)) then
    some s!"`{ty}`: a stabilizer or logical names a qubit ≥ n = {n}"
  else if gf2Rank (d.stabs.map (symVec n)) != n - k then
    some s!"`{ty}`: {d.stabs.length} declared generators have GF(2) rank {gf2Rank (d.stabs.map (symVec n))} but [[{n},{k},…]] needs rank n - k = {n - k}"
  else if d.logX.length != k || d.logZ.length != k then
    some s!"`{ty}`: declared {d.logX.length} logX and {d.logZ.length} logZ but k = {k}"
  -- ⚠⚠ **THE INDEX SET, NOT JUST THE COUNT.**  A LENGTH test accepts `logX[0]` written TWICE with
  --   `logX[1]` never declared: the count is right, and index 1 then has NO representative.  That
  --   is not a harmless omission — `BasisMasks.rep` returns `none` for it, and any check that reads a
  --   logical's support (C11's physical-support disjointness) either refuses a legal program or,
  --   if some caller ever treats "no representative" as "empty support", silently calls an
  --   overlapping pair DISJOINT.  Found by an adversarial sweep, not by a passing test.
  else if (List.range k).any (fun j => (d.logX.filter (fun p => p.1 == j)).length != 1) then
    some s!"`{ty}`: the logX indices are not exactly 0…{k-1}, each once — a repeated or missing index leaves a logical with no representative"
  else if (List.range k).any (fun j => (d.logZ.filter (fun p => p.1 == j)).length != 1) then
    some s!"`{ty}`: the logZ indices are not exactly 0…{k-1}, each once — a repeated or missing index leaves a logical with no representative"
  else if !(d.stabs.all (fun a => d.stabs.all (fun b => commutes a b))) then
    some s!"`{ty}`: two generators ANTICOMMUTE — that is not a stabilizer group"
  else if !(allOps.all (fun o => d.stabs.all (fun g => commutes o g))) then
    some s!"`{ty}`: a logical operator does not commute with every generator"
  else
    -- ★ THE BASIS CONDITION.  `X̄ⱼ` must anticommute with `Z̄ⱼ` and commute with every other `Z̄ᵢ`;
    --   without this the two lists are merely operators that happen to commute with the group.
    match d.logX.find? (fun px =>
            d.logZ.any (fun pz =>
              if px.1 == pz.1 then commutes px.2 pz.2 else !commutes px.2 pz.2)) with
    | some px => some s!"`{ty}`: logX[{px.1}] and the logZ basis do not pair — X̄ⱼ must ANTICOMMUTE with Z̄ⱼ and COMMUTE with every other Z̄ᵢ"
    | none => none

/-! ## §0b. ★★★ TYPED REGISTERS — `codes:` LISTS TYPES, AND EVERY UNIT DECLARES ITS OWN BLOCKS.

**Owner, 2026-08-24:** *"Gadget shouldn't be able to call the global logical qubit block. In Code,
only specify code types, but not naming anything … in each gadget declaration, add a parameter,
declare what code type is used, and how many of them, what is the name of them."*

`codes:` used to read `P : 2*n x rotatedSurface[[9,1,3]]` — a NAME, a COUNT and a type — and a
gadget body then wrote `P[a][0]`, naming a register it never declared and could not be handed a
different one.  **A gadget was not parametric in its qubits at all**, which is the same defect as
inlining one layer up: the unit's meaning depended on a global its signature did not mention.

So `codes:` names nothing — it is the file's registry of TYPES — and a unit declares the blocks it
owns in its own signature:

    codes:
      Surface [[9,1,3]]

    gadget seam(a, b, abase, cbase, Surface[2*n] P):
    program[q: 2*n, c: 48*n, anc: 5*n] (Surface[2*n] P):

⚠⚠ **A REGISTER FORMAL IS A PATCH BASE.**  A gadget body is compiled ONCE and called from several
sites, so `P[a][0]` cannot denote a fixed patch: the CALLER's argument supplies P's offset and the
gadget's addresses are relative to it.  That is structurally identical to `abase` for the ancilla
band (`AncBand.lean`), which is why the two sit side by side.  A register argument is passed BY
NAME; the callee selects within it with ordinary index formals.

★ `q:` is redundant with the program's own register declaration and is KEPT as a CROSS-CHECK
rather than deleted — it must equal `Σ count × k` over the program's registers.  Redundancy that
is checked is a gate; redundancy that is not is how two numbers drift apart. -/

/-- One entry of `codes:` — a TYPE, with no name and no count. -/
structure CodeType where
  /-- The construction's name as written, e.g. `Surface`. -/
  tyName : String
  /-- Data qubits, as declared. -/
  n      : Nat
  /-- Logical qubits per block. -/
  k      : Nat
  /-- The distance EXACTLY as written — `3`, or `?` where the code has none to state.  Kept as
  text so the `codes:` line round-trips; nothing computes with it. -/
  dStr   : String
  /-- ★★ THE DECLARED STABILIZER GROUP AND LOGICAL BASIS (§0c), when the file writes one.
  `none` = not declared, which is legal and is NOT the same as an empty group: an empty `StabDecl`
  would claim a code with no stabilizers, and `stabOK` would refuse it. -/
  stab   : Option StabDecl := none
  /-- ★★ `some` ⇒ CONSTRUCTIBLE: the registry builds it and `[[n,k,d]]` was CHECKED against it.
  `none` ⇒ **DECLARED ONLY**.

  A MERGED block cannot be constructed — `ParserProgram`'s own header says so: its parameters need
  the merged stabilizer group, which this surface does not build.  So `mergedSurface [[18,1,3]]`
  and `bridged [[48,1,3]]` are declarations, and their `n` is checked where it CAN be: at the merge
  site, by `obMergedN`, against the operands' data qubits.  ⚠ A declared-only type may NOT back a
  REGISTER — a register holds real patches — which is what keeps `madeUpCode` refused. -/
  code   : Option CSSCode

/-- `Surface [[9,1,3]]` — a `codes:` line.  ⚠ NO `name :` and NO `count x`: a `codes:` line that
declared either would be the global block this grammar exists to remove. -/
def parseCodeType (l : String) : Except String CodeType :=
  let t := l.trim
  if (t.splitOn ":").length != 1 then
    .error s!"`codes:` entry `{t}` names a register — `codes:` lists TYPES only. Declare blocks in \
the unit that owns them, as `Surface[count] Name` in its signature."
  else
    match t.splitOn "[[" with
    | [nm, rest] =>
        match (rest.trim.dropRight 2).splitOn "," with
        | [nS, kS, dS] =>
            match nS.trim.toNat?, kS.trim.toNat? with
            | some n, some k =>
                let nm := nm.trim
                let d  := dS.trim
                match codeOfName nm ((d.toNat?).getD 0) with
                -- ★ CONSTRUCTIBLE: `[[n,k,d]]` is a claim the registry is held to.
                | some c =>
                    -- ⚠⚠ **`derivedK` MUST NOT RUN FOR A `CodeRegistry` CODE.**  MEASURED:
                    --   `rank lp20.hx` ALONE is 222 s, so `derivedK lp20` is ~7.5 min and
                    --   `derivedK lp24` ~13 min — paid by every parse of every file naming the
                    --   code, on every build.  Even `c.n` is ~15 s there, because forcing the
                    --   structure builds the whole 4350-column matrix pair.  So a registry code
                    --   is checked against the registry's OWN `(n, k)`, where `k` is the length
                    --   of its logical basis.  ⚠ WEAKER, and said so in `Parser.parseCode`'s
                    --   docstring and in `CodeRegistry.nk?`: it is the range of logical indices
                    --   the file may address, not `n − rank Hx − rank Hz`.
                    --   `scripts/ProbeRegistryK.lean` is what keeps the two tied, OFF PATH, and
                    --   it must be re-run whenever a `BasisImport` is regenerated.
                    -- ★ Both arms check the SAME TWO CLAIMS.  Neither is a skip.
                    match Parser.registryNK nm with
                    | some (rn, rk) =>
                        if rn != n then .error s!"declared [[{n},…]] but `{nm}` has n = {rn}"
                        else if rk != k then
                          .error s!"declared [[{n},{k},…]] but `{nm}` has k = {rk}"
                        else .ok ⟨nm, n, k, d, none, some c⟩
                    | none =>
                      if c.n != n then .error s!"declared [[{n},…]] but `{nm}` has n = {c.n}"
                      else if FormalRV.QEC.derivedK c != k then
                        .error s!"declared [[{n},{k},…]] but `{nm}` has k = {FormalRV.QEC.derivedK c}"
                      else .ok ⟨nm, n, k, d, none, some c⟩
                -- ★ DECLARED ONLY.  Legal, and usable ONLY as a merge binding; `resolveRegs`
                --   refuses it for a register, which is what keeps an unknown construction from
                --   becoming a block of real patches.
                | none => .ok ⟨nm, n, k, d, none, none⟩
            | _, _ => .error s!"expected [[n,k,d]] with numeric n and k in `{t}`"
        | _ => .error s!"expected [[n,k,d]] in `{t}`"
    | _ => .error s!"expected `Name [[n,k,d]]` in `{t}`"

/-- A register declared by a unit: `Surface[2*n] P`. -/
structure RegDecl where
  tyName : String
  count  : IdxExpr
  name   : String

/-- `Surface[2*n] P` → `⟨"Surface", 2*n, "P"⟩`.

⚠ The count is `IdxExpr`, not `Nat`: a program over `n` qubits declares `Surface[2*n] P`, and a
count that had to be a numeral would force the register — and therefore every address in the file
— to a single parameter point. -/
def parseRegDecl (s : String) : Except String RegDecl :=
  let t := s.trim
  let cs := t.toList
  -- ⚠⚠ THE CLOSER IS FOUND BY DEPTH, NOT BY `splitOn "]"`.  A count may itself contain brackets —
  --   `Surface[tSynth[0]] P` is a register whose size is a table entry — and `splitOn "]"` yields
  --   THREE pieces there, so the declaration was refused with a message about its shape.  A pin
  --   caught it (§16); the same hazard `closeIdx` exists for on `(`, and `.qppm`'s `ppmrot(` on
  --   its own angle.
  match cs.idxOf '[' with
  | i =>
    if i ≥ cs.length then .error s!"expected `Type[count] Name` in `{t}` — no `[`" else
    let rec close : List Char → Nat → Nat → Option Nat
      | [], _, _ => none
      | c :: rest, d, j =>
          if c == '[' then close rest (d + 1) (j + 1)
          else if c == ']' then (if d == 0 then some j else close rest (d - 1) (j + 1))
          else close rest d (j + 1)
    match close (cs.drop (i + 1)) 0 0 with
    | none => .error s!"expected `Type[count] Name` in `{t}` — the `[` is never closed"
    | some off =>
      let j := i + 1 + off
      let ty  := String.ofList (cs.take i)
      let cnt := String.ofList ((cs.drop (i + 1)).take off)
      let nm  := String.ofList (cs.drop (j + 1))
      match parseIdx cnt.trim with
      | none => .error s!"bad block count `{cnt.trim}` in register declaration `{t}`"
      | some ce =>
          if nm.trim.isEmpty then
            .error s!"register declaration `{t}` has a type and a count but NO NAME"
          else if ty.trim.isEmpty then
            .error s!"register declaration `{t}` has a count and a name but NO TYPE"
          else .ok ⟨ty.trim, ce, nm.trim⟩

/-- Split a signature's comma-separated parameters into INDEX formals and REGISTER declarations.

★ A parameter is a register declaration exactly when it contains a `[`; there is no keyword, and
none is needed — `abase` and `Surface[9] Q` are not confusable. -/
def parseParams (s : String) : Except String (List String × List RegDecl) :=
  (splitTop ',' s).filter (fun x => !x.isEmpty) |>.foldl
    (fun acc p =>
      match acc with
      | .error e => .error e
      | .ok (ixs, regs) =>
        if (p.splitOn "[").length == 1 then .ok (ixs ++ [p.trim], regs)
        else (parseRegDecl p).map (fun r => (ixs, regs ++ [r])))
    (.ok ([], []))

/-! ## §1. A symbolic address — `family[E][E]`.

`Addr` (`Layout.lean:77`) has `Nat` block and logical indices, so it cannot name `P[i][0]` inside a
loop.  `AddrE` is its symbolic image; `evalAddrE` grounds it at a parameter point, which is where
`addrOK` is checked. -/

/-- `family[E][E]` — a logical qubit, addressed symbolically. -/
structure AddrE where
  family  : String
  block   : IdxExpr
  logical : IdxExpr
  deriving Repr

/-- Ground a symbolic address at a parameter point. -/
def AddrE.at (env : String → Nat) (a : AddrE) : Addr :=
  ⟨a.family, a.block.eval env, a.logical.eval env⟩

/-- `P[i][0]` → `⟨"P", .var "i", .lit 0⟩`.  ⚠ The logical index is ALWAYS written, even at `k = 1`:
`lp39_surgery_cost_is_logical_index_dependent` proves it selects a different cost inside one block. -/
def parseAddrE (s : String) : Option AddrE :=
  match s.trim.splitOn "[" with
  | [fam, b, l] => do
      let be ← parseIdx (b.dropRight 1)
      let le ← parseIdx (l.dropRight 1)
      return ⟨fam.trim, be, le⟩
  | _ => none

/-- `Z[P[i][0]]` → `(PKind.z, ⟨"P", .var "i", .lit 0⟩)`. -/
def parseFactorE (s : String) : Option (PKind × AddrE) :=
  let t := s.trim
  if t.isEmpty then none else
  let axis := if t.startsWith "X" then some PKind.x
              else if t.startsWith "Z" then some PKind.z
              else if t.startsWith "Y" then some PKind.y else none
  axis.bind (fun a => (parseAddrE (unbracket (t.drop 1).toString)).map (fun ad => (a, ad)))

def parseFactorsE (s : String) : Option (List (PKind × AddrE)) :=
  (wsTop s).mapM parseFactorE

/-- Every factor of a merge shares one axis — the surface has no mixed-axis merge, and admitting one
silently would misprice it. -/
def commonAxisE : List (PKind × AddrE) → Option (PKind × List AddrE)
  | [] => none
  | (a, x) :: rest =>
      if rest.all (fun p => p.1 == a) then some (a, x :: rest.map Prod.snd) else none

/-! ## §2. A half-open symbolic range `tag[E,E)`. -/

/-- `c[0, 24*n)` / `anc[5*i, 5*i+5)` — a half-open range with symbolic bounds. -/
structure RangeE where
  lo : IdxExpr
  hi : IdxExpr
  deriving Repr

/-- ★ THE MANDATED SPELLING OF EACH REGISTER, AND ITS LEGACY ALIAS.

Owner: *"Ancilla qubits should always be called `ancilla[i]`, no other name allowed … the classical
bits that store syndrome must be named `syndrome[i]` … the classical bits storing other
measurements use a different register, by default `c[i]`."*

⚠⚠ NOTHING IN THE TREE ACCEPTED EITHER LONG SPELLING.  `parseRangeE` tests
  `startsWith (tag ++ "[")` against a tag its CALLER chose, and every caller passes `"c"` or
  `"anc"`, so `ancilla[0,5)` and `syndrome[0,48)` had no production anywhere — the compiler's own
  `.qec` was refused at its first `alloc`.  The aliases are listed here, once, rather than at the
  eleven call sites, so a future spelling cannot be taught to some of them and not the others. -/
def regAliases (tag : String) : List String :=
  -- ★ `LogicalAncilla` IS THE QEC LAYER'S SPELLING.  An ancilla at this layer is a
  --   CODE BLOCK, never a physical qubit - `ancilla` unqualified means the physical
  --   register and lives only in the `.sysprog`.  Longest first: every one of these
  --   is a prefix of the next shorter one.
  if tag == "anc" then ["LogicalAncilla", "ancilla", "anc"]
  else if tag == "c" then ["syndrome", "c"]
  else [tag]

/-- Parse `tag[lo,hi)`, accepting the mandated spelling or its legacy alias.
⚠ `IdxExpr` contains no comma, so splitting on `,` is exact.

⚠ LONGEST FIRST.  `"ancilla["` also starts with `"anc"`, so a shortest-first list would strip three
  characters off the long spelling and hand `"illa[0,5)"` to the index parser — which is precisely
  how `ParserProgram.parseAncRange` failed. -/
def parseRangeE (tag : String) (s : String) : Option RangeE :=
  let t := s.trim
  if !t.endsWith ")" then none else
  match (regAliases tag).find? (fun a => t.startsWith (a ++ "[")) with
  | none => none
  | some a =>
    match ((t.drop (a.length + 1)).dropRight 1).toString.splitOn "," with
    | [lo', hi'] => do
        let lo ← parseIdx lo'
        let hi ← parseIdx hi'
        return ⟨lo, hi⟩
    | _ => none

/-- Width of a range at a parameter point. -/
def RangeE.widthAt (env : String → Nat) (r : RangeE) : Nat := r.hi.eval env - r.lo.eval env

/-! ## §3. ★ THE DERIVED CONTROL FLOW — Iverson brackets over `IdxExpr`.

Only `lit`, `add` and `sub` are used, and `sub` is `Nat` monus.  Truth tables:
`ltI x y = 1 - (1 - (y - x))` is `1` exactly when `x < y`, `0` otherwise. -/

/-- `x < y`, as `1` or `0`. -/
def ltI (x y : IdxExpr) : IdxExpr := .sub (.lit 1) (.sub (.lit 1) (.sub y x))
/-- `x ≤ y`. -/
def leI (x y : IdxExpr) : IdxExpr := ltI x (.add y (.lit 1))
/-- `x = y`. -/
def eqI (x y : IdxExpr) : IdxExpr := .sub (.lit 1) (.add (.sub x y) (.sub y x))
/-- Logical negation of a 0/1 guard. -/
def notI (g : IdxExpr) : IdxExpr := .sub (.lit 1) g

/-- **`if g: A`** — a loop whose trip count is the guard.  Runs the body once when `g = 1`, never
when `g = 0`, so `cost (if g: A) = g * cost A` exactly. -/
def iteProg (ln : Nat) (g : IdxExpr) (thn els : QECProg) : QECProg :=
  let t := QECProg.forRange s!"#g{ln}" (.lit 0) g thn
  match els with
  | .skip => t
  | e => .seq t (QECProg.forRange s!"#e{ln}" (.lit 0) (notI g) e)

/-- **A CALL** — `k` one-trip loops binding the formals, under `k` more that SNAPSHOT the arguments
in the caller's scope first.

★ The snapshot half is not decoration.  Without it a caller whose loop variable shares a name with
an earlier formal silently reads the wrong value — no parse error, and a plausible number.  Because
`#`-names are unwritable, no argument can mention a snapshot binder and no formal's value can depend
on an earlier formal's, so capture is STRUCTURALLY impossible. -/
def callProg (ln : Nat) (formals : List String) (args : List IdxExpr) (body : QECProg) : QECProg :=
  let n := formals.length
  let snap (k : Nat) : String := s!"#a{ln}${k}"
  -- inner: bind each formal from its snapshot, one trip each
  let bindAll : QECProg :=
    (List.range n).foldr
      (fun k acc =>
        let s : IdxExpr := .var (snap k)
        QECProg.forRange (formals.getD k "_") s (.add s (.lit 1)) acc)
      body
  -- outer: snapshot each argument in the CALLER's scope, one trip each
  (List.range n).foldr
    (fun k acc =>
      let a := args.getD k (.lit 0)
      QECProg.forRange (snap k) a (.add a (.lit 1)) acc)
    bindAll

/-! ## §4. The file. -/

/-- A gadget: a name, its formals, and its body. -/
structure Gadget where
  name    : String
  formals : List String
  body    : QECProg
  /-- ★★ THE REGISTERS THIS GADGET DECLARES (§0b).  Without this field a gadget's signature could
  not say which blocks it addresses, so the compiler emitted `gadget probe(abase):` over a body
  full of `Q[...]` — a unit reaching into a register it never declared, which is precisely what
  the typed-register grammar exists to refuse.  The emitter had nowhere to put them. -/
  regs    : List RegDecl := []

/-- A parsed `.qec` file.  Mirrors `QParamPPM.QppmFile` field for field where the two languages
agree, so a reader moving between the layers meets the same record. -/
structure QecFile where
  params : List String := []
  /-- ★ The parameter points the arithmetic checks are RUN at.  `≥ 1` is a parse condition. -/
  points : List (List (String × Nat)) := []
  decl   : QecDecl := ⟨[]⟩
  qubits : IdxExpr := .lit 0
  cbits  : IdxExpr := .lit 0
  anc    : IdxExpr := .lit 0
  prog   : QECProg := .skip
  /-- The `resource { … }` line, as key/value pairs.  SYMBOLIC: a parametric file writes
  `merges: n`, so the value is an `IdxExpr` and the check is an EVALUATION at the witness points,
  exactly as §9's arithmetic checks are. -/
  claims : List (String × IdxExpr) := []
  /-- ★★ THE PROGRAM'S REGISTERS, WITH **SYMBOLIC** COUNTS.  `decl.families` grounds every count
  at the FIRST witness point (`BlockFamily.count : Nat`), so rendering from it turned
  `Surface[2*n] P` into `Surface[4] P` and the file then went out of range at its own SECOND
  witness — a file refusing itself one round trip later. -/
  regs   : List RegDecl := []
  /-- ★★ THE `codes:` TYPE REGISTRY.  Includes DECLARED-ONLY types (`mergedSurface`, `bridged`),
  which back no register and so appear nowhere in `decl.families` — without this field a rendered
  file's `codes:` lost exactly the types its merges bind, and the re-read refused every merge. -/
  types  : List CodeType := []
  /-- ★★ THE GADGET TABLE — the file's `gadget nm(formals):` blocks, in DECLARATION ORDER.

  Without this field a `QECProg.call` could not be given a meaning by anything holding a `QecFile`,
  and the printer had nowhere to put a gadget block — which is precisely why the emitter used to
  inline. Order is load-bearing: `resolveEnv` resolves each body against its PREDECESSORS, which
  is what makes resolution terminate without a fuel. -/
  gadgets : List Gadget := []

instance : Inhabited QecFile := ⟨{}⟩

/-- Environment at one declared point. -/
def envOf (pt : List (String × Nat)) : String → Nat :=
  fun v => ((pt.find? (fun p => p.1 == v)).map Prod.snd).getD 0

/-! ## §5. Lexical layer — indentation blocks, shared with the `.qppm` reader's discipline. -/

/-- `(lineNo, indent, cleaned)` for every non-blank line.  ⚠ Indent is the RAW leading-space count,
not `spaces / 2`: the halving truncates, so an odd indent could not come back. -/
abbrev Lines := List (Nat × Nat × String)

def layout (src : String) : Lines :=
  (src.splitOn "\n").zipIdx.filterMap (fun (l, i) =>
    let c := clean l
    if c.isEmpty then none else
      some (i + 1, ((l.takeWhile (fun ch => ch == ' ')).toString).length, c))

/-- Right-nested sequencing, with `skip` absorbed so an empty block cannot become a node. -/
def seqAll : List QECProg → QECProg
  | []      => .skip
  | [b]     => b
  | b :: bs => .seq b (seqAll bs)

/-! ## §6. Lexical odds and ends the block reader needs.

★ `splitTop` and `wsTop` are in §0 — they are needed from §1 onwards, and there is only one of
each, which is the point of §0's note. -/

/-- Index of the `)` matching an already-consumed `(`, or `none`.

⚠ DEPTH-MATCHED, not `splitOn ")"`.  `ppmrotQEC(pi/2^(e+1))` has two closers and the first is not
the one that ends the head — `.qppm`'s `ppmrot(` production records the same hazard. -/
def closeIdx : List Char → Nat → Nat → Option Nat
  | [], _, _ => none
  | c :: rest, d, i =>
      if c == '(' then closeIdx rest (d + 1) (i + 1)
      else if c == ')' then (if d == 0 then some i else closeIdx rest (d - 1) (i + 1))
      else closeIdx rest d (i + 1)

/-- The first `some` a list produces — the reader's one error-selection idiom, so every refusal is
the FIRST one and the message never depends on evaluation order. -/
def firstSome {α : Type} (f : α → Option String) : List α → Option String
  | [] => none
  | x :: xs => match f x with | some e => some e | none => firstSome f xs

/-- Every table an index expression reads.  `tSynth[j+1]` contributes `"tSynth"` — and the index is
scanned too, because `a[b[i]]` mentions both. -/
def arrNamesOf : IdxExpr → List String
  | .lit _ => []
  | .var _ => []
  | .add a b => arrNamesOf a ++ arrNamesOf b
  | .sub a b => arrNamesOf a ++ arrNamesOf b
  | .mul a b => arrNamesOf a ++ arrNamesOf b
  | .pow a b => arrNamesOf a ++ arrNamesOf b
  | .div a b => arrNamesOf a ++ arrNamesOf b
  | .mod a b => arrNamesOf a ++ arrNamesOf b
  | .arr nm i => nm :: arrNamesOf i
  | .tableMax nm i => nm :: arrNamesOf i
  -- the two constructors the `.qec` grammar never writes: their sub-expressions are scanned
  -- like any other; a record band's reserved register key is not a witness table
  | .ifLt x y a b => arrNamesOf x ++ arrNamesOf y ++ arrNamesOf a ++ arrNamesOf b
  | .recBand lo hi st => arrNamesOf lo ++ arrNamesOf hi ++ arrNamesOf st

/-! ## §7. ★★ A WITNESS POINT CARRIES TABLES, NOT JUST SCALARS.

`envOf` (§4) answers `String → Nat` and nothing else, so every `IdxExpr.arr` — every `tSynth[e]` —
evaluates to `0` under it, silently.  A point that could not supply a table would make every check
touching one VACUOUS while still reporting a number, which is the exact shape of the defect the
`.qppm` layer's error budget had.  So a point is scalars AND tables, and C10 refuses a file that
mentions a table no point supplies. -/

/-- One declared parameter point. -/
structure WPoint where
  vars   : List (String × Nat) := []
  tables : List (String × List Nat) := []
  deriving Repr

instance : Inhabited WPoint := ⟨{}⟩

def WPoint.env (p : WPoint) : String → Nat := envOf p.vars

/-- ⚠ An entry past the end of a supplied table reads `0`, exactly as `IdxExpr.eval` documents for
an unbound one.  That is a silent default INSIDE a declared table, and it is why a table is written
out in full at the point rather than being given a length. -/
def WPoint.aenv (p : WPoint) : IdxExpr.IdxArrEnv :=
  p.tables.map (fun t => (t.1, fun i => t.2.getD i 0))

/-- A point, as a refusal message names it.  ⚠ The parameterless point is NAMED rather than printed
empty: a refusal reading ``[at witness ``]`` looks like a bug in the message, and a reader chasing
that is a reader not reading the refusal. -/
def WPoint.pretty (p : WPoint) : String :=
  if p.vars.isEmpty && p.tables.isEmpty then "the parameterless point" else
  String.intercalate ", "
    (p.vars.map (fun b => b.1 ++ "=" ++ toString b.2)
      ++ p.tables.map (fun t => t.1 ++ "=[" ++ String.intercalate "," (t.2.map toString) ++ "]"))

/-! ## §8. A FAMILY WHOSE COUNT IS AN `IdxExpr`.

`BlockFamily.count` (`Layout.lean:58`) is a `Nat`, so `Q : 3*n x rotatedSurface[[9,1,3]]` has no
path through `Parser.parseFamily`.  `FamilyE` is its symbolic image and `FamilyE.at` grounds it —
the same `AddrE`/`Addr` split §1 makes for addresses, for the same reason. -/

structure FamilyE where
  name  : String
  /-- ★★ THE `codes:` TYPE THIS REGISTER WAS DECLARED WITH, BY NAME.

  ⚠ **IT IS NOT DERIVABLE FROM `code`.**  Two `codes:` entries may build the SAME `CSSCode` and
  differ only in their declared logical BASIS — `logX[0] X[0]X[1]` versus its stabilizer multiple
  `X[2]X[3]` — and that difference is exactly what C11 reads.  So the identity a call site must
  match is the TYPE NAME, which `codes:` keeps unique (`readTop` refuses a repeated one).

  ⚠ NO DEFAULT, deliberately: a defaulted `""` would let a future construction site manufacture a
  register whose type matches nothing, and the compatibility check would then refuse it for the
  wrong reason.  There are exactly two construction sites and both must state it. -/
  ty    : String
  count : IdxExpr
  code  : CSSCode
  k     : Nat
  /-- ★★★ §0c's DECLARED LOGICAL BASIS, CARRIED THROUGH AS SUPPORT MASKS.  `resolveRegs` REFUSES a
  register-backing type that has neither a written block nor a §0d registry basis, so for a register
  family this is `some` by construction — and it is the ONLY place from which the PHYSICAL SUPPORT
  of `P[b][j]` is visible to an obligation.  ⚠ `BlockFamily`/`QecDecl` (`Layout.lean`) deliberately
  do NOT gain a field: they are the resource layer's, which has no business with a logical basis.

  ⚠ IT USED TO BE `Option StabDecl`.  The whole `StabDecl` is still the DECLARED, `stabOK`-checked
  object and still hangs off `CodeType`; what a register needs is only the masks, and carrying only
  those is what lets a §0d registry basis (stored as bitsets) reach here without a 16.7 s decode.
  `BasisMasks`'s docstring has the measurements. -/
  masks : Option BasisMasks := none

def FamilyE.at (env : String → Nat) (aenv : IdxExpr.IdxArrEnv) (f : FamilyE) : BlockFamily :=
  ⟨f.name, f.count.eval env aenv, f.code, f.k⟩

/-- The `codes:` declaration, grounded at one point.  ★ EVERY address check runs against THIS, so a
block bound that reads a parameter is checked at the parameter's declared value and nowhere else. -/
def declAt (fs : List FamilyE) (env : String → Nat) (aenv : IdxExpr.IdxArrEnv) : QecDecl :=
  ⟨fs.map (FamilyE.at env aenv)⟩

/-- `.add`, with literal folding — so a patch offset over literal counts stays a `.lit`.

★ NOT AN OPTIMISATION.  `Render.addrOf` (`Render.lean:150-160`) reads a patch expression back only
in the shapes `.lit n`, `.add (.lit off) b` and `.add b (.lit off)`; an unfolded
`.add (.add (.lit 0) (.lit 2)) b` prints `?patch(…)`, which no reader accepts. -/
def addE : IdxExpr → IdxExpr → IdxExpr
  | .lit 0, b => b
  | a, .lit 0 => a
  | .lit m, .lit n => .lit (m + n)
  | a, b => .add a b

/-- Patches contributed by all families declared before `nm`, SYMBOLICALLY.
`Statements.famPatchOffset` sums `f.count : Nat` and cannot be reused once the count is an
`IdxExpr`. -/
def famPatchOffsetE (fs : List FamilyE) (nm : String) : IdxExpr :=
  go fs (.lit 0)
where
  go : List FamilyE → IdxExpr → IdxExpr
    | [], acc => acc
    | f :: rest, acc => if f.name == nm then acc else go rest (addE acc f.count)

/-- The flat PATCH index of a symbolic address.  ⚠ ALWAYS an `.add`, even at offset `0`: that is the
shape `Render.addrOf`'s `offAt` arm matches, and folding the `.lit 0` away costs the family name in
any file declaring more than one family. -/
def patchE (fs : List FamilyE) (a : AddrE) : IdxExpr :=
  .add (famPatchOffsetE fs a.family) a.block

/-! ### ★★ ADDRESSING AGAINST A UNIT'S OWN REGISTERS (§0b)

A unit — the program, or one gadget — addresses only the registers ITS OWN signature declares.  The
flat patch index of `P[b][l]` is therefore `base(P) + b`, where `base` is:

* for the PROGRAM, the prefix sum over its register declarations — the program is the root, so its
  registers ARE the file's patches and the layout is theirs;
* for a GADGET, the SYMBOLIC formal `Pbase`, supplied by the caller.  A gadget body is compiled
  once and called from several sites, so its addresses cannot be a fixed prefix sum. -/

/-! ### §0d.  ★★★ **A KNOWN BASIS THE FILE DOES NOT HAVE TO WRITE.**

`resolveRegs` requires a register-backing type to state its logical basis, because C11 reads the
PHYSICAL support of `P[b][j]` off it.  For the four Cain–Xu lifted-product codes that rule cannot be
obeyed: `lp20`'s basis is ~11 MB of `.qec` text (1224 logicals, logX mean weight 411, logZ 711) and
`stabOK` on a block that size is ~20 h.  `FormalRV/QParamQEC/CodeRegistry.lean` is the second
registry tier — where the file stays SILENT, Lean may supply the basis — and its header states,
clause by clause, exactly what that trusts and what it does not.

⚠⚠ **THE RELAXATION IS `no block ⇒ ask the registry`, NEVER `known name ⇒ skip the checks`.**  The
difference is the whole safety argument.  A WRITTEN block still goes through `stabOK` and
`declMatchesCode` at `readTop` (:2420-2431), which is keyed on `t.stab.isSome` — i.e. on a written
block — and is deliberately left alone.  Implementing this as "recognise the name, stop checking"
would let a file write a WRONG group under `LP20` and have it ignored. -/

/-- A §0d registry basis for a `codes:` type name, as support masks.

★ NO DECODE: the `BasisImport` bitsets ARE the masks, so this is a `zipIdx` — MEASURED at 5 ms for
`lp20`'s 1224 logicals, against 16.7 s to decode the same basis into `PauliW`.  `zipIdx` pairs
`(mask, position)`, and the POSITION is the logical index, which is why this reverses the pair. -/
def registryMasks? (ty : String) : Option BasisMasks :=
  (CodeRegistry.bits? ty).map (fun p =>
    ⟨p.1.zipIdx.map (fun q => (q.2, q.1)), p.2.zipIdx.map (fun q => (q.2, q.1))⟩)

/-- Resolve a unit's register declarations against the file's `codes:` type registry.

⚠ A type the registry does not list is REFUSED — that is what makes `codes:` load-bearing rather
than documentation.  A duplicate register name is refused too: `QecDecl.find?` takes the FIRST
match, so a shadowed register would silently address the wrong patches. -/
def resolveRegs (tys : List CodeType) (rs : List RegDecl) : Except String (List FamilyE) :=
  rs.foldl
    (fun acc r =>
      match acc with
      | .error e => .error e
      | .ok fs =>
        match tys.find? (fun t => t.tyName == r.tyName) with
        | none =>
            .error s!"register `{r.name}` is declared with code type `{r.tyName}`, which the `codes:` section does not list"
        | some t =>
            if fs.any (fun g => g.name == r.name) then
              .error s!"register `{r.name}` is declared twice in one signature"
            else
              -- ★★ **THE ENFORCEMENT.**  A type that BACKS A REGISTER must have a logical BASIS.
              --   Being constructible is not enough: the registry knows what `Surface` means, the
              --   READER of the artifact does not, and an artifact whose codes are only nameable
              --   inside Lean is not first class (owner ruling 1a).
              --
              --   ⚠⚠ §0d WEAKENS THE SECOND HALF OF THAT, HONESTLY.  For `LP16`/`LP20`/`LP24`/
              --   `LPProc` the basis may come from `CodeRegistry` instead of from the text, so
              --   `LP20 [[4350,1224,?]]` IS a name whose meaning lives in Lean.  The intent that
              --   survives intact is the FIRST: nothing about a register's code may be UNKNOWN.
              --   The intent that is genuinely traded away is READABLE-WITHOUT-LEAN, and only for
              --   the BASIS — note the two halves separate cleanly, because the GROUP of these
              --   codes is recoverable from ~120 characters (the 21-monomial seed
              --   `liftedProduct 75 A_lp20 3 7`) and only the basis is irreducibly large.  A
              --   future lane can restore it for the group at no cost by letting `codes:` carry
              --   the seed instead of a bare name.  Recommended; not done here.
              --
              --   ⚠ The boundary is deliberate and narrow.  Only REGISTER-BACKING types are held
              --   to this.  A MERGE RESULT (`mergedSurface`, `bridged`) is named by a `merge` and
              --   never declared as a register, and NOTHING in this repository constructs its
              --   group — writing one down would be invention, not documentation.  So merge
              --   results stay exempt, and `.refactor/PPM_TO_SURGERY.md` §2 is where that gap
              --   is recorded rather than papered over.
              --
              --   ★★ §0d.  THREE-WAY, AND THE ORDER IS THE RULE: **DECLARED WINS.**  A written
              --   block has already been through `stabOK` and `declMatchesCode`; the registry is
              --   consulted only where the file said nothing, so a file that writes a group can
              --   never have it silently replaced by one that agrees with itself.
              match t.stab.map BasisMasks.ofDecl <|> registryMasks? t.tyName with
              | none =>
                .error s!"register `{r.name}` has code type `{r.tyName}`, which declares NO stabilizer group — every register-backing type must state one as `stab` / `logX[j]` / `logZ[j]` lines under `{r.tyName} [[…]]:`, and `{r.tyName}` is not one of the codes whose logical basis Lean can supply ({CodeRegistry.nameList})"
              | some bm =>
              match t.code <|> (t.stab.bind (cssOfDecl t.n)) with
              | none =>
                  .error s!"register `{r.name}` has code type `{r.tyName}`, whose declared group is not CSS and which the registry does not build — a merge cannot be given its check matrices"
              -- ★★ THE BASIS RIDES THROUGH, and it is what `obBatchDisjoint` reads the PHYSICAL
              --   support of `P[b][j]` out of.  ⚠ `targetSupport`'s `none` arm is an `.error`, so
              --   this is the fail-CLOSED direction: no basis ⇒ the obligation fires.
              | some c => .ok (fs ++ [⟨r.name, t.tyName, r.count, c, t.k, some bm⟩]))
    (.ok [])

/-- Register name → its patch base, for one unit. -/
abbrev RegBases := List (String × IdxExpr)

/-- The synthesised index formal carrying a register's base into a gadget.
★ A plain readable name, like `abase` — it is part of the gadget's compiled signature. -/
def regBaseName (r : String) : String := r ++ "base"

/-- Prefix sums — the PROGRAM's layout. -/
def progBases (fs : List FamilyE) : RegBases :=
  (fs.foldl (fun (acc : RegBases × IdxExpr) f => (acc.1 ++ [(f.name, acc.2)], addE acc.2 f.count))
    ([], .lit 0)).1

/-- Symbolic bases — a GADGET's registers, each carried by its own formal. -/
def gadgetBases (fs : List FamilyE) : RegBases :=
  fs.map (fun f => (f.name, .var (regBaseName f.name)))

/-- `P[b][l]` → its flat patch index, against the unit's bases. -/
def patchAt (bs : RegBases) (a : AddrE) : IdxExpr :=
  .add (((bs.find? (fun p => p.1 == a.family)).map Prod.snd).getD (.lit 0)) a.block

/-- ⚠⚠ **THE ENFORCEMENT.**  A unit may name only the registers it DECLARES.

This is the owner's rule made mechanical: before typed registers, a gadget body wrote `P[a][0]`
naming a block declared globally in `codes:`, so it could not be handed a different one and was not
parametric in its qubits at all.  `patchAt` would default an unknown register to base `0` — a
plausible patch index, silently wrong — so the refusal has to happen HERE, before an address is
ever built. -/
def unknownReg (bs : RegBases) (what : String) (fac : List (PKind × AddrE)) : Option String :=
  (fac.find? (fun ka => !(bs.any (fun p => p.1 == ka.2.family)))).map (fun ka =>
    s!"{what} names register `{ka.2.family}`, which this unit does not declare — a gadget may \
address only the registers in its own signature, and the program only its own")

/-- One factor, addressed against the unit's registers. -/
def factorAt (bs : RegBases) (ka : PKind × AddrE) : LFactor :=
  ⟨patchAt bs ka.2, ka.2.logical, ka.1⟩

def targetAt (bs : RegBases) (fac : List (PKind × AddrE)) : LTarget := fac.map (factorAt bs)

/-- **ONE FACTOR, WITH ITS OWN AXIS.**

⚠⚠ `commonAxisE` (§1) IS NOT USED HERE, AND ITS DOCSTRING IS WRONG.  `LFactor` carries `kind` PER
FACTOR (`Kernel/Syntax.lean:142-146`) precisely because Cain–Xu's instruction set is mixed — every
PPM there is `Z̄_i P̄` with `P̄` an arbitrary logical Pauli on another block (main.tex:444) — and
`Lower.lean:22-24` measures 873 of 5,485 measurements vanishing from the corpus because
`commonAxis` refuses them, *leaving no line at all*.  A single-axis gate here would rebuild exactly
that hole.  `merge Z[A[i][0]] X[B[0][2]]` is LEGAL. -/
def factorE (fs : List FamilyE) (ka : PKind × AddrE) : LFactor :=
  ⟨patchE fs ka.2, ka.2.logical, ka.1⟩

def targetE (fs : List FamilyE) (fac : List (PKind × AddrE)) : LTarget := fac.map (factorE fs)

/-! ## §9. ★★ THE ARITHMETIC CHECKS ARE DEFERRED TO THE WITNESS POINTS — AND UNROLLED.

Normalising two `IdxExpr`s to compare them is UNSOUND (`.sub` is monus, so `IdxExpr` is not a ring
and `(a-b)+b ≠ a`).  So every arithmetic check is an OBLIGATION: a line number, the binder stack it
was written under, the `alloc` scopes live where it was written, and a decision procedure.  At a
witness point the binder stack is UNROLLED — `for 0 <= i < n` at `n = 2` yields `i ∈ {0,1}` — and
the procedure runs at every resulting environment.

⚠ **AN OBLIGATION UNDER A ZERO-TRIP LOOP IS VACUOUS AT THAT POINT.**  That is not a hole to patch;
it is the truth: a body that does not run has nothing to check.  It IS a reason to declare more than
one witness point, and the file names the points it is honest at.

⚠ **AN `if` ARM IS A ZERO-TRIP LOOP WHEN ITS GUARD IS FALSE**, by construction (§3).  So a branch
false at every declared point is UNCHECKED at every declared point. -/

/-- `live → decl-at-the-point → tables → environment → the named refusal, if any`. -/
abbrev ObTest := List RangeE → QecDecl → IdxExpr.IdxArrEnv → (String → Nat) → Option String

/-- One deferred arithmetic check. -/
structure Oblig where
  line    : Nat
  binders : List (String × IdxExpr × IdxExpr) := []
  live    : List RangeE := []
  test    : ObTest

/-- A half-open upper bound the header must cover, under its binders. -/
structure Extent where
  line    : Nat
  binders : List (String × IdxExpr × IdxExpr)
  hi      : IdxExpr

/-- ⚠ **A WITNESS POINT MAY NOT BE UNROLLED WITHOUT A BOUND.**  `for 0 <= i < n` nested three deep
at `n = 1000` is `10⁹` environments; building them would hang the elaborator with no message at all.
So the enumeration is CAPPED and a point past the cap is REFUSED BY NAME, never skipped — a skipped
check is a check that passed for the wrong reason. -/
def envCap : Nat := 4096

/-- Environments a binder stack produces, outermost binder first.  `none` = past the cap.

⚠ THE WIDTH IS SUMMED **BEFORE** THE LEVEL IS BUILT.  Testing the built list's length instead would
mean building it, which is the blow-up this cap exists to prevent. -/
def envsUnder (aenv : IdxExpr.IdxArrEnv) :
    List (String × IdxExpr × IdxExpr) → List (String → Nat) → Option (List (String → Nat))
  | [], envs => some envs
  | (v, lo, hi) :: rest, envs =>
      let ws := envs.map (fun env => hi.eval env aenv - lo.eval env aenv)
      if ws.sum > envCap then none
      else
        let step := (envs.zip ws).flatMap (fun p =>
          (List.range p.2).map (fun k => upd p.1 v (lo.eval p.1 aenv + k)))
        envsUnder aenv rest step

/-- One obligation at one point. -/
def checkAt (fs : List FamilyE) (p : WPoint) (o : Oblig) : Option String :=
  match envsUnder p.aenv o.binders [p.env] with
  | none =>
      some s!"line {o.line}: witness `{p.pretty}` unrolls past {envCap} environments — the arithmetic checks cannot be run there; declare a smaller point"
  | some envs =>
      (firstSome (fun env => o.test o.live (declAt fs p.env p.aenv) p.aenv env) envs).map
        (fun r => s!"line {o.line}: {r}   [at witness `{p.pretty}`]")

def runObligs (fs : List FamilyE) (pts : List WPoint) (obs : List Oblig) : Except String Unit :=
  match firstSome (fun p => firstSome (fun o => checkAt fs p o) obs) pts with
  | some e => .error e
  | none   => .ok ()

/-- The largest upper bound a list of extents reaches at one point. -/
def extMaxAt (p : WPoint) (es : List Extent) : Except String Nat :=
  es.foldl
    (fun acc e =>
      match acc with
      | .error x => .error x
      | .ok m =>
        match envsUnder p.aenv e.binders [p.env] with
        | none =>
            .error s!"line {e.line}: witness `{p.pretty}` unrolls past {envCap} environments"
        | some envs => .ok (envs.foldl (fun m' env => max m' (e.hi.eval env p.aenv)) m))
    (.ok 0)

/-! ### The individual checks, each one a named refusal. -/

/-- **C1** — an address names a DECLARED family, `block < count`, `logical < k`. -/
def obAddr (ln : Nat) (bs : List (String × IdxExpr × IdxExpr)) (what : String) (ad : AddrE) :
    Oblig :=
  { line := ln, binders := bs,
    test := fun _ D aenv env =>
      let a : Addr := ⟨ad.family, ad.block.eval env aenv, ad.logical.eval env aenv⟩
      if addrOK D a then none
      else some s!"{what} names `{a.family}[{a.block}][{a.logical}]`, which is not a declared family or is out of range" }

/-- A range is non-empty and not inverted. -/
def obRange (ln : Nat) (bs : List (String × IdxExpr × IdxExpr)) (tag : String) (r : RangeE) :
    Oblig :=
  { line := ln, binders := bs,
    test := fun _ _ aenv env =>
      let lo := r.lo.eval env aenv
      let hi := r.hi.eval env aenv
      if lo < hi then none
      else some s!"`{tag}[{lo},{hi})` is empty or inverted" }

/-- The distinct `(family, block)` pairs a list of addresses names, grounded. -/
def groundPatches (aenv : IdxExpr.IdxArrEnv) (env : String → Nat) (as : List AddrE) :
    List (String × Nat) :=
  (as.map (fun a => (a.family, a.block.eval env aenv))).eraseDups

/-! ## §9a. ★★★ PHYSICAL SUPPORT — THE PARALLEL SEAM'S NON-INTERFERENCE CRITERION.

`QECStmt.mergeBatch` (`Kernel/Syntax.lean:255-266`) is Cain–Xu 2026 App. C.1: ONE gadget measuring
`t` logical products at once, served by an ancilla system that is *"a union of **disjoint**,
graph-based ancilla systems"* — one graph per measured product, built ON THAT PRODUCT'S PHYSICAL
SUPPORT.  Two products sharing a data qubit cannot be given disjoint ancilla graphs.

Until §0c there was no way to state that: the reader could see a logical ADDRESS and nothing about
what physical qubits it touched.  A declared `logX[j]`/`logZ[j]` block is exactly that missing data,
so the criterion `FormalRV/QEC/Codes/LiftedProduct/LPParallelPPM.lean:105-115` already formalises —
`pairwiseDisjoint` over `ringSupport`, i.e. over PHYSICAL qubits — is now checkable from text.

⚠⚠ **`LPauli.sameSite` (`Kernel/LPauli.lean:78`) IS THE CHEAP WRONG PREDICATE.**  It is
`patch = patch && logical = logical` — LOGICAL-ADDRESS equality.  On a high-rate LDPC block distinct
logicals overlap physically BY CONSTRUCTION, so address-disjointness accepts exactly the batches no
union-of-disjoint-ancilla gadget can serve.  Measured on the `[[4,2,2]]` fixture in §16d:
`Z̄₀ = Z[1]Z[3]` and `Z̄₁ = Z[2]Z[3]` are different addresses (`sameSite = false`, "parallel") and
share physical qubit 3.

★★ **COMMUTATION IS IMPLIED, SO NO COMMUTATION OBLIGATION IS REGISTERED — and that is a theorem,
not a shortcut.**  Two Paulis with disjoint physical support commute: the symplectic form is a sum
over qubits where both act with different kinds, and there are none.  The union below
OVER-approximates each support, so the true supports are subsets and disjoint too, and the
implication survives the approximation.  Disjointness is STRICTLY stronger, which is the
anti-vacuity: §16d pins that the very pair C11 refuses does COMMUTE.  The refusal message says so
out loud, because "but they commute" is the first objection a reader will raise. -/

-- ⚠ `suppMask` and `logRep` USED TO LIVE HERE.  `suppMask` moved up to §0c beside `StabDecl`
--   (`resolveRegs` needs it ~200 lines earlier than this); `logRep` was DELETED and replaced by
--   `BasisMasks.rep`, which answers the same question in the representation the answer is already
--   in.  Its docstring — why `none` must REFUSE, and why that arm is reachable — moved with it.

/-- `family[block]` as ONE key, GROUNDED.

⚠⚠ **THERE IS NO PHYSICAL-QUBIT OFFSET AND ADDING ONE WOULD BE THE BUG.**  A `stab`/`logX`/`logZ`
index is a physical qubit INSIDE one block (:116), and the key already names the block, so supports
are compared PER BLOCK and a physical index is never rebased.  Adding a per-block base would be the
`.qec` face of the recorded "a gadget's slot base is added twice" trap.

⚠⚠ **AND IT IS NOT `patchAt C.bases`, NOR A PREFIX SUM INTO `D.families`.**  For a GADGET every
register's base is the formal `.var "Pbase"`, which `IdxExpr.eval` reads as `0`, collapsing all of a
gadget's registers onto one block.  A prefix sum is no better here: `runObligs` runs every
obligation against the **program's** `QecDecl` (:2413 passes `S.fams`), while the closure carries
the **unit's** register list, so for a gadget the two lists are different and an index into one
would offset by the other's counts.  `(family, block)` is what `groundPatches` already uses, is
unit-local by construction, and needs no table at all.

⚠⚠⚠ **AND IT IS FAITHFUL ONLY BECAUSE THE CALL SITE REFUSES AN ALIASED REGISTER ARGUMENT.**  Inside
a gadget the `family` component is a register FORMAL's name, so `Z[P[0][0]]` and `Z[Q[0][1]]` key
differently *whatever the caller passed* — and `seam(…, P, P)` was ACCEPTED as a two-block seam while
the resolved program put both targets on ONE block with supports `{1,3}` and `{2,3}`.  MEASURED, not
supposed.  The repair is §0b′ in the call production, NOT a change here: a caller may not pass one
register for two register parameters, so distinct formals denote disjoint block ranges by induction
on call depth (the program's own registers are laid out by prefix sum over distinct names).  ★ If you
are about to re-key this on a base or a prefix sum to "fix" aliasing — the two paragraphs above are
why that does not work, and `scripts/ProbeGadgetRegisterArgs.lean` is the control that holds the
actual fix in place.

⚠⚠ THE BASIS THE SUPPORTS ARE READ IN IS THE **UNIT'S OWN**, so a gadget declaring a different
`codes:` type for the register it is handed answers a different question with the same text.  That is
refused at the same call site, and for the same reason it cannot be refused anywhere else. -/
abbrev BlockKey := String × Nat

/-- One target's physical support: `(family, block) ↦ mask`, masks OR-ed per block. -/
def targetSupport (fs : List FamilyE) (aenv : IdxExpr.IdxArrEnv) (env : String → Nat)
    (t : List (PKind × AddrE)) : Except String (List (BlockKey × Nat)) :=
  t.foldl (fun acc ka =>
    match acc with
    | .error e => .error e
    | .ok m =>
      let b := ka.2.block.eval env aenv
      let j := ka.2.logical.eval env aenv
      match fs.find? (fun f => f.name == ka.2.family) with
      | none =>
          .error s!"`mergeBatch` names register `{ka.2.family}`, which this unit does not declare"
      | some f =>
        -- ⚠⚠ **THIS ARM IS WHY THE §0d REGISTRY RELAXATION IS SAFE.**  `FamilyE.masks` is the ONLY
        --   thing this file reads out of a register's logical basis, and a missing basis is an
        --   `.error` — the obligation FIRES.  So a bug in the registry lookup produces a REFUSAL,
        --   never a silent acceptance: the check fails CLOSED.  Do not turn this into a `getD ⟨⟩`.
        match f.masks with
        | none =>
            .error s!"`mergeBatch` reads `{ka.2.family}`, whose code type declares no stabilizer group — a parallel seam needs the PHYSICAL support of each measured operator"
        | some bm =>
          match bm.rep ka.1 j with
          | none =>
              .error s!"`mergeBatch` names `{ka.2.family}[{b}][{j}]`, for which the declared basis has no operator on that axis"
          | some msk =>
            let key : BlockKey := (ka.2.family, b)
            .ok (if m.any (fun p => p.1 == key)
                 then m.map (fun p => if p.1 == key then (p.1, p.2 ||| msk) else p)
                 else m ++ [(key, msk)])) (.ok [])

/-- First target colliding with an EARLIER one: `(i, blockKey, qubit)`.

★ LINEAR, AND IT DECIDES THE PAIRWISE PREDICATE: a family of sets is pairwise disjoint **iff** each
is disjoint from the union of its predecessors.  So this is `LPParallelPPM.pairwiseDisjoint`
(:113-115) without the `t²` set-vs-set intersections — which matters at Cain–Xu's width, where the
naive form is `O(t²·w²)` element comparisons. -/
def firstOverlap (sups : List (List (BlockKey × Nat))) : Option (Nat × BlockKey × Nat) :=
  (sups.zipIdx.foldl (fun (st : List (BlockKey × Nat) × Option (Nat × BlockKey × Nat)) s =>
      match st.2 with
      | some _ => st
      | none =>
        match s.1.findSome? (fun p =>
                match st.1.find? (fun q => q.1 == p.1) with
                | some q =>
                    if (q.2 &&& p.2) != 0 then some (s.2, p.1, Nat.log2 (q.2 &&& p.2)) else none
                | none => none) with
        | some hit => (st.1, some hit)
        | none =>
          (s.1.foldl (fun seen p =>
              if seen.any (fun q => q.1 == p.1)
              then seen.map (fun q => if q.1 == p.1 then (q.1, q.2 ||| p.2) else q)
              else seen ++ [p]) st.1, none))
    ([], none)).2

/-- Which earlier target owns the colliding qubit — one extra `O(t)` pass, on the FAILURE path
only, so the message can name both sides of the collision. -/
def overlapPartner (sups : List (List (BlockKey × Nat))) (i : Nat) (blk : BlockKey) (qb : Nat) :
    Option Nat :=
  ((sups.take i).zipIdx.find? (fun s => s.1.any (fun r => r.1 == blk && r.2.testBit qb))).map
    Prod.snd

/-- **C11 — ★★★ A `mergeBatch`'S TARGETS HAVE PAIRWISE-DISJOINT PHYSICAL SUPPORT.**

⚠ THE CRITERION IS ON THE **DECLARED REPRESENTATIVES**, and that is a real limitation, stated: a
logical operator is a coset `P̄·S`, and a batch refused here might be servable after multiplying one
target by a stabilizer to move its support.  No such search is done.  It is defensible because
Cain–Xu's gadget builds its ancilla GRAPH on the chosen representative's support — so
representative-dependence is a property of the gadget, not an artifact of the check — but it means
C11 is NECESSARY-and-conservative and is nowhere proved sufficient.  ⚠ It also means a declared
basis DECIDES which batches are expressible: a high-weight, heavily overlapping basis refuses
batches a better-conditioned one would accept. -/
def obBatchDisjoint (ln : Nat) (bs : List (String × IdxExpr × IdxExpr)) (fs : List FamilyE)
    (tgts : List (List (PKind × AddrE))) : Oblig :=
  { line := ln, binders := bs,
    test := fun _ _ aenv env =>
      match tgts.mapM (targetSupport fs aenv env) with
      | .error e => some e
      | .ok sups =>
        match firstOverlap sups with
        | none => none
        | some (i, blk, qb) =>
          let j := (overlapPartner sups i blk qb).getD 0
          some s!"`mergeBatch` target #{i} overlaps target #{j} on physical data qubit {qb} of block `{blk.1}[{blk.2}]` — Cain-Xu App. C.1 serves a width-{tgts.length} seam with a UNION OF DISJOINT ancilla systems, one graph per measured product, so two products sharing a data qubit cannot be measured in one window.  ⚠ They may well COMMUTE: commutation is IMPLIED by disjointness and is not the criterion" }

/-- **C11′ — ★★★ THE HYPERGRAPH GADGET: PAIRWISE *LOGICAL* DISJOINTNESS.**

⚠⚠ **THE PAPER GIVES TWO ANCILLA SHAPES AND C11 CHECKS ONLY THE FIRST.**  main.tex:439: a
high-rate gadget's ancilla system `A` is *"either a graph with multiple connected components (i.e. a
union of disjoint, graph-based ancilla systems) **or a hypergraph**"*.  C11 is the disjoint-union
case, where two products sharing a data qubit cannot both own their graph.  The HYPERGRAPH case is
weaker: Cowtan (cited there) measures *"an arbitrary set of logical operators … with **logically
disjoint support**"* — different LOGICAL qubits, physical overlap allowed — with ancilla
`Õ(kω)`, `ω` the max physical weight measured.

★ **THIS IS THE MODE THE PAPER'S `P` NEEDS, AND THE REASON IS ARITHMETIC.**  Under C11 the width is
capped by counting: `t · min-weight ≤ n`.  MEASURED on this tree's own bases —
`n / min-weight` = 87 (lp20), 51 (lpproc), 43 (lp16), 41 (lp24), and the greedy disjoint families
are 5 / 3 / 10 / 9.  The paper's RSA width is `P = 1160` (main.tex:228,230), which exceeds the best
of those bounds by 13×.  So C11 does not merely fail to *find* `P = 1160` on these codes — no
physically-disjoint family that large EXISTS in a 4350-qubit block whose lightest logical has
weight 50.  Expressing the paper's regime REQUIRES this second mode; it is not a tuning knob.

⚠ WHAT THIS MODE DOES **NOT** CHECK, and the honesty matters more here than anywhere else in the
file: the `Õ(kω)` ancilla bound is NOT derived — only the necessary floor "the band is at least as
wide as the heaviest operator measured" is.  And main.tex:439 says in its own words that *"we do not
know such a construction yet that can measure an arbitrary set of logically non-overlapping logicals
… with a guaranteed low overhead"*.  So a `mergeBatchHR` that parses is a statement that the batch
is logically disjoint — the paper's stated precondition — and NOTHING about a gadget existing to
serve it.  `LPauli.sameSite` is the right predicate HERE and the wrong one for C11; neither is
"the cheap wrong one", they model different gadgets. -/
def obBatchLogicalDisjoint (ln : Nat) (bs : List (String × IdxExpr × IdxExpr)) (fs : List FamilyE)
    (ar : RangeE) (tgts : List (List (PKind × AddrE))) : Oblig :=
  { line := ln, binders := bs,
    test := fun _ _ aenv env =>
      -- the logical SITES each target touches: (family, block, index)
      let sites := tgts.map (fun t =>
        t.map (fun ka => (ka.2.family, ka.2.block.eval env aenv, ka.2.logical.eval env aenv)))
      let dup := (sites.zipIdx.findSome? (fun a =>
        (sites.zipIdx.findSome? (fun b =>
          if b.2 < a.2 then
            (a.1.findSome? (fun s => if b.1.contains s then some (a.2, b.2, s) else none))
          else none))))
      match dup with
      | some (i, j, (fam, blk, idx)) =>
          some s!"`mergeBatchHR` target #{i} and target #{j} both name logical qubit `{fam}[{blk}][{idx}]` — the hypergraph gadget (main.tex:439) needs LOGICALLY disjoint support, so one logical qubit may appear in at most one product of a batch"
      | none =>
        -- the necessary floor on the ancilla band: it must hold the heaviest operator measured
        match tgts.mapM (targetSupport fs aenv env) with
        | .error e => some e
        | .ok sups =>
          let widest := sups.foldl (fun acc m =>
            let w := m.foldl (fun a p => a + popCountN (p.2.log2 + 2) p.2) 0
            if w > acc then w else acc) 0
          let band := ar.hi.eval env aenv - ar.lo.eval env aenv
          if band < widest then
            some s!"`mergeBatchHR` measures an operator of physical weight {widest} into an ancilla band of {band} qubits — Cowtan's bound is Õ(kω) with ω the heaviest operator, and a band narrower than ω cannot carry even one of them.  ⚠ Only this FLOOR is checked; the Õ(kω) bound itself is not derived here"
          else none }

/-- **C12 — ★★ THE `t` TARGETS ARE INDEPENDENT, so the seam really yields `t` bits.**

⚠ C11 ALONE DOES NOT GIVE THIS, measured: a target whose two factors CANCEL (`Z̄₀Z̄₀`) still reports
the union `{1,3}` as its support, so disjointness accepts it and the seam then claims a bit it never
measures.  That is exactly the case for which `obMergedK`'s corrected `Σ k − t` would be FALSE, so
C12 is not scope creep — it is what makes Lane 1 sound.

⚠ SOUND ONLY IF THE δᵢⱼ PAIRING HOLDS.  With a genuine symplectic basis, a nonempty product of
distinct basis elements is never in the stabilizer group, so GF(2) independence of the LOGICAL
vectors IS independence modulo `S` — which is the statement `Σ k − t` needs.

⚠⚠⚠ **AND WHERE THAT PREMISE COMES FROM DEPENDS ON WHICH PATH SUPPLIED THE BASIS.**  This used to
read "`stabOK` has already forced it", and since §0d that is FALSE for half the register-backing
types in the tree.  The two paths, stated separately because they have different status:

* **A WRITTEN block** — `stabOK`'s last clause (the `logX.find?` over `logZ` above) COMPUTES the
  pairing at parse time, on the exact operators the file wrote.  Unchanged.
* **A `CodeRegistry` basis** (`LP16`/`LP20`/`LP24`/`LPProc`/`LPTiny`) — `stabOK` does NOT run:
  there are no `stabs` to run it on, and the k² sweep would be ~20 h in the `PauliW` representation
  anyway.  The pairing is ACCEPTED-NOT-PROVED, verified by the external GF(2) solver and recorded
  in each `BasisImport` header (*"the symplectic pairing is EXACT: ⟨X̄ᵢ, Z̄ⱼ⟩ = δᵢⱼ over all 1224²
  pairs"*), under the owner's ruling of 2026-08-25 quoted there.  `LPTiny` is the exception and is
  the pin fixture for exactly that reason: its basis carries a kernel-checked certificate
  (`LPTinyBasisFullCert.lean`).  `scripts/ProbeRegistryK.lean` converts a BOUNDED part of the claim
  back into a computed fact on demand.

So C12 is a real check on both paths, but it rests on a COMPUTATION on one and on RECORDED EXTERNAL
DATA on the other.  ⚠ If you extend `CodeRegistry` to a code whose header does not record that
numeric δ-check, this paragraph stops being true of it.

★ The coordinates are the batch's OWN distinct `(family, block, logical)` sites, in the order met —
the same device `BatchRank.sitesOf` uses.  No file-level table is consulted, so this is correct in a
gadget body as well as in the program. -/
def obBatchIndep (ln : Nat) (bs : List (String × IdxExpr × IdxExpr))
    (tgts : List (List (PKind × AddrE))) : Oblig :=
  { line := ln, binders := bs,
    test := fun _ _ aenv env =>
      let siteOf (ka : PKind × AddrE) : String × Nat × Nat :=
        (ka.2.family, ka.2.block.eval env aenv, ka.2.logical.eval env aenv)
      let sites := ((tgts.flatMap id).map siteOf).eraseDups
      let idxOf (s : String × Nat × Nat) : Nat :=
        ((sites.zipIdx.find? (fun p => p.1 == s)).map Prod.snd).getD 0
      -- ★ `^^^`, not `|||`: repeated factors must CANCEL, which is the whole point.  A `Y` sets
      --   both bits, so the encoding is faithful on all three kinds.
      let vecOf (t : List (PKind × AddrE)) : Nat :=
        t.foldl (fun v ka =>
          let i := idxOf (siteOf ka)
          match ka.1 with
          | .x => v ^^^ (1 <<< (2 * i))
          | .z => v ^^^ (1 <<< (2 * i + 1))
          | .y => v ^^^ (1 <<< (2 * i)) ^^^ (1 <<< (2 * i + 1))) 0
      let vs := tgts.map vecOf
      match (vs.zipIdx.find? (fun p => p.1 == 0)).map Prod.snd with
      | some i =>
          some s!"`mergeBatch` target #{i} measures the IDENTITY — its factors cancel, so the seam claims a bit it never measures"
      | none =>
        if gf2Rank vs != tgts.length then
          some s!"`mergeBatch` states {tgts.length} products but they span only {gf2Rank vs} independent logical operators — a dependent batch yields fewer bits than it claims, and the merged block's `k = Σ k − t` would be wrong by the difference"
        else none }

/-- **C3** — the merged block's declared `n` is the sum of its operands' data qubits.

⚠ **OVER DISTINCT PATCHES, NOT OVER OPERANDS.**  An INTRA-block merge joins two logical qubits of
ONE patch: the data qubits are counted once, because merging two logicals inside a block adds no
data.  `ParserProgram.lean:209-212` records that summing per operand double-counted it and that the
`n` check is what caught it. -/
def obMergedN (ln : Nat) (bs : List (String × IdxExpr × IdxExpr)) (n : Nat) (as : List AddrE) :
    Oblig :=
  { line := ln, binders := bs,
    test := fun _ D aenv env =>
      let ps := groundPatches aenv env as
      let cs := ps.filterMap (fun q => codeOf D ⟨q.1, q.2, 0⟩)
      if cs.length != ps.length then
        some "a merged operand names a family the `codes:` section does not declare"
      else
        let dataSum := (cs.map CSSCode.n).foldl (· + ·) 0
        if dataSum != n then
          some s!"merged block declared n = {n} but its operands hold {dataSum} data qubits — a merge preserves data"
        else none }

/-- **★★ THE MERGED BLOCK'S `k` — CHECKED, not just declared, AND AT THE SEAM'S WIDTH.**

`obMergedN` holds the declared `n` to the operands' data qubits, and NOTHING held `k` to anything:
`mergedTy` returns it and `parseDeclaredParams` never verified it, so every merged type in the
corpus could have claimed any `k` at all.  The emitter claimed **1** for all of them, including
`merged3` and `merged4`.

**THE RULE IS `Σ k − t`, WITH `t` THE NUMBER OF PRODUCTS THE SEAM MEASURES.**  The merged group is
`⟨⊕ Sₚ, M₁ … M_t⟩`: each independent product measured adds one generator, so the rank rises by `t`
and, with `n' = Σ nₚ` already pinned by `obMergedN`, `k' = Σ nₚ − (Σ rₚ + t) = Σ kₚ − t`.  `merge`
and `when … merge` measure ONE product (`t = 1` — a conditional merge takes one branch OR the
other, never both); a `mergeBatch` of `t` targets measures `t`.  ⚠ Hard-coding `t = 1` REFUSED
every physically correct batch: a 2-target batch on a `k = 7` block had to declare `6`, and `5` —
the truth — was a parse error.

⚠⚠ **THE RULE IS CONDITIONAL, AND THIS OBLIGATION DOES NOT DISCHARGE THE CONDITION.**  `Σ k − t` is
the merged `k` only if the `t` products are INDEPENDENT.  The same product written twice raises the
rank by ONE, so that block holds `Σ k − 1` and this check — demanding `Σ k − 2` — would endorse a
falsehood.  Independence belongs to the DISJOINTNESS obligation on the same statement
(`obBatchDisjoint`/`obBatchIndep` below, PHYSICAL support read off the §0c `logX`/`logZ` blocks, NOT
`LPauli.sameSite`'s logical-address equality).  That check settles it completely: disjoint supports
COMMUTE, and since `stabOK` has already forced `logX`/`logZ` to be a symplectic BASIS, a dependent
subset would have to XOR to the identity while its support is a nonempty disjoint union.  **The two
must ship together.**  This edit alone merely changes which wrong number a fabricated batch writes.

⚠ `t > Σ k` is refused SEPARATELY, and not for tidiness: `Nat` subtraction is monus, so `Σ k − t`
collapses to `0` there and a declared `k = 0` would pass a seam claiming more independent commuting
logicals than its operands contain.

⚠ `groundPatches` DEDUPES, and that is load-bearing: `05_merge_two_logicals_one_block.qec` merges
two logicals of ONE block, so the operand set is a single patch and the sum is that block's `k`.

⚠ `Σ k = 0` returns `none`, unchanged and VACUOUS — a merge on operands holding no logicals says
nothing, and the `t > Σ k` guard never fires there.  Stated, not fixed: no shipped file reaches it
and this lane changes no `t = 1` behaviour anywhere. -/
def obMergedK (ln : Nat) (bs : List (String × IdxExpr × IdxExpr)) (k : Nat)
    (tss : List (List (PKind × AddrE))) : Oblig :=
  { line := ln, binders := bs,
    test := fun _ D aenv env =>
      -- ★ `t` is the seam's width and is a PARSE-TIME `Nat`: the `&`-separated target count is
      --   syntactic, hence the same at every witness point.  `tot` is NOT — `groundPatches`
      --   dedupes AT the point — which is why the PARTITION, not a precomputed width, is the
      --   input: one value, so the count and the address list can never desync.
      let as := (tss.flatMap id).map Prod.snd
      let t  := tss.length
      let ps := groundPatches aenv env as
      let ks := ps.filterMap (fun q => (D.find? q.1).map BlockFamily.k)
      if ks.length != ps.length then
        some "a merged operand names a family the `codes:` section does not declare"
      else
        let tot := ks.foldl (· + ·) 0
        if tot == 0 then none        -- nothing to say about a block with no logicals
        else if t > tot then
          some s!"the seam measures {t} products but its operands hold only {tot} logical qubits — at most {tot} independent commuting logical operators exist there, so this batch cannot be independent"
        else if k != tot - t then
          some s!"merged block declared k = {k} but its operands hold {tot} logical qubits and the seam measures {t} product(s), which leaves {tot - t} — each independent product measured raises the stabilizer rank by one"
        else none }

/-- A seam that is open at a given point in the text: its name and every address it merged.
⚠ Kept SYMBOLICALLY, because its check count is `Σ` over distinct PATCHES and which patches those
are depends on the loop variables — i.e. on the witness point. -/
structure OpenMerge where
  name : String
  ops  : List AddrE

/-- **C4** — an `extract`'s classical range is exactly `rounds × checkCount`, and the address it
names is either a legal address in a declared family or an enclosing merged block.

⚠ A merged block's check count is MODELLED as the sum of its operands' checks.  That is a
first-order model, not a derivation — a real merged code gains seam stabilizers and loses boundary
ones — and `ParserProgram.lean:68-71` is where the tree already states it. -/
def obExtract (ln : Nat) (bs : List (String × IdxExpr × IdxExpr)) (ms : List OpenMerge)
    (ad : AddrE) (rounds : IdxExpr) (r : RangeE) : Oblig :=
  { line := ln, binders := bs,
    test := fun _ D aenv env =>
      let a : Addr := ⟨ad.family, ad.block.eval env aenv, ad.logical.eval env aenv⟩
      let ck : Option Nat :=
        match D.find? a.family with
        | some _ => if addrOK D a then (codeOf D a).map checkCount else none
        | none =>
          match ms.find? (fun m => m.name == a.family) with
          | some m =>
              let ps := groundPatches aenv env m.ops
              let cs := ps.filterMap (fun q => codeOf D ⟨q.1, q.2, 0⟩)
              if cs.length != ps.length then none
              else some ((cs.map checkCount).foldl (· + ·) 0)
          | none => none
      match ck with
      | none =>
          some s!"`extract` names `{a.family}[{a.block}][{a.logical}]`, which is neither a legal address in a declared family nor an enclosing merged block"
      | some c0 =>
          let w := r.hi.eval env aenv - r.lo.eval env aenv
          let rr := rounds.eval env aenv
          if w != rr * c0 then
            some s!"syndrome range holds {w} bits but {rr} rounds x {c0} checks needs {rr * c0}"
          else none }

/-- **C5** — a `decode` reads exactly the range the preceding `extract` wrote. -/
def obDecode (ln : Nat) (bs : List (String × IdxExpr × IdxExpr)) (prev cur : RangeE) : Oblig :=
  { line := ln, binders := bs,
    test := fun _ _ aenv env =>
      let el := prev.lo.eval env aenv
      let eh := prev.hi.eval env aenv
      let dl := cur.lo.eval env aenv
      let dh := cur.hi.eval env aenv
      if el == dl && eh == dh then none
      else some s!"`decode` reads c[{dl},{dh}) but the preceding `extract` wrote c[{el},{eh})" }

/-- **C6** — an ancilla range is covered by a LIVE enclosing `alloc` scope.

★ `live` is a FIELD of the obligation rather than baked into the closure, because a gadget's body is
read once and checked at every CALL SITE, where the enclosing scopes are the CALLER's. -/
def obCovered (ln : Nat) (bs : List (String × IdxExpr × IdxExpr)) (lv : List RangeE)
    (what : String) (r : RangeE) : Oblig :=
  { line := ln, binders := bs, live := lv,
    test := fun live _ aenv env =>
      let lo := r.lo.eval env aenv
      let hi := r.hi.eval env aenv
      if live.any (fun s =>
           decide (s.lo.eval env aenv ≤ lo) && decide (hi ≤ s.hi.eval env aenv)) then none
      else some s!"{what} names `anc[{lo},{hi})`, which no live `alloc` scope covers" }

/-! ## §10. Line-level readers for the productions the existing `Parser` cannot reach.

`Parser.parseFamily` forces a numeral count, `ParserProgram.parseHeader` forces numeral widths and
`Statements.extractStmt`/`decodeStmt`/`magicStmt` all take a `Nat` and wrap it in `.lit`.  Each of
those is a `Nat` where this grammar has an `IdxExpr`, so each needs its own reader here.  Everything
that is NOT a `Nat`/`IdxExpr` mismatch — `parseCode`, `parseDeclaredParams`, `unbracket`, `clean` —
is reused rather than rewritten. -/

-- ⚠ `parseFamilyE` — `Q : 3*n x rotatedSurface[[9,1,3]]` — WAS DELETED HERE.  It read the
--   PRE-§0b `codes:` line, the one that named a register and a count together; §0b split that into
--   a TYPE registry (`parseCodeType`) plus a per-unit register list (`parseRegDecl`), and this
--   reader was left behind with ZERO call sites in the whole tree.  It came up because `FamilyE`
--   gained its §0c `stab` field and this was the one site that would have had to write `none` into
--   it — i.e. the one site that would have manufactured a family with NO declared basis, which
--   `resolveRegs` exists to refuse.  Deleting beats updating: by consumer count it was already
--   dead, and keeping it would have kept a second, weaker way to build a `FamilyE`.

/-- ★ STRIP A TRAILING `uses c: N, anc: M, q: K` DECLARATION.

Every gadget and program header now declares its totals, at the owner's instruction: *"this is
helpful for reviewing/checking our SSA convention/index bounding, also helpful for our resource
verification."*  Because it is a SUFFIX, every production that looked at the END of a header line
saw it instead of what it was looking for — and the gadget header did something worse than refuse
(see `parseGadgetHeader`). -/
def dropUsesE (t : String) : String :=
  match t.splitOn " uses " with
  | head :: _ :: _ => head.trim
  | _ => t

/-- Split a `program[…] (regs):` header into its bracketed fields and its register list.
★ The register list is optional in the SYNTAX and required by `checkHeader`, so a file that omits
it is refused with a message about registers rather than about brackets. -/
def splitProgHeader (l : String) : Option (String × String) :=
  if !(l.startsWith "program[" && l.endsWith ":") then none else
  let t := (l.dropRight 1).trim          -- drop the trailing `:`
  let cs := t.toList
  -- ⚠⚠ THE HEADER'S `]` IS FOUND BY DEPTH.  `17_ppmrot.qec` writes
  --   `program[q: 1, c: synthBits[j+1], anc: synthAnc[j+1]]:` — the fields THEMSELVES contain
  --   brackets, so `splitOn "]"` truncates them after the first table read and `anc:` disappears
  --   without an error.  Same hazard as `parseRegDecl`; same fix.
  let rec close : List Char -> Nat -> Nat -> Option Nat
    | [], _, _ => none
    | c :: rest, d, j =>
        if c == '[' then close rest (d + 1) (j + 1)
        else if c == ']' then (if d == 0 then some j else close rest (d - 1) (j + 1))
        else close rest d (j + 1)
  match close (cs.drop 8) 0 0 with
  | none => none
  | some off =>
      let fields := String.ofList ((cs.drop 8).take off)
      -- ⚠ THE `uses` SUFFIX COMES OFF BEFORE THE `endsWith ")"` TEST.  A header now reads
      --   `program[q: 3, c: 3] (Q[1] Q) uses c: 1, anc: 10, q: 3:`, whose tail starts with `(`
      --   and ends with `3`, so this returned `""` and the file was refused for declaring no
      --   registers — the one thing the line demonstrably did declare.
      let tail := dropUsesE ((String.ofList (cs.drop (8 + off + 1))).trim)
      let regs :=
        if tail.startsWith "(" && tail.endsWith ")" then (tail.drop 1).toString.dropRight 1
        else ""
      some (fields, regs)

/-- `program[q: E, c: E, anc: E] (Surface[N] P):` — the widths as `IdxExpr`s.
`Parser.parseHeader` reads the same line with `toNat?` and so cannot see `q: 3*n`. -/

def parseHeaderE (l : String) : Option (IdxExpr × IdxExpr × IdxExpr) :=
  match splitProgHeader l with
  | none => none
  | some (inner, _) =>
  let fields := splitTop ',' inner
  let get (k : String) : Option IdxExpr :=
    (fields.find? (fun f => f.startsWith (k ++ ":"))).bind
      (fun f => parseIdx (f.drop (k.length + 1)).toString)
  -- ⚠ `anc` IS OPTIONAL, AND ITS ABSENCE MEANS ZERO.  The emitter omits a field whose value is
  --   absent rather than writing `anc: 0`, so demanding all three refused every program that
  --   allocates no ancilla patches at the top level.  `q` and `c` stay mandatory.
  -- ★ `ancilla:` IS THE SPELLING; `anc:` is accepted only so the shipped corpus keeps
  --   parsing.  Owner: *"Please use ancilla directly, not anc!"*
  -- ★ `data:` IS THE FIELD NAME, after the register it counts; `q:` is accepted so
  --   the shipped corpus and `.prog` keep parsing.
  -- At the QEC layer the field counts CODE BLOCKS, so `LogicData:` is its name;
  -- `data:` and `q:` are read too, for the shipped corpus and for `.prog`.
  match ((get "LogicData").orElse (fun _ => (get "data").orElse (fun _ => get "q"))),
        get "c" with
  | some q, some c =>
      some (q, c,
        ((get "LogicalAncilla").orElse (fun _ =>
          (get "ancilla").orElse (fun _ => get "anc"))).getD (.lit 0))
  | _, _ => none

/-- `rounds=3*n` — the symbolic twin of `Parser.parseRounds`. -/
def parseRoundsE (s : String) : Option IdxExpr :=
  let t := s.trim
  if t.startsWith "rounds=" then parseIdx (t.drop 7).toString else none

/-- `c[e]` — one outcome slot, spelled exactly as `Render.cslotOf` prints it. -/
def parseCSlot (s : String) : Option IdxExpr :=
  let t := s.trim
  if t.startsWith "c[" && t.endsWith "]" then parseIdx ((t.drop 2).toString.dropRight 1) else none

/-- The corridor a `request` presents.  `route[r,c0,w)` keeps the row (a corridor's row is what
distinguishes it from the ancilla band, `Render.lean:203-206`); `anc[lo,hi)` is read into row 2,
which is the routing band by the same declared convention. -/
def parseRouteE (s : String) : Option RegionE :=
  let t := s.trim
  if t.startsWith "route[" && t.endsWith ")" then
    match splitTop ',' ((t.drop 6).toString.dropRight 1) with
    | [r, c0, w] => do
        let re ← parseIdx r.trim
        let ce ← parseIdx c0.trim
        let we ← parseIdx w.trim
        some (RegionE.rect re ce we)
    | _ => none
  else (parseRangeE "anc" t).map (fun rg => RegionE.rect (.lit 2) rg.lo (.sub rg.hi rg.lo))

/-- The ancilla band an `alloc` opens.

★ THE WIDTH IS BUILT AS `.sub hi lo`, LITERALLY.  `Render.halfOpen` (`Render.lean:185-190`) recovers
`hi` exactly when the width is that difference and writes `lo + w` otherwise — the same number, a
DIFFERENT `IdxExpr`, and no normaliser may be used to make the two one. -/
def ancRegionE (r : RangeE) : RegionE := .rect (.lit 1) r.lo (.sub r.hi r.lo)

/-- `for LO <= v < HI:`.  ⚠ `≤` is normalised before the split, exactly as the `.prog` and
`.sysprog` readers do: splitting on `"<"` without normalising made the Unicode form yield THREE
parts and refused every corpus file. -/
def parseForE (l : String) : Option (String × IdxExpr × IdxExpr) :=
  let t := l.trim
  if !(t.startsWith "for " && t.endsWith ":") then none else
  let body := ((t.drop 4).toString.dropRight 1).replace "≤" "<="
  match body.splitOn "<" with
  | [lo, mid, hi] =>
      let m := mid.trim
      if !m.startsWith "=" then none else do
        let l' ← parseIdx lo.trim
        let h  ← parseIdx hi.trim
        some ((m.drop 1).toString.trim, l', h)
  | _ => none

/-- **`if <a> REL <b>:` AS AN IVERSON BRACKET.**  The six relations `Render.RelOp` prints
(`Render.lean:320-325`) and nothing else.

⚠ `>=`/`>`/`!=` are the NEGATIONS of the three brackets §3 defines, not three more brackets.
`notI (ltI a b)` is the term `Render.guardOf` reads back as `b - a < 1` — the same term, the same
value, and it round-trips exactly, which `x >= y` would not.

⚠ `<=` MUST BE TRIED BEFORE `<` AND `!=` BEFORE `=`, because `"a <= b".splitOn "<"` yields two
parts and would be accepted as `a < (= b)` — no, as `a` and `= b`, whose right half then fails to
parse.  A refusal, but for the wrong reason and on the wrong operator. -/
def parsePredE (s : String) : Option IdxExpr :=
  let t := (s.trim.replace "≤" "<=").replace "≥" ">="
  let mk : String → IdxExpr → IdxExpr → Option IdxExpr := fun op a b =>
    if op == "<=" then some (leI a b)
    else if op == ">=" then some (notI (ltI a b))
    else if op == "!=" then some (notI (eqI a b))
    else if op == "<" then some (ltI a b)
    else if op == ">" then some (notI (leI a b))
    else if op == "=" then some (eqI a b)
    else none
  let one : String → Option IdxExpr := fun op =>
    match t.splitOn op with
    | [aS, bS] => do
        let a ← parseIdx aS.trim
        let b ← parseIdx bS.trim
        mk op a b
    | _ => none
  ["<=", ">=", "!=", "<", ">", "="].foldl
    (fun acc op => match acc with | some e => some e | none => one op) none

/-- The binder stack a `callProg ln formals args` introduces, OUTERMOST FIRST.

⚠⚠ IT MUST MIRROR `callProg` (§3) EXACTLY — snapshots first, then formals, both in `List.range`
order, because `callProg`'s two `foldr`s put `k = 0` outermost.  A stack in any other order would
evaluate a gadget's obligations under the wrong bindings and report a PLAUSIBLE number. -/
def callBinders (ln : Nat) (formals : List String) (args : List IdxExpr) :
    List (String × IdxExpr × IdxExpr) :=
  let n := formals.length
  let snap : Nat → String := fun k => s!"#a{ln}${k}"
  (List.range n).map (fun k =>
      let a := args.getD k (.lit 0)
      (snap k, a, IdxExpr.add a (.lit 1)))
    ++ (List.range n).map (fun k =>
      let s : IdxExpr := .var (snap k)
      (formals.getD k "_", s, IdxExpr.add s (.lit 1)))

/-- ★★ A MERGE BINDING NAMES A **DECLARED** TYPE.  Owner: *"you should declare code type
`mergedSurface[[18,1,3]]` in the code declaration"*.  Repeating `[[n,k,d]]` at every merge site
stated the same parameters many times, so they could disagree; `codes:` states them once and a type
it does not list is REFUSED.  ★ `n` is still checked against the operands by `obMergedN` — the
declaration moved, the obligation did not. -/
def mergedTy (tys : List CodeType) (nm : String) : Except String (String × Nat × Nat) :=
  match tys.find? (fun t => t.tyName == nm.trim) with
  | some t => .ok (t.tyName, t.n, t.k)
  | none => .error s!"merge binds code type `{nm.trim}`, which the `codes:` section does not declare"

/-! ## §11. ★ THE READER'S STATE.

`live`, `merges` and `binders` flow DOWN into a nested block and are RESTORED on the way out.
`lastExt` flows THROUGH.  `obs`, `cExt`, `aExt` and `tabs` accumulate globally. -/

structure RState where
  /-- `alloc` scopes enclosing this line, outermost first. -/
  live    : List RangeE := []
  /-- Seams open at this line. -/
  merges  : List OpenMerge := []
  /-- Loop / `if` / call binders enclosing this line, outermost first. -/
  binders : List (String × IdxExpr × IdxExpr) := []
  /-- The range the preceding `extract` wrote — what C5 holds `decode` to. -/
  lastExt : Option RangeE := none
  obs     : List Oblig := []
  cExt    : List Extent := []
  aExt    : List Extent := []
  /-- `(line, table name)` for every `IdxExpr.arr` the file reads — C10's evidence. -/
  tabs    : List (Nat × String) := []

instance : Inhabited RState := ⟨{}⟩

/-- A gadget, plus the obligations its body owes.

⚠⚠ **A GADGET'S CHECKS CANNOT RUN WHERE IT IS WRITTEN.**  Its formals are unbound there, and an
unbound name evaluates to `0` — so checking a gadget body at its declaration would check it at
`base = 0` and report success for every call.  The obligations are therefore RECORDED and re-emitted
at each CALL SITE under `callBinders`, which is where the formals have values. -/
structure GadgetR where
  gad  : Gadget
  obs  : List Oblig := []
  cExt : List Extent := []
  aExt : List Extent := []
  tabs : List (Nat × String) := []

/-- What a block is read against: the `codes:` families and the gadgets declared EARLIER.
★ **C8 is structural**: the table holds only gadgets already read, so a call can never name a
gadget declared later and expansion terminates. -/
structure ReadCtx where
  /-- ★★ The file's `codes:` type registry — a merge BINDING names a type declared there rather
  than repeating `[[n,k,d]]` inline.  Owner: *"you should declare code type mergedSurface[[18,1,3]]
  in the code declaration"*. -/
  types   : List CodeType := []
  /-- The registers THIS UNIT declares — the program's, or one gadget's.  ★ Not the file's: that is
  the whole point of §0b. -/
  fams    : List FamilyE
  /-- Each declared register's patch base: a prefix sum for the program, a `Pbase` formal for a
  gadget. -/
  bases   : RegBases
  gadgets : List GadgetR

def noteTabs (ln : Nat) (es : List IdxExpr) (st : RState) : RState :=
  { st with tabs := st.tabs ++ (es.flatMap arrNamesOf).map (fun nm => (ln, nm)) }

/-- The indent of the next line, or `0` — `0` can never open a block, so an empty remainder reads as
"no body" without a special case. -/
def nextInd : Lines → Nat
  | (_, j, _) :: _ => j
  | [] => 0

/-! ## §12. ★★ THE LEAF STATEMENTS.

⚠⚠ **DISPATCH ORDER IS THE HAZARD.**  A gadget call matches "anything ending in `)`", and
`extract … -> c[lo,hi)`, `decode … c[lo,hi)`, `magic … -> anc[lo,hi)` and `ppmrotQEC(…) …` ALL end
in `)`.  Every keyword production is therefore tested BEFORE the call, and the call is LAST.
`.qppm`'s `File.lean:259` records this defect class from the other side. -/
def readStmt (C : ReadCtx) (st : RState) (ln : Nat) (l : String) :
    Except String (QECProg × RState) :=
  if l.startsWith "extract " then
    match ((l.drop 8).toString).splitOn "->" with
    | [lhs, rngS] =>
      match wsTop lhs with
      | [addrS, rndS] =>
        match parseAddrE addrS, parseRoundsE rndS, parseRangeE "c" rngS with
        | some ad, some rr, some cr =>
            -- ★★ §1b.  The address and the syndrome band were already PARSED and CHECKED here
            --    and then dropped on the floor; now they ride in the node.
            .ok (QECProg.stmt (QECStmt.extract rr
                   (some ⟨⟨ad.family, ad.block, ad.logical⟩, ⟨cr.lo, cr.hi⟩⟩)),
                 noteTabs ln [ad.block, ad.logical, rr, cr.lo, cr.hi]
                   { st with
                     obs  := st.obs ++ [obRange ln st.binders "c" cr,
                                        obExtract ln st.binders st.merges ad rr cr],
                     cExt := st.cExt ++ [⟨ln, st.binders, cr.hi⟩],
                     lastExt := some cr })
        | _, _, _ => .error s!"line {ln}: expected `extract addr rounds=E -> c[lo,hi)`"
      | _ => .error s!"line {ln}: expected `extract addr rounds=E -> c[lo,hi)`"
    | _ => .error s!"line {ln}: expected `extract addr rounds=E -> c[lo,hi)`"
  else if l.startsWith "decode " then
    match wsTop ((l.drop 7).toString) with
    | [rndS, rngS] =>
      match parseRoundsE rndS, parseRangeE "c" rngS with
      | some rr, some cr =>
        match st.lastExt with
        | none =>
            .error s!"line {ln}: `decode` with no preceding `extract` — there is no syndrome to submit"
        | some prev =>
            .ok (QECProg.stmt (QECStmt.decode rr (some ⟨cr.lo, cr.hi⟩)),
                 noteTabs ln [rr, cr.lo, cr.hi]
                   { st with obs := st.obs ++ [obDecode ln st.binders prev cr] })
      | _, _ => .error s!"line {ln}: expected `decode rounds=E c[lo,hi)`"
    | _ => .error s!"line {ln}: expected `decode rounds=E c[lo,hi)`"
  -- ★ `magic`, NOT `syscall magic`: the owner's spelling for this surface.
  else if l.startsWith "ppmrotQEC(" then
    let body := (l.drop 10).toString
    match closeIdx body.toList 0 0 with
    | none => .error s!"line {ln}: `ppmrotQEC(` has no matching `)`"
    | some j =>
      let angle := (String.ofList (body.toList.take j)).trim
      let after := (String.ofList (body.toList.drop (j + 1))).trim
      if !angle.startsWith "pi/2^" then
        .error s!"line {ln}: expected `ppmrotQEC(pi/2^E)`, got angle `{angle}`"
      else match parseIdx (angle.drop 5).toString with
      | none => .error s!"line {ln}: bad rotation depth in `{angle}`"
      | some depth =>
      match after.splitOn " with " with
      | [facS, tailS] =>
        match tailS.splitOn " magic states " with
        | [mS, rngsS] =>
          match wsTop rngsS with
          | [ancS, cS] =>
            match parseFactorsE facS, parseIdx mS.trim,
                  parseRangeE "anc" ancS, parseRangeE "c" cS with
            | some fac, some m, some ar, some cr =>
              if fac.isEmpty then
                .error s!"line {ln}: `ppmrotQEC` measures nothing"
              else
                let scopes := st.live ++ [ar]
                let inner : QECProg :=
                  seqAll [ .stmt (QECStmt.magic .tState (.lit 1)),
                           .stmt (QECStmt.mergeOp (targetAt C.bases fac)),
                           .stmt (QECStmt.extract (.lit 1)),
                           .stmt (QECStmt.decode (.lit 1)),
                           .stmt QECStmt.split ]
                -- ⚠ THE BINDER IS `#`-PREFIXED AND THEREFORE UNWRITABLE: no source line can name
                --   it (`clean` strips from `#`), so the desugaring cannot capture a user index.
                let loopV := s!"#p{ln}"
                let bs := st.binders ++ [(loopV, IdxExpr.lit 0, m)]
                let prog : QECProg :=
                  seqAll [ .stmt (QECStmt.alloc (ancRegionE ar)),
                           QECProg.forRange loopV (.lit 0) m inner,
                           .stmt QECStmt.free ]
                let ckOb : Oblig :=
                  { line := ln, binders := st.binders,
                    test := fun _ D aenv env =>
                      match fac.head? with
                      | none => none
                      | some f0 =>
                        let a : Addr :=
                          ⟨f0.2.family, f0.2.block.eval env aenv, f0.2.logical.eval env aenv⟩
                        match (if addrOK D a then codeOf D a else none) with
                        | none => some s!"`ppmrotQEC` measures `{a.family}[{a.block}][{a.logical}]`, which is not a legal address"
                        | some cd =>
                          let need := m.eval env aenv * checkCount cd
                          let have' := cr.hi.eval env aenv - cr.lo.eval env aenv
                          if have' != need then
                            some s!"`ppmrotQEC` writes {have'} syndrome bits but {m.eval env aenv} rounds x {checkCount cd} checks needs {need}"
                          else none }
                .ok (prog,
                     noteTabs ln ([depth, m, ar.lo, ar.hi, cr.lo, cr.hi]
                                   ++ fac.flatMap (fun p => [p.2.block, p.2.logical]))
                       { st with
                         obs := st.obs
                                 ++ [obRange ln st.binders "anc" ar, obRange ln st.binders "c" cr]
                                 ++ fac.map (fun p => obAddr ln bs "`ppmrotQEC`" p.2)
                                 ++ [obCovered ln bs scopes "`ppmrotQEC`'s seam" ar, ckOb]
                         cExt := st.cExt ++ [⟨ln, st.binders, cr.hi⟩]
                         aExt := st.aExt ++ [⟨ln, st.binders, ar.hi⟩]
                         lastExt := none })
            | _, _, _, _ =>
              .error s!"line {ln}: expected `ppmrotQEC(pi/2^E) <factors> with E magic states anc[lo,hi) c[lo,hi)`"
          | _ => .error s!"line {ln}: expected `… anc[lo,hi) c[lo,hi)` after `magic states`"
        | _ => .error s!"line {ln}: expected `… with E magic states …`"
      | _ => .error s!"line {ln}: expected `… with E magic states …`"
  -- ★★ AN **UNSCOPED** `request route[r,c0,w)` AND ITS `release`.
  --
  -- ⚠ A corridor's lifetime is NOT a subtree.  `Lower.measBlock` emits
  --   `request … merge … extract … decode … split … release`, so the `release` is a SIBLING of the
  --   request an arbitrary distance down the `seq` spine, exactly as `free` is for `alloc`.  The
  --   scoped `request …:` form covers the case where it happens to nest; this covers the case the
  --   lowering actually produces, and `Render.stmtItems` already prints both as leaves.
  -- ⚠⚠ **ROUTING IS NOT PART OF THIS LANGUAGE.**  Owner, 2026-08-24: *"There is no need to
  --    consider routing at QEC layer, please delete all `request route[…)` and `release`.  They
  --    are illegal."*  A corridor is a FLOORPLAN concern; a `.qec` says which logical operators are
  --    measured and on which blocks, and the router that realises them is the system VM's problem
  --    — the same division `magic |T> xN` already draws (where the state came from is not stated
  --    here either).  ⚠ `QECStmt.request`/`.release` remain KERNEL constructors: the reference
  --    monitor still models grants, and `ResourceKernel.canMerge` still demands one.  What is
  --    refused is a `.qec` FILE containing them.
  -- ★★ `<count> magic <species> -> anc[lo,hi)`.  Owner, 2026-08-25: the count reads FIRST.
  --
  -- ⚠ THE OLD FORM WAS `magic |T> xN -> anc[lo,hi)`, and the `x` was a bare token whose only job
  --   was to keep the species from running into the number.  It had to be explained twice, which
  --   is the argument against it: `3 magic |T>` needs no explaining, and it matches the
  --   `ppmrotQEC … with E magic states` production, which already puts the count first.
  --
  -- ⚠⚠ DISPATCH: this arm is now AFTER `ppmrotQEC(`, deliberately.  A `ppmrot` line contains
  --   ` magic ` too (`with E magic states`), so a test on ` magic ` alone would swallow it — the
  --   same "dispatch order is the hazard" this section opens with.
  else if (l.splitOn " magic ").length == 2 && (l.splitOn "->").length == 2 then
    match l.splitOn "->" with
    | [lhs, ancS] =>
      match lhs.splitOn " magic " with
      | [cS, kS] =>
        let kind : Option MagicKind :=
          if kS.trim == "|T>" then some .tState
          else if kS.trim == "|CCZ>" then some .cczState else none
        match kind, parseIdx cS.trim, parseRangeE "anc" ancS with
        | some kk, some cc, some ar =>
            if cc == IdxExpr.lit 0 then
              .error s!"line {ln}: `magic` draws ZERO states — a draw of nothing is not a draw"
            else
              .ok (QECProg.stmt (QECStmt.magic kk cc (some ⟨ar.lo, ar.hi⟩)),
                   noteTabs ln [cc, ar.lo, ar.hi]
                     { st with obs := st.obs ++ [obRange ln st.binders "anc" ar,
                                                 obCovered ln st.binders st.live "`magic`" ar] })
        | _, _, _ => .error s!"line {ln}: expected `<count> magic |T> -> anc[lo,hi)`"
      | _ => .error s!"line {ln}: expected `<count> magic |T> -> anc[lo,hi)`"
    | _ => .error s!"line {ln}: expected `<count> magic |T> -> anc[lo,hi)`"
  else if l.startsWith "request " || l == "release" then
    .error s!"line {ln}: `{l}` — routing is not expressible in a `.qec` file. A corridor is a floorplan concern; this layer states which logical operators are measured, and the router is the system VM's problem."
  -- ★★ AN **UNSCOPED** `alloc anc[lo,hi)` — allocated, and NOT freed.
  --
  -- ⚠⚠ THIS IS NOT A CONVENIENCE, AND IT IS NOT A SECOND SPELLING OF THE SCOPED FORM.  A `|Y+⟩`
  --    ancilla must stay live until the gadget that consumes it measures it, and the `.qppm` does
  --    not say when that is — all 1,012 preparations name the same site.  `Lower.lean` §H makes
  --    the call in as many words: freeing immediately UNDER-states `progPeakTiles`, "which is the
  --    forbidden direction", so the `free` is deliberately not emitted and `Drops.yPrepUnfreed`
  --    counts the imbalance.  `Render` already prints such an `.alloc` flat and colon-less, on
  --    purpose.  The READER simply had no production for it, so the one shape the lowering is
  --    required to produce was the one shape the language could not read.
  --
  -- ★ The obligations are the SCOPED form's, minus the scope: the range is still checked and still
  --   contributes to `aExt`, so the `anc:` header still has to account for it.  What is absent is
  --   `st.live`, and that is the truth — nothing closes over this patch.
  -- ★★ A FLAT `split` — the closer of a flat merge (owner: no indentation, no `:`).  Both the bare
  --   form and the corpus's `Z[…] Z[…] = split T0`, which names what the seam yields.
  else if l == "split" || (l.splitOn " = split ").length == 2 then
    .ok (QECProg.stmt QECStmt.split, { st with merges := st.merges.dropLast })
  -- ★★ A FLAT `mergeBatchHR`: the HYPERGRAPH gadget (main.tex:439).  Same shape as `mergeBatch`,
  --   same node, same costs — it differs ONLY in which non-interference condition is checked:
  --   C11′ (pairwise LOGICAL disjointness + the ancilla floor) instead of C11 (pairwise PHYSICAL
  --   support disjointness).  ⚠ Tested first: `" = mergeBatch "` demands a space after the word,
  --   so `mergeBatchHR` cannot match it — but ordering it first keeps that independent of a future
  --   edit to either pattern.
  else if (l.splitOn " = mergeBatchHR ").length == 2 then
    match (l.splitOn " with ") with
    | [lhs, ancS] =>
      match lhs.splitOn " = mergeBatchHR " with
      | [decl, tgtsS] =>
        match wsTop decl with
        | [tyS, nmS] =>
          match (tgtsS.splitOn " & ").mapM parseFactorsE, parseRangeE "anc" ancS,
                mergedTy C.types tyS with
          | some tgts, some ar, .ok dp =>
            if tgts.isEmpty || tgts.any List.isEmpty then
              .error s!"line {ln}: a `mergeBatchHR` target measures nothing"
            -- ⚠⚠ §0b: a unit addresses ONLY the registers its signature declares.
            else match unknownReg C.bases "`mergeBatchHR`" (tgts.flatMap id) with
            | some e => .error s!"line {ln}: {e}"
            | none =>
              let addrs := (tgts.flatMap id).map Prod.snd
              .ok (QECProg.stmt (QECStmt.mergeBatch (tgts.map (targetAt C.bases))),
                   noteTabs ln ([ar.lo, ar.hi] ++ addrs.flatMap (fun a => [a.block, a.logical]))
                     { st with
                       merges := st.merges ++ [⟨nmS.trim, addrs⟩],
                       obs := st.obs ++ [obRange ln st.binders "anc" ar,
                                         obCovered ln st.binders st.live "`mergeBatchHR`" ar,
                                         obMergedN ln st.binders dp.2.1 addrs,
                                         obMergedK ln st.binders dp.2.2 tgts]
                               ++ addrs.map (fun a => obAddr ln st.binders "`mergeBatchHR`" a)
                               ++ [obBatchLogicalDisjoint ln st.binders C.fams ar tgts,
                                   obBatchIndep    ln st.binders tgts] })
          | _, _, _ =>
            .error s!"line {ln}: expected `<Type> T = mergeBatchHR <F> & <F> with anc[lo,hi)`"
        | _ => .error s!"line {ln}: expected `<Type> <name> = mergeBatchHR …`"
      | _ => .error s!"line {ln}: expected `<Type> <name> = mergeBatchHR …`"
    | _ => .error s!"line {ln}: expected `… with anc[lo,hi)`"
  -- ★★ A FLAT `mergeBatch`: `<Type> T0 = mergeBatch <F> & <F> with anc[lo,hi)` — no trailing `:`.
  --   ⚠ THE GROUND READER IS INDENTATION-BLIND (`Parser.logicalLines` trims), so §13's BLOCK form
  --   is unreadable there and `qec_def` could bind no file containing a batch.  The flat form is
  --   the shape both readers agree on, exactly as it already is for `merge` below — and MEASURED,
  --   File.lean had no flat batch either, so `line N: unknown statement` was the answer on BOTH
  --   rails.  ★ The block form is NOT removed: it stays the form a `for`/`if` body nests under.
  --   ★ No dispatch collision: the block form is tried first in `readBlockAt` and requires a
  --   trailing `:`; the CALL production requires a `(`, and a batch line has none.
  else if (l.splitOn " = mergeBatch ").length == 2 then
    match (l.splitOn " with ") with
    | [lhs, ancS] =>
      match lhs.splitOn " = mergeBatch " with
      | [decl, tgtsS] =>
        match wsTop decl with
        | [tyS, nmS] =>
          match (tgtsS.splitOn " & ").mapM parseFactorsE, parseRangeE "anc" ancS,
                mergedTy C.types tyS with
          | some tgts, some ar, .ok dp =>
            if tgts.isEmpty || tgts.any List.isEmpty then
              .error s!"line {ln}: a `mergeBatch` target measures nothing"
            -- ⚠⚠ §0b: a unit addresses ONLY the registers its signature declares.
            else match unknownReg C.bases "`mergeBatch`" (tgts.flatMap id) with
            | some e => .error s!"line {ln}: {e}"
            | none =>
              let addrs := (tgts.flatMap id).map Prod.snd
              .ok (QECProg.stmt (QECStmt.mergeBatch (tgts.map (targetAt C.bases))),
                   noteTabs ln ([ar.lo, ar.hi] ++ addrs.flatMap (fun a => [a.block, a.logical]))
                     { st with
                       merges := st.merges ++ [⟨nmS.trim, addrs⟩],
                       obs := st.obs ++ [obRange ln st.binders "anc" ar,
                                         obCovered ln st.binders st.live "`mergeBatch`" ar,
                                         obMergedN ln st.binders dp.2.1 addrs,
                                         obMergedK ln st.binders dp.2.2 tgts]
                               ++ addrs.map (fun a => obAddr ln st.binders "`mergeBatch`" a)
                               ++ [obBatchDisjoint ln st.binders C.fams tgts,
                                   obBatchIndep    ln st.binders tgts] })
          | _, _, _ =>
            .error s!"line {ln}: expected `<Type> T = mergeBatch <F> & <F> with anc[lo,hi)`"
        | _ => .error s!"line {ln}: expected `<Type> <name> = mergeBatch …`"
      | _ => .error s!"line {ln}: expected `<Type> <name> = mergeBatch …`"
    | _ => .error s!"line {ln}: expected `… with anc[lo,hi)`"
  -- ★★ A FLAT MERGE: `<Type> T0 = merge <factors> with anc[lo,hi)` — no trailing `:`.
  else if (l.splitOn " = merge ").length == 2 then
    match (l.splitOn " with ") with
    | [lhs, ancS] =>
      match lhs.splitOn " = merge " with
      | [decl, facS] =>
        match wsTop decl with
        | [tyS, nmS] =>
          match parseFactorsE facS, parseRangeE "anc" ancS, mergedTy C.types tyS with
          | some fac, some ar, .ok dp =>
            if fac.isEmpty then .error s!"line {ln}: `merge` measures nothing"
            else match unknownReg C.bases "`merge`" fac with
            | some e => .error s!"line {ln}: {e}"
            | none =>
              let addrs := fac.map Prod.snd
              .ok (QECProg.stmt (QECStmt.mergeOp (targetAt C.bases fac)
                     (some ⟨dp.1, nmS.trim, dp.2.1, dp.2.2, ⟨ar.lo, ar.hi⟩⟩)),
                   noteTabs ln ([ar.lo, ar.hi] ++ addrs.flatMap (fun a => [a.block, a.logical]))
                     { st with
                       merges := st.merges ++ [⟨nmS.trim, addrs⟩],
                       obs := st.obs ++ [obRange ln st.binders "anc" ar,
                                         obCovered ln st.binders st.live "`merge`" ar,
                                         obMergedN ln st.binders dp.2.1 addrs,
                                      -- ★ ONE product, so `t = 1` — today's rule, unchanged.
                                      obMergedK ln st.binders dp.2.2 [fac]]
                               ++ addrs.map (fun a => obAddr ln st.binders "`merge`" a) })
          | _, _, _ => .error s!"line {ln}: expected `<Type> T = merge <factors> with anc[lo,hi)`"
        | _ => .error s!"line {ln}: expected `<Type> <name> = merge …`"
      | _ => .error s!"line {ln}: expected `<Type> <name> = merge …`"
    | _ => .error s!"line {ln}: expected `… with anc[lo,hi)`"
  -- ⚠⚠ `release_ancilla` IS A **SYSTEM-LAYER** INSTRUCTION AND HAS NO `.qec` SPELLING (owner,
  --   2026-09-04).  The `.qec` states what is allocated and what is done with it; WHEN the
  --   qubits stop being live is the VM layer's question, and R2 derives it there from the magic
  --   injection it is already lowering.  Keeping it out of this language is what lets
  --   `LogicalAncilla` stay a purely logical declaration.
  else if l == "free" || l.startsWith "release_ancilla" then
    .error s!"line {ln}: `free`/`release_ancilla` is not part of this language — `alloc` is a flat declaration and the `anc:` header states the total.  Liveness is stated at the SYSTEM layer, where `release_ancilla count=N ancilla[b]` is an instruction.  Remove it."
  else if False then
    -- ★ The closer of a FLAT `alloc`.  It used to be emitted by the scoped form and never written;
    --   with `alloc` flat (owner's ruling) it is an ordinary statement like every other.
    -- ⚠⚠ IT POPS `st.live`.  Liveness used to be maintained by the BLOCK — a band was live for the
    --   body and restored on the way out — and flattening the syntax must not silently delete the
    --   obligation: `obCovered` still refuses a `merge`/`magic` naming a band no `alloc` holds.
    --   The scope is now the alloc/free INTERVAL rather than an indented block; same property,
    --   stated by the text instead of by the nesting.
    .ok (QECProg.stmt QECStmt.free, { st with live := st.live.dropLast })
  else if l.startsWith "alloc " then
    match parseRangeE "anc" ((l.drop 6).toString) with
    | none => .error s!"line {ln}: expected `alloc anc[lo,hi)` or `alloc anc[lo,hi):`"
    | some r =>
        .ok (QECProg.stmt (QECStmt.alloc (ancRegionE r)),
             noteTabs ln [r.lo, r.hi]
               { st with live := st.live ++ [r],
                         obs  := st.obs ++ [obRange ln st.binders "anc" r],
                         aExt := st.aExt ++ [⟨ln, st.binders, r.hi⟩] })
  -- ★ THE CALL, LAST — everything ending in `)` reaches here.
  else if l.endsWith ")" && (l.splitOn "(").length ≥ 2 then
    -- ⚠ SPLIT ON THE **FIRST** `(` ONLY.  `splitOn "("` cuts at every one, so an argument that
    --   needs parentheses — `(a + b)*c`, which `IdxExpr.fmt` emits whenever precedence demands —
    --   yields THREE parts and the call is refused.  `.qppm`'s `parseCall` found this by parsing
    --   its own printer's output.
    match l.trim.splitOn "(" with
    | nm :: tl@(_ :: _) =>
      let argsS := String.intercalate "(" tl
      let args0 := (splitTop ',' (argsS.dropRight 1)).filter (fun x => !x.isEmpty)
      -- ★★ §0b.  AN ARGUMENT IS AN INDEX EXPRESSION **OR A REGISTER NAME**.  A register is passed
      --    BY NAME and resolves to ITS BASE in the CALLER's scope — which is exactly what the
      --    callee's synthesised `<Name>base` formal expects.  The register table is consulted
      --    FIRST: a bare identifier that names a register in scope is that register, not a
      --    variable that happens to share its spelling.
      match C.gadgets.find? (fun g => g.gad.name == nm.trim) with
      | none =>
          .error s!"line {ln}: call to `{nm.trim}`, which no `gadget` declared EARLIER in this file defines"
      | some g =>
        let nAll := g.gad.formals.length
        let nReg := g.gad.regs.length
        if args0.length != nAll then
          .error s!"line {ln}: `{nm.trim}` takes {nAll} arguments but {args0.length} were given"
        else
        -- ★★★ §0b′.  **THE REGISTER ARGUMENTS ARE CHECKED HERE, AND NOWHERE ELSE CAN CHECK THEM.**
        --
        -- A gadget body is read ONCE, against ITS OWN signature: `C.fams` inside the body is the
        -- gadget's register list, `C.bases` is `Pbase`/`Qbase`, and every obligation the body owes
        -- is recorded against those formals.  So the two facts a `mergeBatch` in that body silently
        -- ASSUMES — that two register formals name two DIFFERENT blocks, and that `P`'s declared
        -- code type is the one whose basis its supports should be read in — are facts about the
        -- CALL, not about the body.  They cannot be discharged where the body is written (the
        -- formals have no values there, and `IdxExpr.eval` reads them as `0`), and they are not
        -- visible after `QECProg.call` is built (its arguments are `IdxExpr`s: a register has
        -- already become a base and its NAME is gone).  This is the one point where both are known.
        --
        -- ⚠⚠ AND IT IS A **SYNTACTIC** REFUSAL, NOT AN `Oblig`.  An obligation under a zero-trip
        --   loop is vacuous at that witness point (§9), so `for 0 <= i < n:` with a point at `n = 0`
        --   would silently un-check every call in the body.  Register arguments are written text
        --   and are the same at every parameter point, so nothing is deferred and nothing can be
        --   skipped.
        --
        -- ★ The register parameters are the LAST `nReg` formals, because `readTop` builds
        --   `formals := ixs ++ regs.map regBaseName` — one order, stated in one place.
        let regArgs := (args0.drop (nAll - nReg)).map String.trim
        match (g.gad.regs.zip regArgs).findSome? (fun (rd, an) =>
                match C.fams.find? (fun f => f.name == an) with
                -- ⚠ A REGISTER PARAMETER FED AN ORDINARY INDEX EXPRESSION.  `seam(0, 0, P, 0)`
                --   parsed: the `0` became `Qbase`, so the callee addressed `Q[b]` at patch `b`
                --   with no register behind it — a plausible patch index, and its declared type a
                --   fiction.  A register is passed BY NAME (§0b) and this is what enforces it.
                | none =>
                    some s!"line {ln}: `{nm.trim}`'s register parameter `{rd.tyName}[…] {rd.name}` is passed `{an}`, which is not a register this unit declares — a register argument is passed BY NAME, and an index expression there hands the callee a patch base with no block behind it"
                -- ⚠⚠ **HOLE B — TYPE SUBSTITUTION.**  The callee's declared type is the basis
                --   `obBatchDisjoint` reads the PHYSICAL SUPPORT of `{rd.name}[b][j]` out of
                --   (`C.fams` inside the body is the CALLEE's register list).  Two `codes:` entries
                --   can build the same code and declare different representatives — `logX[0]` and
                --   its stabilizer multiple — so ONE TOKEN in the gadget's signature moved a seam
                --   from refused to accepted while the program, the body and the batch all stayed
                --   byte-identical.  Measured, not supposed.
                | some f =>
                    if f.ty != rd.tyName then
                      some s!"line {ln}: `{nm.trim}` declares its register parameter `{rd.name}` as `{rd.tyName}`, but the caller passes register `{an}`, which is declared `{f.ty}` — a gadget's declared type is the basis every physical-support check inside its body reads, so a substituted type moves the support of `{rd.name}[b][j]` without changing one line of the body"
                    else none) with
        | some e => .error e
        | none =>
        -- ⚠⚠ **HOLE A — REGISTER ALIASING.**  `BlockKey` is `(family, block)` and inside a gadget
        --   the family is the FORMAL's name, so `Z[P[0][0]]` and `Z[Q[0][1]]` key differently no
        --   matter what the caller passed.  `seam(…, P, P)` therefore read as a two-block seam and
        --   C11 accepted it, while the resolved program put both targets on ONE block with
        --   overlapping support.  ⚠ Do NOT try to fix this by re-keying on `patchAt`: the
        --   `BlockKey` docstring records why a base and a prefix sum were both rejected, and those
        --   reasons stand.  Distinctness HERE is what makes the key faithful — by induction on call
        --   depth, since the program's own registers are laid out by prefix sum over distinct names.
        match regArgs.zipIdx.findSome? (fun (an, i) =>
                if (regArgs.take i).contains an then some an else none) with
        | some an =>
            .error s!"line {ln}: `{nm.trim}` is passed register `{an}` for TWO of its register parameters. A gadget's body assumes its register parameters name DIFFERENT blocks — that assumption is what lets a `mergeBatch` inside it read one operator under each formal as physically disjoint — so an aliased call would let a seam overlap itself and be accepted"
        | none =>
        match args0.mapM (fun a =>
                match C.bases.find? (fun p => p.1 == a.trim) with
                | some (_, base) => some base
                | none => parseIdx a) with
        | none => .error s!"line {ln}: bad argument list in `{l}`"
        | some args =>
            let cb := callBinders ln g.gad.formals args
            let bs := st.binders ++ cb
            -- ★★★ THE CALL SURVIVES.  This line used to be `callProg ln … g.gad.body`, which
            --   spliced the callee in at the call site: the same program, a size that depends on
            --   the parameters, and the gadget's name gone.  `callBinders` below is UNCHANGED and
            --   still needed — the obligations re-emitted at this site must be read with the
            --   formals bound, which is a fact about the CHECK, not about the representation.
            .ok (QECProg.call nm.trim args,
                 noteTabs ln args
                   { st with
                     obs  := st.obs ++ g.obs.map (fun o =>
                               { o with binders := bs ++ o.binders, live := st.live ++ o.live })
                     cExt := st.cExt ++ g.cExt.map (fun e => { e with binders := bs ++ e.binders })
                     aExt := st.aExt ++ g.aExt.map (fun e => { e with binders := bs ++ e.binders })
                     tabs := st.tabs ++ g.tabs })
    | _ => .error s!"line {ln}: expected `name(args)` in `{l}`"
  else .error s!"line {ln}: unknown statement `{l}`"

/-! ## §13. ★★ THE BLOCK READER — ONE FUNCTION, AN ACCUMULATOR, AND THE REMAINDER COMES BACK.

⚠⚠ **THE UNCONSUMED REMAINDER IS RETURNED.**  At PPM a reader that returned `[]` TRUNCATED its own
block: every line after a gadget call vanished, all fourteen artifacts silently lost lines
(`70_Gidney2025` 1158 → 1000), and the emitter's gate could not see it because the dropped
statements were INSIDE gadget bodies and the gadget TALLY was still exactly right
(`QParamPPM/File.lean:277-304`).  This is the single most expensive defect class on this rail.

⚠⚠ **THE SIBLING RECURSION IS AN ACCUMULATOR.**  Written the obvious way — recurse for the rest of
the block, then cons — the descent is once per LINE, and `60_GE2021` is 11,082.  `QParamSys` records
that overflowing the elaborator's stack this way took down the largest listing in the corpus.  With
`acc` the sibling call is a tail call and the only genuine recursion left is into a BODY, whose
depth is the nesting depth.

⚠ **FUEL IS THE REMAINING LINE COUNT AND RUNNING OUT IS AN ERROR, NOT A RETURN.**  `QParamSys`
returns `ok` at fuel `0`; that is safe only because its fuel provably cannot run out, and a reader
that answers `ok` on exhaustion is a reader that truncates silently the day the bound is wrong.

⚠ **OVER-INDENTATION IS REFUSED.**  `.qppm`'s reader accepts it, which means a mis-indented
statement joins the wrong block and the file still parses. -/
def readBlockAt : Nat → Nat → ReadCtx → RState → Lines → List QECProg →
    Except String (List QECProg × RState × Lines)
  | 0, _, _, _, _, _ =>
      .error "block reader ran out of fuel — this is a reader defect, not a file defect"
  | _ + 1, _, _, st, [], acc => .ok (acc.reverse, st, [])
  | f + 1, ind, C, st, (ln, i, l) :: rest, acc =>
    if i < ind then .ok (acc.reverse, st, (ln, i, l) :: rest)
    else if i > ind then
      .error s!"line {ln}: unexpected indentation before `{l}` — expected {ind} spaces, found {i}"
    else
      let cInd := nextInd rest
      let deeper := cInd > i
      -- `else:` reaches here only when no `if` opened at this indent.
      if l == "else:" then
        .error s!"line {ln}: dangling `else` — no `if` opens a block at this indentation"
      else if l.startsWith "for " && l.endsWith ":" then
        match parseForE l with
        | none => .error s!"line {ln}: expected `for LO <= v < HI:`"
        | some (v, lo, hi) =>
          if !deeper then .error s!"line {ln}: `for` has an empty body" else
          match readBlockAt f cInd C
                  (noteTabs ln [lo, hi] { st with binders := st.binders ++ [(v, lo, hi)] })
                  rest [] with
          | .error e => .error e
          | .ok (body, st', rest') =>
            if body.isEmpty then .error s!"line {ln}: `for` has an empty body" else
            readBlockAt f ind C { st' with binders := st.binders } rest'
              (QECProg.forRange v lo hi (seqAll body) :: acc)
      else if l.startsWith "if " && l.endsWith ":" then
        match parsePredE ((l.drop 3).toString.dropRight 1) with
        | none =>
            .error s!"line {ln}: expected `if <a> REL <b>:` with REL one of `<` `<=` `=` `>=` `>` `!=`"
        | some g =>
          if !deeper then .error s!"line {ln}: `if` has an empty body" else
          match readBlockAt f cInd C
                  (noteTabs ln [g] { st with binders := st.binders ++ [(s!"#g{ln}", .lit 0, g)] })
                  rest [] with
          | .error e => .error e
          | .ok (thn, st1, rest1) =>
            if thn.isEmpty then .error s!"line {ln}: `if` has an empty body" else
            match rest1 with
            | (ln2, i2, l2) :: more =>
              if i2 == ind && l2 == "else:" then
                let eInd := nextInd more
                if eInd ≤ i2 then .error s!"line {ln2}: `else` has an empty body" else
                match readBlockAt f eInd C
                        { st1 with binders := st.binders ++ [(s!"#e{ln}", .lit 0, notI g)] }
                        more [] with
                | .error e => .error e
                | .ok (els, st2, rest2) =>
                  if els.isEmpty then .error s!"line {ln2}: `else` has an empty body" else
                  -- ⚠ `lastExt` IS CLEARED PAST AN `if`: an extract inside a branch need not have
                  --   run, so a later `decode` naming it would be a check that passed by luck.
                  readBlockAt f ind C { st2 with binders := st.binders, lastExt := none } rest2
                    (iteProg ln g (seqAll thn) (seqAll els) :: acc)
              else
                readBlockAt f ind C { st1 with binders := st.binders, lastExt := none } rest1
                  (iteProg ln g (seqAll thn) .skip :: acc)
            | [] =>
              readBlockAt f ind C { st1 with binders := st.binders, lastExt := none } rest1
                (iteProg ln g (seqAll thn) .skip :: acc)
      -- ★ SCOPED `alloc` — the `free` is EMITTED, never written.  An `alloc` whose closer a human
      --   has to remember is an `alloc` a human forgets, and an unfreed patch costs nothing.
      else if l.startsWith "alloc " && l.endsWith ":" then
        match parseRangeE "anc" ((l.drop 6).toString.dropRight 1) with
        | none => .error s!"line {ln}: expected `alloc anc[lo,hi):`"
        | some r =>
          if !deeper then
            .error s!"line {ln}: `alloc` has an empty body — a scope holding nothing allocates nothing"
          else
          match readBlockAt f cInd C
                  (noteTabs ln [r.lo, r.hi]
                    { st with live := st.live ++ [r],
                              obs := st.obs ++ [obRange ln st.binders "anc" r],
                              aExt := st.aExt ++ [⟨ln, st.binders, r.hi⟩] })
                  rest [] with
          | .error e => .error e
          | .ok (body, st', rest') =>
            if body.isEmpty then .error s!"line {ln}: `alloc` has an empty body" else
            readBlockAt f ind C { st' with live := st.live } rest'
              (seqAll ([QECProg.stmt (QECStmt.alloc (ancRegionE r))] ++ body
                        ++ [QECProg.stmt QECStmt.free]) :: acc)
      -- ★ SCOPED `request` — the corridor is handed back by the CLOSER, not by a written `release`.
      else if l.startsWith "request " && l.endsWith ":" then
        match parseRouteE ((l.drop 8).toString.dropRight 1) with
        | none => .error s!"line {ln}: expected `request anc[lo,hi):` or `request route[r,c0,w):`"
        | some g =>
          if !deeper then .error s!"line {ln}: `request` has an empty body" else
          match readBlockAt f cInd C st rest [] with
          | .error e => .error e
          | .ok (body, st', rest') =>
            if body.isEmpty then .error s!"line {ln}: `request` has an empty body" else
            readBlockAt f ind C st' rest'
              (seqAll ([QECProg.stmt (QECStmt.request g)] ++ body
                        ++ [QECProg.stmt QECStmt.release]) :: acc)
      -- ★ `when` BEFORE `merge`: a `condMerge` line contains the word `merge` too.
      else if (l.splitOn " = when ").length == 2 && l.endsWith ":" then
        match (l.dropRight 1).splitOn " with " with
        | [lhs, ancS] =>
          match lhs.splitOn " = when " with
          | [decl, sel0] =>
            match wsTop decl with
            | [tyS, nmS] =>
              match sel0.trim.splitOn "] merge " with
              | [selS, tgts] =>
                if !selS.trim.startsWith "parity[" then
                  .error s!"line {ln}: expected `when parity[c[e], …] merge <F> : <F>`"
                else
                match tgts.splitOn " : " with
                | [tS, eS] =>
                  match ((splitTop ',' ((selS.trim.drop 7).toString)).filter
                            (fun x => !x.isEmpty)).mapM parseCSlot,
                        parseFactorsE tS, parseFactorsE eS,
                        parseRangeE "anc" ancS, mergedTy C.types tyS with
                  | some sel, some fT, some fE, some ar, .ok dp =>
                    if fT.isEmpty || fE.isEmpty then
                      .error s!"line {ln}: a `when … merge` branch measures nothing"
                    else if !deeper then
                      .error s!"line {ln}: `{nmS.trim}` has an empty body — a seam that closes immediately measures nothing"
                    else
                    let addrs := (fT ++ fE).map Prod.snd
                    let st0 := noteTabs ln ([ar.lo, ar.hi] ++ sel
                                   ++ addrs.flatMap (fun a => [a.block, a.logical]))
                      { st with
                        merges := st.merges ++ [⟨nmS.trim, addrs⟩],
                        obs := st.obs ++ [obRange ln st.binders "anc" ar,
                                          obCovered ln st.binders st.live "`when … merge`" ar,
                                          obMergedN ln st.binders dp.2.1 addrs,
                                      -- ★ ONE pseudo-target ON PURPOSE: a conditional merge
                                      --   measures one BRANCH, never both, so t = 1; but `tot`
                                      --   must still see every patch either branch joins, hence
                                      --   `fT ++ fE` and not `[fT]`.  ⚠ `[fT, fE]` would silently
                                      --   make t = 2 for every conditional merge.
                                      obMergedK ln st.binders dp.2.2 [fT ++ fE]]
                                ++ addrs.map (fun a => obAddr ln st.binders "`when … merge`" a) }
                    match readBlockAt f cInd C st0 rest [] with
                    | .error e => .error e
                    | .ok (body, st', rest') =>
                      if body.isEmpty then .error s!"line {ln}: `{nmS.trim}` has an empty body" else
                      readBlockAt f ind C { st' with merges := st.merges } rest'
                        (seqAll ([QECProg.stmt
                                    (QECStmt.condMerge sel (targetAt C.bases fT) (targetAt C.bases fE))]
                                  ++ body ++ [QECProg.stmt QECStmt.split]) :: acc)
                  | _, _, _, _, _ =>
                    .error s!"line {ln}: expected `<code>[[n,k,d]] T = when parity[c[e]] merge <F> : <F> with anc[lo,hi):`"
                | _ => .error s!"line {ln}: expected two branches, `<F> : <F>`, in a `when … merge`"
              | _ => .error s!"line {ln}: expected `when parity[c[e], …] merge …`"
            | _ => .error s!"line {ln}: expected `<code>[[n,k,d]] <name> = when …`"
          | _ => .error s!"line {ln}: expected `<code>[[n,k,d]] <name> = when …`"
        | _ => .error s!"line {ln}: expected `… with anc[lo,hi):`"
      else if (l.splitOn " = mergeBatch ").length == 2 && l.endsWith ":" then
        match (l.dropRight 1).splitOn " with " with
        | [lhs, ancS] =>
          match lhs.splitOn " = mergeBatch " with
          | [decl, tgtsS] =>
            match wsTop decl with
            | [tyS, nmS] =>
              match (tgtsS.splitOn " & ").mapM parseFactorsE,
                    parseRangeE "anc" ancS, mergedTy C.types tyS with
              | some tgts, some ar, .ok dp =>
                if tgts.any List.isEmpty || tgts.isEmpty then
                  .error s!"line {ln}: a `mergeBatch` target measures nothing"
                else if !deeper then
                  .error s!"line {ln}: `{nmS.trim}` has an empty body"
                -- ⚠⚠ §0b GATE, WHICH THIS PRODUCTION WAS MISSING.  `merge` applies `unknownReg`
                --   (below); the batch applied it to nothing, so a batch could name a register the
                --   unit does not declare and `patchAt` would default it to base 0.
                else match unknownReg C.bases "`mergeBatch`" (tgts.flatMap id) with
                | some e => .error s!"line {ln}: {e}"
                | none =>
                let addrs := (tgts.flatMap id).map Prod.snd
                let st0 := noteTabs ln ([ar.lo, ar.hi]
                               ++ addrs.flatMap (fun a => [a.block, a.logical]))
                  { st with
                    merges := st.merges ++ [⟨nmS.trim, addrs⟩],
                    obs := st.obs ++ [obRange ln st.binders "anc" ar,
                                      obCovered ln st.binders st.live "`mergeBatch`" ar,
                                      obMergedN ln st.binders dp.2.1 addrs,
                                      -- ★★ THE PARTITION, not `addrs`: `t = tgts.length` is the
                                      --   seam's width and `addrs` cannot see it.
                                      obMergedK ln st.binders dp.2.2 tgts]
                            ++ addrs.map (fun a => obAddr ln st.binders "`mergeBatch`" a)
                            -- ⚠ ORDER IS DELIBERATE — C11/C12 come AFTER the `obAddr` list.
                            --   `runObligs`/`firstSome` reports the FIRST failing obligation, and
                            --   `targetSupport` will happily key a block index past `count`, so an
                            --   out-of-range block must be reported as a RANGE error and not as a
                            --   disjointness failure.
                            ++ [obBatchDisjoint ln st.binders C.fams tgts,
                                obBatchIndep    ln st.binders tgts] }
                match readBlockAt f cInd C st0 rest [] with
                | .error e => .error e
                | .ok (body, st', rest') =>
                  if body.isEmpty then .error s!"line {ln}: `{nmS.trim}` has an empty body" else
                  readBlockAt f ind C { st' with merges := st.merges } rest'
                    (seqAll ([QECProg.stmt (QECStmt.mergeBatch (tgts.map (targetAt C.bases)))]
                              ++ body ++ [QECProg.stmt QECStmt.split]) :: acc)
              | _, _, _ =>
                .error s!"line {ln}: expected `<code>[[n,k,d]] T = mergeBatch <F> & <F> with anc[lo,hi):`"
            | _ => .error s!"line {ln}: expected `<code>[[n,k,d]] <name> = mergeBatch …`"
          | _ => .error s!"line {ln}: expected `<code>[[n,k,d]] <name> = mergeBatch …`"
        | _ => .error s!"line {ln}: expected `… with anc[lo,hi):`"
      else if (l.splitOn " = merge ").length == 2 && l.endsWith ":" then
        match (l.dropRight 1).splitOn " with " with
        | [lhs, ancS] =>
          match lhs.splitOn " = merge " with
          | [decl, facS] =>
            match wsTop decl with
            | [tyS, nmS] =>
              match parseFactorsE facS, parseRangeE "anc" ancS, mergedTy C.types tyS with
              | some fac, some ar, .ok dp =>
                if fac.isEmpty then .error s!"line {ln}: `merge` measures nothing"
                -- ⚠⚠ §0b ENFORCEMENT: a unit addresses ONLY the registers its signature declares.
                else match unknownReg C.bases "`merge`" fac with
                | some e => .error s!"line {ln}: {e}"
                | none =>
                if !deeper then
                  .error s!"line {ln}: `{nmS.trim}` has an empty body — a seam that closes immediately measures nothing"
                else
                let addrs := fac.map Prod.snd
                let st0 := noteTabs ln ([ar.lo, ar.hi]
                               ++ addrs.flatMap (fun a => [a.block, a.logical]))
                  { st with
                    merges := st.merges ++ [⟨nmS.trim, addrs⟩],
                    obs := st.obs ++ [obRange ln st.binders "anc" ar,
                                      obCovered ln st.binders st.live "`merge`" ar,
                                      obMergedN ln st.binders dp.2.1 addrs,
                                      -- ★ ONE product, so `t = 1` — today's rule, unchanged.
                                      obMergedK ln st.binders dp.2.2 [fac]]
                            ++ addrs.map (fun a => obAddr ln st.binders "`merge`" a) }
                match readBlockAt f cInd C st0 rest [] with
                | .error e => .error e
                | .ok (body, st', rest') =>
                  if body.isEmpty then .error s!"line {ln}: `{nmS.trim}` has an empty body" else
                  readBlockAt f ind C { st' with merges := st.merges } rest'
                    (seqAll ([QECProg.stmt (QECStmt.mergeOp (targetAt C.bases fac)
                                 (some ⟨dp.1, nmS.trim, dp.2.1, dp.2.2, ⟨ar.lo, ar.hi⟩⟩))]
                              ++ body ++ [QECProg.stmt QECStmt.split]) :: acc)
              | _, _, _ =>
                .error s!"line {ln}: expected `<code>[[n,k,d]] T = merge <factors> with anc[lo,hi):`"
            | _ => .error s!"line {ln}: expected `<code>[[n,k,d]] <name> = merge …`"
          | _ => .error s!"line {ln}: expected `<code>[[n,k,d]] <name> = merge …`"
        | _ => .error s!"line {ln}: expected `… with anc[lo,hi):`"
      else
        match readStmt C st ln l with
        | .error e => .error e
        | .ok (p, st') => readBlockAt f ind C st' rest (p :: acc)

/-! ## §14. The file. -/

/-- `witness n=2, r=3, tSynth=[0,0,1,1]` — scalars and tables at one point. -/
def parseWitness (ln : Nat) (s : String) : Except String WPoint :=
  let fields := (splitTop ',' s).filter (fun x => !x.isEmpty)
  if fields.isEmpty then
    .error s!"line {ln}: `witness` binds nothing — an EMPTY point checks nothing, so it is refused"
  else
    fields.foldl
      (fun acc fd =>
        match acc with
        | .error e => .error e
        | .ok p =>
          match fd.splitOn "=" with
          | [nm, v] =>
            let nmT := nm.trim
            let vT := v.trim
            if vT.startsWith "[" && vT.endsWith "]" then
              let items := (((vT.drop 1).toString.dropRight 1).splitOn ",").map String.trim
              match (items.filter (fun x => !x.isEmpty)).mapM String.toNat? with
              | some ns => .ok { p with tables := p.tables ++ [(nmT, ns)] }
              | none => .error s!"line {ln}: table `{nmT}` must be a list of numerals"
            else
              match vT.toNat? with
              | some n => .ok { p with vars := p.vars ++ [(nmT, n)] }
              | none => .error s!"line {ln}: `{nmT}` must be bound to a numeral"
          | _ => .error s!"line {ln}: expected `name=value` in `witness`, got `{fd}`")
      (.ok {})

/-- `resource { merges: 4, extracts: n, decodes: 2*n }` — the claim, as an `IdxExpr`.

⚠⚠ **A RESOURCE VALUE IS SYMBOLIC, AND DEMANDING A NUMERAL REFUSED EIGHT OF THE TEN PARAMETRIC
EXAMPLES.**  `toNat?` was the reader here, so `merges: n` — which is what a file with `params n`
must write — was rejected as "not a numeral", and the message named the resource key, so it read
like a malformed file rather than a language that could not say what the corpus says.

★ AND IT MADE THE NEGATIVE CONTROL VACUOUS.  `19_wrong_resource_control.qec` is supposed to be
refused because `extracts: 5` contradicts a loop that extracts `r` times.  It WAS refused — for
writing `decodes: r`.  A control refused for the wrong reason looks exactly like a control that
works, and it goes on looking that way until something else starts passing.

⚠ A malformed entry is REFUSED rather than dropped: a key that silently vanished here would make
the cost obligation pass on a claim the file never made. -/
def parseClaims (ln : Nat) (l : String) : Except String (List (String × IdxExpr)) :=
  let t := (l.drop 8).toString.trim
  let inner := if t.startsWith "{" && t.endsWith "}" then ((t.drop 1).toString.dropRight 1) else t
  -- ⚠ `splitTop`, not `splitOn ","` — a value may be `tSynth[0,1]` or `f(a, b)`, whose comma is
  --   inside brackets.  §0.
  (splitTop ',' inner).filter (fun x => !x.isEmpty) |>.foldl
    (fun acc fd =>
      match acc with
      | .error e => .error e
      | .ok kvs =>
        match fd.splitOn ":" with
        | [k, v] =>
          match parseIdx v.trim with
          | some e => .ok (kvs ++ [(k.trim, e)])
          | none => .error s!"line {ln}: `resource` value for `{k.trim}` is not an index expression"
        | _ => .error s!"line {ln}: expected `key: value` inside the `resource` braces")
    (.ok [])

/-- Everything the file reader accumulates. -/
structure FState where
  params  : List String := []
  arrays  : List String := []
  pts     : List WPoint := []
  fams    : List FamilyE := []
  /-- ★ `codes:` — the file's registry of code TYPES.  Names no register and allocates no patch. -/
  types   : List CodeType := []
  /-- The program's register declarations, kept SYMBOLICALLY for the printer. -/
  progRegs : List RegDecl := []
  -- ⚠ `regs : List (String × List FamilyE)` — "each gadget's declared registers, for the call-site
  --   compatibility check" — WAS DELETED HERE.  It was WRITE-ONLY: one assignment in `readTop` and
  --   not a single reader in the tree.  The check it was reserved for now exists (§0b′, the call
  --   production) and reads `GadgetR.gad.regs` and the CALLER's `ReadCtx.fams` instead, because
  --   those are what the call site has in hand.  A field whose docstring names a check it does not
  --   feed is worse than no field: it sends the next reader to the wrong place.
  gads    : List GadgetR := []
  qubits  : IdxExpr := .lit 0
  cbits   : IdxExpr := .lit 0
  anc     : IdxExpr := .lit 0
  prog    : QECProg := .skip
  claims  : List (String × IdxExpr) := []
  hasProg : Bool := false
  obs     : List Oblig := []
  cExt    : List Extent := []
  aExt    : List Extent := []
  tabs    : List (Nat × String) := []

instance : Inhabited FState := ⟨{}⟩

/-- **THE SECTION READER.**  Sections live at indentation `0`; everything deeper belongs to the
section above it and is consumed by the reader for that section — which RETURNS ITS REMAINDER. -/
def readTop : Nat → FState → Lines → Except String FState
  | 0, _, _ => .error "file reader ran out of fuel — this is a reader defect, not a file defect"
  | _ + 1, S, [] => .ok S
  | f + 1, S, (ln, i, l) :: rest =>
    if i != 0 then .error s!"line {ln}: `{l}` is indented but opens no section"
    else if l.startsWith "params" then
      let ns := (((l.drop 6).toString.splitOn ",").map String.trim).filter (fun x => !x.isEmpty)
      readTop f { S with params := S.params ++ ns } rest
    else if l.startsWith "arrays" then
      let ns := (((l.drop 6).toString.splitOn ",").map String.trim).filter (fun x => !x.isEmpty)
      readTop f { S with arrays := S.arrays ++ ns } rest
    else if l.startsWith "witness" then
      match parseWitness ln (l.drop 7).toString with
      | .error e => .error e
      | .ok p => readTop f { S with pts := S.pts ++ [p] } rest
    else if l == "codes:" then
      let body := rest.takeWhile (fun x => x.2.1 > 0)
      let after := rest.drop body.length
      if body.isEmpty then .error s!"line {ln}: `codes:` declares nothing"
      else
        -- ★★ §0b.  `codes:` LISTS TYPES.  A line naming a register is REFUSED by
        --    `parseCodeType`, because that named block is exactly what a gadget must not reach.
        -- ★★ A TYPE LINE MAY OPEN A `stab` BLOCK (§0c): `Surface [[9,1,3]]:` followed by INDENTED
        --    `stab` / `logX[j]` / `logZ[j]` lines.  The block is folded into the type and CHECKED
        --    by `stabOK` right here — a group carried and not checked is decoration.
        let minInd := (body.map (fun e => e.2.1)).foldl Nat.min 1000
        let step : Except String (List CodeType) :=
          body.foldl
            (fun acc (e : Nat × Nat × String) =>
              match acc with
              | .error x => .error x
              | .ok ts =>
                if e.2.1 > minInd then
                  -- a `stab`/`logX`/`logZ` line: attach it to the type most recently declared
                  match ts.getLast?, parseStabLine e.2.2 with
                  | none, _ => .error s!"line {e.1}: `{e.2.2}` before any code type"
                  | _, none => .error s!"line {e.1}: expected `stab P`, `logX[j] P` or `logZ[j] P`"
                  | some ty, some sl =>
                      let d : StabDecl := ty.stab.getD {}
                      let d' := match sl with
                                | .gen p => { d with stabs := d.stabs ++ [p] }
                                | .lx j p => { d with logX := d.logX ++ [(j, p)] }
                                | .lz j p => { d with logZ := d.logZ ++ [(j, p)] }
                      .ok (ts.dropLast ++ [{ ty with stab := some d' }])
                else
                  -- a type line; a trailing `:` merely opens its block
                  let raw := e.2.2.trim
                  let line := if raw.endsWith ":" then raw.dropRight 1 else raw
                  match parseCodeType line with
                  | .error x => .error s!"line {e.1}: {x}"
                  | .ok ty =>
                    if ts.any (fun g => g.tyName == ty.tyName) then
                      .error s!"line {e.1}: code type `{ty.tyName}` is listed twice"
                    else .ok (ts ++ [ty]))
            (.ok S.types)
        -- ★ every DECLARED group is held to `stabOK`; a type with no block is untouched.
        -- ⚠⚠ **KEYED ON `t.stab.isSome` — ON A *WRITTEN* BLOCK — AND THAT IS THE POINT (§0d).**
        --    The registry may SUPPLY a basis where the file is silent, and it is consulted in
        --    `resolveRegs`, not here.  Do NOT "optimise" this into `if the name is a registry code
        --    then skip`: that is the vacuity hole the whole lane was designed around — a file
        --    could then write a WRONG group under `LP20` and have it ignored, which is worse than
        --    where §0c started.  `scripts/ProbeRegistryBasis.lean` pins that both ways.
        let step : Except String (List CodeType) := step.bind (fun (ts : List CodeType) =>
          match ts.findSome? (fun (t : CodeType) =>
                  match t.stab with
                  | none => none
                  | some d =>
                    -- ★ the group itself, THEN its agreement with the construction where one exists
                    match stabOK t.tyName t.n t.k d with
                    | some e => some e
                    | none => t.code.bind (fun c => declMatchesCode t.tyName c d)) with
          | some e => .error s!"`codes:` — {e}"
          | none => .ok ts)
        match step with
        | .error e => .error e
        | .ok ts => readTop f { S with types := ts } after
    else if l.startsWith "gadget " && l.endsWith ":" then
      -- ⚠⚠ `dropUsesE` HERE IS NOT COSMETIC — WITHOUT IT THE SUFFIX IS SWALLOWED SILENTLY, WHICH
      --   IS WORSE THAN A REFUSAL.  For
      --       gadget jointZZ(a, b, rv_ancbase, rv_synbase, rv_recbase) uses c: 48, anc: 5, q: 2:
      --   the old body split on `(` and handed `parseParams` the string
      --       "a, b, rv_ancbase, rv_synbase, rv_recbase) uses c: 48, anc: 5, q: "
      --   — a closing paren in the middle, the declaration read as formals, and the final `2`
      --   chopped off by `dropRight 1`.  The file did not fail here; it failed several hundred
      --   lines later with "register `P`, which this unit does not declare", pointing at a line
      --   that was correct.
      match (dropUsesE (((l.drop 7).toString.trim).dropRight 1)).splitOn "(" with
      | [nm0, ps] =>
        -- ★ A GADGET DECLARES ITS TOTALS IN A BRACKET, exactly as `.prog` does:
        --   `gadget groverIterate[q: anc + n - 2](n, s, anc):`.  The bracket sits
        --   between the name and the formals, so the name is what precedes it.
        --   ⚠ Without this the gadget's NAME became `jointZZ[q: 2, c: 48, anc: 5]`
        --     and every call to `jointZZ` then named an undeclared gadget.
        let nm := (nm0.splitOn "[").headD nm0
        -- ★★ §0b.  The signature carries INDEX formals and REGISTER declarations.  The gadget
        --    addresses ONLY the registers named here — `unknownReg` refuses anything else — and
        --    each register contributes a synthesised `<Name>base` formal, because the body is
        --    compiled once and the caller supplies the offset.
        match parseParams (ps.dropRight 1) with
        | .error e => .error s!"line {ln}: {e}"
        | .ok (ixs, rds) =>
        match resolveRegs S.types rds with
        | .error e => .error s!"line {ln}: {e}"
        | .ok regs =>
        let formals := ixs ++ regs.map (fun r => regBaseName r.name)
        if S.gads.any (fun g => g.gad.name == nm.trim) then
          .error s!"line {ln}: gadget `{nm.trim}` is declared twice"
        else if nextInd rest == 0 then
          .error s!"line {ln}: `gadget {nm.trim}` has an empty body"
        else
          match readBlockAt (rest.length + 1) (nextInd rest)
                  ⟨S.types, regs, gadgetBases regs, S.gads⟩ {} rest [] with
          | .error e => .error e
          | .ok (body, st', rest') =>
            if body.isEmpty then .error s!"line {ln}: `gadget {nm.trim}` has an empty body"
            else
              readTop f { S with gads := S.gads
                            ++ [⟨⟨nm.trim, formals, seqAll body, rds⟩,
                                 st'.obs, st'.cExt, st'.aExt, st'.tabs⟩] } rest'
      | _ => .error s!"line {ln}: expected `gadget name(formals):`"
    else if l.startsWith "program[" then
      if S.hasProg then .error s!"line {ln}: a second `program[…]:` header" else
      match parseHeaderE l, splitProgHeader l with
      | none, _ => .error s!"line {ln}: expected `program[q: E, c: E, anc: E] (Type[N] Name, …):`"
      | _, none => .error s!"line {ln}: expected `program[q: E, c: E, anc: E] (Type[N] Name, …):`"
      | some (q, c, a), some (_, regsS) =>
        -- ★★ §0b.  THE PROGRAM IS THE ROOT: its registers ARE the file's patches, laid out by
        --    prefix sum.  `codes:` supplied the types; this line supplies the blocks.
        match parseParams regsS with
        | .error e => .error s!"line {ln}: {e}"
        | .ok (stray, rds) =>
        if !stray.isEmpty then
          .error s!"line {ln}: `program` takes REGISTER declarations only, but got `{stray.headD ""}` — a program has no index parameters, it is the root"
        else
        match resolveRegs S.types rds with
        | .error e => .error s!"line {ln}: {e}"
        | .ok regs =>
        if regs.isEmpty then
          .error s!"line {ln}: `program` declares no registers — after `codes:` was reduced to a type registry, the program is what brings blocks into existence"
        else
        if nextInd rest == 0 then .error s!"line {ln}: `program` has an empty body" else
        match readBlockAt (rest.length + 1) (nextInd rest)
                ⟨S.types, regs, progBases regs, S.gads⟩ {} rest [] with
        | .error e => .error e
        | .ok (body, st', rest') =>
          if body.isEmpty then .error s!"line {ln}: `program` has an empty body" else
          readTop f { S with hasProg := true, qubits := q, cbits := c, anc := a,
                             fams := regs, progRegs := rds,
                             prog := seqAll body,
                             obs := S.obs ++ st'.obs,
                             cExt := S.cExt ++ st'.cExt,
                             aExt := S.aExt ++ st'.aExt,
                             tabs := S.tabs ++ st'.tabs
                                      ++ ([q, c, a].flatMap arrNamesOf).map (fun n => (ln, n)) }
            rest'
    else if l.startsWith "resource" then
      match parseClaims ln l with
      | .error e => .error e
      | .ok kvs => readTop f { S with claims := S.claims ++ kvs } rest
    else .error s!"line {ln}: unknown section `{l}`"

/-- **C7** — the declared `program[q:, c:, anc:]` widths against the body, at EVERY point. -/
def checkHeader (S : FState) (pts : List WPoint) : Except String Unit :=
  match firstSome
          (fun (p : WPoint) =>
            let D := declAt S.fams p.env p.aenv
            let q := QecDecl.totalLogical D
            let qd := S.qubits.eval p.env p.aenv
            if q != qd then
              some s!"header says q: {qd} but `codes:` declares {q} logical qubits at witness `{p.pretty}`"
            else
              match extMaxAt p S.cExt, extMaxAt p S.aExt with
              | .error e, _ => some e
              | _, .error e => some e
              | .ok ch, .ok ah =>
                let cd := S.cbits.eval p.env p.aenv
                let ad := S.anc.eval p.env p.aenv
                if ch != cd then
                  some s!"header says c: {cd} but the body writes syndrome up to bit {ch} at witness `{p.pretty}`"
                else if ah != ad then
                  some s!"header says anc: {ad} but the body reaches ancilla {ah} at witness `{p.pretty}`"
                else none)
          pts with
  | some e => .error e
  | none => .ok ()

/-! ## §15. ★★★ `resolve` — THE COST IDENTITY, KEPT, WHILE THE REPRESENTATION STAYS PARAMETRIC.

**Owner, 2026-08-24:** *"Don't inline call! This makes the proof non-parametricable!"*

`QECProg.call` carries a NAME and arguments and no body, so the printed program is finite and
parameter-independent.  But fifteen cost columns walk a `QECProg` with no gadget table, and a
column that cannot see a body charges a call ZERO — which is what a dropped gadget also looks like.

⇒ **The two concerns are separated rather than traded off.**  `.call` is how a call is REPRESENTED.
`callProg` — `k` one-trip `forRange`s binding the formals under `k` more that snapshot the
arguments — remains what a call MEANS to a cost column, and `resolve` is the one function that goes
from the first to the second.  Every existing column keeps its definition, its proofs and its
signature; nothing gained a gadget-environment parameter.

★★ **AND IT NEEDS NO FUEL.**  A gadget's body is resolved against the gadgets declared BEFORE it,
so the environment is built by a fold over the declaration list and the recursion is structural.
That is the same C8 argument the reader already relies on: the table holds only gadgets already
read, so a call can never name a gadget declared later. -/

/-- A gadget table whose bodies are already resolved: name, formals, resolved body. -/
abbrev ResolvedEnv := List (String × List String × QECProg)

/-- Rewrite every `.call` to the `callProg` encoding against an ALREADY-RESOLVED table.

⚠⚠ **AN UNRESOLVABLE CALL IS A REFUSAL, NOT A `.skip`.**  At PPM the miss arm is `| none => .lit 0`
(`Descent/QParamPPM.lean:654`) — a call to a name nobody defined expands to a program that costs
NOTHING, which is the defect this whole node exists to stop reproducing. -/
def resolveIn (G : ResolvedEnv) : QECProg → Except String QECProg
  | .skip => .ok .skip
  | .stmt s => .ok (.stmt s)
  | .seq a b => do return .seq (← resolveIn G a) (← resolveIn G b)
  | .forRange v lo hi b => do return .forRange v lo hi (← resolveIn G b)
  | .call nm args =>
      match G.find? (fun g => g.1 == nm) with
      | none => .error s!"call to `{nm}`, which no `gadget` block in this file defines"
      | some (_, formals, body) =>
          if formals.length != args.length then
            .error s!"`{nm}` takes {formals.length} argument(s) but {args.length} were given"
          -- ★ `callProg 0` — the line number is only used to make the `#` binder names unique
          --   within one expansion, and a resolved program is never printed back.
          else .ok (callProg 0 formals args body)

/-- Resolve the gadget table itself, in DECLARATION ORDER — each body against its predecessors.
★ A fold, so termination is the list's, not a fuel's. -/
def resolveEnv (gads : List Gadget) : Except String ResolvedEnv :=
  gads.foldl
    (fun (acc : Except String ResolvedEnv) (g : Gadget) =>
      match acc with
      | .error e => .error e
      | .ok G =>
        match resolveIn G g.body with
        | .error e => .error s!"gadget `{g.name}`: {e}"
        | .ok b => .ok (G ++ [(g.name, g.formals, b)]))
    (.ok [])

/-- **THE FILE'S PROGRAM, RESOLVED.**  ★ The one call a cost column should be handed.

⚠ `QECProg.hasCall` on the result is `false` by construction — that is the property that makes a
number quoted off it mean anything, and it is worth asserting at the call site rather than assuming
here. -/
def resolveProg (gads : List Gadget) (p : QECProg) : Except String QECProg := do
  resolveIn (← resolveEnv gads) p

/-! ## §14b. ★★ THE `resource` LINE IS AN OBLIGATION, NOT A LABEL.

The seven keys are COUNTED off the program the same reader just built, and compared to what the file
CLAIMS, at every witness point.  Both operands come from the same bytes — the claim from the
`resource` line, the count from the `program` block — so there is nothing for a human to transcribe
and nothing to fall out of step.

⚠⚠ **AN UNKNOWN KEY IS REFUSED, NOT IGNORED.**  A `resource { merges: 4, widgets: 9 }` whose second
key nothing counts would otherwise be a claim the file makes and no one checks — and it would read
as checked, because the line is there and the file is green.  That is the vacuity `01`–`09` already
demonstrate by carrying no `resource` block at all; there is no reason to build a second way in. -/

/-- The seven counted columns, by the name a `resource` line uses.  ★ These are the CANONICAL
columns from `Kernel/Resource.lean`, `Kernel/DecodeColumn.lean` and `Semantics/BatchRank.lean` — not
a second counter written here, which could only ever agree with them by luck. -/
def countedColumn (k : String) : Option ((String → Nat) → QECProg → Nat) :=
  match k with
  | "merges"   => some FormalRV.QEC.Kernel.Resource.progMerges
  -- ★★★ THE SEAM COUNT AND THE PRODUCT COUNT ARE DIFFERENT NUMBERS.  A `mergeBatch` opens ONE
  --   seam (`merges`) measuring SEVERAL logical products (`ppms`).  That difference IS the
  --   high-rate-surgery speedup, and until these two rows existed the width appeared in no
  --   checkable column at all: `Resource.stmtMerges` prices `.mergeBatch _ => 1`, so a width-1160
  --   seam and a width-1 seam were the same file as far as `resource` could tell.
  | "ppms"     => some FormalRV.QEC.Kernel.Resource.progPPMs
  -- ⚠⚠ AND `ppms` ALONE IS INFLATABLE FROM THE FILE'S OWN TEXT: `mergeBatch [P,P,P]` DECLARES 3
  --   and is worth 1.  This is the honest unit, `dim⟨L⟩`.  ⚠ It is OPT-IN — `checkClaims` iterates
  --   over the keys the FILE writes — so a file may claim `ppms` and omit `ppmrank`.  It is a
  --   column, not a substitute for the disjointness/independence obligations on the statement
  --   itself (§9a); what it buys is that a fabricated speedup cannot be CLAIMED honestly.
  | "ppmrank"  => some FormalRV.QEC.Semantics.BR.progPPMRank
  | "extracts" => some FormalRV.QEC.Kernel.Decode.progExtracts
  | "decodes"  => some FormalRV.QEC.Kernel.Decode.progDecodes
  | "allocs"   => some FormalRV.QEC.Kernel.Resource.progAllocs
  | "magic"    => some FormalRV.QEC.Kernel.Resource.progMagic
  | _          => none

/-! ### ⚠⚠ GROUNDING THE TABLES BEFORE COUNTING

`Resource.progMagic` and friends take `env : String → Nat` and evaluate every `IdxExpr` with
`e.eval env` — no ARRAY environment.  `IdxExpr.eval` reads an unbound table as **0**, silently, so
a program whose trip count is `tSynth[j+1]` was counted as a loop of ZERO trips: `17_ppmrot.qec`
claims `magic: tSynth[j+1] = 1` and the columns reported **0**.

★ The witness point supplies the tables; grounding them into the term before counting is what a
witness point is FOR, and it keeps the columns' signatures untouched. -/

/-- Replace every `arr` read by its value at this point. -/
def groundArr (aenv : IdxExpr.IdxArrEnv) (env : String → Nat) : IdxExpr → IdxExpr
  | .lit n => .lit n
  | .var v => .var v
  | .add a b => .add (groundArr aenv env a) (groundArr aenv env b)
  | .sub a b => .sub (groundArr aenv env a) (groundArr aenv env b)
  | .mul a b => .mul (groundArr aenv env a) (groundArr aenv env b)
  | .pow a b => .pow (groundArr aenv env a) (groundArr aenv env b)
  | .div a b => .div (groundArr aenv env a) (groundArr aenv env b)
  | .mod a b => .mod (groundArr aenv env a) (groundArr aenv env b)
  | .arr nm i => .lit ((IdxExpr.arr nm (groundArr aenv env i)).eval env aenv)
  | .tableMax nm i => .lit ((IdxExpr.tableMax nm (groundArr aenv env i)).eval env aenv)
  | .ifLt x y a b =>
      .ifLt (groundArr aenv env x) (groundArr aenv env y) (groundArr aenv env a) (groundArr aenv env b)
  | .recBand lo hi st => .recBand (groundArr aenv env lo) (groundArr aenv env hi) (groundArr aenv env st)

def groundRegion (aenv : IdxExpr.IdxArrEnv) (env : String → Nat) : RegionE → RegionE
  | .rect r c w => .rect (groundArr aenv env r) (groundArr aenv env c) (groundArr aenv env w)
  | .cells cs => .cells (cs.map (fun c => (groundArr aenv env c.1, groundArr aenv env c.2)))

def groundFac (aenv : IdxExpr.IdxArrEnv) (env : String → Nat) (f : LFactor) : LFactor :=
  ⟨groundArr aenv env f.patch, groundArr aenv env f.logical, f.kind⟩

def groundStmt (aenv : IdxExpr.IdxArrEnv) (env : String → Nat) : QECStmt → QECStmt
  | .alloc r => .alloc (groundRegion aenv env r)
  | .free => .free
  | .request g => .request (groundRegion aenv env g)
  | .release => .release
  | .mergeOp t b => .mergeOp (t.map (groundFac aenv env)) b
  | .condMerge sel a b =>
      .condMerge (sel.map (groundArr aenv env)) (a.map (groundFac aenv env)) (b.map (groundFac aenv env))
  | .mergeBatch ts => .mergeBatch (ts.map (fun t => t.map (groundFac aenv env)))
  | .extract r st => .extract (groundArr aenv env r) st
  | .split st => .split st
  | .decode r sr => .decode (groundArr aenv env r) sr
  | .magic k c d => .magic k (groundArr aenv env c) d
  -- ★ A FRAME'S TARGET IS GROUNDED LIKE ANY OTHER, and it must be: its factors carry `patch` and
  --   `logical` indices exactly as a merge's do, so leaving them symbolic here would make a
  --   grounded program still mention a table read.
  | .frameUpd t => .frameUpd (t.map (groundFac aenv env))
  | .condFrame sel t =>
      .condFrame (sel.map (groundArr aenv env)) (t.map (groundFac aenv env))
  | .ppmRot neg ax e m a b r =>
      .ppmRot neg (ax.map (groundFac aenv env)) (groundArr aenv env e) (groundArr aenv env m)
        a b (groundArr aenv env r)

/-- The program with every table read replaced by its value at this point. -/
def groundProg (aenv : IdxExpr.IdxArrEnv) (env : String → Nat) : QECProg → QECProg
  | .skip => .skip
  | .stmt s => .stmt (groundStmt aenv env s)
  | .seq a b => .seq (groundProg aenv env a) (groundProg aenv env b)
  | .forRange v lo hi b =>
      .forRange v (groundArr aenv env lo) (groundArr aenv env hi) (groundProg aenv env b)
  | .call nm args => .call nm (args.map (groundArr aenv env))

/-- Check every claimed key against its column, at every point.

⚠⚠ **`prog` MUST BE RESOLVED.**  Every column charges a `.call` zero (`QECProg.hasCall` says why),
so handing this the raw program would price a file whose whole body is one gadget call at ZERO and
report the `resource` line as satisfied.  The caller resolves; this asserts it rather than trusting
it, because "I resolved first" is exactly the kind of discipline that holds until it doesn't. -/
def checkClaims (prog : QECProg) (claims : List (String × IdxExpr)) (pts : List WPoint) :
    Except String Unit :=
  if prog.hasCall then
    .error "internal: checkClaims was given an UNRESOLVED program — every call would cost 0"
  else
  match firstSome
          (fun (kv : String × IdxExpr) =>
            match countedColumn kv.1 with
            | none =>
                some s!"`resource` claims `{kv.1}`, which is not a counted column — the seven are \
merges, ppms, ppmrank, extracts, decodes, allocs, magic.  A key nothing counts is a claim nothing \
checks."
            | some col =>
                firstSome (fun (p : WPoint) =>
                  let want := kv.2.eval p.env p.aenv
                  -- ★ ground the tables INTO the term, then count.  See the note above.
                  let got  := col p.env (groundProg p.aenv p.env prog)
                  if want == got then none
                  else some s!"`resource` claims {kv.1}: {kv.2.pretty} = {want}, but the program \
performs {got} at witness `{p.pretty}`")
                  pts)
          claims with
  | some e => .error e
  | none => .ok ()

/-- ★ EVERYTHING THE READER RECOVERS.

`QecFile` (§4) is `Render.renderFile`'s input and is left exactly as it was, which means it has no
place for the `arrays` line, a point's TABLES, or a family count that is an `IdxExpr`.  Those are
not decoration — without them the checks above cannot be re-run by a later consumer — so they ride
here, and `QecFile` is the projection. -/
structure QecSource where
  file    : QecFile
  arrays  : List String := []
  points  : List WPoint := []
  fams    : List FamilyE := []
  gadgets : List Gadget := []

/-- **THE PARSE.**

⚠ `QecSource.file.decl` grounds the family counts at the FIRST witness point, because
`BlockFamily.count` is a `Nat` (`Layout.lean:58`).  Every check above ran against `QecSource.fams`
at EVERY point; the `QecFile` projection is honest only at the first.  A file with no `params` has
literal counts, so there the projection is exact. -/
def parseQecSource (src : String) : Except String QecSource :=
  let ls := layout src
  match readTop (ls.length + 1) {} ls with
  | .error e => .error e
  | .ok S =>
    -- ⚠ THE CHECK IS ON `codes:` (TYPES), NOT ON REGISTERS.  `fams` comes from the PROGRAM's
    --   register list, so a LIBRARY — no program by definition — had none and was refused for
    --   "no `codes:` section" while having one right there.
    if S.types.isEmpty then
      .error "no `codes:` section — a .qec file must declare its code types"
    -- ★★ A FILE WITH NO `program` BLOCK IS A **LIBRARY**, legal exactly when it defines gadgets.
    -- This is `QParamPPM/File.lean:404`'s rule, and it is the same rule because it is about the
    -- same four files: `01_primer`, `cuccaro`, `gidney` and `modmult` have no top-level program in
    -- either language — they exist to be CALLED.  A `.qppm` library that could not compile to a
    -- `.qec` library would make the two languages disagree about what a file IS.
    -- ⚠ The emptiness check is KEPT, not dropped: a file with neither a program NOR a gadget is
    --   still nothing at all, and that is the case this refusal was really guarding.
    else if !S.hasProg && S.gads.isEmpty then
      .error "no `program[q: E, c: E, anc: E]:` section and no `gadget` blocks — the file defines nothing"
    -- ★★ C9.  A parametric file whose checks were never evaluated anywhere states nothing at all.
    else if !S.params.isEmpty && S.pts.isEmpty then
      .error "`params` is declared but no `witness` point is — every arithmetic check would be vacuous"
    else
      -- A file with no parameters has literal arithmetic, so the empty point is the only point and
      -- it is EXACT there — not a spot check.
      let pts := if S.pts.isEmpty then [({} : WPoint)] else S.pts
      match firstSome
              (fun (p : WPoint) =>
                firstSome (fun (v : String) =>
                  if p.vars.any (fun b => b.1 == v) then none
                  else some s!"witness `{p.pretty}` does not bind the declared parameter `{v}` — an unbound parameter reads 0")
                  S.params) pts with
      | some e => .error e
      | none =>
        -- ★★ C10.  `IdxExpr.eval` reads an unbound table as `0`, silently; these two refusals are
        --    the only thing standing between that default and a check that passes on it.
        match firstSome
                (fun (t : Nat × String) =>
                  if S.arrays.contains t.2 then none
                  else some s!"line {t.1}: an index expression reads table `{t.2}`, which no `arrays` line declares")
                S.tabs with
        | some e => .error e
        | none =>
          match firstSome
                  (fun (p : WPoint) =>
                    firstSome (fun (t : Nat × String) =>
                      if p.tables.any (fun x => x.1 == t.2) then none
                      else some s!"line {t.1}: table `{t.2}` is not supplied at witness `{p.pretty}`")
                      S.tabs) pts with
          | some e => .error e
          | none =>
            match runObligs S.fams pts S.obs with
            | .error e => .error e
            | .ok _ =>
              match checkHeader S pts with
              | .error e => .error e
              -- ★★ §14b.  The `resource` line is checked HERE, inside the parse, so a file whose
              --    claim contradicts its own program is not a `QecFile` at all.
              | .ok _ =>
              -- ★ RESOLVE, THEN COUNT.  The resolution is also the check that every call names
              --   a gadget the file declares, so an undeclared callee is refused here rather than
              --   costing nothing.
              match resolveProg (S.gads.map GadgetR.gad) S.prog with
              | .error e => .error e
              | .ok rp =>
              match checkClaims rp S.claims pts with
              | .error e => .error e
              | .ok _ =>
                let p0 := pts.headD {}
                .ok { file := { params := S.params,
                                points := pts.map WPoint.vars,
                                decl := declAt S.fams p0.env p0.aenv,
                                qubits := S.qubits, cbits := S.cbits, anc := S.anc,
                                prog := S.prog, claims := S.claims, types := S.types, regs := S.progRegs,
                                gadgets := S.gads.map GadgetR.gad },
                      arrays := S.arrays, points := pts, fams := S.fams,
                      gadgets := S.gads.map GadgetR.gad }

/-- **THE READER.**  Text in, a `QecFile` out — the `.qec` file is the artifact and this is the only
thing that turns it into a term. -/
def parseQecFile (src : String) : Except String QecFile :=
  (parseQecSource src).map QecSource.file

/-! ## §16. PINS FOR THE TYPED-REGISTER GRAMMAR (§0b).

⚠ These are `#guard`s, not theorems — `/-! … -/`, never `/-- … -/`, because `#guard` is not a
declaration and an orphaned doc comment is a parse error. -/

section TypedRegisterPins

/-! A `codes:` line is a TYPE.  ★ And the NEGATIVE control is the point of the whole change: the
old `P : 2*n x rotatedSurface[[9,1,3]]` form — a global block a gadget could reach into — must be
REFUSED, not silently reinterpreted. -/
#guard (parseCodeType "Surface [[9,1,3]]").toOption.isSome
#guard (parseCodeType "Steane [[7,1,3]]").toOption.isSome
#guard ((parseCodeType "Surface [[9,1,3]]").toOption.map CodeType.tyName) == some "Surface"
#guard ((parseCodeType "Surface [[9,1,3]]").toOption.map CodeType.k) == some 1
-- ⚠⚠ THE OLD GLOBAL-BLOCK FORM IS REFUSED.
#guard (parseCodeType "P : 2*n x rotatedSurface[[9,1,3]]").toOption.isNone
-- ⚠ …and a mis-stated [[n,k,d]] still is, so the type check did not get weaker.
#guard (parseCodeType "Surface [[8,1,3]]").toOption.isNone
/-! ★★ AN UNKNOWN NAME IS A **DECLARED-ONLY** TYPE, NOT A REFUSAL — a merged block cannot be
constructed, so `mergedSurface [[18,1,3]]` has to be sayable.  What keeps that from becoming a hole
is that a declared-only type may NOT back a REGISTER (`resolveRegs`), and that its `n` IS checked
at the merge site by `obMergedN` against the operands' data qubits. -/
#guard (parseCodeType "NotACode [[9,1,3]]").toOption.isSome
#guard ((parseCodeType "NotACode [[9,1,3]]").toOption.bind (fun t => t.code)).isNone
#guard ((parseCodeType "Surface [[9,1,3]]").toOption.bind (fun t => t.code)).isSome
#guard ((parseCodeType "mergedSurface [[18,1,3]]").toOption.map CodeType.n) == some 18
/-! ⚠ …and the distance is kept AS WRITTEN, so `lp39 [[39,7,?]]` round-trips its `?`. -/
#guard ((parseCodeType "lp39 [[39,7,?]]").toOption.map CodeType.dStr) == some "?"
/-! **★★ THE ENFORCEMENT, PINNED BOTH WAYS.**

A register-backing type must DECLARE its group.  The two refusals below fail for the same reason —
no block — so on their own they would be a vacuous control; the ACCEPT is what shows the rule can
be satisfied, and that satisfying it is exactly a matter of writing the group down. -/
/-! a type nothing constructs and nothing declares -/
#guard (resolveRegs [⟨"NotACode", 9, 1, "3", none, none⟩] [⟨"NotACode", .lit 1, "P"⟩]).toOption.isNone
/-! ⚠⚠ AND A CONSTRUCTIBLE TYPE IS REFUSED TOO WHEN THE FILE STAYS SILENT.  `Surface [[9,1,3]]`
is in the registry and used to pass here; the artifact must still say what its group IS. -/
#guard (resolveRegs ((parseCodeType "Surface [[9,1,3]]").toOption.toList)
          [⟨"Surface", .lit 1, "P"⟩]).toOption.isNone
/-! ★ DECLARING IT IS SUFFICIENT — the [[3,1,1]] repetition code, group written out, no registry
entry anywhere.  This is the case that keeps the two refusals above honest. -/
private def repDecl : StabDecl :=
  { stabs := [[(PKind.z, 0), (PKind.z, 1)], [(PKind.z, 1), (PKind.z, 2)]],
    logX  := [(0, [(PKind.x, 0), (PKind.x, 1), (PKind.x, 2)])],
    logZ  := [(0, [(PKind.z, 0)])] }
#guard (resolveRegs [⟨"Rep", 3, 1, "1", some repDecl, none⟩]
          [⟨"Rep", .lit 1, "P"⟩]).toOption.isSome

/-! ### §16d′.  ★★★ §0d — THE REGISTRY MAY SUPPLY THE BASIS, AND THE SCOPE IS PINNED.

⚠ The file-level controls are `scripts/ProbeRegistryBasis.lean` (15/15, message-asserted, with the
DISCRIMINATING pair and the DECLARED-WINS oracle).  These are the unit-level pins, and they exist
mainly to hold the SCOPE: which names the relaxation reaches, and which it must not. -/
/-! ★ THE ACCEPT.  `LPTiny` is `Algebraic.lpTiny [[15,3,·]]`, whose basis is the one entry with a
KERNEL-CHECKED certificate (`LPTinyBasisFullCert.lean`).  No `stab` block, and yet a register. -/
#guard (resolveRegs ((parseCodeType "LPTiny [[15,3,?]]").toOption.toList)
          [⟨"LPTiny", .lit 1, "P"⟩]).toOption.isSome
/-! ⚠⚠ …AND THE BASIS THAT ARRIVES IS THE IMPORTED ONE, NOT AN EMPTY PLACEHOLDER.  A relaxation
that handed back `⟨[], []⟩` would pass the accept above and make every C11 obligation refuse with
"no operator on that axis" — green here, useless there.  `X̄₀ = {2,3}`, `Z̄₀ = {2,6}`. -/
#guard (registryMasks? "LPTiny").map BasisMasks.x == some [(0, 12), (1, 17), (2, 34)]
#guard (registryMasks? "LPTiny").map BasisMasks.z == some [(0, 68), (1, 129), (2, 258)]
/-! ⚠⚠ **THE SCOPE, AND RISK 1 OF THE DESIGN.**  `Surface` is CONSTRUCTIBLE and `declOfCode` finds
its basis in milliseconds at `n = 9` — so an entry is tempting.  It must not have one: it would
relieve every shipped `.qec` and every emitted artifact of its `stab` block and invert the pin
above.  Construction alone does NOT lift §0c's rule; only a BASIS does, and these are two tiers. -/
#guard (registryMasks? "Surface").isNone
#guard (registryMasks? "steane").isNone
#guard (registryMasks? "lp39").isNone
#guard (registryMasks? "bb18").isNone
/-! ★ AND `[[n,k,d]]` IS STILL A CLAIM ON A REGISTRY TYPE — the two perturbations die in DIFFERENT
clauses, which is what keeps them from being one control written twice. -/
#guard (parseCodeType "LPTiny [[15,3,?]]").toOption.isSome
#guard (parseCodeType "LPTiny [[15,4,?]]").toOption.isNone     -- the k clause
#guard (parseCodeType "LPTiny [[16,3,?]]").toOption.isNone     -- the n clause
/-! ⚠ `declOfCode` REPRODUCES the imported `LPTiny` basis exactly — an independent Lean computation
agreeing with the external solver, which is the only registry entry where that comparison is cheap
enough to run at build time. -/
#guard ((declOfCode FormalRV.QEC.Algebraic.lpTiny).map BasisMasks.ofDecl).map BasisMasks.x
        == some [(0, 12), (1, 17), (2, 34)]

/-! A register declaration is `Type[count] Name`, and the count is SYMBOLIC. -/
#guard ((parseRegDecl "Surface[9] Q").toOption.map RegDecl.name) == some "Q"
#guard ((parseRegDecl "Surface[9] Q").toOption.map RegDecl.tyName) == some "Surface"
#guard ((parseRegDecl "Surface[2*n] P").toOption.map (fun r => r.count.eval (fun v => if v == "n" then 5 else 0) []))
        == some 10
-- ⚠ A declaration with no NAME is refused: `Surface[9]` would be a block nothing can address.
#guard (parseRegDecl "Surface[9]").toOption.isNone
#guard (parseRegDecl "Surface[] Q").toOption.isNone

/-! A signature splits into index formals and register declarations, in order, with no keyword. -/
#guard ((parseParams "a, b, abase, cbase, Surface[2*n] P").toOption.map (fun p => p.1))
        == some ["a", "b", "abase", "cbase"]
#guard ((parseParams "a, b, abase, cbase, Surface[2*n] P").toOption.map (fun p => p.2.map RegDecl.name))
        == some ["P"]
/-! ★ TWO registers, and an index formal AFTER one — order is preserved within each kind and the
two kinds do not have to be segregated. -/
#guard ((parseParams "Surface[n] A, i, LP39[1] B").toOption.map (fun p => p.1)) == some ["i"]
#guard ((parseParams "Surface[n] A, i, LP39[1] B").toOption.map (fun p => p.2.map RegDecl.name))
        == some ["A", "B"]
/-! ⚠⚠ A NESTED BRACKET IN THE COUNT.  `Surface[tSynth[0]] P` is a register sized by a table entry;
a plain `splitOn "]"` yields THREE pieces and the declaration was refused with a message about its
shape.  This pin is the one that caught it — `parseRegDecl` now finds the closer by DEPTH.
★ Note the comma case cannot be tested here: no valid `IdxExpr` contains a comma (there is no
function application in the grammar), so `splitTop ','` in `parseParams` is defensive rather than
exercised, and saying so is better than a guard that pretends otherwise. -/
#guard ((parseParams "abase, Surface[tSynth[0]] P").toOption.map (fun p => p.2.length)) == some 1
#guard ((parseParams "abase, Surface[tSynth[0]] P").toOption.map (fun p => p.1)) == some ["abase"]
#guard ((parseRegDecl "Surface[tSynth[0]] P").toOption.map RegDecl.name) == some "P"
/-! ⚠ An unclosed `[` is refused rather than read as a name. -/
#guard (parseRegDecl "Surface[9 Q").toOption.isNone
#guard (parseRegDecl "[9] Q").toOption.isNone
/-! A signature with no registers at all is legal — that is a gadget over indices only. -/
#guard ((parseParams "a, b").toOption.map (fun p => p.2.length)) == some 0

end TypedRegisterPins

/-! ## §17. PINS FOR THE STABILIZER DECLARATION (§0c). -/

section StabPins

/-! The operator parser: `X[1]Z[2]` is the owner's own example, and it is MIXED. -/
#guard (parsePauliW "X[1]Z[2]") == some [(PKind.x, 1), (PKind.z, 2)]
#guard (parsePauliW "X[0]X[1]X[3]X[4]").map List.length == some 4
#guard (parsePauliW "Y[7]") == some [(PKind.y, 7)]
/-! ⚠ MALFORMED IS `none`, NEVER A SHORTER OPERATOR — a stabilizer missing a factor still commutes
with plenty, so a truncating parse would produce a group that passes every test below. -/
#guard (parsePauliW "X[1]Z").isNone
#guard (parsePauliW "X[1]Z[").isNone
#guard (parsePauliW "X[]").isNone
#guard (parsePauliW "W[1]").isNone
#guard (parsePauliW "").isNone

/-! ★ COMMUTATION IS THE SYMPLECTIC FORM, so a MIXED pair is a real test and not a formality. -/
#guard commutes [(PKind.x, 0)] [(PKind.z, 1)]            -- disjoint support
#guard commutes [(PKind.x, 0)] [(PKind.x, 0)]            -- same kind, same qubit
#guard !commutes [(PKind.x, 0)] [(PKind.z, 0)]           -- X and Z on ONE qubit anticommute
#guard commutes [(PKind.x, 0), (PKind.x, 1)] [(PKind.z, 0), (PKind.z, 1)]  -- two overlaps: EVEN

/-! **THE CHECK ACCEPTS A REAL CODE.**  Steane-like shape: [[3,1,1]] with two generators. -/
private def good : StabDecl :=
  { stabs := [[(PKind.z, 0), (PKind.z, 1)], [(PKind.z, 1), (PKind.z, 2)]],
    logX  := [(0, [(PKind.x, 0), (PKind.x, 1), (PKind.x, 2)])],
    logZ  := [(0, [(PKind.z, 0)])] }
#guard (stabOK "T" 3 1 good).isNone

/-! ⚠⚠ AND IT REFUSES, ONE FAILURE MODE AT A TIME. -/
/-! an index past the end -/
#guard (stabOK "T" 2 1 good).isSome
/-! generators that ANTICOMMUTE are not a group -/
#guard (stabOK "T" 3 1 { good with
          stabs := [[(PKind.x, 0)], [(PKind.z, 0)]] }).isSome
/-! a logical that does not commute with a generator -/
#guard (stabOK "T" 3 1 { good with logX := [(0, [(PKind.x, 0)])] }).isSome
/-! ★ THE BASIS CONDITION: `X̄₀` must ANTICOMMUTE with `Z̄₀`.  Here it commutes, so the two are
merely operators in the normaliser — not a basis. -/
#guard (stabOK "T" 3 1 { good with logZ := [(0, [(PKind.z, 1), (PKind.z, 2)])] }).isSome
/-! too FEW generators: rank 1 where n - k = 2 -/
#guard (stabOK "T" 3 1 { good with stabs := [[(PKind.z, 0), (PKind.z, 1)]] }).isSome

/-! **★★ THE RANK TEST, BOTH WAYS — this is the pin the length test would have failed.**

A REDUNDANT generator is legal: `Z₀Z₂ = (Z₀Z₁)(Z₁Z₂)` is already in the group, so three generators
of rank 2 still present a [[3,1,1]].  `LP39` is this case at scale — 36 checks, rank 32 — and the
old `stabs.length == n - k` test refused it. -/
#guard (stabOK "T" 3 1 { good with
          stabs := good.stabs ++ [[(PKind.z, 0), (PKind.z, 2)]] }).isNone
/-! ⚠ and PADDING does not buy rank: three generators spanning only rank 1 is still refused, so the
test cannot be passed by repeating a row until the count is right. -/
#guard (stabOK "T" 3 1 { good with
          stabs := [[(PKind.z, 0), (PKind.z, 1)], [(PKind.z, 0), (PKind.z, 1)],
                    [(PKind.z, 0), (PKind.z, 1)]] }).isSome
/-! the rank machinery itself, independently of any code -/
#guard gf2Rank [1, 2, 3] == 2          -- 3 = 1 xor 2
#guard gf2Rank [1, 2, 4] == 3
#guard gf2Rank [0, 0] == 0
/-! ★ `symVec` is FAITHFUL: `X₀`, `Z₀` and `Y₀` are three different vectors, and `Y = XZ`. -/
#guard symVec 3 [(PKind.y, 0)] == (symVec 3 [(PKind.x, 0)]) ||| (symVec 3 [(PKind.z, 0)])
#guard symVec 3 [(PKind.x, 0)] != symVec 3 [(PKind.z, 0)]
/-! the wrong number of logicals -/
#guard (stabOK "T" 3 1 { good with logZ := [] }).isSome

end StabPins

/-! ## §16c. PINS FOR THE SEAM'S WIDTH (`obMergedK`'s `Σ k − t`).

⚠ Each pin PARSES A WHOLE FILE.  The obligation IS the parse — `runObligs` runs inside
`parseQecSource` — so a pin calling `obMergedK` directly would test a function the reader might not
reach.  ★ BOTH DIRECTIONS AND MORE THAN ONE FAILURE MODE: four ACCEPTS, four refusals on the `k`
arithmetic at three different `t`, one on the `t > Σ k` monus guard.  `F` is the ANTI-REGRESSION
pin: `Σ k − 1` is what the width-blind rule DEMANDED of a 2-target batch, and it is now REFUSED. -/

section BatchWidthPins

/-- A 3-logical operand block (`stabOK`-legal: rank 2 = n − k, three symplectic pairs), a merged
type declaring `K`, and one seam.  `blk` selects the block form (trailing `:`, indented body). -/
private def pinSrc (K : Nat) (seam : String) (blk : Bool) : String :=
  "codes:\n  triv5 [[5,3,?]]:\n    stab    Z[0]Z[1]\n    stab    X[0]X[1]\n" ++
  "    logX[0] X[2]\n    logZ[0] Z[2]\n    logX[1] X[3]\n    logZ[1] Z[3]\n" ++
  "    logX[2] X[4]\n    logZ[2] Z[4]\n  m5 [[5," ++ toString K ++ ",?]]\n\n" ++
  "program[q: 3, c: 2, anc: 1] (triv5[1] R):\n  alloc anc[0,1)\n" ++
  "  m5 T0 = " ++ seam ++ " with anc[0,1)" ++ (if blk then ":" else "") ++ "\n" ++
  (if blk then "    " else "  ") ++ "extract T0[0][0] rounds=1 -> c[0,2)\n" ++
  "  decode rounds=1 c[0,2)\n"

private def pinOK (K : Nat) (seam : String) (blk : Bool) : Bool :=
  (parseQecSource (pinSrc K seam blk)).toOption.isSome

-- t = 1, the FLAT merge: unchanged in both directions.
#guard  pinOK 2 "merge Z[R[0][0]]" false
#guard !pinOK 1 "merge Z[R[0][0]]" false
-- t = 1, a ONE-TARGET batch: a batch of one is a merge.
#guard  pinOK 2 "mergeBatch Z[R[0][0]]" true
#guard !pinOK 1 "mergeBatch Z[R[0][0]]" true
-- t = 2: Σ k − 2 = 1 is the truth …
#guard  pinOK 1 "mergeBatch Z[R[0][0]] & Z[R[0][1]]" true
-- … and Σ k − 1 = 2, what the width-blind rule demanded, is REFUSED.
#guard !pinOK 2 "mergeBatch Z[R[0][0]] & Z[R[0][1]]" true
-- t = 3, both ways.
#guard  pinOK 0 "mergeBatch Z[R[0][0]] & Z[R[0][1]] & Z[R[0][2]]" true
#guard !pinOK 1 "mergeBatch Z[R[0][0]] & Z[R[0][1]] & Z[R[0][2]]" true
-- t = 4 > Σ k = 3: the MONUS guard, a DIFFERENT clause.  Without it `Σ k − t = 0` and this passes.
#guard !pinOK 0 "mergeBatch Z[R[0][0]] & Z[R[0][1]] & Z[R[0][2]] & Z[R[0][0]]" true
-- ★ THE FLAT BATCH READS TOO — the shape the ground reader can also read (§13, Lane 4).
#guard  pinOK 1 "mergeBatch Z[R[0][0]] & Z[R[0][1]]" false

/-! ### ★★ `when … merge` PASSES **ONE** PSEUDO-TARGET, AND THIS IS WHAT PINS IT.

⚠⚠ NO SHIPPED `.qec` USES `when parity … merge` — grepped, zero files in `Examples` and
`Exercises` — so without this fixture that call site is argued and not tested, and a later reader
"fixing" `[fT ++ fE]` to `[fT, fE]` would silently demand `Σ k − 2` of every conditional merge.

THREE blocks, TRUE branch joining `0,1` and ELSE branch joining `0,2`, so the three candidate
encodings give three DIFFERENT answers and the pin separates them:

| passed to `obMergedK`  | `t` | `tot` | demands `k` |
|---|---|---|---|
| `[fT ++ fE]` (SHIPPED) | 1 | 9 | **8** |
| `[fT]`                 | 1 | 6 | 5 — misses the else branch's patch entirely |
| `[fT, fE]`             | 2 | 9 | 7 — prices ONE branch-choice as TWO products |

A conditional merge measures one branch OR the other, never both — so `t = 1` — while `tot` must
still see every patch either branch joins. -/
private def condSrc (K : Nat) : String :=
  "codes:\n  triv5 [[5,3,?]]:\n    stab    Z[0]Z[1]\n    stab    X[0]X[1]\n" ++
  "    logX[0] X[2]\n    logZ[0] Z[2]\n    logX[1] X[3]\n    logZ[1] Z[3]\n" ++
  "    logX[2] X[4]\n    logZ[2] Z[4]\n  m15 [[15," ++ toString K ++ ",?]]\n\n" ++
  "program[q: 9, c: 6, anc: 1] (triv5[3] R):\n  alloc anc[0,1)\n" ++
  "  m15 T0 = when parity[c[0]] merge Z[R[0][0]] Z[R[1][0]] : Z[R[0][1]] Z[R[2][1]] " ++
  "with anc[0,1):\n" ++
  "    extract T0[0][0] rounds=1 -> c[0,6)\n" ++
  "  decode rounds=1 c[0,6)\n"

private def condOK (K : Nat) : Bool := (parseQecSource (condSrc K)).toOption.isSome

#guard  condOK 8       -- `[fT ++ fE]`, t = 1 over tot = 9 — the shipped encoding
#guard !condOK 5       -- what `[fT]` would demand: the else branch's patch unseen
#guard !condOK 7       -- what `[fT, fE]` would demand: a branch-choice priced as two products
#guard !condOK 9       -- and a merge that consumes no logical qubit at all is still refused

end BatchWidthPins

/-! ## §16d. PINS FOR THE PARALLEL SEAM'S NON-INTERFERENCE CONDITION (§9a).

★★ THE DISCRIMINATING PAIR IS `intra`: one `[[4,2,2]]` block, two logicals, and the ONLY difference
between the accepted file and the refused one is which two operators the seam names — same `n`, same
`k`, same ancilla band, same syndrome width.  That matters because a perturbation that also changes
`n` is caught by `obMergedN` FIRST and proves nothing about disjointness; two of my own controls
died that way before being rebuilt.  ⚠ Check the MESSAGE, not the `isSome` bit. -/

section BatchDisjointPins

/-- A real `[[4,2,2]]` symplectic basis — `stabOK` accepts it, pinned below, so nothing here passes
on a junk declaration.  ★ `Z̄₀ = Z[1]Z[3]` and `Z̄₁ = Z[2]Z[3]` OVERLAP physically while
`X̄₀ = X[0]X[1]` and `Z̄₁` do not: that is the whole experiment. -/
private def d422 : StabDecl :=
  { stabs := [[(PKind.x,0),(PKind.x,1),(PKind.x,2),(PKind.x,3)],
              [(PKind.z,0),(PKind.z,1),(PKind.z,2),(PKind.z,3)]],
    logX  := [(0, [(PKind.x,0),(PKind.x,1)]), (1, [(PKind.x,0),(PKind.x,2)])],
    logZ  := [(0, [(PKind.z,1),(PKind.z,3)]), (1, [(PKind.z,2),(PKind.z,3)])] }
private def c422 : CSSCode := (cssOfDecl 4 d422).getD ⟨0, [], []⟩
private def fs422 : List FamilyE :=
  [⟨"P", "FourTwoTwo", .lit 2, c422, 2, some (BasisMasks.ofDecl d422)⟩]
private def D422  : QecDecl := ⟨[⟨"P", 2, c422, 2⟩]⟩
private def AA (b l : Nat) : AddrE := ⟨"P", .lit b, .lit l⟩
private def bt (ts : List (List (PKind × AddrE))) : Option String :=
  (obBatchDisjoint 0 [] fs422 ts).test [] D422 [] (fun _ => 0)
private def bi (ts : List (List (PKind × AddrE))) : Option String :=
  (obBatchIndep 0 [] ts).test [] D422 [] (fun _ => 0)

/-! ★ THE FIXTURE IS A REAL CODE. -/
#guard (stabOK "FourTwoTwo" 4 2 d422).isNone

/-! ### C11 — physical-support disjointness. -/
/-! ACCEPT, and it is the INTRA-BLOCK case the paper is about: two logicals of ONE block whose
declared representatives do not share a qubit. -/
#guard (bt [[(.x, AA 0 0)], [(.z, AA 0 1)]]).isNone
/-! ACCEPT, inter-block: the SAME operator on a DIFFERENT block.  ★ This is what proves the block
key discriminates blocks at all — keying by family alone would still pass every other pin. -/
#guard (bt [[(.z, AA 0 0)], [(.z, AA 1 0)]]).isNone
/-! REFUSE — THE FABRICATED SPEEDUP: the same operator twice.  This parsed and reported a width-2
seam before §9a existed. -/
#guard (bt [[(.z, AA 0 0)], [(.z, AA 0 0)]]).isSome
/-! ⚠⚠ REFUSE — COMMUTING BUT PHYSICALLY OVERLAPPING, and this is the pin that shows
`LPauli.sameSite`'s LOGICAL-ADDRESS equality is the cheap wrong criterion: these are two DIFFERENT
addresses, so `sameSite` calls them parallel, and they share physical qubit 3. -/
#guard (bt [[(.z, AA 0 0)], [(.z, AA 0 1)]]).isSome
/-! ★★ ATTRIBUTION.  The refused pair COMMUTES — so it was refused by DISJOINTNESS and by nothing
else — and the accepted pair commutes too, as disjoint supports must.  Together these are why NO
commutation obligation is registered: disjointness is strictly stronger, and it is the GADGET, not
the algebra, that is the binding constraint. -/
#guard commutes [(PKind.z,1),(PKind.z,3)] [(PKind.z,2),(PKind.z,3)] == true
#guard commutes [(PKind.x,0),(PKind.x,1)] [(PKind.z,2),(PKind.z,3)] == true
/-! REFUSE — a logical index outside the declared basis.  ⚠ REACHABLE FROM A FILE: `stabOK` checks
only `logX.length == k`, never that the written indices are a permutation of `0 … k-1`. -/
#guard (bt [[(.z, AA 0 0)], [(.z, AA 0 5)]]).isSome
/-! REFUSE — no declared group.  ⚠ UNIT-LEVEL ONLY: `resolveRegs` already refuses a register-backing
type with `stab = none`, so this branch is unreachable through the surface.  It keeps the function
total; do NOT claim a file pin for it. -/
#guard ((obBatchDisjoint 0 [] [⟨"P", "FourTwoTwo", .lit 2, c422, 2, none⟩] [[(.z, AA 0 0)]]).test
          [] D422 [] (fun _ => 0)).isSome
/-! REFUSE — a register this unit does not declare. -/
#guard (bt [[(.z, ⟨"Q", .lit 0, .lit 0⟩)]]).isSome

/-! ### C12 — independence, and WHY IT IS NOT REDUNDANT.
★★ THE PAIR THAT SEPARATES THE TWO OBLIGATIONS.  A target whose factors CANCEL still reports the
union `{1,3}` as its support, so C11 ACCEPTS it — and the seam then claims a bit it never measures,
which is exactly the case for which `obMergedK`'s `Σ k − t` would be false.  Without the first
`#guard` the second could be passing for the wrong reason. -/
#guard (bt [[(.z, AA 0 0), (.z, AA 0 0)], [(.z, AA 1 0)]]).isNone
#guard (bi [[(.z, AA 0 0), (.z, AA 0 0)], [(.z, AA 1 0)]]).isSome
/-! ACCEPT — C12 is not a blanket refusal either. -/
#guard (bi [[(.x, AA 0 0)], [(.z, AA 0 1)]]).isNone
#guard (bi [[(.z, AA 0 0)], [(.z, AA 1 0)], [(.x, AA 0 0)]]).isNone
/-! REFUSE — the same operator twice is rank-deficient as well as overlapping. -/
#guard (bi [[(.z, AA 0 0)], [(.z, AA 0 0)]]).isSome
/-! REFUSE — DISTINCT BUT DEPENDENT, `P₃ = P₁·P₂`.  ⚠ A `Nodup` check accepts this batch; the rank
does not.  This is the pin that shows de-duplication would have been the wrong fix. -/
#guard (bi [[(.z, AA 0 0)], [(.z, AA 1 0)], [(.z, AA 0 0), (.z, AA 1 0)]]).isSome
/-! the rank arithmetic underneath, independently of any code -/
#guard gf2Rank [2, 4] == 2
#guard gf2Rank [0, 4] == 1

/-! ### END TO END — the obligations must be WIRED, not merely defined.
★★ `intra` holds EVERYTHING fixed but the two operators. -/
private def intra (t0 t1 : String) : String :=
  "codes:\n  FourTwoTwo [[4,2,2]]:\n" ++
  "    stab    X[0]X[1]X[2]X[3]\n    stab    Z[0]Z[1]Z[2]Z[3]\n" ++
  "    logX[0] X[0]X[1]\n    logZ[0] Z[1]Z[3]\n" ++
  "    logX[1] X[0]X[2]\n    logZ[1] Z[2]Z[3]\n" ++
  "  m422 [[4,0,2]]\n\n" ++
  "program[q: 2, c: 2, anc: 2] (FourTwoTwo[1] P):\n  alloc anc[0,2)\n" ++
  "  m422 T0 = mergeBatch " ++ t0 ++ " & " ++ t1 ++ " with anc[0,2)\n" ++
  "  extract T0[0][0] rounds=1 -> c[0,2)\n" ++
  "  " ++ t0 ++ " " ++ t1 ++ " = split T0\n" ++
  "  decode rounds=1 c[0,2)\n"

/-! ACCEPT: `X̄₀` on `{0,1}` beside `Z̄₁` on `{2,3}`. -/
#guard (parseQecSource (intra "X[P[0][0]]" "Z[P[0][1]]")).toOption.isSome
/-! REFUSE: `Z̄₀` on `{1,3}` beside `Z̄₁` on `{2,3}` — one qubit in common, and nothing else changed.
⚠ MEASURED before §9a: this file was ACCEPTED and reported a width-2 seam. -/
#guard (parseQecSource (intra "Z[P[0][0]]" "Z[P[0][1]]")).toOption.isNone
/-! REFUSE, on C12 and NOT on C11: a single target whose factors cancel to the identity.  `t = 1`
here, so `k = 2 − 1 = 1` and `obMergedK` is satisfied — this pin can only be dying on independence.
-/
#guard (parseQecSource
          ((intra "Z[P[0][0]]" "Z[P[0][1]]").replace
             "m422 T0 = mergeBatch Z[P[0][0]] & Z[P[0][1]]"
             "m422 T0 = mergeBatch Z[P[0][0]] Z[P[0][0]]" |>.replace
             "m422 [[4,0,2]]" "m422 [[4,1,2]]")).toOption.isNone

end BatchDisjointPins

end FormalRV.QParamQEC.File
