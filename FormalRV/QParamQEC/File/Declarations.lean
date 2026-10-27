import FormalRV.QParamQEC.ParserProgram
import FormalRV.QParamQEC.IdxRead
import FormalRV.QParamQEC.DelimitedText
-- The COUNTED columns the `resource` obligation (§14b) compares against.  Imported explicitly:
--   the check must use the canonical columns, never a private re-count.
import FormalRV.QEC.Kernel.Resource
import FormalRV.QEC.Kernel.DecodeColumn
-- `ppmrank` — `dim⟨L⟩`, the HONEST operator count of a parallel seam.  A rank needs `GF2Rank`,
--   which `Kernel/Resource.lean` may not import (its documented invariant is `Kernel.Syntax` only),
--   so the column lives in `Semantics/BatchRank.lean` and is imported here.  Verified: no cycle.
import FormalRV.QEC.Semantics.BatchRank

/-!
# The parametric `.qec` reader: the splitter, stabilizer declarations and typed registers

The one depth-counting splitter every split in the reader uses (`splitTop`, `wsTop`). The
stabilizer group and logical basis written down as Pauli words with indices (`PauliW`, `StabLine`,
`StabDecl`), checked against a code (`cssOfDecl`, `declMatchesCode`) and derived from a
construction (`declOfCode`, with the GF(2) helpers `gf2Rank`, `kernelOf`, `quotOf`). Typed
registers: `codes:` lists code types (`CodeType`) and every unit declares its own blocks
(`RegDecl`, `parseParams`).
-/

namespace FormalRV.QParamQEC.File

open FormalRV.QEC FormalRV.QEC.Parametric FormalRV.QEC.Kernel FormalRV.QParamQEC QecDecl
open FormalRV.PPM.Prog FormalRV.QParamQEC.Parser

/-! ## §0. The one splitter — depth-counting, and every split in this file uses it.

**A SEPARATOR INSIDE BRACKETS IS NOT A SEPARATOR — AND THAT IS TRUE OF THE SPACE, NOT JUST THE
COMMA.**  This file used to define a depth-counting splitter for `,` (because `witness n=2,
tSynth=[0,0,1]` and `when parity[c[i], c[j]]` carry commas that belong to a bracketed sub-term) and
then split on `" "` with `String.splitOn` at EIGHT sites.  The hazard is identical:

    decode  rounds=3   c[48*i, 48*i+48)

has a space after the comma, inside the range, so a plain space-split yields THREE tokens —
`rounds=3`, `c[48*i,`, `48*i+48)` — and the `decode` production, which expects two, refuses.

**That refused NINE of the ten hand-written `FormalRV/QEC/Examples`.**  And it refused the tenth,
`wrong_resource_control`, for the SAME reason — so the corpus's one NEGATIVE CONTROL was passing
while testing nothing: it is supposed to be refused because `extracts: 5` contradicts a loop that
extracts `r` times, and it was actually being refused for a space.  A control refused for the wrong
reason is indistinguishable from a control that works, and it stays that way until something else
starts passing.

So there is ONE splitter, it counts depth over `[` and `(`, and both the comma sites and the
whitespace sites call it.  A run of spaces yields empty pieces, which every caller already filters. -/

/-- Split `s` at occurrences of `sep` that are at BRACKET DEPTH ZERO.

`[`/`(` both open and `]`/`)` both close, deliberately: a half-open range is written `c[lo,hi)`,
opening with `[` and closing with `)`, and a splitter that insisted the kinds match would count it
as forever-open and never cut again. -/
def splitTop (sep : Char) (s : String) : List String :=
  DelimitedText.splitTop sep s

/-- Top-level whitespace tokens: `splitTop ' '` with the empty pieces a run of spaces leaves
dropped.  This is what every `splitOn " "` in this file used to be. -/
def wsTop (s : String) : List String :=
  (splitTop ' ' s.trim).filter (fun x => !x.trim.isEmpty)

/-! ## §0c. The stabilizer group and logical basis, written down.

**Owner, 2026-08-25:** *"design a syntax that allows the user to specify the Stabilizer group and
Logical basis of the code.  The syntax should be very basic Stabilizer with index, e.g. `X[1]Z[2]`."*

    codes:
      Surface [[9,1,3]]:
        stab    X[0]X[1]X[3]X[4]
        stab    Z[0]Z[1]Z[3]Z[4]
        logX[0] X[0]X[3]X[6]
        logZ[0] Z[0]Z[1]Z[2]

THE INDEX IS A **PHYSICAL QUBIT**, not `family[block][logical]`.  A stabilizer lives inside ONE
code block, so the two-level address the program surface uses has nothing to address here.

## WHY THIS IS NOT `CSSCode`

`CSSCode` is `n`, `hx`, `hz` — its generators are matrix ROWS, so each is pure-X or pure-Z.  The
owner's own example `X[1]Z[2]` is MIXED and no row can hold it.  A declared group is therefore its
own object, and CSS is the CHECKABLE SPECIAL CASE: when every generator is homogeneous, the
declaration can be compared against the registry's matrices.

## WHAT MAKES THIS A CLAIM RATHER THAN A COMMENT

A stabilizer group nobody checks is decoration, and this file has paid for decoration repeatedly.
`stabOK` refuses a declaration that is not a stabilizer group:

  · every index is `< n`;
  · generators COMMUTE pairwise — mixed factors make this a real symplectic test, not a formality;
  · every logical COMMUTES with every generator;
  · `logX[j]` ANTICOMMUTES with `logZ[j]`, and COMMUTES with `logZ[i]` for `i ≠ j` — this is what
    makes the pair a BASIS rather than two arbitrary operators;
  · exactly `k` of each logical are declared, and `n - k` generators.

INDEPENDENCE IS **NOT** CHECKED.  `n - k` generators that are not independent generate a smaller
group, and deciding that needs GF(2) rank over a symplectic representation this section does not
build.  The count is checked, the independence is not, and that is stated rather than implied. -/

/-- One Pauli factor on a PHYSICAL qubit — `X[1]`. -/
abbrev PFac := PKind × Nat

/-- A Pauli operator as written: `X[1]Z[2]`.  NO SIGN.  `LTarget` has no sign either
(`PPM_TO_SURGERY.md` §4), so admitting one here would let a file state a phase nothing downstream
can carry. -/
abbrev PauliW := List PFac

/-- `X[1]Z[2]` → `[(x,1), (z,2)]`.  TOTAL: a trailing or malformed factor is `none`, never a
silently shorter operator — a stabilizer missing a factor still commutes with plenty. -/
def parsePauliW (s : String) : Option PauliW :=
  let t := s.trim
  if t.isEmpty then none else
  -- FUEL, and it is the STRING'S LENGTH — every factor consumes at least `P[` `]`, so the list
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

/-- Do two Pauli operators commute?  Count the positions where BOTH act and their kinds DIFFER;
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
      -- UP TO THE **FIRST** `]`, NOT `splitOn "]"`.  The body is a Pauli operator and is FULL of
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

/-- Kind-blind support of a Pauli word as a bitmask over ONE block's physical qubits.  UNION:
cancellation is invisible, so this OVER-approximates.  For a refusal criterion that is the safe
direction — it can only refuse more, never accept an overlap.  C12 is what covers the gap.

It lives HERE, beside `StabDecl`, and not beside its consumer in §9a, because `BasisMasks` below
is built at `resolveRegs` time — hundreds of lines before C11 ever runs. -/
def suppMask (p : PauliW) : Nat := p.foldl (fun m f => m ||| (1 <<< f.2)) 0

/-- **THE LOGICAL BASIS, REDUCED TO THE ONE THING A PHYSICAL-SUPPORT CHECK READS.**

For each axis, `(logical index, support MASK over the block's physical qubits)`.  That is the ENTIRE
content C11 (`obBatchDisjoint`) extracts from a `StabDecl`: `logRep` then `suppMask`, and nothing
else in this file ever looked at a register's basis.

**WHY THIS IS A SEPARATE TYPE AND NOT JUST `StabDecl`, AND IT IS NOT AN OPTIMISATION.**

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
  1224 `lp20` logX and all 1224 logZ.  The decode is the LOSSY direction, not this one — a
  `PauliW` built by `(List.range n).filterMap …` silently drops a bit at index ≥ n.

The GROUP does not come along, and it is not missing: `FamilyE.code : CSSCode` already carries
`hx`/`hz`, which is what `obMergedN` and the resource columns read.  `StabDecl` survives untouched
as the DECLARED, `stabOK`-checked object on `CodeType`, and `Render` still prints from it. -/
structure BasisMasks where
  /-- `logX[j]`'s physical support, as a bitmask.  Positional entry `(j, mask)`, NOT an array
  indexed by `j`: a written block may declare its logicals in any order. -/
  x : List (Nat × Nat) := []
  /-- `logZ[j]`'s physical support, as a bitmask. -/
  z : List (Nat × Nat) := []

/-- A WRITTEN block's basis, as masks.  Runs only on a block `stabOK` has already accepted, so
every index is `< n` and the two lists are exactly `0 … k−1`. -/
def BasisMasks.ofDecl (d : StabDecl) : BasisMasks :=
  ⟨d.logX.map (fun p => (p.1, suppMask p.2)), d.logZ.map (fun p => (p.1, suppMask p.2))⟩

/-- The support of the DECLARED representative of `axis` on logical `j`.

`none` must REFUSE, and it is REACHABLE: `stabOK` checks the LENGTH of `logX`/`logZ` against `k`
and — before the index-set clause was added — not that the written indices are a permutation of
`0 … k−1`, so a lookup here can genuinely fail.  Any caller treating "no representative" as "empty
support" would silently call an overlapping pair DISJOINT.

The `.y` arm ORs the two masks, which is exactly what the `PauliW` form did: `logRep`'s `.y` arm
returned `px ++ pz`, whose `suppMask` is `maskX ||| maskZ`. -/
def BasisMasks.rep (b : BasisMasks) (ax : PKind) (j : Nat) : Option Nat :=
  match ax with
  | .x => (b.x.find? (fun p => p.1 == j)).map Prod.snd
  | .z => (b.z.find? (fun p => p.1 == j)).map Prod.snd
  | .y => do let mx ← (b.x.find? (fun p => p.1 == j)).map Prod.snd
             let mz ← (b.z.find? (fun p => p.1 == j)).map Prod.snd
             pure (mx ||| mz)

/-- **A DECLARED GROUP AS A `CSSCode`, when every generator is homogeneous.**

This is what makes the syntax USEFUL rather than documentary: a type the registry does not build
becomes usable the moment the file says what it IS.  `Repetition [[3,1,1]]` with `Z[0]Z[1]`,
`Z[1]Z[2]` is a real code and can now back a register.

`none` for a MIXED generator, and that is not a gap to paper over: `CSSCode`'s generators are
matrix ROWS, so a row is pure-X or pure-Z by construction.  A mixed group is still CHECKED by
`stabOK` and still carried; what it cannot do is become a `CSSCode`.  Refusing is the honest answer
— inventing an `hx`/`hz` pair for `X[1]Z[2]` would put a DIFFERENT code into the file. -/
def cssOfDecl (n : Nat) (d : StabDecl) : Option CSSCode :=
  let row (p : PauliW) : List Bool := (List.range n).map (fun i => p.any (fun f => f.2 == i))
  let homo (k : PKind) (p : PauliW) : Bool := p.all (fun f => f.1 == k)
  if d.stabs.any (fun p => !(homo PKind.x p) && !(homo PKind.z p)) then none
  else some ⟨n, (d.stabs.filter (homo PKind.x)).map row, (d.stabs.filter (homo PKind.z)).map row⟩

/-- **A DECLARED GROUP MUST MATCH THE CONSTRUCTED ONE.**

This is the anti-vacuity for the whole feature.  Where the registry BUILDS the code, the file's
block and the construction are two independent statements of the same object — so they are compared,
generator by generator, as sets of supports.  A block that agreed with nothing would be a comment
with a keyword in front of it.

Compared as SETS: `hx`/`hz` fix an order the file has no reason to reproduce, and demanding one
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

The logical basis is COMPUTED, not read off the construction: `X̄` spans `ker Hz` modulo the rows
of `Hx`, `Z̄` spans `ker Hx` modulo `Hz`, and the two are then put into symplectic correspondence by
Gram–Schmidt so that `⟨X̄ᵢ, Z̄ⱼ⟩ = δᵢⱼ`.  Without that last step the two lists are bases of the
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
          -- the partner moves to slot `i`; every later step leaves slots `< i` alone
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

**THE SIZE TEST IS ON RANK, NOT LENGTH.**  It began as `stabs.length == n - k`, which demands a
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
  -- **THE INDEX SET, NOT JUST THE COUNT.**  A LENGTH test accepts `logX[0]` written TWICE with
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
    -- THE BASIS CONDITION.  `X̄ⱼ` must anticommute with `Z̄ⱼ` and commute with every other `Z̄ᵢ`;
    --   without this the two lists are merely operators that happen to commute with the group.
    match d.logX.find? (fun px =>
            d.logZ.any (fun pz =>
              if px.1 == pz.1 then commutes px.2 pz.2 else !commutes px.2 pz.2)) with
    | some px => some s!"`{ty}`: logX[{px.1}] and the logZ basis do not pair — X̄ⱼ must ANTICOMMUTE with Z̄ⱼ and COMMUTE with every other Z̄ᵢ"
    | none => none

/-! ## §0b. Typed registers — `codes:` lists types, and every unit declares its own blocks.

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

**A REGISTER FORMAL IS A PATCH BASE.**  A gadget body is compiled ONCE and called from several
sites, so `P[a][0]` cannot denote a fixed patch: the CALLER's argument supplies P's offset and the
gadget's addresses are relative to it.  That is structurally identical to `abase` for the ancilla
band (`AncBand.lean`), which is why the two sit side by side.  A register argument is passed BY
NAME; the callee selects within it with ordinary index formals.

`q:` is redundant with the program's own register declaration and is KEPT as a CROSS-CHECK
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
  /-- THE DECLARED STABILIZER GROUP AND LOGICAL BASIS (§0c), when the file writes one.
  `none` = not declared, which is legal and is NOT the same as an empty group: an empty `StabDecl`
  would claim a code with no stabilizers, and `stabOK` would refuse it. -/
  stab   : Option StabDecl := none
  /-- `some` ⇒ CONSTRUCTIBLE: the registry builds it and `[[n,k,d]]` was CHECKED against it.
  `none` ⇒ **DECLARED ONLY**.

  A MERGED block cannot be constructed — `ParserProgram`'s own header says so: its parameters need
  the merged stabilizer group, which this surface does not build.  So `mergedSurface [[18,1,3]]`
  and `bridged [[48,1,3]]` are declarations, and their `n` is checked where it CAN be: at the merge
  site, by `obMergedN`, against the operands' data qubits.  A declared-only type may NOT back a
  REGISTER — a register holds real patches — which is what keeps `madeUpCode` refused. -/
  code   : Option CSSCode

/-- `Surface [[9,1,3]]` — a `codes:` line.  NO `name :` and NO `count x`: a `codes:` line that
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
                -- CONSTRUCTIBLE: `[[n,k,d]]` is a claim the registry is held to.
                | some c =>
                    -- **`derivedK` MUST NOT RUN FOR A `CodeRegistry` CODE.**  MEASURED:
                    --   `rank lp20.hx` ALONE is 222 s, so `derivedK lp20` is ~7.5 min and
                    --   `derivedK lp24` ~13 min — paid by every parse of every file naming the
                    --   code, on every build.  Even `c.n` is ~15 s there, because forcing the
                    --   structure builds the whole 4350-column matrix pair.  So a registry code
                    --   is checked against the registry's OWN `(n, k)`, where `k` is the length
                    --   of its logical basis.  WEAKER, and said so in `Parser.parseCode`'s
                    --   docstring and in `CodeRegistry.nk?`: it is the range of logical indices
                    --   the file may address, not `n − rank Hx − rank Hz`.
                    --   `scripts/probes/ProbeRegistryK.lean` is what keeps the two tied, OFF PATH, and
                    --   it must be re-run whenever a `BasisImport` is regenerated.
                    -- Both arms check the SAME TWO CLAIMS.  Neither is a skip.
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
                -- DECLARED ONLY.  Legal, and usable ONLY as a merge binding; `resolveRegs`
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

The count is `IdxExpr`, not `Nat`: a program over `n` qubits declares `Surface[2*n] P`, and a
count that had to be a numeral would force the register — and therefore every address in the file
— to a single parameter point. -/
def parseRegDecl (s : String) : Except String RegDecl :=
  let t := s.trim
  let cs := t.toList
  -- THE CLOSER IS FOUND BY DEPTH, NOT BY `splitOn "]"`.  A count may itself contain brackets —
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

A parameter is a register declaration exactly when it contains a `[`; there is no keyword, and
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

end FormalRV.QParamQEC.File
