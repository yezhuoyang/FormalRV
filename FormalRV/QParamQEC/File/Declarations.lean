import FormalRV.QParamQEC.ParserProgram
import FormalRV.QParamQEC.IdxRead
import FormalRV.QParamQEC.DelimitedText
-- The counted columns the `resource` obligation (§14b) compares against.  Imported explicitly:
--   the check must use the canonical columns, never a private re-count.
import FormalRV.QEC.Kernel.Resource
import FormalRV.QEC.Kernel.DecodeColumn
-- `ppmrank`, that is `dim⟨L⟩`, the number of independent operators a batch measures. A rank needs
-- `GF2Rank`, and `Kernel/Resource.lean` imports `Kernel.Syntax` only, so the column lives in
-- `Semantics/BatchRank.lean`.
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

/-! ## §0. The splitter.

A separator inside brackets does not separate. This holds for the commas in
`witness n=2, tSynth=[0,0,1]` and for the space in

    decode  rounds=3   c[48*i, 48*i+48)

So every split in this file, on commas or on spaces, uses one function that counts the depth over
`[` and `(`. A run of spaces yields empty pieces, which the callers drop. -/

/-- Split `s` at occurrences of `sep` that are at bracket depth zero.

`[`/`(` both open and `]`/`)` both close, deliberately: a half-open range is written `c[lo,hi)`,
opening with `[` and closing with `)`, and a splitter that insisted the kinds match would count it
as forever-open and never cut again. -/
def splitTop (sep : Char) (s : String) : List String :=
  DelimitedText.splitTop sep s

/-- Top-level whitespace tokens: `splitTop ' '` with the empty pieces a run of spaces leaves
dropped. -/
def wsTop (s : String) : List String :=
  (splitTop ' ' s.trimAscii.copy).filter (fun x => !x.trimAscii.copy.isEmpty)

/-! ## §0c. The stabilizer group and logical basis, written down.

A file may state a code's stabilizer group and logical basis, one Pauli operator per line in the
form `X[1]Z[2]`:

    codes:
      Surface [[9,1,3]]:
        stab    X[0]X[1]X[3]X[4]
        stab    Z[0]Z[1]Z[3]Z[4]
        logX[0] X[0]X[3]X[6]
        logZ[0] Z[0]Z[1]Z[2]

The index is a physical qubit, not `family[block][logical]`.  A stabilizer lives inside one code
block, so the two-level address the program surface uses has nothing to address here.

## Why this is not `CSSCode`

`CSSCode` is `n`, `hx`, `hz` — its generators are matrix rows, so each is pure-X or pure-Z.  A
mixed generator such as `X[1]Z[2]` fits no row.  A declared group is therefore its own object,
and CSS is the checkable special case: when every generator is homogeneous, the declaration can be
compared against the registry's matrices.

## What makes this a claim rather than a comment

`stabOK` refuses a declaration that is not a stabilizer group:

  · every index is `< n`;
  · generators commute pairwise — mixed factors make this a real symplectic test;
  · every logical commutes with every generator;
  · `logX[j]` anticommutes with `logZ[j]`, and commutes with `logZ[i]` for `i ≠ j` — this is what
    makes the pair a basis rather than two arbitrary operators;
  · exactly `k` of each logical are declared, and `n - k` generators.

Independence is not checked.  `n - k` generators that are not independent generate a smaller
group, and deciding that needs GF(2) rank over a symplectic representation this section does not
build; the count is checked, the independence is not. -/

/-- One Pauli factor on a physical qubit — `X[1]`. -/
abbrev PFac := PKind × Nat

/-- A Pauli operator as written: `X[1]Z[2]`.  No sign.  `LTarget` has no sign either, so
admitting one here would let a file state a phase nothing downstream can carry. -/
abbrev PauliW := List PFac

/-- `X[1]Z[2]` → `[(x,1), (z,2)]`.  Total: a trailing or malformed factor is `none`, never a
silently shorter operator — a stabilizer missing a factor still commutes with plenty. -/
def parsePauliW (s : String) : Option PauliW :=
  let t := s.trimAscii.copy
  if t.isEmpty then none else
  -- Fuel, and it is the string's length — every factor consumes at least `P[` `]`, so the list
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

/-- Do two Pauli operators commute?  Count the positions where both act and their kinds differ;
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
  let t := l.trimAscii.copy
  if t.startsWith "stab " then (parsePauliW ((t.drop 5).toString)).map StabLine.gen
  else
    let idxOf (kw : String) : Option (Nat × String) :=
      if !t.startsWith (kw ++ "[") then none else
      -- Up to the **first** `]`, not `splitOn "]"`.  The body is a Pauli operator and is full of
      --   brackets — `logX[0] X[0]X[1]X[2]` splits into five pieces.
      let rest := ((t.drop (kw.length + 1)).toString).toList
      let jS := String.ofList (rest.takeWhile (fun d => d != ']'))
      match jS.trimAscii.copy.toNat?, rest.dropWhile (fun d => d != ']') with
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

/-- Kind-blind support of a Pauli word as a bitmask over one block's physical qubits.  Union:
cancellation is invisible, so this over-approximates.  For a refusal criterion that is the safe
direction — it can only refuse more, never accept an overlap.  C12 is what covers the gap.

It lives here, beside `StabDecl`, and not beside its consumer in §9a, because `BasisMasks` below
is built at `resolveRegs` time — hundreds of lines before C11 ever runs. -/
def suppMask (p : PauliW) : Nat := p.foldl (fun m f => m ||| (1 <<< f.2)) 0

/-- The physical supports of a logical basis: for each axis, pairs of a logical index and a bitmask
over the block's physical qubits. This is all that the disjointness check C11 (`obBatchDisjoint`)
reads.

It is a type of its own because a registry basis (§0d) is stored as bitmasks, such as
`lp20Imported_lxBits`. Decoding it into Pauli words (`PauliW`) would take seconds on every call of
`resolveRegs`, and the check itself is much faster on masks. The stabilizer group is not included:
`FamilyE.code` carries `hx` and `hz`. The declaration written in the file stays in `StabDecl`, which
`stabOK` checks and `Render` prints. -/
structure BasisMasks where
  /-- `logX[j]`'s physical support, as a bitmask.  Positional entry `(j, mask)`, not an array
  indexed by `j`: a written block may declare its logicals in any order. -/
  x : List (Nat × Nat) := []
  /-- `logZ[j]`'s physical support, as a bitmask. -/
  z : List (Nat × Nat) := []

/-- A written block's basis, as masks.  Runs only on a block `stabOK` has already accepted, so
every index is `< n` and the two lists are exactly `0 … k−1`. -/
def BasisMasks.ofDecl (d : StabDecl) : BasisMasks :=
  ⟨d.logX.map (fun p => (p.1, suppMask p.2)), d.logZ.map (fun p => (p.1, suppMask p.2))⟩

/-- The support of the declared representative of `axis` on logical `j`.

`none` means that the basis has no representative for `j`. A caller must refuse in that case,
because reading it as an empty support would make an overlapping pair look disjoint. A basis that
`stabOK` accepted has every index below `k`.

For `Y` the result is the union of the two masks. -/
def BasisMasks.rep (b : BasisMasks) (ax : PKind) (j : Nat) : Option Nat :=
  match ax with
  | .x => (b.x.find? (fun p => p.1 == j)).map Prod.snd
  | .z => (b.z.find? (fun p => p.1 == j)).map Prod.snd
  | .y => do let mx ← (b.x.find? (fun p => p.1 == j)).map Prod.snd
             let mz ← (b.z.find? (fun p => p.1 == j)).map Prod.snd
             pure (mx ||| mz)

/-- **A declared group as a `CSSCode`, when every generator is homogeneous.**

A type that no construction in the library builds can therefore back a register once the file writes
its group, for example `Repetition [[3,1,1]]` with `Z[0]Z[1]` and `Z[1]Z[2]`.

`none` for a mixed generator such as `X[1]Z[2]`, because each generator of a `CSSCode` is a matrix
row and therefore pure `X` or pure `Z`. -/
def cssOfDecl (n : Nat) (d : StabDecl) : Option CSSCode :=
  let row (p : PauliW) : List Bool := (List.range n).map (fun i => p.any (fun f => f.2 == i))
  let homo (k : PKind) (p : PauliW) : Bool := p.all (fun f => f.1 == k)
  if d.stabs.any (fun p => !(homo PKind.x p) && !(homo PKind.z p)) then none
  else some ⟨n, (d.stabs.filter (homo PKind.x)).map row, (d.stabs.filter (homo PKind.z)).map row⟩

/-- **A declared group must match the constructed one.**

Where the library builds the code, the block written in the file is compared with the construction,
generator by generator, as sets of supports.

Compared as sets: `hx`/`hz` fix an order the file has no reason to reproduce, and demanding one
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

/-- A Pauli word as a symplectic bit-vector, packed into one `Nat`: bit `i` is the `X` part on
qubit `i`, bit `n + i` the `Z` part.  A `Y` sets both — which is what makes the packing faithful. -/
def symVec (n : Nat) (p : PauliW) : Nat :=
  p.foldl (fun acc f =>
    match f.1 with
    | PKind.x => acc ||| (1 <<< f.2)
    | PKind.z => acc ||| (1 <<< (n + f.2))
    | PKind.y => acc ||| (1 <<< f.2) ||| (1 <<< (n + f.2))) 0

/-- GF(2) rank by XOR-basis insertion.  The basis is kept sorted by pivot descending with distinct
pivots, so reducing a new row against it in one pass is Gaussian elimination: `xor w b` can only
disturb bits at or below `b`'s pivot, and those pivots are still ahead of us. -/
def gf2Rank (rows : List Nat) : Nat :=
  (rows.foldl (fun basis v =>
    let w := basis.foldl (fun w b => if b != 0 && w.testBit (Nat.log2 b) then w ^^^ b else w) v
    if w == 0 then basis
    else (w :: basis).mergeSort (fun a b => Nat.log2 b ≤ Nat.log2 a)) []).length

/-! ### §0c′.  Deriving a declaration from a construction.

`declMatchesCode` checks a written block against the registry.  This is the other direction: given a
`CSSCode`, produce the block a file would have to write.  The compiler needs it, because a `.qec`
file must declare the codes it uses.

The logical basis is computed, not read off the construction: `X̄` spans `ker Hz` modulo the rows
of `Hx`, `Z̄` spans `ker Hx` modulo `Hz`, and the two are then put into symplectic correspondence by
Gram–Schmidt so that `⟨X̄ᵢ, Z̄ⱼ⟩ = δᵢⱼ`.  `stabOK` checks this last condition. -/

/-- Population count, fuel-bounded on the bit width — the physical weight of a packed support. -/
def popCountN : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | f + 1, x => (x % 2) + popCountN f (x / 2)

/-- Parity of the population count — the GF(2) symplectic form on two CSS supports. -/
def popPar : Nat → Nat → Bool
  | 0, _ => false
  | _ + 1, 0 => false
  | f + 1, x => Bool.xor (x % 2 == 1) (popPar f (x / 2))

/-- Reduce `v` against a basis held with distinct pivots, descending. -/
def redVec (basis : List Nat) (v : Nat) : Nat :=
  basis.foldl (fun w b => if b != 0 && w.testBit (Nat.log2 b) then w ^^^ b else w) v

/-- Insert a reduced non-zero row, keeping the pivot order the reduction relies on. -/
def insVec (basis : List Nat) (w : Nat) : List Nat :=
  (w :: basis).mergeSort (fun a b => Nat.log2 b ≤ Nat.log2 a)

/-- Row space of `rows`, as a pivot basis. -/
def spanOf (rows : List Nat) : List Nat :=
  rows.foldl (fun bs v => let w := redVec bs v; if w == 0 then bs else insVec bs w) []

/-- Kernel of the matrix whose rows are `rows`, bitmasks over `n` columns.

The elimination runs on the columns, each tagged with the unit vector it came from: a combination of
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

`none` when some `xᵢ` has no partner, which does not happen for a CSS code. -/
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

/-- **The block a file must write for `c`.**  `none` only when the pairing fails. -/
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

/-- **The group check.**  `none` is acceptance.

**The size test is on rank, not length.**  The number of stabilizers can exceed `n - k`, because
LDPC codes use redundant generators: `LP39` has 36 checks of GF(2) rank 32. So the check compares
the rank with `n - k`. -/
def stabOK (ty : String) (n k : Nat) (d : StabDecl) : Option String :=
  let allOps := d.stabs ++ d.logX.map Prod.snd ++ d.logZ.map Prod.snd
  if allOps.any (fun o => o.any (fun f => f.2 ≥ n)) then
    some s!"`{ty}`: a stabilizer or logical names a qubit ≥ n = {n}"
  else if gf2Rank (d.stabs.map (symVec n)) != n - k then
    some s!"`{ty}`: {d.stabs.length} declared generators have GF(2) rank {gf2Rank (d.stabs.map (symVec n))} but [[{n},{k},…]] needs rank n - k = {n - k}"
  else if d.logX.length != k || d.logZ.length != k then
    some s!"`{ty}`: declared {d.logX.length} logX and {d.logZ.length} logZ but k = {k}"
  -- **The index set, not just the count.**  A length test accepts `logX[0]` written twice with
  --   `logX[1]` never declared: the count is right, and index 1 then has no representative.
  --   `BasisMasks.rep` returns `none` for it.
  else if (List.range k).any (fun j => (d.logX.filter (fun p => p.1 == j)).length != 1) then
    some s!"`{ty}`: the logX indices are not exactly 0…{k-1}, each once — a repeated or missing index leaves a logical with no representative"
  else if (List.range k).any (fun j => (d.logZ.filter (fun p => p.1 == j)).length != 1) then
    some s!"`{ty}`: the logZ indices are not exactly 0…{k-1}, each once — a repeated or missing index leaves a logical with no representative"
  else if !(d.stabs.all (fun a => d.stabs.all (fun b => commutes a b))) then
    some s!"`{ty}`: two generators ANTICOMMUTE — that is not a stabilizer group"
  else if !(allOps.all (fun o => d.stabs.all (fun g => commutes o g))) then
    some s!"`{ty}`: a logical operator does not commute with every generator"
  else
    -- The basis condition.  `X̄ⱼ` must anticommute with `Z̄ⱼ` and commute with every other `Z̄ᵢ`;
    --   without this the two lists are merely operators that happen to commute with the group.
    match d.logX.find? (fun px =>
            d.logZ.any (fun pz =>
              if px.1 == pz.1 then commutes px.2 pz.2 else !commutes px.2 pz.2)) with
    | some px => some s!"`{ty}`: logX[{px.1}] and the logZ basis do not pair — X̄ⱼ must ANTICOMMUTE with Z̄ⱼ and COMMUTE with every other Z̄ᵢ"
    | none => none

/-! ## §0b. Typed registers — `codes:` lists types, and every unit declares its own blocks.

A gadget cannot address a global logical block.  `codes:` names nothing — it is the file's
registry of types — and a unit declares the blocks it owns in its own signature, so its meaning
does not depend on a global its signature does not mention:

    codes:
      Surface [[9,1,3]]

    gadget seam(a, b, abase, cbase, Surface[2*n] P):
    program[q: 2*n, c: 48*n, anc: 5*n] (Surface[2*n] P):

A register formal is a patch base.  A gadget body is compiled once and called from several sites,
so `P[a][0]` cannot denote a fixed patch: the caller's argument supplies P's offset and the
gadget's addresses are relative to it.  That is structurally identical to `abase` for the ancilla
band, which is why the two sit side by side.  A register argument is passed by
name; the callee selects within it with ordinary index formals.

`q:` is redundant with the program's own register declaration and is kept as a cross-check — it
must equal `Σ count × k` over the program's registers. -/

/-- One entry of `codes:` — a type, with no name and no count. -/
structure CodeType where
  /-- The construction's name as written, e.g. `Surface`. -/
  tyName : String
  /-- Data qubits, as declared. -/
  n      : Nat
  /-- Logical qubits per block. -/
  k      : Nat
  /-- The distance exactly as written — `3`, or `?` where the code has none to state.  Kept as
  text so the `codes:` line round-trips; nothing computes with it. -/
  dStr   : String
  /-- The declared stabilizer group and logical basis (§0c), when the file writes one.
  `none` = not declared, which is legal and is not the same as an empty group: an empty `StabDecl`
  would claim a code with no stabilizers, and `stabOK` would refuse it. -/
  stab   : Option StabDecl := none
  /-- `some` ⇒ constructible: the registry builds it and `[[n,k,d]]` was checked against it.
  `none` ⇒ **declared only**.

  A merged block cannot be constructed — `ParserProgram`'s own header says so: its parameters need
  the merged stabilizer group, which this surface does not build.  So `mergedSurface [[18,1,3]]`
  and `bridged [[48,1,3]]` are declarations, and their `n` is checked where it can be: at the merge
  site, by `obMergedN`, against the operands' data qubits.  A declared-only type may not back a
  register — a register holds real patches — which is what keeps `madeUpCode` refused. -/
  code   : Option CSSCode

/-- `Surface [[9,1,3]]` — a `codes:` line.  No `name :` and no `count x`: a `codes:` line that
declared either would be the global block this grammar exists to remove. -/
def parseCodeType (l : String) : Except String CodeType :=
  let t := l.trimAscii.copy
  if (t.splitOn ":").length != 1 then
    .error s!"`codes:` entry `{t}` names a register — `codes:` lists TYPES only. Declare blocks in \
the unit that owns them, as `Surface[count] Name` in its signature."
  else
    match t.splitOn "[[" with
    | [nm, rest] =>
        match (rest.trimAscii.copy.dropEnd 2).copy.splitOn "," with
        | [nS, kS, dS] =>
            match nS.trimAscii.copy.toNat?, kS.trimAscii.copy.toNat? with
            | some n, some k =>
                let nm := nm.trimAscii.copy
                let d  := dS.trimAscii.copy
                match codeOfName nm ((d.toNat?).getD 0) with
                -- Constructible: `[[n,k,d]]` is a claim the registry is held to.
                | some c =>
                    -- **`derivedK` must not run for a `CodeRegistry` code.**  Measured:
                    --   `rank lp20.hx` alone is 222 s, so `derivedK lp20` is ~7.5 min and
                    --   `derivedK lp24` ~13 min — paid by every parse of every file naming the
                    --   code, on every build.  Even `c.n` is ~15 s there, because forcing the
                    --   structure builds the whole 4350-column matrix pair.  So a registry code
                    --   is checked against the registry's own `(n, k)`, where `k` is the length
                    --   of its logical basis.  Weaker, and said so in `Parser.parseCode`'s
                    --   docstring and in `CodeRegistry.nk?`: it is the range of logical indices
                    --   the file may address, not `n − rank Hx − rank Hz`.
                    -- Both arms check the same two claims.  Neither is a skip.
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
                -- Declared only.  Legal, and usable only as a merge binding; `resolveRegs`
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
  let t := s.trimAscii.copy
  let cs := t.toList
  -- The closer is found by depth, not by `splitOn "]"`.  A count may itself contain brackets —
  --   `Surface[tSynth[0]] P` is a register whose size is a table entry — and `splitOn "]"` yields
  --   Three pieces there, so the declaration was refused with a message about its shape.  A pin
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
      match parseIdx cnt.trimAscii.copy with
      | none => .error s!"bad block count `{cnt.trimAscii.copy}` in register declaration `{t}`"
      | some ce =>
          if nm.trimAscii.copy.isEmpty then
            .error s!"register declaration `{t}` has a type and a count but NO NAME"
          else if ty.trimAscii.copy.isEmpty then
            .error s!"register declaration `{t}` has a count and a name but NO TYPE"
          else .ok ⟨ty.trimAscii.copy, ce, nm.trimAscii.copy⟩

/-- Split a signature's comma-separated parameters into index formals and register declarations.

A parameter is a register declaration exactly when it contains a `[`; there is no keyword, and
none is needed — `abase` and `Surface[9] Q` are not confusable. -/
def parseParams (s : String) : Except String (List String × List RegDecl) :=
  (splitTop ',' s).filter (fun x => !x.isEmpty) |>.foldl
    (fun acc p =>
      match acc with
      | .error e => .error e
      | .ok (ixs, regs) =>
        if (p.splitOn "[").length == 1 then .ok (ixs ++ [p.trimAscii.copy], regs)
        else (parseRegDecl p).map (fun r => (ixs, regs ++ [r])))
    (.ok ([], []))

end FormalRV.QParamQEC.File
