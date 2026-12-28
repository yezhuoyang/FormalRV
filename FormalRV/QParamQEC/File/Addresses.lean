import FormalRV.QParamQEC.File.Declarations

/-!
# The parametric `.qec` reader: addresses, ranges, control flow and families

A symbolic address `family[E][E]` (`AddrE`) and a half-open symbolic range `tag[E,E)` (`RangeE`);
the derived control flow, Iverson brackets over `IdxExpr` (`ltI`, `iteProg`, `callProg`); the file
record (`Gadget`, `QecFile`); the lexical layer (`layout`); witness points that carry tables as
well as scalars (`WPoint`); a family whose count is an `IdxExpr` (`FamilyE`); addressing against a
unit's own registers (`RegBases`, `patchAt`, `targetE`); and the bases the registry supplies for
codes whose file does not write one (`registryMasks?`, `resolveRegs`).
-/

namespace FormalRV.QParamQEC.File

open FormalRV.QEC FormalRV.QEC.Parametric FormalRV.QEC.Kernel FormalRV.QParamQEC QecDecl
open FormalRV.PPM.Prog FormalRV.QParamQEC.Parser

/-! ## §1. A symbolic address — `family[E][E]`.

`Addr` (`FormalRV/QParamQEC/Layout.lean`) has `Nat` block and logical indices, so it cannot name
`P[i][0]` inside a loop.  `AddrE` is its symbolic image; `evalAddrE` grounds it at a parameter
point, which is where `addrOK` is checked. -/

/-- `family[E][E]` — a logical qubit, addressed symbolically. -/
structure AddrE where
  family  : String
  block   : IdxExpr
  logical : IdxExpr
  deriving Repr

/-- Ground a symbolic address at a parameter point. -/
def AddrE.at (env : String → Nat) (a : AddrE) : Addr :=
  ⟨a.family, a.block.eval env, a.logical.eval env⟩

/-- `P[i][0]` → `⟨"P", .var "i", .lit 0⟩`.  The logical index is always written, even at `k = 1`:
`lp39_surgery_cost_is_logical_index_dependent` proves it selects a different cost inside one
block. -/
def parseAddrE (s : String) : Option AddrE :=
  match s.trimAscii.copy.splitOn "[" with
  | [fam, b, l] => do
      let be ← parseIdx (b.dropEnd 1).copy
      let le ← parseIdx (l.dropEnd 1).copy
      return ⟨fam.trimAscii.copy, be, le⟩
  | _ => none

/-- `Z[P[i][0]]` → `(PKind.z, ⟨"P", .var "i", .lit 0⟩)`. -/
def parseFactorE (s : String) : Option (PKind × AddrE) :=
  let t := s.trimAscii.copy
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

/-- The mandated spelling of each register, and its legacy alias.

Owner: *"Ancilla qubits should always be called `ancilla[i]`, no other name allowed … the classical
bits that store syndrome must be named `syndrome[i]` … the classical bits storing other
measurements use a different register, by default `c[i]`."*

Nothing in the tree accepted either long spelling.  `parseRangeE` tests
  `startsWith (tag ++ "[")` against a tag its caller chose, and every caller passes `"c"` or
  `"anc"`, so `ancilla[0,5)` and `syndrome[0,48)` had no production anywhere — the compiler's own
  `.qec` was refused at its first `alloc`.  The aliases are listed here, once, rather than at the
  eleven call sites, so a future spelling cannot be taught to some of them and not the others. -/
def regAliases (tag : String) : List String :=
  -- `LogicalAncilla` is the QEC layer's spelling.  An ancilla at this layer is a
  --   Code block, never a physical qubit - `ancilla` unqualified means the physical
  --   register and lives only in the `.sysprog`.  Longest first: every one of these
  --   is a prefix of the next shorter one.
  if tag == "anc" then ["LogicalAncilla", "ancilla", "anc"]
  else if tag == "c" then ["syndrome", "c"]
  else [tag]

/-- Parse `tag[lo,hi)`, accepting the mandated spelling or its legacy alias.
A `tablemax` bound inside an `IdxExpr` contains commas, so the range is split at a top-level `,`
only.

Longest first.  `"ancilla["` also starts with `"anc"`, so a shortest-first list would strip three
  characters off the long spelling and hand `"illa[0,5)"` to the index parser. -/
def parseRangeE (tag : String) (s : String) : Option RangeE :=
  let t := s.trimAscii.copy
  if !t.endsWith ")" then none else
  match (regAliases tag).find? (fun a => t.startsWith (a ++ "[")) with
  | none => none
  | some a =>
    -- A `tablemax` bound contains commas: split at bracket depth zero only.
    match splitTop ',' ((t.drop (a.length + 1)).dropEnd 1).copy with
    | [lo', hi'] => do
        let lo ← parseIdx lo'
        let hi ← parseIdx hi'
        return ⟨lo, hi⟩
    | _ => none

/-- Width of a range at a parameter point. -/
def RangeE.widthAt (env : String → Nat) (r : RangeE) : Nat := r.hi.eval env - r.lo.eval env

/-! ## §3. The derived control flow — Iverson brackets over `IdxExpr`.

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

/-- **A call** — `k` one-trip loops binding the formals, under `k` more that snapshot the arguments
in the caller's scope first.

The snapshot half is not decoration.  Without it a caller whose loop variable shares a name with
an earlier formal silently reads the wrong value — no parse error, and a plausible number.  Because
`#`-names are unwritable, no argument can mention a snapshot binder and no formal's value can depend
on an earlier formal's, so capture is structurally impossible. -/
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
  /-- The registers this gadget declares (§0b).  Without this field a gadget's signature could
  not say which blocks it addresses, so the compiler emitted `gadget probe(abase):` over a body
  full of `Q[...]` — a unit reaching into a register it never declared, which is precisely what
  the typed-register grammar exists to refuse.  The emitter had nowhere to put them. -/
  regs    : List RegDecl := []

/-- A parsed `.qec` file.  Mirrors `QParamPPM.QppmFile` field for field where the two languages
agree, so a reader moving between the layers meets the same record. -/
structure QecFile where
  params : List String := []
  /-- The parameter points the arithmetic checks are run at.  `≥ 1` is a parse condition. -/
  points : List (List (String × Nat)) := []
  decl   : QecDecl := ⟨[]⟩
  qubits : IdxExpr := .lit 0
  cbits  : IdxExpr := .lit 0
  anc    : IdxExpr := .lit 0
  prog   : QECProg := .skip
  /-- The `resource { … }` line, as key/value pairs.  Symbolic: a parametric file writes
  `merges: n`, so the value is an `IdxExpr` and the check is an evaluation at the witness points,
  exactly as §9's arithmetic checks are. -/
  claims : List (String × IdxExpr) := []
  /-- The program's registers, with **symbolic** counts.  `decl.families` grounds every count
  at the first witness point (`BlockFamily.count : Nat`), so rendering from it turned
  `Surface[2*n] P` into `Surface[4] P` and the file then went out of range at its own second
  witness — a file refusing itself one round trip later. -/
  regs   : List RegDecl := []
  /-- The `codes:` type registry.  Includes declared-only types (`mergedSurface`, `bridged`),
  which back no register and so appear nowhere in `decl.families` — without this field a rendered
  file's `codes:` lost exactly the types its merges bind, and the re-read refused every merge. -/
  types  : List CodeType := []
  /-- The gadget table — the file's `gadget nm(formals):` blocks, in declaration order.

  Without this field a `QECProg.call` could not be given a meaning by anything holding a `QecFile`,
  and the printer would have nowhere to put a gadget block, so the emitter would have to
  inline. Order is load-bearing: `resolveEnv` resolves each body against its predecessors, which
  is what makes resolution terminate without a fuel. -/
  gadgets : List Gadget := []

instance : Inhabited QecFile := ⟨{}⟩

/-- Environment at one declared point. -/
def envOf (pt : List (String × Nat)) : String → Nat :=
  fun v => ((pt.find? (fun p => p.1 == v)).map Prod.snd).getD 0

/-! ## §5. Lexical layer — indentation blocks, shared with the `.qppm` reader's discipline. -/

/-- `(lineNo, indent, cleaned)` for every non-blank line.  Indent is the raw leading-space count,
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

`splitTop` and `wsTop` are in §0 — they are needed from §1 onwards, and there is only one of
each, which is the point of §0's note. -/

/-- Index of the `)` matching an already-consumed `(`, or `none`.

Depth-matched, not `splitOn ")"`.  `ppmrotQEC(pi/2^(e+1))` has two closers and the first is not
the one that ends the head — `.qppm`'s `ppmrot(` production records the same hazard. -/
def closeIdx : List Char → Nat → Nat → Option Nat
  | [], _, _ => none
  | c :: rest, d, i =>
      if c == '(' then closeIdx rest (d + 1) (i + 1)
      else if c == ')' then (if d == 0 then some i else closeIdx rest (d - 1) (i + 1))
      else closeIdx rest d (i + 1)

/-- The first `some` a list produces — the reader's one error-selection idiom, so every refusal is
the first one and the message never depends on evaluation order. -/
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

/-! ## §7. A witness point carries tables, not just scalars.

`envOf` (§4) answers `String → Nat` and nothing else, so every `IdxExpr.arr` — every `tSynth[e]` —
evaluates to `0` under it, silently.  A point that could not supply a table would make every check
touching one vacuous while still reporting a number, which is the exact shape of the defect the
`.qppm` layer's error budget had.  So a point is scalars and tables, and C10 refuses a file that
mentions a table no point supplies. -/

/-- One declared parameter point. -/
structure WPoint where
  vars   : List (String × Nat) := []
  tables : List (String × List Nat) := []
  deriving Repr

instance : Inhabited WPoint := ⟨{}⟩

def WPoint.env (p : WPoint) : String → Nat := envOf p.vars

/-- An entry past the end of a supplied table reads `0`, exactly as `IdxExpr.eval` documents for
an unbound one.  That is a silent default inside a declared table, and it is why a table is written
out in full at the point rather than being given a length. -/
def WPoint.aenv (p : WPoint) : FormalRV.Symbolic.ArrEnv :=
  p.tables.map (fun t => (t.1, fun i => t.2.getD i 0))

/-- A point, as a refusal message names it.  The parameterless point is named rather than printed
empty: a refusal reading ``[at witness ``]`` looks like a bug in the message, and a reader chasing
that is a reader not reading the refusal. -/
def WPoint.pretty (p : WPoint) : String :=
  if p.vars.isEmpty && p.tables.isEmpty then "the parameterless point" else
  String.intercalate ", "
    (p.vars.map (fun b => b.1 ++ "=" ++ toString b.2)
      ++ p.tables.map (fun t => t.1 ++ "=[" ++ String.intercalate "," (t.2.map toString) ++ "]"))

/-! ## §8. A family whose count is an `IdxExpr`.

`BlockFamily.count` (`Layout.lean:58`) is a `Nat`, so `Q : 3*n x rotatedSurface[[9,1,3]]` has no
path through `Parser.parseFamily`.  `FamilyE` is its symbolic image and `FamilyE.at` grounds it —
the same `AddrE`/`Addr` split §1 makes for addresses, for the same reason. -/

structure FamilyE where
  name  : String
  /-- The `codes:` type this register was declared with, by name.

  **It is not derivable from `code`.**  Two `codes:` entries may build the same `CSSCode` and
  differ only in their declared logical basis — `logX[0] X[0]X[1]` versus its stabilizer multiple
  `X[2]X[3]` — and that difference is exactly what C11 reads.  So the identity a call site must
  match is the type name, which `codes:` keeps unique (`readTop` refuses a repeated one).

  No default, deliberately: a defaulted `""` would let a future construction site manufacture a
  register whose type matches nothing, and the compatibility check would then refuse it for the
  wrong reason.  There are exactly two construction sites and both must state it. -/
  ty    : String
  count : IdxExpr
  code  : CSSCode
  k     : Nat
  /-- §0c's declared logical basis, carried through as support masks.  `resolveRegs` refuses a
  register-backing type that has neither a written block nor a §0d registry basis, so for a register
  family this is `some` by construction — and it is the only place from which the physical support
  of `P[b][j]` is visible to an obligation.  `BlockFamily`/`QecDecl` (`Layout.lean`) deliberately
  do not gain a field: they are the resource layer's, which has no business with a logical basis.

  The whole `StabDecl` is the declared, `stabOK`-checked object and hangs off `CodeType`; what a
  register needs is only the masks, and carrying only those is what lets a §0d registry basis
  (stored as bitsets) reach here without a 16.7 s decode.  `BasisMasks`'s docstring has the
  measurements. -/
  masks : Option BasisMasks := none

def FamilyE.at (env : String → Nat) (aenv : FormalRV.Symbolic.ArrEnv) (f : FamilyE) : BlockFamily :=
  ⟨f.name, f.count.eval env aenv, f.code, f.k⟩

/-- The `codes:` declaration, grounded at one point.  Every address check runs against this, so a
block bound that reads a parameter is checked at the parameter's declared value and nowhere else. -/
def declAt (fs : List FamilyE) (env : String → Nat) (aenv : FormalRV.Symbolic.ArrEnv) : QecDecl :=
  ⟨fs.map (FamilyE.at env aenv)⟩

/-- `.add`, with literal folding — so a patch offset over literal counts stays a `.lit`.

Not an optimisation.  `Render.addrOf` (`FormalRV/QParamQEC/Render.lean`) reads a patch expression
back only in the shapes `.lit n`, `.add (.lit off) b` and `.add b (.lit off)`; an unfolded
`.add (.add (.lit 0) (.lit 2)) b` prints `?patch(…)`, which no reader accepts. -/
def addE : IdxExpr → IdxExpr → IdxExpr
  | .lit 0, b => b
  | a, .lit 0 => a
  | .lit m, .lit n => .lit (m + n)
  | a, b => .add a b

/-- Patches contributed by all families declared before `nm`, symbolically.
`Statements.famPatchOffset` sums `f.count : Nat` and cannot be reused once the count is an
`IdxExpr`. -/
def famPatchOffsetE (fs : List FamilyE) (nm : String) : IdxExpr :=
  go fs (.lit 0)
where
  go : List FamilyE → IdxExpr → IdxExpr
    | [], acc => acc
    | f :: rest, acc => if f.name == nm then acc else go rest (addE acc f.count)

/-- The flat patch index of a symbolic address.  Always an `.add`, even at offset `0`: that is the
shape `Render.addrOf`'s `offAt` arm matches, and folding the `.lit 0` away costs the family name in
any file declaring more than one family. -/
def patchE (fs : List FamilyE) (a : AddrE) : IdxExpr :=
  .add (famPatchOffsetE fs a.family) a.block

/-! ### Addressing against a unit's own registers (§0b)

A unit — the program, or one gadget — addresses only the registers its own signature declares.
The flat patch index of `P[b][l]` is `base(P) + b`, where `base` is:

* for the program, the prefix sum over its register declarations — the program is the root, so its
  registers are the file's patches;
* for a gadget, the symbolic formal `Pbase`, supplied by the caller.  A gadget body is compiled
  once and called from several sites, so its addresses cannot be a fixed prefix sum. -/

/-! ### §0d.  A known basis the file does not have to write.

`resolveRegs` requires a register-backing type to state its logical basis, because C11 reads the
physical support of `P[b][j]` off it.  For the four Cain–Xu lifted-product codes that rule cannot be
obeyed: `lp20`'s basis is ~11 MB of `.qec` text (1224 logicals, logX mean weight 411, logZ 711) and
`stabOK` on a block that size is ~20 h.  `FormalRV/QParamQEC/CodeRegistry.lean` is the second
registry tier — where the file stays silent, Lean may supply the basis — and its header states,
clause by clause, exactly what that trusts and what it does not.

**The relaxation is `no block ⇒ ask the registry`, never `known name ⇒ skip the checks`.**  The
difference is the whole safety argument.  A written block still goes through `stabOK` and
`declMatchesCode` at `readTop` (:2420-2431), which is keyed on `t.stab.isSome` — i.e. on a written
block — and is deliberately left alone.  Implementing this as "recognise the name, stop checking"
would let a file write a wrong group under `LP20` and have it ignored. -/

/-- A §0d registry basis for a `codes:` type name, as support masks.

No decode: the `BasisImport` bitsets are the masks, so this is a `zipIdx` — measured at 5 ms for
`lp20`'s 1224 logicals, against 16.7 s to decode the same basis into `PauliW`.  `zipIdx` pairs
`(mask, position)`, and the position is the logical index, which is why this reverses the pair. -/
def registryMasks? (ty : String) : Option BasisMasks :=
  (CodeRegistry.bits? ty).map (fun p =>
    ⟨p.1.zipIdx.map (fun q => (q.2, q.1)), p.2.zipIdx.map (fun q => (q.2, q.1))⟩)

/-- Resolve a unit's register declarations against the file's `codes:` type registry.

A type the registry does not list is refused — that is what makes `codes:` load-bearing rather
than documentation.  A duplicate register name is refused too: `QecDecl.find?` takes the first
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
              -- **The enforcement.**  A type that backs a register must have a logical basis.
              --   Being constructible is not enough: the registry knows what `Surface` means, the
              --   Reader of the artifact does not, and an artifact whose codes are only nameable
              --   inside Lean is not first class (owner ruling 1a).
              --
              --   §0d weakens the second half of that, honestly.  For `LP16`/`LP20`/`LP24`/
              --   `LPProc` the basis may come from `CodeRegistry` instead of from the text, so
              --   `LP20 [[4350,1224,?]]` is a name whose meaning lives in Lean.  The intent that
              --   survives intact is the first: nothing about a register's code may be unknown.
              --   The intent that is genuinely traded away is readable-without-Lean, and only for
              --   the basis — note the two halves separate cleanly, because the group of these
              --   codes is recoverable from ~120 characters (the 21-monomial seed
              --   `liftedProduct 75 A_lp20 3 7`) and only the basis is irreducibly large.  A
              --   future lane can restore it for the group at no cost by letting `codes:` carry
              --   the seed instead of a bare name.  Recommended; not done here.
              --
              --   The boundary is deliberate and narrow.  Only register-backing types are held
              --   to this.  A merge result (`mergedSurface`, `bridged`) is named by a `merge` and
              --   never declared as a register, and nothing in this repository constructs its
              --   group — writing one down would be invention, not documentation.  So merge
              --   results stay exempt.
              --
              --   §0d.  Three-way, and the order is the rule: **declared wins.**  A written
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
              -- The basis rides through, and it is what `obBatchDisjoint` reads the physical
              --   support of `P[b][j]` out of.  `targetSupport`'s `none` arm is an `.error`, so
              --   this is the fail-closed direction: no basis ⇒ the obligation fires.
              | some c => .ok (fs ++ [⟨r.name, t.tyName, r.count, c, t.k, some bm⟩]))
    (.ok [])

/-- Register name → its patch base, for one unit. -/
abbrev RegBases := List (String × IdxExpr)

/-- The synthesised index formal carrying a register's base into a gadget.
A plain readable name, like `abase` — it is part of the gadget's compiled signature. -/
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

/-- **The enforcement.**  A unit may name only the registers it declares.

This is the owner's rule made mechanical: before typed registers, a gadget body wrote `P[a][0]`
naming a block declared globally in `codes:`, so it could not be handed a different one and was not
parametric in its qubits at all.  `patchAt` would default an unknown register to base `0` — a
plausible patch index, silently wrong — so the refusal has to happen here, before an address is
ever built. -/
def unknownReg (bs : RegBases) (what : String) (fac : List (PKind × AddrE)) : Option String :=
  (fac.find? (fun ka => !(bs.any (fun p => p.1 == ka.2.family)))).map (fun ka =>
    s!"{what} names register `{ka.2.family}`, which this unit does not declare — a gadget may \
address only the registers in its own signature, and the program only its own")

/-- One factor, addressed against the unit's registers. -/
def factorAt (bs : RegBases) (ka : PKind × AddrE) : LFactor :=
  ⟨patchAt bs ka.2, ka.2.logical, ka.1⟩

def targetAt (bs : RegBases) (fac : List (PKind × AddrE)) : LTarget := fac.map (factorAt bs)

/-- **One factor, with its own axis.**

`commonAxisE` (§1) is not used here, and its docstring is wrong.  `LFactor` carries `kind` per
factor (`LFactor` in `FormalRV/QEC/Kernel/Syntax.lean`) precisely because Cain–Xu's instruction set
is mixed — every PPM there is `Z̄_i P̄` with `P̄` an arbitrary logical Pauli on another block
(main.tex:444) — and `Lower.lean:22-24` measures 873 of 5,485 measurements vanishing from the corpus
because `commonAxis` refuses them, *leaving no line at all*.  A single-axis gate here would rebuild
exactly that hole.  `merge Z[A[i][0]] X[B[0][2]]` is legal. -/
def factorE (fs : List FamilyE) (ka : PKind × AddrE) : LFactor :=
  ⟨patchE fs ka.2, ka.2.logical, ka.1⟩

def targetE (fs : List FamilyE) (fac : List (PKind × AddrE)) : LTarget := fac.map (factorE fs)

end FormalRV.QParamQEC.File
