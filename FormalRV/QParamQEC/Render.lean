/-
  FormalRV.QParamQEC.Render
  ─────────────────────────
  **THE `.qec` PRINTER — a `QecFile` back out as source text.  THIS MODULE'S OUTPUT IS THE ARTIFACT.**

  `File.lean` reads a `.qec` into a `QecFile` whose program is a real `QECProg`: loops stay loops,
  and `if`/`call` are DERIVED — a `forRange` over a 0/1 Iverson bound, and nested one-trip
  `forRange`s binding a gadget's formals.  Nothing wrote that shape back out.  The `.qppm` layer
  measured what a missing printer costs (`QParamPPM/Render.lean:12-15`): with no way OUT, the
  emitters went through `QParamPPMAST.eventsIn` — the INLINER — and `20_Grover`'s seven gadgets and
  eleven loops became ZERO of each in the emitted `.ppm`, `.qec` and `.sysprog`.

  ## ★★ THE DESUGARED BINDER IS PRINTED BACK AS ITS SOURCE FORM

  A `#`-prefixed binder is UNWRITABLE by construction — `clean` strips `#` to end of line — so it
  can only have come from `iteProg`/`callProg`.  Printing those loops literally would be honest and
  unreadable: `seam(2*i, 2*i+1, 5*i, 48*i)` is EIGHT nested one-trip loops.  So

  * `#g<ln>` → `if <guard>:`, the guard read back out of its Iverson bracket, and the paired
    `#e<ln>` sibling → `else:`;
  * `#a<ln>$k` → one `call(p = e, …):` block over the gadget body.

  ⚠ **WHERE THE SOURCE FORM CANNOT BE RECOVERED THE LOOP IS PRINTED HONESTLY**, `#` binder and all —
  which makes the line one the reader REFUSES.  That is the `.qppm` printer's own rule for `GateS.I`
  (*"prints a no-op the reader rejects loudly"*).  A printer that guesses is worse than one that
  refuses, because a guess PARSES.

  ## ⚠⚠ THIS IS AN INVERSE OF THE IR, NOT OF THE SOURCE TEXT — five fields are gone before it runs

  Not cosmetic, and not repairable here.  These surface fields are dropped by the reader and exist
  nowhere in `QECProg`:

  | source | the node | what is not carried |
  |---|---|---|
  | `extract T0[0][0] rounds=3 -> c[0,48)` | `.extract (rounds : IdxExpr)` | the address AND the syndrome range |
  | `decode rounds=3 c[0,48)` | `.decode (rounds)` | the syndrome range |
  | `mergedSurface[[18,1,3]] T0 = merge … with anc[0,5)` | `.mergeOp (tgt : LTarget)` | the merged block's name, its `[[n,k,d]]`, the ancilla range |
  | `magic \|T> x1 -> anc[0,1)` | `.magic (kind) (count)` | the DESTINATION — the node takes a count and no site |
  | `g(e₁,…,e_k)` | nested one-trip `forRange`s | the gadget's NAME (`callProg` INLINES the body) |

  So `extract rounds=3` and `decode rounds=3` are what can be written, and they are shorter than the
  grammar's productions.  **Nothing is invented to fill the gap.**  Emitting `extract T0[0][0]
  rounds=3 -> c[0,48)` from a term holding only `3` would manufacture an address, a block name and a
  bit range — the plausible-number defect class, inside an artifact a human is meant to audit.
  Closing those gaps is a change to `QECStmt`, not to this file.

  ## The two scoped forms ARE recovered, because they are what the surface has

  A scoped `alloc anc[lo,hi):` emits `.alloc` … body … `.free`, and a scoped merge emits `.mergeOp`
  … body … `.split`, so balance is structural and `split` needs no production at all.  A flat
  `split` line would therefore be text the surface cannot read.  §4 pairs each opener with its
  closer ON A FLAT ITEM STREAM — where matching is an ordinary `List` walk, with none of the
  same-level lookahead a walk over the tree cannot do — and **only a matched pair prints as a
  block**.  An UNMATCHED `.alloc` prints flat, colon-less: opening a block that never closes would
  put a `free` into the re-read program that the term does not contain.

  ## Round-trip discipline, inherited

  `QParamSys/RoundTrip.lean` holds `IdxExpr.fmt` and `parseIdx` to being exact inverses, including
  the cases that need parentheses (`a - (b + 1)`, `(a^b)^c`).  **Every index here goes through
  `IdxExpr.pretty`** for that reason, and no expression is assembled by hand.

  Definitions only (house rule: spec ⟂ proof).  Round-trip and refusal pins belong in a `Pins`
  module beside this one, exactly as `FilePins.lean` sits beside `File.lean`.

  ## ⚠⚠ THIS IS A ROUND-TRIP CHECK, NOT A WAY TO CREATE A `.qec`

  **Owner, 2026-08-24:** *"Defining program in Lean and rendered in .qec file is the wrong way to
  go. Instead, you should directly write .qec file, and only parse it by Lean. .qec file is the
  first class citizen."*

  A `.qec` produced by printing a Lean term is a REPORT ABOUT that term: the term is then the
  truth, the file is derived, and every property proved holds of the term rather than of the
  artifact anyone reads.  That inverts the arrow the whole repo runs on — `qec_def` exists so a
  Lean constant IS the parse of a file, and rendering makes the file the parse of a constant.

  ⇒ **The only legitimate use of this module is `parse ∘ render = id` on an ALREADY-PARSED file** —
  a check that the reader and the printer agree, which is what catches a reader that silently drops
  a production.  ⚠ Note that `parse ∘ render` is NOT the identity at PPM today, so this check is
  worth running rather than assuming.

  ⚠ NOTHING in `FormalRV/Examples/QECLanguage/` or `FormalRV/QEC/Exercises/` may be generated by calling
  `renderFile`.  Those files are written directly and bound by `qec_def`.
-/
import FormalRV.QParamQEC.File

namespace FormalRV.QParamQEC.Render

open FormalRV.QEC FormalRV.QEC.Parametric FormalRV.QEC.Kernel FormalRV.QParamQEC
open FormalRV.QParamQEC.File
open FormalRV.PPM.Prog

/-! ## §1. Leaves that are pure text. -/

/-- Indentation is RAW spaces, two per level — the unit `layout`'s `indentOf` counts, so an odd
indent could not survive a round trip through a halving. -/
def pad (n : Nat) : String := String.ofList (List.replicate n ' ')

def kindLetter : PKind → String
  | .x => "X" | .y => "Y" | .z => "Z"

def speciesOf : MagicKind → String
  | .tState => "|T>" | .cczState => "|CCZ>"

/-- ⚠ A COMPOUND FIELD IS PARENTHESISED.  `.qppm`'s `expOf` records the reason: `pi/2^0+1` reads as
`(pi/2^0)+1`, a different number, and it round-tripped only because the field ran to end of line.
`magic |T> x2*n` has the same hazard the moment anything may follow the count. -/
def atomOf (e : IdxExpr) : String :=
  match e with
  | .lit _ => e.pretty
  | .var _ => e.pretty
  | _      => "(" ++ e.pretty ++ ")"

/-! ## §2. Addresses — `family[block][logical]`, recovered from the FLAT patch index.

`LFactor` carries `patch`, which `flatPatch` built as `famPatchOffset + block`.  The family NAME is
therefore not in the factor and has to come from the `codes:` declaration, which is why every
address printer here takes the `QecDecl`.

⚠ THE LOGICAL INDEX IS ALWAYS WRITTEN, even at `k = 1`:
`ResourceModelPins.lp39_surgery_cost_is_logical_index_dependent` proves it selects a different cost
inside ONE block. -/

/-- `(name, patch offset, patch count)` per declared family, in declaration order. -/
def patchBands (D : QecDecl) : List (String × Nat × Nat) :=
  (D.families.foldl
      (fun (acc : List (String × Nat × Nat) × Nat) f =>
        (acc.1 ++ [(f.name, acc.2, f.count)], acc.2 + f.count))
      ([], 0)).1

/-- Which family owns a GROUND patch index, and the block inside it. -/
def familyOfPatch (D : QecDecl) (n : Nat) : Option (String × Nat) :=
  ((patchBands D).find? (fun b => decide (b.2.1 ≤ n) && decide (n < b.2.1 + b.2.2))).map
    (fun b => (b.1, n - b.2.1))

/-- **`family[block][logical]`.**

⚠ A SYMBOLIC PATCH IS REFUSED RATHER THAN GUESSED.  A patch expression carrying no literal family
offset could land in ANY family once its loop variable is instantiated; the single exception is a
file declaring ONE family, where the offset is `0` by construction.  Everything else prints
`?patch(e)`, which no reader accepts — a wrong address that parses is precisely what must not be
produced. -/
def addrOf (D : QecDecl) (patch logical : IdxExpr) : String :=
  let sfx := "[" ++ logical.pretty ++ "]"
  let bad := "?patch(" ++ patch.pretty ++ ")" ++ sfx
  -- ⚠⚠ THE FAMILY-OFFSET READING MUST FALL THROUGH, NOT COMMIT.  `j + 1` is `.add (.var j)
  --   (.lit 1)`, which matched the offset arm, looked for a family BASED at 1, found none, and
  --   printed the poison marker — so `20_Grover` emitted `Z[?patch(j + 1)[0]]` for an ordinary
  --   loop-indexed patch.  A `+ k` is only a family offset if `k` really is a declared family's
  --   base; otherwise it is arithmetic, and the one-family rule applies.
  let offAt? (off : Nat) (b : IdxExpr) : Option String :=
    ((patchBands D).find? (fun x => x.2.1 == off)).map
      (fun x => x.1 ++ "[" ++ b.pretty ++ "]" ++ sfx)
  -- The single exception the header describes: ONE declared family, so the offset is 0 by
  -- construction and any expression addresses it.
  let solo (e : IdxExpr) : String :=
    match D.families with
    | [f] => f.name ++ "[" ++ e.pretty ++ "]" ++ sfx
    | _   => bad
  match patch with
  | .lit n =>
      match familyOfPatch D n with
      | some (fam, b) => fam ++ "[" ++ toString b ++ "]" ++ sfx
      | none => bad
  | .add (.lit off) b => (offAt? off b).getD (solo patch)
  | .add b (.lit off) => (offAt? off b).getD (solo patch)
  | e => solo e

def factorOf (D : QecDecl) (f : LFactor) : String :=
  kindLetter f.kind ++ "[" ++ addrOf D f.patch f.logical ++ "]"

/-- A logical Pauli product, one factor per space — the `factors` production. -/
def targetOf (D : QecDecl) (t : LTarget) : String :=
  String.intercalate " " (t.map (factorOf D))

/-- An outcome slot, as `condMerge`'s `sel` names it. -/
def cslotOf (e : IdxExpr) : String := "c[" ++ e.pretty ++ "]"

/-! ## §3. Regions.

⚠ `.qec` PLACES NOTHING IN 2-D.  Row 1 is the ancilla band and row 2 the routing band — a declared
naming convention, not a floorplan.  An `alloc` whose region is not a row-1 rectangle has no
`anc[lo,hi)` spelling at all, so it prints a form the reader refuses rather than being silently
re-banded into one. -/

/-- `lo,hi` from a base and a WIDTH.

★ `hi` comes back EXACTLY when the width is the difference the scoped `alloc` built it from
(`.rect (.lit 1) lo (hi - lo)`).  Otherwise the upper bound is written `lo + w`, which denotes the
same number at every parameter point but is a DIFFERENT `IdxExpr` — `.sub` is monus, so `IdxExpr` is
not a ring and no normaliser may be used to make the two terms one. -/
def halfOpen (lo w : IdxExpr) : String :=
  let hi : IdxExpr :=
    match w with
    | .sub h l => if l == lo then h else .add lo w
    | _ => .add lo w
  lo.pretty ++ "," ++ hi.pretty

def cellsOf (cs : List CellE) : String :=
  "?cells{" ++ String.intercalate ", "
    (cs.map (fun c => "(" ++ c.1.pretty ++ "," ++ c.2.pretty ++ ")")) ++ "}"

/-- The ancilla band, as `alloc` names it. -/
def ancRegionOf : RegionE → String
  | .rect (.lit 1) lo w => "anc[" ++ halfOpen lo w ++ ")"
  | .rect r c0 w => "?band[" ++ r.pretty ++ "," ++ c0.pretty ++ "," ++ w.pretty ++ ")"
  | .cells cs => cellsOf cs

/-- The routing band, as `request` names it — the ROW is written here, because a corridor's row is
what distinguishes it from the ancilla band. -/
def routeRegionOf : RegionE → String
  | .rect r c0 w => "route[" ++ r.pretty ++ "," ++ c0.pretty ++ "," ++ w.pretty ++ ")"
  | .cells cs => cellsOf cs

/-! ## §4. ★ THE ITEM STREAM — how a block gets its indentation.

A scoped form's closer (`free` for an `alloc`, `split` for a merge) is a SIBLING an arbitrary
distance later in the `seq` spine, never a subterm, so a walk over the TREE cannot see it without
either a flattening pass or a fabricated closer.  So §7's walk — which is structural — emits a FLAT
stream of open/leaf/close items, and this section matches openers to closers on that list, where
matching is an ordinary `List` walk. -/

/-- What an opener opens.  `blk` is a loop, an `if` arm or a call — emitted in PAIRS by §7 and
therefore always matched.  `alc` and `mrg` come from separate statements and may not be. -/
inductive Scope where
  | blk | alc | mrg
  deriving DecidableEq, Repr

/-- One printed line, before its indentation is known. -/
inductive Item where
  /-- An ordinary statement line. -/
  | leaf (s : String)
  /-- Opens a block IF its closer is found; printed WITHOUT the `:` when it is not. -/
  | opens (k : Scope) (s : String)
  /-- A closer.  Prints nothing when matched, and `flat` when orphaned — `""` for a `blk`, which
  cannot be orphaned. -/
  | closes (k : Scope) (flat : String)

/-- Items to drop to get past a `blk` group's closer.  `blk` openers and closers are emitted in
pairs, so this counter cannot be fooled by an unbalanced `alc`/`mrg`. -/
def skipBlk : Nat → List Item → Option Nat
  | _, [] => none
  | d, .leaf _ :: rest => (skipBlk d rest).map (· + 1)
  | d, .opens k _ :: rest =>
      if k == Scope.blk then (skipBlk (d + 1) rest).map (· + 1) else (skipBlk d rest).map (· + 1)
  | d, .closes k _ :: rest =>
      if k == Scope.blk then (if d == 0 then some 1 else (skipBlk (d - 1) rest).map (· + 1))
      else (skipBlk d rest).map (· + 1)

/-- Index of the closer matching an opener of kind `k`.

⚠ A NESTED `blk` GROUP IS SKIPPED WHOLE, not counted.  Counting it would let an `alloc` outside a
loop pair with a `free` INSIDE it, and the block would then be printed straddling the loop header —
a nesting the term does not have.  `none` — no matching closer at this level — is what makes the
opener print flat. -/
def findClose (k : Scope) : Nat → List Item → Option Nat
  | _, [] => none
  | d, .leaf _ :: rest => (findClose k d rest).map (· + 1)
  | d, .opens k' _ :: rest =>
      if k' == Scope.blk then
        match skipBlk 0 rest with
        | some j => (findClose k d (rest.drop j)).map (fun i => i + 1 + j)
        | none => none
      else if k' == k then (findClose k (d + 1) rest).map (· + 1)
      else (findClose k d rest).map (· + 1)
  | d, .closes k' _ :: rest =>
      -- ⚠⚠ **THE OWN-CLOSER TEST MUST COME FIRST, AND IT DID NOT.**  When `k` is itself `blk`, a
      -- `.closes blk` IS this opener's closer — but the "enclosing block ended first" arm below
      -- matched on `k' == blk` before `k' == k` could, so EVERY `blk` opener answered `none`,
      -- printed flat and WITHOUT its `:`, and its body was emitted at the CALLER's indent.  Every
      -- `for` and every `if` in every emitted `.qec` was a header with no block under it, and the
      -- file read as a flat statement list that merely mentioned loops.
      --
      -- ⚠⚠⚠ **AND NO SIZE CHECK COULD HAVE SEEN IT.**  `10_DJ.qec` is 123 lines before this fix
      -- and 123 lines after; the whole diff is six colons and the leading spaces (2738 → 3024
      -- bytes).  A defect that moves every statement out of the loop that should run it, while
      -- leaving the line count EXACTLY equal, is invisible to every gate that counts lines, nodes
      -- or bytes.  The only thing that catches it is reading the text — or parsing it back.
      if k' == k then (if d == 0 then some 0 else (findClose k (d - 1) rest).map (· + 1))
      -- The ENCLOSING block ended first: this opener has no closer of its own.
      else if k' == Scope.blk then none
      else (findClose k d rest).map (· + 1)
  termination_by _d l => l.length
  decreasing_by
    all_goals (simp [List.length_cons, List.length_drop]; try omega)

/-- **THE INDENTER.**  Two spaces per open block.

⚠⚠ **THIS USED TO BE QUADRATIC, AND IT COST EIGHT MINUTES A RUN.**  Every opener called
`findClose`, which RESCANS the rest of the item list — O(n²) in the file's length, and `modmult` is
27,000 lines.  The search existed because `alloc`'s `free` and a merge's `split` were SIBLINGS an
arbitrary distance down the spine, so an opener could not know whether its closer was ever coming.

★ The owner's flattening removed that: `alloc`, `free`, `merge` and `split` are LEAF statements now,
so the only openers left are `blk` — loops, `if` arms and call blocks — and `blockOf` emits those in
MATCHED PAIRS by construction.  A depth counter is therefore exact, and the walk is O(n).

⚠ `alc`/`mrg` openers can no longer be produced by `stmtItems`.  They are printed FLAT rather than
dropped, so a future arm that revived one would show up in the text instead of vanishing. -/
def emit (ind : Nat) : List Item → List String
  | [] => []
  | .leaf s :: rest => (pad ind ++ s) :: emit ind rest
  | .opens k s :: rest =>
      if k == Scope.blk then (pad ind ++ s ++ ":") :: emit (ind + 2) rest
      else (pad ind ++ s) :: emit ind rest
  | .closes k flat :: rest =>
      if k == Scope.blk then emit (ind - 2) rest
      else if flat.isEmpty then emit ind rest
      else (pad ind ++ flat) :: emit ind rest

/-! ## §5. Statements. -/

def condLine (D : QecDecl) (sel : List IdxExpr) (tT tE : LTarget) : String :=
  "when parity[" ++ String.intercalate ", " (sel.map cslotOf) ++ "] merge "
    ++ targetOf D tT ++ " : " ++ targetOf D tE

/-- `c[lo,hi)` / `anc[lo,hi)` — a §1b band, as the surface writes it. -/
def bandOf (tag : String) (b : Band) : String :=
  tag ++ "[" ++ b.lo.pretty ++ "," ++ b.hi.pretty ++ ")"

/-- `T0[0][0]` — a §1b symbolic address. -/
def saddrOf (a : SAddr) : String :=
  a.family ++ "[" ++ a.block.pretty ++ "][" ++ a.logical.pretty ++ "]"

/-- One `QECStmt`, as items.

⚠ TOTAL, WITH NO FALLBACK CASE — deliberately, and it is the `.qppm` printer's rule: a new
constructor must be a COMPILE ERROR at the one place that has to decide how it reads, never a
silently dropped line. -/
def stmtItems (D : QecDecl) : QECStmt → List Item
  -- ★★ AN `alloc` IS A FLAT STATEMENT.  Owner, 2026-08-24: *"I don't think we need indentation and
  --    `:` when we allocate ancilla qubits."*  It was a scoped block whose closer `free` was
  --    EMITTED rather than written, which bought balance-by-construction — but at the cost of a
  --    block whose body is everything that follows, indenting the whole program under its own
  --    ancilla.  The band `anc[lo,hi)` already SAYS what is allocated and for how long; the nesting
  --    added no information.
  | .alloc r => [.leaf ("alloc " ++ ancRegionOf r)]
  -- ⚠ `free` IS NOT PART OF THIS LANGUAGE (owner: *"`free` looks unnecessary, please remove it"*).
  --   With `alloc` flat there is no block for it to close, and the `anc:` header already states the
  --   total.  The KERNEL constructor stays — the reference monitor still models retirement — so a
  --   term carrying one prints a marker the reader refuses rather than vanishing silently.
  | .free => [.leaf "?free-not-expressible"]
  -- ⚠ ROUTING IS NOT IN THIS LANGUAGE (owner).  These constructors remain in the KERNEL — the
  --   reference monitor still models grants — but a `.qec` file may not contain them, so they
  --   print as a marker the reader refuses rather than as text that looks legal.
  | .request _ => [.leaf "?routing-not-expressible"]
  | .release => [.leaf "?routing-not-expressible"]
  -- ★★ THE FRAME'S SURFACE FORM.  `frame Z[Q[0][0]] X[Q[1][0]]`, and the guarded form
  --    `frame on parity[c] ...` — the image of `.qppm`'s `frame P` and `when c: frame P`.
  -- ⚠ WRITABLE, NOT A MARKER.  The other two `?...-not-expressible` arms above are constructors
  --    the kernel models and the FILE may not contain.  A frame is the opposite: the file must
  --    contain it, because without it the `.sysprog`'s frame lines are not derivable from their
  --    own source — measured at 2978 -> 0 -> 2291 across the three layers.
  -- ★★ THE ROTATION'S SURFACE FORM.  It declares its ANGLE, its magic count, the ROUNDS the code
  --    costs it, and the two bands it reserves — everything the PPM layer wrote plus the one
  --    number only this layer knows.
  | .ppmRot neg ax e m a b r =>
      [.leaf ("ppmrot(" ++ (if neg then "-" else "") ++ "pi/2^" ++ e.pretty ++ ") "
              ++ targetOf D ax ++ " with " ++ m.pretty ++ " magic states rounds=" ++ r.pretty
              ++ " anc[" ++ a.lo.pretty ++ "," ++ a.hi.pretty ++ ") c["
              ++ b.lo.pretty ++ "," ++ b.hi.pretty ++ ")")]
  | .frameUpd t => [.leaf ("frame " ++ targetOf D t)]
  | .condFrame sel t =>
      [.leaf ("frame on parity[" ++ String.intercalate ", " (sel.map IdxExpr.pretty) ++ "] "
              ++ targetOf D t)]
  -- ★★ §1b.  With the binding STATED the surface form is writable; without it the short form is
  --   printed and the reader refuses it, which is the honest outcome for a term that never said.
  -- ★★ A MERGE IS A FLAT STATEMENT TOO (owner).  It was a block whose closer `split` was emitted
  --    rather than written; the seam's extent is already stated by the `split` line that names the
  --    block, so the nesting added nothing and indented the whole body under it.
  | .mergeOp t (some b) =>
      [.leaf (b.ty ++ " " ++ b.name ++ " = merge " ++ targetOf D t
                ++ " with " ++ bandOf "anc" b.anc)]
  | .mergeOp t none => [.leaf ("merge " ++ targetOf D t)]
  | .condMerge sel tT tE => [.opens .mrg (condLine D sel tT tE)]
  -- ★★ A BATCH IS A FLAT STATEMENT, exactly as `merge` is — and printing it as `.opens` was a
  --   defect with a blast radius: a block-opener INDENTS everything after it, so a term containing
  --   a batch rendered the whole remainder of the program under a line neither reader accepts.
  -- ⚠⚠ AND IT IS STILL NOT ROUND-TRIPPABLE, deliberately marked rather than papered over.
  --   `QECStmt.mergeBatch` carries NO `MergedBlk` — no type, no name, no `with anc[lo,hi)` — so
  --   those three are simply absent from the term and inventing them would put a DIFFERENT file on
  --   disk.  This is the same situation as `mergeOp t none` two lines up, and it is handled the
  --   same way: print the short form, which the reader REFUSES, rather than text that looks legal.
  --   The fix is `mergeBatch (tgts) (blk : Option MergedBlk := none)`, an arity change across 24
  --   match sites in 16 files; it is recorded here, not started here.
  | .mergeBatch ts => [.leaf ("mergeBatch " ++ String.intercalate " & " (ts.map (targetOf D)))]
  -- ★★ SYMMETRIC TO THE MERGE (owner).  `Z[…] X[…] = split T0` names WHAT comes apart and WHAT it
  --   yields; a bare `split` said a seam closed without saying either.
  | .split (some sp) => [.leaf (targetOf D sp.yields ++ " = split " ++ sp.blk)]
  | .split none => [.leaf "split"]
  -- ⚠ SHORTER THAN THE GRAMMAR: `.extract` holds rounds and NOTHING ELSE — no address, no `c[…)`.
  | .extract r (some st) =>
      [.leaf ("extract " ++ saddrOf st.blk ++ " rounds=" ++ r.pretty ++ " -> " ++ bandOf "c" st.dst)]
  | .extract r none => [.leaf ("extract rounds=" ++ r.pretty)]
  | .decode r (some b) => [.leaf ("decode rounds=" ++ r.pretty ++ " " ++ bandOf "c" b)]
  | .decode r none => [.leaf ("decode rounds=" ++ r.pretty)]
  -- ⚠ `-> anc[lo,hi)` IS NOT PRINTED BECAUSE IT IS NOT CARRIED: `.magic` takes a COUNT, no site.
  -- ★ `<count> magic <species>` — the count reads first (owner), and no `x` token is needed.
  -- ★ NO BRACKETS ON THE COUNT.  `atomOf` existed to stop the old `x` token running into a
  --   compound count; with the count FIRST and the keyword `magic` after it, the reader splits on
  --   ` magic ` and the count is unambiguously everything before it.  `tSynth[j + 1] magic |T>`
  --   reads; `(tSynth[j + 1]) magic |T>` only looks like it has to.
  | .magic k c (some b) =>
      [.leaf (c.pretty ++ " magic " ++ speciesOf k ++ " -> " ++ bandOf "anc" b)]
  | .magic k c none => [.leaf (c.pretty ++ " magic " ++ speciesOf k)]

/-! ## §6. ★★ THE GUARD, READ BACK OUT OF ITS IVERSON BRACKET.

`ltI x y = 1 - (1 - (y - x))`, `leI x y = ltI x (y+1)`, `eqI x y = 1 - ((x-y) + (y-x))`.  Matching
those three shapes recovers the relation a human wrote.  ⚠ `eqI`'s two differences must be checked
to name the SAME pair — Lean's patterns are linear, so that equality is written out. -/

inductive RelOp where
  | lt | le | eq
  deriving DecidableEq, Repr

def RelOp.str : RelOp → String
  | .lt => "<" | .le => "<=" | .eq => "="

/-- The complement, for a bracket reached under a `notI`. -/
def RelOp.negStr : RelOp → String
  | .lt => ">=" | .le => ">" | .eq => "!="

def relOf : IdxExpr → Option (IdxExpr × RelOp × IdxExpr)
  | .sub (.lit 1) inner =>
      match inner with
      | .sub (.lit 1) d =>
          match d with
          | .sub (.add y (.lit 1)) x => some (x, .le, y)
          | .sub y x => some (x, .lt, y)
          -- ⚠⚠ THE FOLDED FORM.  `ltI 0 y` is `1 - (1 - (y - 0))`, and NORMALISING the index
          --   collapses `y - 0` to `y` — so the bracket became `1 - (1 - y)` and this match, which
          --   only knew the `.sub` shape, stopped recognising it.  `30_MeasAdder` then printed the
          --   desugared loop LITERALLY: `for 0 <= #g0 < 1 - (1 - i):`, and `clean` strips from `#`,
          --   truncating the line to `for 0 <=` — a refusal whose message named the wrong thing.
          -- ★ A bare `y` here IS `y - 0`, so the relation is `0 < y`.  Reading it back that way is
          --   exact, not a guess: `ltI (.lit 0) y` normalises to precisely this term.
          | y => some (.lit 0, .lt, y)
      | .add (.sub a b) (.sub c e) => if a == e && b == c then some (a, .eq, b) else none
      | _ => none
  | _ => none

/-- The guard's SOURCE spelling, or `none` when the bound is not a bracket this printer knows.

⚠ `notI (ltI x y)` matches `relOf` as `y - x < 1` before it ever reaches the negation arm.  That is
not a bug: it is the same term and the same value and it round-trips exactly, whereas `x >= y` would
read back as `geI x y`, a DIFFERENT term.  The negation arm is for a bound that is a bracket only
underneath the `notI`. -/
def guardOf (g : IdxExpr) : Option String :=
  match relOf g with
  | some (a, r, b) => some (a.pretty ++ " " ++ r.str ++ " " ++ b.pretty)
  | none =>
      match g with
      | .sub (.lit 1) h =>
          (relOf h).map (fun p => p.1.pretty ++ " " ++ p.2.1.negStr ++ " " ++ p.2.2.pretty)
      | _ => none

/-! ## §7. ★★ THE BODY.

Structural recursion, and the DEPTH of the recursion is the program's nesting depth — not one step
per instruction.  That is the whole difference between this artifact and the flattened one. -/

/-- `for lo <= v < hi:` — production 9, spelled exactly as `.qppm` spells its loop, so a reader of
one language can read the other. -/
def loopHdr (v : String) (lo hi : IdxExpr) : String :=
  "for " ++ lo.pretty ++ " <= " ++ v ++ " < " ++ hi.pretty

def blockOf (hdr : String) (inner : List Item) : List Item :=
  Item.opens .blk hdr :: inner ++ [Item.closes .blk ""]

/-- The loops a FAILED call peel had already consumed, printed honestly, innermost last.

⚠ Their `#` binders survive into the text, and a line naming one is a line the reader REFUSES —
which is the intended outcome for a shape this printer could not recognise. -/
def honestLoops : List (String × IdxExpr × IdxExpr) → List Item → List Item
  | [], inner => inner
  | (v, lo, hi) :: rest, inner => blockOf (loopHdr v lo hi) (honestLoops rest inner)

/-- `call(p = e, q = e'):` — the ANONYMOUS call block.

⚠ THE GADGET'S NAME IS NOT RECOVERABLE.  `callProg` INLINES the body and `QecFile` carries no gadget
table, so `seam(0, 1, 0, 0)` cannot be written back; what IS recovered — every formal, its argument
as written in the CALLER's scope, and the body — is everything the term holds. -/
def callHdr (bs : List (String × IdxExpr)) : String :=
  "call(" ++ String.intercalate ", " (bs.map (fun b => b.1 ++ " = " ++ b.2.pretty)) ++ ")"

def callBlock (bs : List (String × IdxExpr)) (body : List Item) : List Item :=
  blockOf (callHdr bs) body

/-- **`g(e₁, …, e_k)` — THE CALL, WITH ITS NAME.**

★ This is the line owner ruling 1b is about.  A `.call` node prints as ONE leaf naming the gadget
and its arguments as written in the CALLER's scope — no body, no binders, nothing whose size
depends on a parameter.  The `call(p = e, …)` block below is the LEGACY shape: what `callProg`'s
one-trip binders print back as when a call was still represented by inlining. -/
def callLeaf (regs : List String) (nm : String) (args : List IdxExpr) : Item :=
  -- ★★ A REGISTER IS PASSED BY NAME.  The callee's signature ends in `Type[N] R`, which the reader
  --   turns into the synthesised index formal `Rbase`; the ARGUMENT that fills it is the caller's
  --   register, written as its name.  Printing only the index arguments left every call one short
  --   and the re-read refused it for arity.
  -- ⚠⚠ THE TRAILING ARGS **ARE** THE REGISTER BASES — drop them and print the NAMES.  The reader
  --   turns `…, P)` into a `Pbase` argument, so appending the names to the full list printed the
  --   register TWICE and the next read refused the call for arity.  One register, one argument.
  .leaf (nm ++ "(" ++ String.intercalate ", "
           ((args.take (args.length - regs.length)).map IdxExpr.pretty ++ regs) ++ ")")

private def gPrefix : String := "#g"
private def ePrefix : String := "#e"
private def aPrefix : String := "#a"

/-- The `<ln>` of a `#g<ln>` / `#e<ln>` binder — what pairs a then-arm with its else-arm. -/
private def tagOf (v : String) : String := (v.drop 2).toString

/-- The two loops really are `iteProg`'s pair — the `#g`/`#e` binders of ONE line, both starting at
`0`, and an else bound that is EXACTLY `notI g` — AND the guard is a bracket that can be named.
Anything less and they are two loops.  ★ Both tests in one place, so `itemsOf` cannot use one
without the other. -/
private def iteHdr (vg ve : String) (lo1 lo2 g ge : IdxExpr) : Option String :=
  if vg.startsWith gPrefix && ve.startsWith ePrefix && tagOf vg == tagOf ve
      && lo1 == IdxExpr.lit 0 && lo2 == IdxExpr.lit 0 && ge == notI g then guardOf g
  else none

/-- The guard of a lone `#g`/`#e` arm, when there is one. -/
private def armHdr (v : String) (lo hi : IdxExpr) : Option String :=
  if (v.startsWith gPrefix || v.startsWith ePrefix) && lo == IdxExpr.lit 0 then guardOf hi else none

/-! ⚠ THE MEASURE IS `2 * nodes`, AND THE ODD NUMBER IS LOAD-BEARING.  `loopItems` is handed the
loop's BODY, the very term `itemsOf` would be called on next, so at the same `nodes` the two would
not decrease against each other.  Doubling leaves a rung between them: `loopItems` sits at
`2 * nodes b + 1` and `itemsOf b` at `2 * nodes b`.  A lexicographic pair would say the same thing
with a `Prod.Lex` goal at every call site. -/

mutual

/-- **THE WALK.**  One item stream for a whole program. -/
def itemsOf (R : List String) (D : QecDecl) : QECProg → List Item
  | .skip => []
  | .stmt s => stmtItems D s
  | .forRange v lo hi b => loopItems R D v lo hi b
  | .call nm args => [callLeaf R nm args]
  -- ★ AN `if/else` IS TWO SIBLINGS, so the pair is recognised HERE and not at either loop.  Both
  --   associations are matched: `seqAll` nests to the right, `iteProg` builds its own pair to the
  --   left, and a printer that knew only one of them would silently print half the corpus as loops.
  | .seq (.forRange vg lo1 g thn) (.forRange ve lo2 ge els) =>
      match iteHdr vg ve lo1 lo2 g ge with
      | some gs => blockOf ("if " ++ gs) (itemsOf R D thn) ++ blockOf "else" (itemsOf R D els)
      | none => loopItems R D vg lo1 g thn ++ loopItems R D ve lo2 ge els
  | .seq (.forRange vg lo1 g thn) (.seq (.forRange ve lo2 ge els) rest) =>
      match iteHdr vg ve lo1 lo2 g ge with
      | some gs =>
          blockOf ("if " ++ gs) (itemsOf R D thn) ++ blockOf "else" (itemsOf R D els) ++ itemsOf R D rest
      | none => loopItems R D vg lo1 g thn ++ (loopItems R D ve lo2 ge els ++ itemsOf R D rest)
  | .seq a b => itemsOf R D a ++ itemsOf R D b
  termination_by p => 2 * QECProg.nodes p
  decreasing_by
    all_goals (try simp [QECProg.nodes])
    all_goals omega

/-- A loop node: the head of a call, a lone `if` arm, or an ordinary `for`. -/
def loopItems (R : List String) (D : QecDecl) (v : String) (lo hi : IdxExpr) (b : QECProg) : List Item :=
  if v.startsWith aPrefix then peelSnaps R D [(v, lo, hi)] b
  else
    match armHdr v lo hi with
    | some gs => blockOf ("if " ++ gs) (itemsOf R D b)
    | none => blockOf (loopHdr v lo hi) (itemsOf R D b)
  termination_by 2 * QECProg.nodes b + 1
  decreasing_by all_goals omega

/-- Peel a call's argument SNAPSHOTS — the outer `#a<ln>$k` binders, whose `lo` IS the argument as
written in the caller's scope. -/
def peelSnaps (R : List String) (D : QecDecl) (acc : List (String × IdxExpr × IdxExpr)) : QECProg → List Item
  | .forRange v lo hi b =>
      if v.startsWith aPrefix then peelSnaps R D (acc ++ [(v, lo, hi)]) b
      else
        -- `v` must now be the FIRST formal, bound from the first snapshot.
        match acc[0]?, lo with
        | some (s, arg, _), .var w =>
            if w == s then
              (if acc.length == 1 then callBlock [(v, arg)] (itemsOf R D b)
               else peelBinds R D acc [(v, lo, hi)] [(v, arg)] b)
            else honestLoops acc (loopItems R D v lo hi b)
        | _, _ => honestLoops acc (loopItems R D v lo hi b)
  | .skip => honestLoops acc []
  | .stmt s => honestLoops acc (stmtItems D s)
  | .call nm args => honestLoops acc [callLeaf R nm args]
  | .seq a b => honestLoops acc (itemsOf R D a ++ itemsOf R D b)
  termination_by p => 2 * QECProg.nodes p
  decreasing_by
    all_goals (try simp [QECProg.nodes])
    all_goals omega

/-- Peel the FORMAL binders, one per snapshot and in the same order, then emit the call block.
`done` is what has already been consumed, kept so a failure can print it back honestly. -/
def peelBinds (R : List String) (D : QecDecl) (snaps done : List (String × IdxExpr × IdxExpr))
    (bound : List (String × IdxExpr)) : QECProg → List Item
  | .forRange v lo hi b =>
      match snaps[done.length]?, lo with
      | some (s, arg, _), .var w =>
          if w == s then
            (if done.length + 1 == snaps.length then callBlock (bound ++ [(v, arg)]) (itemsOf R D b)
             else peelBinds R D snaps (done ++ [(v, lo, hi)]) (bound ++ [(v, arg)]) b)
          else honestLoops (snaps ++ done) (loopItems R D v lo hi b)
      | _, _ => honestLoops (snaps ++ done) (loopItems R D v lo hi b)
  | .skip => honestLoops (snaps ++ done) []
  | .stmt s => honestLoops (snaps ++ done) (stmtItems D s)
  | .call nm args => honestLoops (snaps ++ done) [callLeaf R nm args]
  | .seq a b => honestLoops (snaps ++ done) (itemsOf R D a ++ itemsOf R D b)
  termination_by p => 2 * QECProg.nodes p
  decreasing_by
    all_goals (try simp [QECProg.nodes])
    all_goals omega

end

/-! ## §8. The file. -/

/-- **THE INVERSE OF `codeOfName`, AND IT IS AN INVERSE ONLY BECAUSE THE REGISTRY IS CLOSED.**

`BlockFamily` carries a `CSSCode`, not the construction that built it, so the ctor name has to be
recovered.  Over the closed registry `{rotatedSurface d, steane, lp39}` the data qubit count decides
it — `d²` is never 7 and never 39.  ⚠ A family whose code came from anywhere else prints
`?unregistered[[…]]`, which the reader refuses: naming it `rotatedSurface` because the arithmetic
happened to fit would put a code into the artifact that the file never declared.

⚠ `d` IS NOT CHECKED anywhere and is written `?` where it is not established — `lp39` is `[[39,7,?]]`
in this tree, as `parseCode`'s own docstring requires. -/
def familyCode (f : BlockFamily) : String :=
  let n := f.code.n
  let d := Nat.sqrt n
  if n == 7 && f.k == 1 then "steane[[7,1,3]]"
  else if n == 39 && f.k == 7 then "lp39[[39,7,?]]"
  else if d * d == n && f.k == 1 then
    "rotatedSurface[[" ++ toString n ++ ",1," ++ toString d ++ "]]"
  else "?unregistered[[" ++ toString n ++ "," ++ toString f.k ++ ",?]]"

/-- `P : 2 x rotatedSurface[[9,1,3]]` — ⚠ the split is on `" x "`, so the count stays a numeral.
★ LEGACY: kept for the pins that still exercise the pre-typed-register grammar. -/
def familyLine (f : BlockFamily) : String :=
  f.name ++ " : " ++ toString f.count ++ " x " ++ familyCode f

/-! ## §8b. ★★ TYPED REGISTERS (`File.lean` §0b) — `codes:` LISTS TYPES, THE PROGRAM DECLARES BLOCKS.

`BlockFamily` is (name, count, code, k), which is exactly a REGISTER.  So the split is purely in
the printing: the code half goes to `codes:` once per distinct type, and the name-and-count half
goes to the declaring unit's signature. -/

/-- The register-grammar spelling of a code — `Surface[[9,1,3]]` rather than
`rotatedSurface[[9,1,3]]`.  ⚠ Both are the SAME entry in the one registry (`Parser.codeOfName`), so
this is a spelling and not a second code. -/
def typeCode (f : BlockFamily) : String :=
  let c := familyCode f
  if c.startsWith "rotatedSurface" then "Surface" ++ (c.drop 14).toString
  else if c.startsWith "lp39" then "LP39" ++ (c.drop 4).toString
  else if c.startsWith "steane" then "Steane" ++ (c.drop 6).toString
  else c

/-- The type NAME alone — `Surface`. -/
def typeName (f : BlockFamily) : String := ((typeCode f).splitOn "[[").headD (typeCode f)

/-- `codes:` — one line per DISTINCT type, in declaration order, naming nothing.

★ Driven by the file's TYPE REGISTRY, not by its families: a DECLARED-ONLY type (`mergedSurface`,
`bridged`) backs no register, so a `codes:` reconstructed from `decl.families` dropped precisely
the types the merges bind and every merge was refused on re-read. -/
def pauliStr (p : File.PauliW) : String :=
  String.join (p.map (fun f =>
    (match f.1 with | .x => "X" | .z => "Z" | .y => "Y") ++ "[" ++ toString f.2 ++ "]"))

/-- The `stab` / `logX[j]` / `logZ[j]` lines of a declared group, at the indent §0c reads. -/
def stabBlockLines (d : File.StabDecl) : List String :=
  d.stabs.map (fun p => "    stab    " ++ pauliStr p)
  ++ d.logX.map (fun p => "    logX[" ++ toString p.1 ++ "] " ++ pauliStr p.2)
  ++ d.logZ.map (fun p => "    logZ[" ++ toString p.1 ++ "] " ++ pauliStr p.2)

/-- ★★ A TYPE PRINTS ITS GROUP.  `resolveRegs` now REQUIRES one of every register-backing type, so
a `codes:` line on its own is no longer a complete declaration — an emitter that printed only the
`[[n,k,d]]` header would produce files its own reader refuses. -/
def codeTypeLines (f : QecFile) : List String :=
  f.types.flatMap (fun t =>
    let hdr := "  " ++ t.tyName ++ " [[" ++ toString t.n ++ "," ++ toString t.k ++ "," ++ t.dStr ++ "]]"
    match t.stab with
    | none   => [hdr]
    | some d => (hdr ++ ":") :: stabBlockLines d)

/-- `Surface[2*n] P` — one register, as its owning unit declares it. -/
def regDeclOf (f : BlockFamily) : String :=
  typeName f ++ "[" ++ toString f.count ++ "] " ++ f.name

/-- `(Surface[2*n] P, LP39[1] B)` — a unit's register list, or `""` when it declares none. -/
def regListOf (fs : List BlockFamily) : String :=
  if fs.isEmpty then "" else
    " (" ++ String.intercalate ", " (fs.map regDeclOf) ++ ")"

/-- `witness n=2, r=3` — ★ ONE LINE PER DECLARED POINT, and the points are the whole reason the
arithmetic checks under a loop mean anything: `IdxExpr.sub` is monus, so `IdxExpr` is not a ring and
normalising two of them to compare is UNSOUND.  What the file can honestly say is where it was
evaluated. -/
def witnessLine (pt : List (String × Nat)) : String :=
  "witness " ++ String.intercalate ", " (pt.map (fun b => b.1 ++ "=" ++ toString b.2))

/-- `resource { merges: 4, … }` — CARRIED, not interpreted, exactly as the reader carries it.
`QParamSpecQEC` owns its meaning, the same two-reader split the `.prog` rail uses. -/
def resourceLine (kvs : List (String × IdxExpr)) : String :=
  "resource { " ++ String.intercalate ", " (kvs.map (fun kv => kv.1 ++ ": " ++ kv.2.pretty)) ++ " }"

/-! ## §9. ★ GADGET BLOCKS — what a LIBRARY is made of.

Four of the fourteen `.qppm` artifacts have no `program` block at all: `01_primer`, `cuccaro`,
`gidney`, `modmult`.  They are libraries, they exist to be called, and `QParamPPM/File.lean:404`
admits them for exactly that reason.  A `.qppm` library that could not compile to a `.qec` library
would leave four of the fourteen with nothing to compile TO — which is how they came to be reported
as `OK nodes=1` for a program that does not exist. -/

/-- `gadget nm(a, b):` followed by its body, indented. -/
def gadgetBlock (D : QecDecl) (nm : String) (formals : List String) (body : QECProg)
    (regs : List File.RegDecl := []) : List String :=
  -- ★★ §0b: the signature carries the INDEX formals AND the registers this gadget declares, so a
  --   reader can see which blocks the body is entitled to address.
  -- ⚠⚠ THE SYNTHESISED REGISTER-BASE FORMALS ARE **NOT** PRINTED.  The reader turns
  --   `Surface[N] P` into an extra index formal `Pbase`; printing BOTH the formal and the
  --   declaration made the signature grow by one parameter on every round trip, and the second
  --   read then refused the call for arity.  The declaration is the source form; `Pbase` is its
  --   image, and only one of them belongs in the text.
  let synth := regs.map (fun r => File.regBaseName r.name)
  let ps := formals.filter (fun f => !synth.contains f)
              ++ regs.map (fun r => r.tyName ++ "[" ++ r.count.pretty ++ "] " ++ r.name)
  ("gadget " ++ nm ++ "(" ++ String.intercalate ", " ps ++ "):")
    :: emit 2 (itemsOf (regs.map (fun r => r.name)) D body)

/-- **THE ARTIFACT.**  ⚠ No comments: these are read as PROGRAMS.

★ EACH SECTION IS OMITTED WHEN IT IS EMPTY, and that is not tidiness — it is the `.qppm` printer's
lesson twice over.  A `resource { }` line on a file that claims nothing is the exact shape
`specQECCostOK` passes VACUOUSLY on, so a file with no claims must say nothing rather than appear to
claim an empty set; and a `codes:` or `program[…]:` header with no body is a file the reader refuses
in as many words, which is the right outcome for a program that declares nothing and does nothing —
but the refusal must come from the READER, so the header is still written whenever there IS a body
to hang under it. -/
def renderFile (f : QecFile) : String :=
  let hdr :=
    (if f.params.isEmpty then [] else ["params  " ++ String.intercalate ", " f.params])
      -- ⚠ AN EMPTY POINT PRINTS NOTHING.  A parameterless file has ONE point — the empty one —
      --   and `witness ` with no bindings is a line the reader refuses ("binds nothing — an EMPTY
      --   point checks nothing").  The file was refusing its own re-render.
      ++ (f.points.filter (fun pt => !pt.isEmpty)).map witnessLine
  let hdr := if hdr.isEmpty then [] else hdr ++ [""]
  let codes :=
    if f.decl.families.isEmpty then []
    else ("codes:" :: codeTypeLines f) ++ [""]
  -- ★★★ GADGET BLOCKS COME FIRST, because a call may only name a gadget declared EARLIER — the
  --   reader's C8, and the same order `resolveEnv` relies on to terminate without a fuel.
  let gads := f.gadgets.flatMap (fun g =>
    gadgetBlock f.decl g.name g.formals g.body g.regs ++ [""])
  let body := emit 2 (itemsOf (f.regs.map (fun r => r.name)) f.decl f.prog)
  let prog :=
    ("program[q: " ++ f.qubits.pretty ++ ", c: " ++ f.cbits.pretty
       ++ ", anc: " ++ f.anc.pretty ++ "]"
       ++ (if f.regs.isEmpty then regListOf f.decl.families
           else " (" ++ String.intercalate ", "
                  (f.regs.map (fun r => r.tyName ++ "[" ++ r.count.pretty ++ "] " ++ r.name)) ++ ")")
       ++ ":") :: body
  let res := if f.claims.isEmpty then [] else ["", resourceLine f.claims]
  String.intercalate "\n" (hdr ++ codes ++ gads ++ prog ++ res) ++ "\n"

/-- **A LIBRARY.**  Header, `codes:`, then one `gadget` block per definition — and NO `program`
section, because there is no program.

⚠⚠ **THE BODIES STILL INLINE THEIR OWN CALLS.**  `QECProg` has no `call` constructor, so a gadget
that calls another gadget has the callee's body spliced in under one-trip binders (`callProg`).
The NAMED blocks are real and the file is a library; what is not yet true is that a call INSIDE one
survives as a call.  That is owner ruling 1b and it is open — see `.refactor/PROMPT_QEC_LANGUAGE.md`
§2.  Recorded here rather than left for a reader to discover from the line count. -/
def renderLibrary (f : QecFile)
    (gs : List (String × List String × QECProg × List File.RegDecl)) : String :=
  let hdr :=
    (if f.params.isEmpty then [] else ["params  " ++ String.intercalate ", " f.params])
      -- ⚠ AN EMPTY POINT PRINTS NOTHING.  A parameterless file has ONE point — the empty one —
      --   and `witness ` with no bindings is a line the reader refuses ("binds nothing — an EMPTY
      --   point checks nothing").  The file was refusing its own re-render.
      ++ (f.points.filter (fun pt => !pt.isEmpty)).map witnessLine
  let hdr := if hdr.isEmpty then [] else hdr ++ [""]
  let codes :=
    if f.decl.families.isEmpty then []
    else ("codes:" :: codeTypeLines f) ++ [""]
  let blocks := gs.flatMap (fun g => gadgetBlock f.decl g.1 g.2.1 g.2.2.1 g.2.2.2 ++ [""])
  let res := if f.claims.isEmpty then [] else [resourceLine f.claims]
  String.intercalate "\n" (hdr ++ codes ++ blocks ++ res) ++ "\n"

end FormalRV.QParamQEC.Render

namespace FormalRV.QParamQEC

-- ★ The printer is reachable as `QParamQEC.renderFile`, beside the reader it inverts.
export Render (renderFile renderLibrary)

end FormalRV.QParamQEC
