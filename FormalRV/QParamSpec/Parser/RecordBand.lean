import FormalRV.QParamSpec.Parser.DeclarationChecks

/-!
# The record band across calls and `seq` normalisation

The call arm of clauses (1b) (`firstUnwrittenRead`) and (1c) (`slotsInOrder`) of the
classical-register discipline (`RecBand`, `Cover`), the check `checkFile`, the consumers' entry
point `parseChecked`, and the right-nested normal form `nSeq` under which a printed and a parsed
`Circ.seq` chain are compared.
-/

namespace Exercise.Parser

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.Core (normE)
open FormalRV.QParamSpec.Core (CmpOp SProp SpecDecl DefBody DefineDecl dimVar)

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! ## §7c. The record band across calls

A call is a record origin: `recOriginsX` (above) treats it so, and clause (1d) decides the base of
a delegated band.  This section gives clauses (1b) (`firstUnwrittenRead`) and (1c)
(`slotsInOrder`) the same call arm.  Without it the two are jointly unsatisfiable for a unit that
delegates a band to a callee and reads it:

* (1b) would test membership with raw structural equality against the slot expressions this
  unit's own literal `measure`s wrote, so a `when c[k]:` could read only a slot its own unit
  measured, spelled identically;
* (1c) would flatten calls away, so a callee-owned band would be a gap and consecutive literal
  `measure`s would have to satisfy `normE (a+1) == normE b` across it.

`Gidney2025.prog` is written in that shape: `gLoop4Step` reads `c[cb+2·(2^w4−w4)+4·f+1+b]` for
`b < f+1`, which is the band `mxDescending(f+1, accBase, 3, cb+2·(2^w4−w4)+4·f+1)` opens, and the
conditional `lookupPP` + `gidneyCompare` own `(2^w4−w4)+f+1` slots between the two literal
regions — no spelling makes that gap `+1`.

Why this is a new sibling rather than a change to `recWrites`.  `recWrites` returns a list of
points and its one other consumer is `slotWrittenTwice`, which compares those points with raw
`==`.  Crediting a callee's band base there as if it were a written point would (i) claim one slot
where the callee owns many, and (ii) manufacture false `slotWrittenTwice` refusals on the `.ite`
alternatives that (1d-ii) exempts via `sameBranch`.  So the `.call` arm lives here, on a type that
can carry a width, and `recWrites` keeps its narrow meaning.

What this layer does not do.  `normE` collects no linear combination — it is a constant-folder with
unit/zero laws and a proved `normE_eval`, and `…+2·ell+1+ell+1` and the arithmetically identical
`…+3·ell+2` are different expressions to it.  It is not changed here: it is the load-bearing lemma
of `Core/PlacementLimit.lean` and the elaborator normalises placed wires with it, so a rewrite
would need `normE_eval` re-proved and would change every elaborated `Circ` in the corpus.  The band
algebra below works on the `+` spine — which is how every `.prog` in the tree spells a running
record base — and defers what it cannot align, as `checkFile`'s wire clause defers `wire < W`. -/

/-- A record REGION: `[base, base + width)`.  A literal `measure` is a region of width `1`; a CALL
    is a region of the callee's own declared width.  `via` names the callee (`""` for a `measure`)
    and exists only so a refusal can say whose band it was. -/
structure RecBand where
  base  : GExpr
  width : GExpr
  via   : String
  deriving Repr, DecidableEq

instance : Inhabited RecBand := ⟨⟨.lit 0, .lit 0, ""⟩⟩

/-- THE WIDTH OF A GADGET'S OWN BAND: its declared `c:` with the record-base PARAMETER set to
    `0`.  `c: K` is a base-relative TOP OF RANGE (§9.6), so `K[cb := 0]` is the COUNT.
    `mxDescending[c: cb + W](W, base, stride, cb)` ⟶ `W`; `lookupPP[c: cb + 2^a - a - 1]` ⟶
    `2^a - a - 1`.  A unit with no record-base parameter has an absolute `c:` and is not
    delegable, so its width is its `c:` outright. -/
def bandWidthOf (rb : String → Option Nat) (d : GadgetDecl) : GExpr :=
  match rb d.name with
  | some p => (match d.params[p]? with
               | some v => normE (d.cwidth.subst [(v, .lit 0)])
               | none   => normE d.cwidth)
  | none   => normE d.cwidth

/-- **DATA, NOT A CLOSURE — AND THAT IS THE WHOLE POINT, FOR THE SECOND TIME IN THIS FILE.**
    `recBaseRoundL`'s docstring records the first: a `let tbl := …; fun nm => …` is free to float
    the table INSIDE the lambda, so every lookup recomputes it.  Written as a closure, this table
    made `CainXu2026.prog` (62 gadgets, several calls per body) stop terminating — measured,
    >200 s against 1 s — because `callBand` looks the callee up once per CALL SITE.  A `List`
    cannot be re-derived by anyone. -/
abbrev BandTbl := List (String × Nat × List String × GExpr)

/-- Callee ⟶ (record-base parameter index, formals, band width). -/
def bandTableOf (gs : List GadgetDecl) (rb : String → Option Nat) : BandTbl :=
  gs.filterMap (fun d => (rb d.name).map (fun p => (d.name, p, d.params, bandWidthOf rb d)))

def bandOf (bt : BandTbl) (nm : String) : Option (Nat × List String × GExpr) :=
  (bt.find? (fun q => q.1 == nm)).map (fun q => q.2)

/-- **THE CONSUMER RULE.**  A unit whose record band is based at a FORMAL it never writes —
    no literal `measure`, no record-bearing call, and at least one `when` — is a CONSUMER: it does
    not own its band, it READS one its caller already filled.  `Gidney2025.prog`'s
    `ventCorrectAt[c: mBase + stride*width](mBase, stride, width, tgtBase, tgtStride)` is the
    shape, and its own comment says so ("it writes nothing, so it is a CONSUMER and owns no
    slots").

    **THE DUAL IS WHAT KEEPS THIS FROM BEING A HOLE.**  Exempting a consumer's reads only moves
    the obligation; it does not discharge it.  So `uncoveredReads` treats a CALL TO A CONSUMER as a
    READ of the callee's whole band at the call site, checked against the CALLER's write bands.
    Dropping that half would let any dead read be laundered through a one-line wrapper. -/
def isConsumerBody (bt : BandTbl) (d : GadgetDecl) : Bool :=
  -- **"BASED AT A FORMAL" IS A CONJUNCT, NOT A DESCRIPTION.**  A caller can only thread a band
  --    into a unit that has a record-base PARAMETER to receive it, and `bandOf` isSome is exactly
  --    that (`recBaseTable` resolves the parameter INDEX or nothing).  Without this, a gadget
  --    reading a LITERAL `c[0]` — nothing to inherit, no caller could ever supply it — would be
  --    exempted as a consumer, which is `ParserCheck` §11b (B3) and a straight vacuity.
  (bandOf bt d.name).isSome
    && (recWrites d.body).isEmpty && !(recReads d.body).isEmpty
    && (callArgSites d.body).all (fun q => (bandOf bt (if isRev q.1 then dropRev q.1 else q.1)).isNone)

/-- The names of the file's CONSUMER gadgets.  Computed against the FULL band table: a consumer
    by definition makes no record-bearing call, so this is a single pass, not a fixpoint. -/
def consumerNames (gs : List GadgetDecl) (bt : BandTbl) : List String :=
  gs.filterMap (fun d => if isConsumerBody bt d then some d.name else none)

/-- The band a CALL opens, with the callee's formals substituted by the call's arguments.
    Returns `none` for a CONSUMER: a consumer writes nothing, so crediting its band as WRITTEN
    would be the exact vacuity this layer exists to close. -/
def callBand (bt : BandTbl) (cons : List String)
    (n : String) (args : List GExpr) : Option RecBand :=
  let key := if isRev n then dropRev n else n
  if cons.contains key then none else
  match bandOf bt key with
  | none => none
  | some (p, ps, wdt) =>
      match args[p]? with
      -- BOTH FIELDS ARE STORED ALREADY NORMALISED.  `coverOf` compares a normalised read
      --   against them with RAW `==`; re-normalising a band base once per (band, read) pair is
      --   what made `CainXu2026.prog` — 61 gadgets with slot expressions hundreds of nodes
      --   deep — stop terminating.  Measured: >120 s, against 1 s before and after.
      | some a => some ⟨normE a, normE (wdt.subst (ps.zip args)), key⟩
      | none   => none

/-- **A LOOP'S BANDS, SWEPT.**  Trip `v` of `for lo ≤ v < hi` opens `[B(v), B(v)+W)`.  When
    `B` is affine in `v` with coefficient `c ≥ 1` and the width is exactly `c`, the trips TILE and
    the union is `[B(lo), B(lo) + c·(hi−lo))` — the shape `for 0 ≤ k < W: measure … ↦ c[cb+k]`
    satisfies, and `mxDescending`'s body is literally that.

    `c = 0` means every trip opens the SAME band, so the union IS that band (and clause (1d-i)
    refuses the shape anyway).  Anything else returns `none` — claiming NOTHING is the safe
    direction for a WRITE set. -/
def sweepBand (v : String) (lo hi : GExpr) (bd : RecBand) : Option RecBand :=
  match affineIn v bd.base with
  | none        => none
  | some (c, k) =>
      if c == 0 then some bd
      else if normE bd.width == GExpr.lit c then
        -- `k` FIRST: every `.prog` spells a running base `cb + …`, and `1 + cb` would not match
        --   it structurally.  `normE` has no commutativity.
        some ⟨normE (.add k (.mul (.lit c) lo)), normE (.mul (.lit c) (.sub hi lo)), bd.via⟩
      else none

/-- **EVERY RECORD REGION A TERM OPENS — `measure` AND `.call` ALIKE.**  This is the `.call`
    arm of clauses (1b) and (1c), credited through the argument sitting at the callee's
    record-base parameter, as in `recOriginsX`.  Loops are swept (`sweepBand`), so a band opened
    per trip becomes one region. -/
partial def recWriteBands (bt : BandTbl) (cons : List String) :
    Circ → List RecBand
  | .measure _ c => [⟨normE c, .lit 1, ""⟩]
  | .call n args _ => (callBand bt cons n args).toList
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => recWriteBands bt cons b
  | .seq a b | .ite _ a b => recWriteBands bt cons a ++ recWriteBands bt cons b
  | .forRange v lo hi b | .forRangeH v lo hi b =>
      (recWriteBands bt cons b).filterMap (sweepBand v lo hi)
  | .forRangeDown v hi b => (recWriteBands bt cons b).filterMap (sweepBand v (.lit 0) hi)
  | _ => []

/-- The same regions with the loop binders still IN SCOPE — no sweep.  Used only to seed a loop
    body with its own writes, which is how `firstUnwrittenRead` has always let trip `i` read what
    trip `i-1` wrote. -/
partial def recBandsHere (bt : BandTbl) (cons : List String) :
    Circ → List RecBand
  | .measure _ c => [⟨normE c, .lit 1, ""⟩]
  | .call n args _ => (callBand bt cons n args).toList
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => recBandsHere bt cons b
  | .seq a b | .ite _ a b => recBandsHere bt cons a ++ recBandsHere bt cons b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => recBandsHere bt cons b
  | _ => []

/-- Peel the trailing ℕ-subtractions off a read: `((b + δ) − y₁) − y₂` ⟶ core `b + δ`, subs
    `[y₁, y₂]`.  NOT a rewrite: nothing is claimed about `b + (δ − y)`, which is FALSE in ℕ
    when `y > δ`.  The two halves are discharged separately below. -/
partial def peelSubs : GExpr → GExpr × List GExpr
  | .sub a b => let (c, ys) := peelSubs a; (c, ys ++ [b])
  | e        => (e, [])

/-- The offset of `e` over the base `b`, along the `+` SPINE — the same walk `basedAt` does, but
    returning the offset instead of a Bool.

    **BOTH ARGUMENTS MUST ALREADY BE `normE`-NORMALISED, AND THAT IS A PERFORMANCE CONTRACT,
    NOT A STYLE NOTE.**  The obvious spelling normalises each PREFIX of the spine as it walks,
    which is `O(size²)` on a left-nested `+` chain — and every running record base in the corpus
    is exactly such a chain.  `CainXu2026.prog` stopped terminating on it (>120 s, from 1 s).
    Normalising ONCE at the top is equivalent: `normE` maps `.add a b` to `.add (normE a)
    (normE b)` except when a side folds to `.lit 0`, and that only SHORTENS the spine. -/
partial def offsetOver (b : GExpr) (e : GExpr) : Option GExpr :=
  if e == b then some (.lit 0)
  else match e with
       | .add x y => (offsetOver b x).map (fun d => if d == GExpr.lit 0 then y else .add d y)
       | _        => none

/-- Recognize a relative address with interleaved additions and natural subtractions.
This is only a dependency test: subtraction can move the address below the base, so it
must never discharge containment. In particular, consumer endpoint construction adds a
width after the caller's subtractions and cannot use `peelSubs` alone. -/
partial def relativeSpine (b : GExpr) (e : GExpr) : Bool :=
  if e == b then true else
  match e with
  | .add x _ | .sub x _ => relativeSpine b x
  | _ => false

/-- `v < min(x, y)` GIVES BOTH `v < x` AND `v < y`.  `min(a,b)` desugars to `.ifLt a b a b`
    (`parseIndexExpr`, `:763`), so this is a syntactic and ℕ-sound WIDENING of the binder table.
    Applied only by the record clauses (`dischargeSlotR`), never by the wire clause: widening
    there would change `decided`/`obls` counts that other files pin. -/
def expandMinBinders (bs : List (String × GExpr)) : List (String × GExpr) :=
  bs.flatMap (fun (v, b) =>
    match b with
    | .ifLt x y a c => if a == x && c == y then [(v, b), (v, x), (v, y)] else [(v, b)]
    | _             => [(v, b)])

/-- Decide `d < W` for the record clauses: closed arithmetic first, then the affine discharger
    over the min-widened binder table. -/
def dischargeSlotR (bs : List (String × GExpr)) (d W : GExpr) : Bool :=
  if closedE d && closedE W then d.eval [] [] < W.eval [] []
  else (dischargeWire (expandMinBinders bs) d W).isSome

/-- Three-valued, because a read that cannot be PLACED and a read that cannot be DECIDED are
    different findings: the first is the dead branch clause (1b) exists to catch, the second is an
    obligation of the same kind the wire clause already returns. -/
inductive Cover where
  | yes
  | no
  | unknown
  deriving Repr, DecidableEq

/-- **IS `r` IN `[base, base + width)`?**  Two shapes, and each half is ℕ-sound on its own:

    * `r = base + δ` on the `+` spine ⟹ need `δ < width`.
    * `r = (base + δ) − y` ⟹ **upper** `r ≤ base + δ < base + width` needs only `δ < width`, and
      **lower** `r ≥ base` needs `y ≤ δ`, discharged as `y < δ + 1`.  This is what admits
      `gQftMeasure`'s `c[cb + u − d]` under `1 ≤ d < min(g, u+1)` without any ℕ-subtraction rule.

    More than one subtrahend returns `unknown`: the sum would have to be bounded and `normE`
    cannot form it.

    `r` MUST ARRIVE `normE`-NORMALISED (`coverBy` does it once) — see `offsetOver`. -/
def coverOf (bs : List (String × GExpr)) (bd : RecBand) (r : GExpr) : Cover :=
  let (core, ys) := peelSubs r
  match offsetOver bd.base core with
  | none =>
      if !relativeSpine bd.base core then .no
      else if closedE r && closedE bd.base && closedE bd.width then
        if bd.base.eval [] [] ≤ r.eval [] [] &&
            r.eval [] [] < bd.base.eval [] [] + bd.width.eval [] [] then .yes else .no
      else .unknown
  | some d =>
      -- A CLOSED OFFSET AGAINST A CLOSED WIDTH IS **DECIDED**, in BOTH directions.  This is
      --    what keeps the repair from being a weakening: `wr(cb)` opens one slot and `c[cb+500]`
      --    is 500 past its end, so the band REFUTES the read rather than merely failing to
      --    support it.  A `basedAt`-style spine test could only say "same base" and had to admit
      --    it — that was a documented hole (`ParserCheck` §11b (A4)) and it is closed here.
      let inRange : Cover :=
        if closedE d && closedE bd.width then
          (if d.eval [] [] < bd.width.eval [] [] then .yes else .no)
        else if (dischargeWire (expandMinBinders bs) d bd.width).isSome then .yes
        else .unknown
      match inRange with
      | .no      => .no
      | .unknown => .unknown
      | .yes     => match ys with
        | []  => .yes
        | [y] => if dischargeSlotR bs y (normE (.add d (.lit 1))) then .yes else .unknown
        | _   => .unknown

/-- The verdict of the whole write set on one read: `yes` if ANY band covers it, `unknown` if any
    band could and none does, `no` only when NO band even shares its spine.  Short-circuits on
    the first `yes` — the write set grows with the term and `coverOf` is not free. -/
def coverBy (bs : List (String × GExpr)) (wr : List RecBand) (r0 : GExpr) : Cover :=
  let r := normE r0
  let rec go : List RecBand → Bool → Cover
    | [],       su => if su then .unknown else .no
    | bd :: bs', su =>
        match coverOf bs bd r with
        | .yes     => .yes
        | .unknown => go bs' true
        | .no      => go bs' su
  go wr false

/-- **THE CONSUMER DUAL, AT ONE CALL SITE.**  Exempting a CONSUMER's reads only MOVES the
    obligation — so a call to a consumer is itself a READ here, of the callee's whole band
    `[a, a + w)` with the callee's formals substituted by this call's arguments.  Both endpoints
    are checked against the CALLER's write set; a symbolic containment becomes an obligation, the
    same as any other undecided offset.

    Without this, any dead read could be laundered through a one-line wrapper gadget.  A call to
    a NON-consumer reads nothing (its band is a WRITE, credited by `callBand`). -/
def uncoveredCallReads (bt : BandTbl)
    (cons : List String) (bs : List (String × GExpr)) (wr : List RecBand)
    (n : String) (args : List GExpr) : List (GExpr × Bool) :=
  let key := if isRev n then dropRev n else n
  if !(cons.contains key) then [] else
  match bandOf bt key with
  | none => []
  | some (p, ps, wdt) =>
      match args[p]? with
      | none   => []
      | some a =>
          let w  := normE (wdt.subst (ps.zip args))
          -- the band's LAST slot is `a + w - 1`; covering both endpoints covers the run between
          let hi := normE (.sub (.add a w) (.lit 1))
          (match coverBy bs wr a with
           | .yes => [] | .unknown => [(a, true)] | .no => [(a, false)])
          ++ (match coverBy bs wr hi with
              | .yes => [] | .unknown => [(hi, true)] | .no => [(hi, false)])

/-- **CLAUSE (1b), WITH THE `.call` ARM.**  Walks the term in EXECUTION ORDER carrying the
    regions opened so far and returns every `when c[k]:` the write set does not cover, tagged with
    WHY: `false` = no band shares its spine (a genuinely dead branch — the finding clause (1b) has
    always made), `true` = a band could cover it but the offset is symbolic and undischarged (an
    obligation, reported as such).

    THE CONSUMER DUAL lives on the `.call` arm: a call to a CONSUMER is a READ of the callee's
    whole band, checked against THIS unit's write set, so the obligation is TRANSFERRED and never
    dropped.

    **RETURNS THE REGIONS IT OPENED ALONGSIDE THE READS, AND THAT IS WHY.**  The obvious
    spelling calls `recWriteBands` on the left half at every `.seq` node, which re-walks the whole
    prefix once per statement — `O(n²)` traversals, each substituting and normalising expressions
    hundreds of nodes deep.  Threading the regions out of the SAME traversal makes it one pass. -/
partial def uncoveredReadsB (bt : BandTbl) (cons : List String)
    (bs : List (String × GExpr)) (wr : List RecBand) : Circ → List (GExpr × Bool) × List RecBand
  | .measure _ c => ([], [⟨normE c, .lit 1, ""⟩])
  | .cif c b =>
      let here := match coverBy bs wr c with
        | .yes => [] | .unknown => [(c, true)] | .no => [(c, false)]
      let (rs, bds) := uncoveredReadsB bt cons bs wr b
      (here ++ rs, bds)
  -- a record parity reads `c[k(v)]` for every `v < n`: the read is checked with `v` bound.
  | .cifPar v n c _ b =>
      let here := match coverBy ((v, n) :: bs) wr c with
        | .yes => [] | .unknown => [(c, true)] | .no => [(c, false)]
      let (rs, bds) := uncoveredReadsB bt cons bs wr b
      (here ++ rs, bds)
  | .seq a b =>
      let (ra, ba) := uncoveredReadsB bt cons bs wr a
      let (rb, bb) := uncoveredReadsB bt cons bs (wr ++ ba) b
      (ra ++ rb, ba ++ bb)
  | .ite _ a b =>
      let (ra, ba) := uncoveredReadsB bt cons bs wr a
      let (rb, bb) := uncoveredReadsB bt cons bs wr b
      (ra ++ rb, ba ++ bb)
  | .ctrl _ b | .embed _ b => uncoveredReadsB bt cons bs wr b
  -- a loop's body may read what an EARLIER TRIP wrote, so its own regions are in scope with the
  -- binder still bound; what leaves the loop is the SWEPT union.
  | .forRange v lo hi b | .forRangeH v lo hi b =>
      let bh := recBandsHere bt cons b
      let (rs, _) := uncoveredReadsB bt cons ((v, hi) :: bs) (wr ++ bh) b
      (rs, bh.filterMap (sweepBand v lo hi))
  | .forRangeDown v hi b =>
      let bh := recBandsHere bt cons b
      let (rs, _) := uncoveredReadsB bt cons ((v, hi) :: bs) (wr ++ bh) b
      (rs, bh.filterMap (sweepBand v (.lit 0) hi))
  | .call n args _ =>
      (uncoveredCallReads bt cons bs wr n args, (callBand bt cons n args).toList)
  | _ => ([], [])

/-- **CLAUSE (1b) AT A UNIT.**  The uncovered reads of a body, under no binders and an empty
    write set.  THE OBLIGATION IS THE PARSE: this is what `checkFile` calls. -/
def uncoveredReads (bt : BandTbl) (cons : List String)
    (body : Circ) : List (GExpr × Bool) :=
  (uncoveredReadsB bt cons [] [] body).1

/-- THE CHECK.  Returns the residual report, or the first refusal.

    Three things are decided here and nothing is assumed:
      1. every call resolves against the file's own gadgets, at the right arity;
      2. no body has more measurement sites than its `c:` declares;
      3. every wire expression is compared with the enclosing `q:` — decided when both are closed,
         RETURNED as an obligation otherwise. -/
def checkFile (f : ProgFile) : Except Err CheckReport := do
  let defined := f.gadgets.map (fun d => (d.name, d.params.length))
  -- ── (0) THE SPEC BLOCKS.  Scope FIRST, because an unbound name in a `requires` is not an
  --      error downstream: `GExpr.eval` reads it as 0 and the precondition becomes unsatisfiable.
  if f.params.contains dimVar then throw .specDimDeclared
  -- ── (0a) THE `define` TABLE — `SpecTem/GRAMMAR.md` §5, and it comes FIRST because a
  --      `define` is expanded into every `requires` that calls it: a bad table is a bad spec
  --      everywhere, and diagnosing it at the call site would name the wrong line.
  for d in f.defines do
    -- SKIP A BODY THAT ALREADY CARRIES THE PLACEHOLDER.  A `define` whose own body recorded a
    --   refusal (a self-call, a forward reference, a bad arity) was expanded to `#define`, which is
    --   a FREE NAME — so the scope clause below would fire on it and report `specDefineFreeName`
    --   for what is really `specDefineRecursive`.  Skipping here, and throwing the RECORDED
    --   refusal at (0b), is what makes each of these clauses attributable to its own fixture.
    if (d.body.freeVars []).contains defineErrVar then continue
    if (f.defines.filter (fun e => e.name == d.name)).length > 1 then
      -- THE `f(0,…)` / `f(k+1,…)` PAIR LANDS HERE TOO, and `specDefineRecursive` below is the
      --   accurate diagnosis of it — so the non-identifier formal is checked FIRST.
      match d.formals.find? (fun x => !isIdent x) with
      | some _ => throw (.specDefineRecursive d.name)
      | none   => throw (.specDefineDuplicate d.name)
    -- a formal that is not a NAME is §5's recursive shape (`f(0, …)`, `f(k+1, …)`)
    match d.formals.find? (fun x => !isIdent x) with
    | some _ => throw (.specDefineRecursive d.name)
    | none   => pure ()
    -- SHADOWING IS NOT SILENT.  A formal spelled like a `params`/`arrays` entry, like the
    --   reserved `dim`, or like another formal of the same `define`, has two readings that both
    --   type-check and denote different numbers (`GRAMMAR.md` §4 makes the point for gadgets).
    for x in d.formals do
      if x == dimVar || f.params.contains x || f.arrays.contains x
         || (d.formals.filter (fun y => y == x)).length > 1 then
        throw (.specDefineShadowsParam d.name x)
    -- SCOPE: A BODY MAY NAME ONLY ITS OWN FORMALS.  Earlier `define`s are already EXPANDED
    --   away by the parser, so they leave no free name; a `params` entry is deliberately NOT in
    --   scope (see `Err.specDefineFreeName`), and neither is `dim`.
    match d.body.freeVars d.formals with
    | n :: _ => throw (.specDefineFreeName d.name n)
    | []     => pure ()
    -- an array read has no `ArrEnv` supplier, exactly as in a `requires` (`specArrayRead`)
    -- …with the same exception, for the same reason: `recRegsArr` is the reserved key a
    --   `c[band]` reads, not a name the file could have declared.
    match d.body.arrSyms.filter (· != recRegsArr) with
    | n :: _ => throw (.specDefineFreeName d.name (n ++ "[…]"))
    | []     => pure ()
  -- ── (0b) THE CALL-SITE REFUSALS THE PARSER RECORDED.  See the `Err` header (§1c) for why
  --      they arrive here rather than as a `parseFile` string: `"parse error"` names no clause.
  match f.defineErrs with
  | e :: _ => throw e
  | []     => pure ()
  for s in f.specs do
    if (f.specs.filter (fun t => t.unit == s.unit)).length > 1 then
      throw (.specDuplicateUnit s.unit)
    -- `GRAMMAR.md` §4: gadget formals are a binder and scope over that gadget's `spec`.
    -- THE PROGRAM'S UNIT NAME IS `f.progName`, NOT THE LITERAL `"program"`.  It defaults to
    --   `"program"`, so the anonymous form is the same test it always was; a NAMED program is now
    --   nameable by its `spec` block, which is what `GRAMMAR.md` §9.1 rules.
    let formals : List String :=
      if f.programs.any (fun d => d.name == s.unit) then []
      else match f.gadgets.find? (fun d => d.name == s.unit) with
           | some d => d.params
           | none   => []
    unless (f.programs.any (fun d => d.name == s.unit))
             || (f.gadgets.any (fun d => d.name == s.unit)) do
      throw (.specUnknownUnit s.unit)
    -- TOLERATE THE PLACEHOLDER, exactly as (0a) does for a `define` body.  This reader SKIPS
    --   every `define` body by design, so a `requires` that CALLS a declared `define` carries
    --   `#define` here.  That is not a free name in the file — it is this reader saying "not my
    --   column".  The spec column's one reader is `QParamParser`, which resolves the call properly
    --   and is what `qparmspec_def` binds.  Without this, `parseChecked` refused EVERY program file
    --   whose precondition calls a `define` — `Lookup` and `Shor` both, and a one-`define`
    --   file reproduces it.  A genuinely unbound name is still refused, because it is not `#define`.
    -- THE BLOCK'S OWN PREFIX BINDERS ARE IN SCOPE, exactly as `GRAMMAR.md` §4's binder
    --   table says: a quantifier binds over the block it heads.
    match (s.requires.freeVars (dimVar :: f.params ++ formals ++ s.binders)).filter (· != defineErrVar) with
    | n :: _ => throw (.specFreeName s.unit n)
    | []     => pure ()
    -- AN ARRAY READ IS ADMITTED EXACTLY WHEN THE FILE DECLARES THE ARRAY.  A declared name is
    --   what a consumer's `ArrEnv` can be keyed to (`Exercise/Spec/Lookup.lean`'s `lookupAenv`
    --   supplies `"T"`, matching `arrays T`); an UNDECLARED one has no supplier and `.idx` would
    --   silently read `0`, which is the `specFreeName` vacuity again.
    --   THE RESERVED RECORD SUPPLIER IS NOT AN ARRAY PARAMETER.  A `c[band]` read (§7) reports
    --     `GateLang.recRegsArr` from `arrSyms` — it must, or `gexpr_eval_congr` would be false of
    --     that arm — but it is a RESERVED key a consumer binds (`GateLang.recRegsEnv`), exactly as
    --     `dim` is a reserved variable this same check binds two lines above.  `#` is unforgeable
    --     in a surface identifier, so nothing a file writes can reach this filter.
    match (s.requires.arrSyms.filter (· != recRegsArr)).find? (fun n => !f.arrays.contains n) with
    | some n => throw (.specArrayRead s.unit n)
    | none   => pure ()
  let mut decided := 0
  let mut obls : List WireObligation := []
  let mut placed := 0
  let mut atId := 0
  let mut blocks := 0
  -- the program is checked too, under its own `qubits` / `records`
  let recBase := recBaseTable f.gadgets
  -- §7c: the record-band table and the CONSUMER set, built once for the whole file.
  let bandTbl := bandTableOf f.gadgets recBase
  let consumers := consumerNames f.gadgets bandTbl
  let units : List (String × GExpr × GExpr × Circ × RecBase) :=
    (f.gadgets.map (fun d => (d.name, d.width, d.cwidth, d.body, recBaseOf recBase d)))
      -- the program is listed under ITS OWN NAME, so a width/slot refusal names the unit the
      --   author wrote rather than the generic word `program`.
      -- EVERY program, each under ITS OWN name and base — not just the first.
      ++ f.programs.map (fun d => (d.name, d.qubits, d.records, d.body, RecBase.at d.qubits))
  for (nm, w, cw, body, ownBase) in units do
    -- (1) calls: the callee must exist, at the right arity, and the PLACEMENT is tallied
    for (callee0, got, m) in callSites body do
      -- a REVERSED call (`uncompute g(…)`) names `!rev!g`; it resolves against `g`.
      let callee := if isRev callee0 then dropRev callee0 else callee0
      match defined.find? (fun p => p.1 == callee) with
      | none => throw (.unknownGadget nm callee)
      | some (_, expected) =>
          if expected != got then throw (.gadgetArity nm callee expected got)
      -- AND THIS IS THE CHECK `Circ.inv` COULD NOT HAVE.  `Circ.reverse` cannot produce the
      -- adjoint of an `Rz`: `diag(1, e^{−iπ/2^k})` has a FIXED sign and no `Rz` denotes its
      -- conjugate, so reversing a region containing one silently yields the WRONG circuit.
      -- `Circ.reverseOk` says so, and at a CALL the checker can close over the callee's body
      -- TRANSITIVELY — which is precisely what an `inv` node over an arbitrary term could not do,
      -- because at a symbolic `n` it could not know what the term would become.
      if isRev callee0 then
        if !(reverseClosureOk f.gadgets 32 callee) then
          throw (.irreversible nm callee)
      if m.isId then atId := atId + 1 else placed := placed + 1
    -- (1b) THE CLASSICAL REGISTER DISCIPLINE.  Both clauses exist because a record write is
    --      an XOR against a slot that starts at 0 (`GateLangLower.lean`, `.measure` arm): one
    --      write assigns, two cancel, and a read with no write is dead.
    let wrs := recWrites body
    for k in wrs do
      if (wrs.filter (fun e => e == k)).length > 1 then throw (.slotWrittenTwice nm k)
    -- The `.call` arm (§7c).  Raw structural equality against this unit's own literal
    --      `measure` slots would refuse a `when` on a delegated band however it was spelled.
    --      `uncoveredReads` credits the callee's region through the argument at its record-base
    --      parameter, as `recOriginsX` does, and returns a verdict per read:
    --        `false` — no write band even shares the read's `+` spine: a dead branch, refused.
    --        `true`  — a band could cover it but the offset is symbolic and undischarged.  Filed
    --                  as an obligation, the same treatment the wire clause gives `wire < W`.
    --      `dischargeSlotR` decides closed offsets against closed widths numerically, so the
    --      closed case is decided, not weakened.
    -- THE CONSUMER RULE.  A unit that writes NOTHING and reads a band based at one of its
    --      own formals does not own that band — its caller does.  Its reads are therefore not
    --      checked HERE; they are checked at every CALL SITE by `uncoveredCallReads`, which is
    --      the DUAL and is what makes this a TRANSFER rather than an exemption.
    unless consumers.contains nm do
      for (k, sym) in uncoveredReads bandTbl consumers body do
        if !sym then throw (.slotReadBeforeWrite nm k)
        else obls := obls ++ [{ gadget := nm, wire := k, width := cw, binders := [] }]
    -- (1c) FIRST COME, FIRST SERVE.  Consecutive slots differ by exactly one.  Compared
    --      through `normE`, so `cb+i+1` and `cb+(i+1)` are the same slot and a genuine gap is not
    --      hidden by a spelling.
    let ordered := slotsInOrder body
    -- FIRST COME, FIRST SERVE STARTS AT ZERO.  Consecutiveness alone let a unit begin at 8.
    match ordered.head? with
    | some first =>
        -- strip the unit's OWN base, the same way the width comparison does: the program's
        -- slots carry `qubits + k`, a gadget's carry `k` outright.
        let f0 := match first, cw with
          | .add b1 e1, .add b2 _ => if b1 == b2 then e1 else first
          | _, _ => first
        if closedE f0 && f0.eval [] [] != 0 then throw (.slotsDoNotStartAtZero nm f0)
    | none => pure ()
    -- **(1c) NOW RUNS OVER REGIONS, NOT POINTS — §7c.**  `slotsInOrder` had no `.call` arm,
    --      so a callee-owned band was an invisible GAP and two literal `measure`s straddling one
    --      were required to differ by `+1`.  That is the half of the joint unsatisfiability
    --      (1b)'s repair does NOT cover, and `gLoop4Step` is the witness: `lookupPP` +
    --      `gidneyCompare` own `(2^w4−w4)+f+1` slots between its two literal regions.
    --      A region's successor must start where it ENDS (`base + width`), and a `measure` is a
    --      region of width `1` — so on a unit that delegates nothing this is the OLD rule,
    --      character for character.
    let regions := recBandsHere bandTbl consumers body
    for (a, b) in regions.zip (regions.drop 1) do
      let want := normE (.add a.base a.width)
      -- AN EXACT COLLISION IS NOT AN ORDERING FAULT, AND (1d-ii) OWNS IT.  `rel(4); rel(4)`
      --   now has two REGIONS at the same base, which this clause would report as
      --   `slotOutOfOrder` — a true but WRONGLY-ATTRIBUTED refusal, and `ParserCheck` §11's
      --   control demands `recOriginsCollide`.  Skipping identical bases here leaves the
      --   diagnosis to the clause that names it.  Nothing escapes: a duplicated `measure` is
      --   `slotWrittenTwice` (above) and a duplicated CALL is `recOriginsCollide` (below).
      if normE b.base == a.base then pure ()
      else if normE b.base != want then
        -- REFUSE ONLY WHAT IS DECIDED.  Both endpoints closed ⟹ arithmetic, and every refusal
        --   the point-wise rule used to make is one of these (a literal `measure` chain has
        --   `width = 1` throughout).  A symbolic straddle is left alone rather than refused,
        --   because `normE` COLLECTS NO LINEAR COMBINATION: `…+2·ell+1+ell+1` and `…+3·ell+2`
        --   denote the same slot and it cannot see it.  That is strictly MORE detection than
        --   before, where a call contributed nothing at all — never a false refusal.
        if closedE want && closedE b.base then throw (.slotOutOfOrder nm want b.base)
        else if a.via.isEmpty && b.via.isEmpty then throw (.slotOutOfOrder nm want b.base)
    -- (1d) THE RECORD BASE IS ANCHORED, ACROSS CALLS -- which (1c) structurally COULD NOT
    --      do, because `slotsInOrder` has no `.call` arm.  Ordered AFTER (1c) so that §9's
    --      control stays attributable to `slotsDoNotStartAtZero`: on an input both clauses can
    --      see, the older and narrower one must be the one that fires.
    let origs := recOriginsX recBase [] [] [] body
    -- (1d-0) A unit that owns records must declare a classical width.  `measSites` has no
    --        `.call` arm, so a delegating unit such as `gidneyMeasReverse[q: 3·n](n, cb)` —
    --        responsible for all `n` record slots — is caught here, through its origins.  `c:`
    --        defaults to `0` (`parseGadgetHead`).  The test is syntactic (`cw == .lit 0`) rather
    --        than `closedE`-guarded, because the declarations here are symbolic (`c: cb+n`) and a
    --        value test would skip exactly the units that need it.
    unless origs.isEmpty do
      if cw == .lit 0 then throw (.undeclaredRecords nm (measSites body + origs.length))
    -- (1d-i) AN ORIGIN UNDER A LOOP MUST BE INDEXED BY THAT LOOP.  `for 0 <= i < n:
    --        measure i -> c[0]` used to pass EVERY clause — `recWrites` sees one site, so
    --        `slotWrittenTwice` cannot fire — while writing one record bit `n` times.  This is
    --        the clause that makes `slotsInOrder`'s "trip `i` writes slot `i`" a checked fact
    --        instead of an assumption, and it closes the SAME hole under `forRangeDown`.
    for o in origs do
      for v in o.loops do
        unless (o.e.freeVars []).contains v do
          throw (.recOriginLoopInvariant nm v o.e)
    -- (1d-ii) TWO ORIGINS THAT CAN BOTH RUN AND NAME THE SAME SLOT COLLIDE.  Compared on
    --        `normE` of the UNSUBSTITUTED expression, so `g(cb+k)` twice inside one loop counts;
    --        skipped across `.ite` arms, which are alternatives.  Collisions only — see
    --        `Err.recOriginsCollide` for why the partition itself is out of reach.
    for i in List.range origs.length do
      for j in List.range origs.length do
        if i < j then
          match origs[i]?, origs[j]? with
          | some o, some o' =>
              if sameBranch o.path o'.path && normE o.e == normE o'.e then
                throw (.recOriginsCollide nm (normE o.e))
          | _, _ => pure ()
    -- (1d-iii) THE BASE ITSELF.  `firstOriginsX` yields one candidate per executable branch, so
    --        a compile-time `if` no longer hides its else-arm's opening slot behind the then-arm's.
    match origs with
    | [] => pure ()
    | _ =>
        match ownBase with
        | .ambiguous => throw (.recBaseAmbiguous nm)
        | .literal =>
            for o in firstOriginsX recBase [] [] body do
              let first := normE (o.e.subst o.bs)
              unless first == .lit 0 do throw (.recBaseDoesNotStartAtBase nm first (.lit 0))
        | .at b0 =>
            let b := normE b0
            for o in origs do
              unless basedAt b o.e do throw (.recBaseNotOwn nm o.e b)
            for o in firstOriginsX recBase [] [] body do
              let first := normE (o.e.subst o.bs)
              unless first == b do throw (.recBaseDoesNotStartAtBase nm first b)
    blocks := blocks + embedSites body
    -- (2) records: a body that measures must DECLARE a classical width, and a closed declaration
    --     must cover the sites.  `c:` defaults to `0`, so without the first clause a program that
    --     measures would pass by saying nothing.
    let sites := measSites body
    if closedE cw then
      let k := cw.eval [] []
      if 0 < sites && k == 0 then throw (.undeclaredRecords nm sites)
      if k < sites then throw (.tooManyRecords nm k sites)
    -- (2b) SLOTS, AGAINST THE DECLARED CLASSICAL WIDTH — the same treatment wires get.
    for (bs, slot0) in slotExprsB [] body do
      -- compare LOCAL index against LOCAL width: both carry the same base, so strip it.
      let (slot, cwL) := match slot0, cw with
        | .add b1 e1, .add b2 e2 => if b1 == b2 then (e1, e2) else (slot0, cw)
        | _, _ => (slot0, cw)
      let cw := cwL
      if closedE slot && closedE cw then
        let sv := slot.eval [] []
        let dv := cw.eval [] []
        if sv < dv then decided := decided + 1
        else throw (.slotOutOfWidth nm slot cw sv dv)
      else if (dischargeWire bs slot cw).isSome then
        decided := decided + 1
      else if closedE cw then
        -- A CLOSED WIDTH ADMITS NO OBLIGATION.  `c: 1` says there is exactly ONE slot; a slot
        -- expression that cannot be shown below it is WRONG, not deferred.  Deferring it is what
        -- let `measurePhase[c: 1]` write `c[rec+i]` for `i < n` — the check fired and then filed
        -- the violation as future work.  A symbolic WIDTH still yields an obligation (below),
        -- because there the bound genuinely depends on a parameter.
        throw (.slotOutOfWidth nm slot cw 0 (cw.eval [] []))
      else
        obls := obls ++ [{ gadget := nm, wire := slot, width := cw, binders := bs }]
    -- (3) wires, UNDER THE BINDERS IN SCOPE
    for (bs, wire) in wireExprsB recBase [] body do
      if closedE wire && closedE w then
        let wv := wire.eval [] []
        let dv := w.eval [] []
        if wv < dv then decided := decided + 1
        else throw (.wireOutOfWidth nm wire w wv dv)
      else if (dischargeWire bs wire w).isSome then
        decided := decided + 1
      else
        obls := obls ++ [{ gadget := nm, wire := wire, width := w, binders := bs }]
  return { decided := decided, obligations := obls, placed := placed, atIdentity := atId
         , blocks := blocks }

/-- Convenience: parse and check in one step. -/
def parseChecked (src : String) : Except String ProgFile := do
  let f ← parseFile src
  -- SURFACE -> PHYSICAL for the program's record-base arguments (§9.6).  It happens HERE
  -- and not in `parseFile` because it needs `recBaseTable`, a FIXPOINT over the gadget list
  -- that cannot be computed until every gadget is read.  `parseChecked` is documented above
  -- as the only door into this tree, so no consumer sees the unresolved form.
  let f := resolveRecArgs f
  match checkFile f with
  | .error e => throw e.pretty
  | .ok _    => return f

/-! ## §8 `seq` normalisation

`Circ.seq` associativity is the one thing no printer/parser pair can recover: a chain prints flat.
`nSeq` is the right-nested normal form both sides are compared under. -/

/-- Right-nested append.  Structural on the first argument. -/
def appendSeqS : Circ → Circ → Circ
  | .seq x y, z => .seq x (appendSeqS y z)
  | x,        z => .seq x z

/-- THIS MUST NOT BE `partial`.  A `partial def` is opaque to the kernel, so **no theorem about
    it closes by `rfl`** — and `Exercise/ProgramsQ.lean` §2's five gadget-agreement theorems are
    exactly `nSeq d.body == nSeq e.body := rfl`.  Measured: with `nSeq` partial they fail with
    "Not a definitional equality". Written structurally, via `appendSeqS`. -/
def nSeq : Circ → Circ
  | .seq a b => appendSeqS (nSeq a) (nSeq b)
  | .cif c b => .cif c (nSeq b)
  | .cifPar v n c q b => .cifPar v n c q (nSeq b)
  | .ctrl c b => .ctrl c (nSeq b)
  | .embed o b => .embed o (nSeq b)
  | .ite p a b => .ite p (nSeq a) (nSeq b)
  | .forRange v lo hi b => .forRange v lo hi (nSeq b)
  | .forRangeH v lo hi b => .forRangeH v lo hi (nSeq b)
  | .forRangeDown v hi b => .forRangeDown v hi (nSeq b)
  | c => c

end Exercise.Parser
