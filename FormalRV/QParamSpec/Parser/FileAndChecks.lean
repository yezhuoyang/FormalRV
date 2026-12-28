import FormalRV.QParamSpec.Parser.StatementsAndSpecs

/-!
# The file reader and the declaration checks

The whole-file reader `parseFile`; the checks that make `q:`, `c:` and call names binding (every
call resolves at the declared arity, no body has more measurement sites than its `c:` declares,
every wire expression is compared with the enclosing `q:`, decided by the affine discharge when the
obligation is affine in one binder and returned as an obligation otherwise); the record base and the
record band across calls, where a call is a record origin; `checkFile` and the consumers' entry
point `parseChecked`, so the file's whole reader sits in this part; and the right-nested normal form
`nSeq` under which a printed and a parsed `Circ.seq` chain are compared.
-/

namespace Exercise.Parser

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.Core (normE)
open FormalRV.QParamSpec.Core (CmpOp SProp SpecDecl DefBody DefineDecl dimVar)

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-- Parse a whole `.prog` file. -/
partial def parseFile (src : String) : Except String ProgFile := do
  let lines := (src.splitOn "\n").map (fun l => l.replace "\r" "")
  let mut f : ProgFile := {}
  let mut ls := lines
  -- Pre-scan the `define` names.  `GRAMMAR.md` §5 admits calls to earlier `define`s only,
  -- and the table below is therefore built as a prefix.  Knowing all the names in advance is what
  -- lets a call to a later one be reported as an ordering error (`specDefineForwardRef`) instead
  -- of as "undeclared" — two different fixes, and the message has to name the right one.
  let mut defNames : List String := []
  for l in lines do
    let t := (stripComment l).trimAscii.copy
    -- `program <name>[…]` is the grammar's form (`GRAMMAR.md:518`: "program blocks are
    --   Named, and the name binds the spec").  Matching only `program[` walked pass 1 past a named
    --   header into the body — `unknown header line: program shor[q: rec + m, c: m]:`.
    if t.startsWith "program[" || t.startsWith "program " || t.startsWith "gadget " then break
    if t.startsWith "define " then
      let hd := (drp t 7).trimAscii.copy
      match (hd.toList.zipIdx.filter (fun p => p.1 == '(')).head?.map Prod.snd with
      | some i => defNames := defNames ++ [(String.ofList (hd.toList.take i)).trimAscii.copy]
      | none   => pure ()
  -- ── pass 1: header (`params` / `arrays` / `define` / `map`) ──
  let mut nHdr := 0
  -- True while the current logical header line is a `define`/`amps` this reader skips.
  --   `QParamParser` owns the `define` column now; this reader keeps `requires` only.
  let mut inSkipped := false
  for l in lines do
    let t := (stripComment l).trimAscii.copy
    -- `program <name>[…]` is the grammar's form (`GRAMMAR.md:518`: "program blocks are
    --   Named, and the name binds the spec").  Matching only `program[` walked pass 1 past a named
    --   header into the body — `unknown header line: program shor[q: rec + m, c: m]:`.
    if t.startsWith "program[" || t.startsWith "program " || t.startsWith "gadget " then break
    -- Accumulate, not replace: with `use` a file legitimately sees two `params` lines (the
    --   used file's and its own).  Assigning dropped the first, so `DJ.prog` lost
    --   `primer`'s `theta, phaseNum, phaseDen`.
    if t.startsWith "params "  then
      inSkipped := false
      f := { f with params  := f.params ++ (splitCommas (drp t 7)).filter (fun x => !f.params.contains x) }
    -- `code` / `witness` — the program's own compilation target and its own legal
    --   Parameter setting.  They were readable only in the `.qppm` and writable nowhere.
    --   16 of the 22 shipped artifacts open with `code surface d=3`; no `.prog` declared it,
    --   so the artifact carried a fact its source did not and could not be the compilation of
    --   it — `progc --check` reported 16 differs whose entire divergence was that prologue.
    --   The artifact's own comment states the rule this arm implements: *"Declared by the
    --   Source, not by the invocation."*
    --   Skipped here, not parsed, exactly as `define`/`amps` are: this reader builds a
    --   `Circ`, and neither declaration is part of one.  They are carried to the artifact by
    --   the emitter, which copies the source's preamble verbatim.  Refusing them (the old
    --   behaviour, via the `unknown header line` fall-through) made every `.prog` that
    --   declares its own code unparseable, which is why the declaration lived only downstream.
    else if t.startsWith "code " || t.startsWith "witness " then
      inSkipped := false
    else if t.startsWith "arrays "  then
      inSkipped := false
      f := { f with arrays  := f.arrays ++ (splitCommas (drp t 7)).filter (fun x => !f.arrays.contains x) }
    -- A `define` sees only the `define`s above it (`f.defines`), and its refusals accumulate
    --   into `f.defineErrs` rather than being thrown — see the `Err` §1c header.
    -- **Skipped, not parsed.**  This reader's `GExpr` has no `Σ`, no `sqrt`, no `⊕`, and its
    --   only conditional tests `<` — the corpus `define`s use every one of them, so parsing them
    --   could only ever refuse (`define binom`, `define bit` did exactly that).  The column is
    --   read by `QParamParser`/`qparmspec_defs`.
    else if t.startsWith "define " then
      inSkipped := true
    -- `amps` is still skipped as a `Circ` declaration, but its names are now kept — see
    --   `ProgFile.amps`.  Seven corpus files declare `amps α`, and `primer.prog` (which the
    --   others `use`) is one of them.
    else if t.startsWith "amps " then
      inSkipped := true
      let ns := FormalRV.QParamSpec.QParamSpec.Parser.parseNameList (drp t 5)
      f := { f with amps := f.amps ++ ns.filter (fun x => !f.amps.contains x) }
    else if t.startsWith "map "     then
      inSkipped := false
      f := { f with maps := f.maps ++ [← parseMapDef t] }
    -- The old header lines are gone.  A program declares its widths in the same bracket form
    -- as a gadget (`program[q: …, c: …]:`), because it is one — `checkFile` puts it through the
    -- identical width and slot checks, and two spellings for one declaration is one too many.
    else if t.startsWith "qubits " || t.startsWith "records " then
      throw s!"`qubits`/`records` header lines are gone — declare them like a gadget: \
               `program[q: <expr>, c: <expr>]:`"
    -- **A `spec` block in header position is refused — it used to vanish.**
    --   Pass 2 begins at `lines.drop nHdr`, i.e. at the first `gadget`/`program` line, so a
    --   `spec <unit>:` written above that line can never be read.  It was not refused either: the
    --   fall-through below is guarded by `!inSkipped`, and any preceding `define`/`amps` latches
    --   that flag true.  The file therefore parsed clean with the whole block gone — a spec that
    --   claims nothing, silently.
    --   The five shipped files escaped by accident of ordering, not by design: each happens to
    --   end its header with a `map` line, which clears the flag.  The design corpus is already in
    --   the vulnerable shape — `DJ`, `Grover`, `MeasAdder` and `Lookup` all end their
    --   headers with a `define`.  Tested by `ParserCheck.lean`'s header-spec control, which
    --   discriminates: the vulnerable shape must refuse and the legal placement must still be
    --   Accepted *with its spec present*.
    else if t.startsWith "spec " then
      throw s!"a `spec` block must come AFTER the unit it is about — this one sits in the HEADER, \
               above the first `gadget`/`program` line, where the reader would never see it.  \
               Move it below its unit; got: {t}"
    -- a wrapped `define` continues onto the next line; `inSkipped` is that rule.
    else if !t.isEmpty && !inSkipped then throw s!"unknown header line: {t}"
    nHdr := nHdr + 1
  ls := lines.drop nHdr
  -- ── pass 2: gadget blocks, then the program ──
  let mut sawProgram := false
  while !ls.isEmpty do
    match ls with
    | [] => break
    | l :: rest =>
      -- A block header wraps too, and pass 2 does not go through `parseBlock`.
      let t0 := (stripComment l).trimAscii.copy
      let (t, rest) :=
        if opensUnit t0 then joinHeaderLine t0 rest else joinOpenBrackets t0 rest
      if t.isEmpty then ls := rest
      else if t.startsWith "program " then
        -- Named program.  Same bracket reader as a gadget; the name binds the spec block.
        let after := (drp t 8).trimAscii.copy
        let some iOpen := (after.toList.zipIdx.filter (fun q => q.1 == '[')).head?.map Prod.snd
          | throw s!"a named `program` needs a width bracket — `program <name>[q: …]:`; got: {t}"
        let nm := (String.ofList (after.toList.take iOpen)).trimAscii.copy
        unless isIdent nm do
          throw s!"`{nm}` is not a name a `program` may take (`GRAMMAR.md` §4); got: {t}"
        let brackets := drpR (String.ofList (after.toList.drop iOpen)) 1
        let (_, _, w, cw) ← parseGadgetHead ("gadget " ++ nm ++ brackets ++ "():")
        let (c, rem) ← parseBlock f.maps 1 rest
        if c == Circ.skip then throw s!"the `program {nm}[…]:` block is empty"
        -- Accumulated, not assigned.  A second block used to replace the first silently
        --   (`GE2021.prog` declares two).  `programs` keeps them all; the legacy
        --   `prog`/`qubits`/`records`/`progName` fields are set from the first, below.
        if (f.programs.any (fun d => d.name == nm)) then
          throw s!"`program {nm}[…]:` is declared twice — unit names are unique within a file"
        f := { f with programs := f.programs ++ [{ name := nm, qubits := w, records := cw,
                                                   body := c }] }
        sawProgram := true
        ls := rem
      else if t.startsWith "program[" then
        -- The same bracket reader as a gadget.  `parseGadgetHead` wants a `gadget NAME[…](…):`
        -- shape, so the program is handed to it as the zero-parameter gadget it effectively is.
        let (_, _, w, cw) ← parseGadgetHead ("gadget program" ++ drpR (drp t 7) 1 ++ "():")
        let (c, rem) ← parseBlock f.maps 1 rest
        if c == Circ.skip then throw "the `program[…]:` block is empty"
        if sawProgram then
          throw "`program[…]:` is the SECOND program block in this file"
        f := { f with programs := f.programs ++ [{ name := "program", qubits := w,
                                                   records := cw, body := c }] }
        sawProgram := true
        ls := rem
      else if t.startsWith "gadget " then
        let (nm, ps, w, cw) ← parseGadgetHead t
        let (bodyC, rem) ← parseBlock f.maps 1 rest
        if bodyC == Circ.skip then throw s!"gadget `{nm}` has an empty body"
        f := { f with gadgets := f.gadgets ++ [{ name := nm, params := ps, width := w,
                                                 cwidth := cw, body := bodyC }] }
        ls := rem
      -- A `spec <unit>:` block.  It may appear before or after the unit it is about; the
      -- unit's existence is checked once the whole file is read (`checkFile`, §7), so a spec on a
      -- gadget declared further down is legal and a spec on a name nothing declares is refused.
      else if t.startsWith "spec " then
        unless t.endsWith ":" do
          throw s!"a spec block opens `spec <unit>:` — the colon is the block opener; got: {t}"
        let unit := (drpR (drp t 5) 1).trimAscii.copy
        if unit.isEmpty then throw "a `spec` block must name its unit: `spec <unit>:`"
        let (inner, rem) := takeIndented 1 rest
        if inner.isEmpty then throw s!"spec `{unit}`: the block is empty"
        -- `self := ""` — a `requires` is not inside any `define`, so every declared `define` is
        --   "earlier" and none of them can be a self-call.
        let ctx : DefCtx := { defs := f.defines, allNames := defNames, self := ""
                            , unit := "spec " ++ unit }
        let (sd, errs) ← (parseSpecBlock ctx f.amps unit inner).run f.defineErrs
        f := { f with specs := f.specs ++ [sd], defineErrs := errs }
        ls := rem
      else throw s!"expected `gadget …:`, `spec …:` or `program[q: …, c: …]:`, got: {t}"
  -- A file of shared cells has no program, and `GRAMMAR.md` names `primer.prog` as
  --   exactly that ("which every other file `use`s").  Demanding a program refused it.
  unless sawProgram || !f.gadgets.isEmpty do
    throw "no `program[q: …, c: …]:` section, and no `gadget` either — the file declares nothing"
  -- Resolve the record base, once, now that the program's qubit width is known.
  -- Slots are written 0-based and private (`c[0]`, `c[i]`); the physical record wire is
  -- `<program qubits> + k`, disjoint from the data band by construction.  Doing it here rather
  -- than at each `c[…]` is what lets a gadget body — parsed before `program[q: …]` is seen — use
  -- the same 0-based spelling as the program.
  -- The base resolves differently for the program and for a gadget, and the asymmetry is the
  -- encapsulation:
  --   * The program owns the device, so its `c[k]` is the physical record wire `qubits + k`.
  --     Records sit immediately above the data band, disjoint by construction.
  --   * A gadget is shared — the same library entry is inlined into programs of different widths —
  --     so it cannot know any program's `qubits`.  Its `c[k]` is `k` in its own 0-based namespace,
  --     and a gadget instantiated more than once takes an explicit base parameter, which the
  --     caller supplies.  That is allocation, and it is the caller's job.
  -- Each program resolves its own base.  `c[k]` is wire `<that program's qubits> + k`, and
  -- with two programs in one file the two bases genuinely differ, so the substitution is per
  -- program rather than once over a single `prog`.
  f := { f with programs := f.programs.map (fun (d : ProgramDecl) =>
                  { d with body    := d.body.substE [(recBaseVar, d.qubits)]
                         , records := d.records.subst [(recBaseVar, d.qubits)] })
              , gadgets := f.gadgets.map (fun d =>
                  { d with body := dropRecBase d.body, cwidth := dropRecBaseE d.cwidth }) }
  -- The legacy fields are the first program.  Every consumer that reads `f.prog` predates
  -- multi-program files and means "the program"; on the single-program files that is exactly what
  -- it still is, and on `GE2021.prog` it is `ge2021Ideal`, the one its `spec` calls the
  -- headline.  `f.programs` is the complete list and is what `checkFile` walks.
  match f.programs.head? with
  | none   => return f
  | some d => return { f with prog := d.body, qubits := d.qubits, records := d.records
                            , progName := d.name }

/-! ## §7 The declaration checks — what makes `q:` / `c:` / call names more than decoration -/

/-- Placed-block sites (`Circ.embed`, written `@ shift(e):`). -/
partial def embedSites : Circ → Nat
  | .embed _ b            => 1 + embedSites b
  | .seq a b | .ite _ a b => embedSites a + embedSites b
  | .cif _ b | .ctrl _ b | .cifPar _ _ _ _ b => embedSites b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => embedSites b
  | _                     => 0

/-- **Every slot expression, under the binders in scope** — the classical counterpart of
    `wireExprsB`, and the thing whose absence let `c: 1` stand on a gadget that writes `n` slots.

    `c: K` means the same as `q: W`: the top of the index range, not a count.  `checkFile`
    compares every slot against it exactly as it compares every wire against `q:` — closed cases
    decided, symbolic ones returned as obligations.  Counting measurement sites (which is all the
    old `Err.tooManyRecords` did) cannot catch this: a loop is one site and `n` slots. -/
partial def slotExprsB (bs : List (String × GExpr)) : Circ → List (List (String × GExpr) × GExpr)
  | .measure _ c => [(bs, c)]
  | .cif c b     => (bs, c) :: slotExprsB bs b
  | .cifPar v n c _ b => ((v, n) :: bs, c) :: slotExprsB bs b
  | .ctrl _ b | .embed _ b => slotExprsB bs b
  | .ite _ a b | .seq a b => slotExprsB bs a ++ slotExprsB bs b
  | .forRange v _lo hi b | .forRangeH v _lo hi b => slotExprsB ((v, hi) :: bs) b
  | .forRangeDown v hi b => slotExprsB ((v, hi) :: bs) b
  | _ => []

/-- **Record slots written**, as the expressions they are written as.  A `measure q -> c[k]`
    writes `k`.  A slot inside a loop is counted once here — the loop body is one site — which
    is why a slot written inside a loop is one write, not one per trip.

    Not `partial`: every arm recurses on a direct subterm, so structural recursion accepts it and
    the equation lemmas exist.  The invariant "no placement, anywhere, changes the slots a circuit
    writes" is stated by induction on it. -/
def recWrites : Circ → List GExpr
  | .measure _ c => [c]
  | .seq a b | .ite _ a b => recWrites a ++ recWrites b
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => recWrites b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => recWrites b
  | _ => []

/-- **Record slots read** — every `when c[k]:`.  Not `partial`, for the same reason as
    `recWrites` above: the invariant is stated by induction, so the equations must exist. -/
def recReads : Circ → List GExpr
  | .cif c b => c :: recReads b
  | .cifPar _ _ c _ b => c :: recReads b
  | .seq a b | .ite _ a b => recReads a ++ recReads b
  | .ctrl _ b | .embed _ b => recReads b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => recReads b
  | _ => []

/-- **Slots are assigned first-come-first-serve, and the checker says so.**

    The owner's rule: a classical bit is used once, and the indices grow `0, 1, 2, …` in time
    order.  So the slot a `measure` writes is not a free choice — it is determined by how many
    measurements precede it, and writing anything else is an error rather than a different layout.

    This returns the slot expressions in execution order.  `checkFile` then requires consecutive
    slots to differ by exactly one, which is the whole rule: contiguous, ascending, no reuse, no
    gaps.  A unit may start at any base (`cb` in MeasAdder) because a gadget cannot know how many
    measurements ran before it was called — the base is what the caller threads.

    A loop contributes its body once, symbolically.  `for 0 <= i < n: measure q -> c[i]` is the
    rule satisfied exactly: trip `i` is the `i`-th measurement and writes slot `i`. -/
partial def slotsInOrder : Circ → List GExpr
  | .measure _ c => [c]
  | .seq a b | .ite _ a b => slotsInOrder a ++ slotsInOrder b
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => slotsInOrder b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => slotsInOrder b
  | _ => []

/-- **Is every read preceded by its write?**  Walks the term in execution order carrying the
    set of slots written so far, and reports the first `when c[k]:` whose slot was never written.

    This is what makes `when` mean what it says.  Before the classical register was written down,
    `when q:` re-measured a qubit, so a `when` with no preceding `measure` was not an error — it
    just measured whatever was on the wire.  A read of an unwritten record is now a genuine defect:
    records start at |0>, so it is a branch that can never be taken. -/
partial def firstUnwrittenRead (wr : List GExpr) : Circ → Option GExpr
  | .measure _ _ => none
  | .cif c b => if wr.contains c then firstUnwrittenRead wr b else some c
  | .cifPar _ _ c _ b => if wr.contains c then firstUnwrittenRead wr b else some c
  | .seq a b =>
      match firstUnwrittenRead wr a with
      | some e => some e
      | none   => firstUnwrittenRead (wr ++ recWrites a) b
  | .ite _ a b =>
      match firstUnwrittenRead wr a with | some e => some e | none => firstUnwrittenRead wr b
  | .ctrl _ b | .embed _ b => firstUnwrittenRead wr b
  -- a loop's body may read what an earlier trip wrote, so its own writes are in scope
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b =>
      firstUnwrittenRead (wr ++ recWrites b) b
  | _ => none

/-- A measurement site count.  Loops count once: this is a property of the text, not of a trip. -/
def measSites : Circ → Nat
  | .measure _ _ => 1
  | .seq a b | .ite _ a b => measSites a + measSites b
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => measSites b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => measSites b
  | _ => 0

/-- Every wire-position expression of a term, **with the loop binders in scope at that position**
    and their upper bounds.  The binders are what makes the `q:` check more than a syntactic
    comparison: `base+i < base+n` is not a fact about `i`, it is a fact about `i` under `i < n`,
    and a walk that drops the binder can never discharge it.

    `forRangeDown v hi` binds `v` with the same upper bound `hi` (it runs `hi-1 … 0`), so it is
    treated identically here. -/
partial def wireExprsB (rb : String → Option Nat) (bs : List (String × GExpr)) :
    Circ → List (List (String × GExpr) × GExpr)
  | .X q | .H q => [(bs, q)]
  | .Rz q _ => [(bs, q)]
  | .CX a b => [(bs, a), (bs, b)]
  | .CCX a b c => [(bs, a), (bs, b), (bs, c)]
  -- **A record index is not a wire position**, and treating it as one manufactured
  -- Obligations nobody could ever discharge.  `Circ.wires` does merge the two index spaces, but the
  -- declared `q:` is the top of the qubit band and records sit at or above it by construction — so
  -- `slot < q:` is false the moment the convention holds.  Measured before this fix: 22 such
  -- obligations across the five `.prog` files, including the hard-false `rec+m < rec+m` on Shor
  -- (no binders, so not even a parameter point could rescue it).
  -- `Exercise/Core/WireCensus.lean:87` has always made this exclusion (`| .measure q _ => [q]`);
  -- `wireExprsB` never got it.
  | .measure q _ => [(bs, q)]
  | .cif _ b => wireExprsB rb bs b
  | .cifPar v n _ _ b => wireExprsB rb (bs ++ [(v, n)]) b
  | .ctrl c b => (bs, c) :: wireExprsB rb bs b
  | .embed _ b => wireExprsB rb bs b
  | .seq a b | .ite _ a b => wireExprsB rb bs a ++ wireExprsB rb bs b
  | .forRange v _ hi b | .forRangeH v _ hi b => wireExprsB rb (bs ++ [(v, hi)]) b
  | .forRangeDown v hi b => wireExprsB rb (bs ++ [(v, hi)]) b
  -- …and the same exclusion at a call: the argument sitting at the callee's record-base
  -- position is a slot base, not a wire.  This is the one that made Shor's `rec+m < rec+m`.
  | .call n args _ =>
      let bad := rb (if isRev n then dropRev n else n)
      (args.zipIdx).filterMap (fun (a, i) =>
        if bad == some i then none else some (bs, a))
  | _ => []

/-- Every wire-position expression, binders discarded. -/
def wireExprs (c : Circ) : List GExpr := (wireExprsB (fun _ => none) [] c).map Prod.snd

/-- Gadget names a term calls. -/
partial def callsOf : Circ → List String
  | .call n _ _ => [n]
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => callsOf b
  | .seq a b | .ite _ a b => callsOf a ++ callsOf b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => callsOf b
  | _ => []

/-- Calls, with the argument count and the placement at each site. -/
partial def callSites : Circ → List (String × Nat × MapExpr)
  | .call n args m => [(n, args.length, m)]
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => callSites b
  | .seq a b | .ite _ a b => callSites a ++ callSites b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => callSites b
  | _ => []

/-- **Is this gadget reversible, transitively?**  `Circ.reverseOk` answers it for one body;
    a body that calls is only as reversible as everything it reaches, so this closes over the
    call graph.  `fuel` bounds the walk — a cyclic gadget set returns `false` rather than
    diverging, which is the safe direction (it refuses an `uncompute`, it does not admit one).

    This is the obligation `Circ.inv` could not discharge.  As a node it sat over an arbitrary
    term; deciding `reverseOk` for it meant deciding what that term would become after
    instantiation at a symbolic `n`, which no traversal can do.  As a modifier on a call the
    question is finite and local: name the callee, close over the graph, decide. -/
partial def reverseClosureOk (gs : List GadgetDecl) : Nat → String → Bool
  | 0, _ => false
  | fuel + 1, nm =>
      match gs.find? (fun d => d.name == nm) with
      | none   => false
      | some d =>
          d.body.reverseDOk
            && (callsOf d.body).all (fun c =>
                 reverseClosureOk gs fuel (if isRev c then dropRev c else c))

/-- A residual well-formedness obligation the checker could not decide.  Returned as data, never
    assumed: `holds` is the `Prop` it stands for, so a later lane can discharge it. -/
structure WireObligation where
  gadget  : String
  wire    : GExpr
  width   : GExpr
  /-- The loop binders in scope, outermost first, with their upper bounds.  An obligation whose
      statement drops them is not the obligation the program actually owes. -/
  binders : List (String × GExpr) := []
  deriving Repr, DecidableEq

/-- `∀ x₀ < n₀, ∀ x₁ < n₁, …, wire < W` — the meaning of a residual obligation under its binders.
    Written out rather than hand-waved: an obligation whose statement is not a `Prop` cannot be
    discharged by anyone later. -/
def underBinders (aenv : ArrEnv) : VarEnv → List (String × GExpr) → GExpr → GExpr → Prop
  | env, [],           wire, w => wire.eval env aenv < w.eval env aenv
  | env, (v, n) :: bs, wire, w =>
      ∀ x, x < n.eval env aenv → underBinders aenv ((v, x) :: env) bs wire w

/-- What a residual obligation means. -/
def WireObligation.holds (o : WireObligation) : Prop :=
  ∀ env aenv, underBinders aenv env o.binders o.wire o.width

/-- What the checker found. -/
structure CheckReport where
  /-- Wire bounds decided (both sides closed, and the wire really is below the width). -/
  decided    : Nat
  /-- Wire bounds left as obligations, because a side is symbolic. -/
  obligations : List WireObligation
  /-- The placement ledger.  Call sites whose map is not the identity — i.e. where the wiring
      is genuinely carried by the map — against sites at `@ id()`, where the callee's local wires
      land where they lie and the placement (if any) rides in a wire-valued parameter instead.
      Reported as a number so the debt is visible and pinnable, not as a silence. -/
  placed     : Nat
  atIdentity : Nat
  /-- Placed blocks (`@ shift(e):`, i.e. `Circ.embed`).  A block placement is carried by a map by
      construction — there is no parameter to smuggle it through — so this column is the one that
      is currently non-zero, and it is non-zero only in Shor. -/
  blocks     : Nat
  deriving Repr, Inhabited

/-- Is this expression closed (no variables, no array reads)? -/
private def closedE (e : GExpr) : Bool := (e.freeVars []).isEmpty && e.arrSyms.isEmpty

/-! ### The affine discharge — what makes `q:` decide rather than defer

A wire obligation is `wire < W` under the loop binders in scope.  The overwhelmingly common shape
in real programs is *affine in one binder*: `base + i` under `i < n` against `q: base + n`, or
`3·i + 1` under `i < n` against `q: 3·n`.  Both are decidable, and deciding them is the whole point
of writing the width down. -/

/-- Split `e` as `c·v + k` with `k` free of `v`.  `none` if `e` is not affine in `v` (a `sub`,
    `div`, `mod`, `pow` or `idx` mentioning `v`, or a non-literal coefficient).
    `sub` is refused even when it looks harmless: ℕ truncation makes `a - b + b = a` false, the
    same trap `Core/PlacementLimit.lean` §3 turns on. -/
partial def affineIn (v : String) (e : GExpr) : Option (Nat × GExpr) :=
  if !(e.freeVars []).contains v then some (0, e) else
  match e with
  | .var s   => if s == v then some (1, .lit 0) else none
  | .lit _   => some (0, e)
  | .add a b => do
      let (c₁, k₁) ← affineIn v a
      let (c₂, k₂) ← affineIn v b
      return (c₁ + c₂, normE (.add k₁ k₂))
  | .mul a b =>
      match affineIn v a, affineIn v b with
      -- one side must be v-free and a literal, or the product is not affine
      | some (0, ka), some (cb, kb) =>
          match ka with
          | .lit m => some (m * cb, normE (.mul ka kb))
          | _      => none
      | some (ca, ka), some (0, kb) =>
          match kb with
          | .lit m => some (ca * m, normE (.mul ka kb))
          | _      => none
      | _, _ => none
  | _ => none

/-- **The arithmetic of the affine discharge, proved.**  `c·v + k < c·b + j` whenever `v < b`,
    `1 ≤ c` and `k < c + j`.  Every case `dischargeAffine` accepts is an instance: `j := k` (then
    `k < c + k` is `0 < c`) covers `base + i < base + n`; `k` literal below `c` covers
    `3·i + 1 < 3·n`.

    **What this does *not* prove, stated so it is not read as more than it is.**  The residual
    trust is `affineIn`: that when it returns `(c, k)` the expression really denotes `c·v + k` at
    every environment.  That is a statement about the extraction, and it is unproved here.  So the
    discharge is "sound arithmetic over an unverified reading of the syntax" — strictly better than
    an unexamined `decide`, strictly weaker than a discharged obligation, and the honest place to
    put the next lane's effort (`affineIn_eval : (affineIn v e = some (c,k)) → ∀ env aenv,
    e.eval env aenv = c * (env-lookup v) + k.eval env aenv`). -/
theorem affine_lt {c v k b j : Nat} (hv : v < b) (hc : 1 ≤ c) (hk : k < c + j) :
    c * v + k < c * b + j := by
  have h1 : c * v + c ≤ c * b := by
    have : c * (v + 1) ≤ c * b := Nat.mul_le_mul_left c hv
    simpa [Nat.mul_add] using this
  omega

/-- Read `W` as `c·b + j` and return `j`.  Structural: `W` must literally be `c·b`, or a sum with
    `c·b` on one side.  Anything cleverer would need symbolic ℕ subtraction, which is exactly the
    unsound direction (`a - b + b = a` is false in ℕ). -/
private def slackOver (cb W : GExpr) : Option GExpr :=
  let W' := normE W
  if W' == cb then some (.lit 0)
  else match W' with
    | .add x y => if normE x == cb then some (normE y)
                  else if normE y == cb then some (normE x)
                  else none
    | _ => none

/-- Try to discharge `wire < W` from one binder.  An instance of `affine_lt`: read `wire` as
    `c·v + k`, read `W` as `c·b + j`, and check `k < c + j`.  The three cases below are the ones
    decidable without an arithmetic decision procedure — `k = j`, both literal, or `k` literal
    below `c` — and each is `affine_lt` at that `j`. -/
def dischargeAffine (wire W : GExpr) (v : String) (b : GExpr) : Option String := do
  let (c, k) ← affineIn v wire
  if c == 0 then none else
  let cb := normE (.mul (.lit c) b)
  let j ← slackOver cb W
  let ok :=
    if normE k == j then true                                    -- k < c + k  ⇔  1 ≤ c
    else match normE k, j with
      | .lit m, .lit n => m < c + n                              -- both literal: decide
      | .lit m, _      => m < c                                  -- k < c ≤ c + j
      | _,      _      => false
  if ok then
    some s!"affine: {c}·{v}+{k.pretty} < {c}·{b.pretty}+{j.pretty}, from {v} < {b.pretty}"
  else none

/-- Soundness of the binder-free rule: a wire strictly below the width by a positive literal
    slack needs no binder at all.  `n < n+1` is the shape (`djOracle`'s target wire against
    `q: n+1`). -/
theorem slack_lt {w j : Nat} (hj : 0 < j) : w < w + j := by omega

/-- Try to discharge `wire < W` with no binder: `W` is `wire + j` for a positive literal `j`. -/
def dischargeSlack (wire W : GExpr) : Option String :=
  match slackOver (normE wire) W with
  | some (.lit j) => if 0 < j then some s!"slack: {wire.pretty} + {j} = {W.pretty}" else none
  | _             => none

/-- Try the binder-free rule, then every binder in scope. -/
def dischargeWire (bs : List (String × GExpr)) (wire W : GExpr) : Option String :=
  match dischargeSlack wire W with
  | some r => some r
  | none   => bs.findSome? (fun (v, b) => dischargeAffine wire W v b)

/-! ## §7b. The record base, across calls

`slotsInOrder` has no `.call` arm, so a unit that measures nothing and delegates everything showed
an empty slot list and the whole classical block was a no-op on it.  That is exactly the shape of
`MeasAdderLegacy.prog`'s and `LookupLegacy.prog`'s top-level program, and it is why a free `cb`
survived every check.  **A call is a record origin**, and its origin is the argument sitting at the
callee's record-base parameter.

What (1d) decides, and what it does not.  Every record origin lies on the `+`/`-` spine of the
unit's base, and four further cases are refused, each with a fixture in `ParserCheck` §11–§12:

  (1d-0) a unit that owns records and declares no `c:`, including a unit that only delegates
         (`measSites` has no `.call` arm);
  (1d-i) a record origin under a loop that does not mention the loop's binder — the same slot on
         every trip, invisible to `slotWrittenTwice` because `recWrites` counts a loop body once;
  (1d-ii) two origins that can both run and open at the same slot;
  (1d-iii) a compile-time `if` whose else arm opens the register somewhere else (`.ite` is not
         flattened into `.seq`).

Not decided: (1d) anchors and de-duplicates the band; it does not partition it.  `g(cb)` followed
by `g2(cb+500)` is accepted, with 499 dead slots, because deciding it needs a symbolic slot count
per callee: `c: K` is a base-relative top of range, `normE` has no ℕ-subtraction rules, and the
partition identity `MeasAdder` satisfies (`cb+1+(n-2) = cb+n-1`) is false without an `n ≥ 2` side
condition the header grammar has no production for. -/

/-- The variable an offset expression is based at -- the left spine of `+`/`-`.
    `sub` is on the spine because the offset may itself be a subtraction: `LookupLegacy.prog` really
    writes `c[cb+2^d-2]`, whose head node is a `.sub`.  In ℕ every offset is ≥ 0, so there is no
    non-negativity left to test; what needs testing is the base. -/
partial def baseVarOf : GExpr → Option String
  | .var v   => some v
  | .add a _ => baseVarOf a
  | .sub a _ => baseVarOf a
  | _        => none

/-- Is `e` based at the already-normalised `b`? -/
partial def basedAt (b : GExpr) (e : GExpr) : Bool :=
  if normE e == b then true
  else match e with
       | .add a _ => basedAt b a
       | .sub a _ => basedAt b a
       | _        => false

/-- Calls with their arguments.  `callSites` keeps only the arity, which is all the arity check
    needed; a record base lives in an argument, so this needs the arguments. -/
partial def callArgSites : Circ → List (String × List GExpr)
  | .call n args _ => [(n, args)]
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => callArgSites b
  | .seq a b | .ite _ a b => callArgSites a ++ callArgSites b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => callArgSites b
  | _ => []

/-- A record origin, with everything clause (1d) needs in order to judge it.

    * `bs`    — the enclosing loop binders at their first-trip value (`lo` ascending, `hi-1`
                descending).  Not the upper bound as in `slotExprsB`/`wireExprsB`: the question
                here is where the first write lands, which is about time, not about range.
    * `loops` — the same binders as names.  An origin that does not mention them writes the same
                slot on every trip; see `Err.recOriginLoopInvariant`.
    * `path`  — the `.ite` branch trail, outermost first.  A compile-time `if` picks one arm, so
                two origins whose paths disagree are alternatives and must not be compared with
                each other; flattening `.ite` like `.seq` would lose this. -/
structure RecOrigin where
  bs    : List (String × GExpr)
  loops : List String
  path  : List Bool
  e     : GExpr
  deriving Repr, DecidableEq

-- `GExpr` has no `Inhabited`, so the `deriving` above cannot produce one and `partial def`
-- needs it.  Written out rather than dropped: the traversals below are `partial`.
instance : Inhabited RecOrigin := ⟨⟨[], [], [], .lit 0⟩⟩

/-- Can two origins both run?  Only if their `.ite` trails agree wherever both are defined. -/
def sameBranch : List Bool → List Bool → Bool
  | [], _ => true
  | _, [] => true
  | a :: p, b :: q => a == b && sameBranch p q

/-- Every record origin of a unit, in execution order, with its loop and branch context. -/
partial def recOriginsX (rb : String → Option Nat) (bs : List (String × GExpr))
    (loops : List String) (path : List Bool) : Circ → List RecOrigin
  | .measure _ c => [⟨bs, loops, path, c⟩]
  | .call n args _ =>
      (match rb (if isRev n then dropRev n else n) with
       | some p => (match args[p]? with | some a => [⟨bs, loops, path, a⟩] | none => [])
       | none   => [])
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => recOriginsX rb bs loops path b
  | .seq a b => recOriginsX rb bs loops path a ++ recOriginsX rb bs loops path b
  | .ite _ a b =>
      recOriginsX rb bs loops (path ++ [true]) a ++ recOriginsX rb bs loops (path ++ [false]) b
  | .forRange v lo _ b | .forRangeH v lo _ b => recOriginsX rb ((v, lo) :: bs) (v :: loops) path b
  | .forRangeDown v hi b => recOriginsX rb ((v, .sub hi (.lit 1)) :: bs) (v :: loops) path b
  | _ => []

/-- Does this term produce a record origin on every path through it?  Conservative: `.cif` and
    `.ctrl` are runtime-conditional and a loop may run zero trips, so none of them counts.  Used
    only to decide whether `firstOriginsX` must keep looking past a `.seq`'s left half — being
    too pessimistic here makes the head check stricter, never weaker. -/
partial def surelyOrigin (rb : String → Option Nat) : Circ → Bool
  | .measure _ _ => true
  | .call n args _ =>
      (match rb (if isRev n then dropRev n else n) with
       | some p => (args[p]?).isSome
       | none   => false)
  | .seq a b => surelyOrigin rb a || surelyOrigin rb b
  | .ite _ a b => surelyOrigin rb a && surelyOrigin rb b
  | .embed _ b => surelyOrigin rb b
  | _ => false

/-- The origins that could be **first in time** — one per executable branch.

    **This is hole (c), closed.**  Clause (1d) used to test `recOriginsB`'s head, and the head
    of a flattened `.ite` is always the then arm's.  A compile-time `if` whose else arm opened the
    register at a different offset was therefore never checked against the unit's base — the
    `basedAt` sweep passed it, because `basedAt` walks the left spine of `+`/`-` and cannot see an
    offset.  Here the two arms are alternatives: both contribute a possible first origin and
    (1d) tests every one of them.

    `.seq` keeps first-wins, so a straight-line body yields the same singleton it always did; it
    only looks past `a` when `a` might produce no origin at all. -/
partial def firstOriginsX (rb : String → Option Nat) (bs : List (String × GExpr))
    (loops : List String) : Circ → List RecOrigin
  | .measure _ c => [⟨bs, loops, [], c⟩]
  | .call n args _ =>
      (match rb (if isRev n then dropRev n else n) with
       | some p => (match args[p]? with | some a => [⟨bs, loops, [], a⟩] | none => [])
       | none   => [])
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => firstOriginsX rb bs loops b
  | .seq a b =>
      let fa := firstOriginsX rb bs loops a
      if surelyOrigin rb a then fa else fa ++ firstOriginsX rb bs loops b
  | .ite _ a b => firstOriginsX rb bs loops a ++ firstOriginsX rb bs loops b
  | .forRange v lo _ b | .forRangeH v lo _ b => firstOriginsX rb ((v, lo) :: bs) (v :: loops) b
  | .forRangeDown v hi b => firstOriginsX rb ((v, .sub hi (.lit 1)) :: bs) (v :: loops) b
  | _ => []

/-- The origins alone, for the base-variable inference below, which has no use for the context. -/
def recOriginsB (rb : String → Option Nat) (bs : List (String × GExpr)) (c : Circ) :
    List (List (String × GExpr) × GExpr) :=
  (recOriginsX rb bs [] [] c).map (fun o => (o.bs, o.e))

/-- The base variable of every origin of a gadget, reads included: a `when c[k]:` at a foreign
    base is the same defect as a write at one. -/
def recBaseVarsOf (rb : String → Option Nat) (d : GadgetDecl) : List (Option String) :=
  let es := (recWrites d.body ++ recReads d.body)
            ++ (callArgSites d.body).filterMap (fun q =>
                 match rb (if isRev q.1 then dropRev q.1 else q.1) with
                 | some p => q.2[p]?
                 | none   => none)
  es.map (fun e => (baseVarOf (normE e)).filter (fun v => d.params.contains v))

/-- **The fixpoint is iterated over a table of data, not a chain of closures — and that is
the whole point.**

It used to build `gs.length + 1` nested closures, each round being `fun nm => … recBaseVarsOf rb d`
with `rb` the round below.  Nothing was memoised, so evaluating the top layer at one name called
the layer beneath it once per call site in that gadget's body — making the cost
`(call sites) ^ (gadgets + 1)`.

The five live files have 11 gadgets and thin bodies, so it merely looked slow-free.
`GE2021.prog` has 35 gadgets, i.e. 36 layers over bodies with several calls each, and
`checkFile` **did not terminate on it** — measured: no result in 10 minutes, localised to the
first `rb` lookup that actually resolves (`wireExprsB` forces one per call site).

A `List (String × Nat)` threaded through the same number of rounds computes the identical fixpoint
in O(rounds × gadgets × call sites): each round reads the previous table instead of re-deriving it.
The iteration count and the meaning are unchanged — only the sharing. -/
def recBaseRoundL (gs : List GadgetDecl) (tbl : List (String × Nat)) : List (String × Nat) :=
  let look : String → Option Nat := fun nm => (tbl.find? (fun q => q.1 == nm)).map Prod.snd
  gs.filterMap (fun d =>
    match recBaseVarsOf look d with
    | []       => none
    | v0 :: vs =>
        if vs.all (fun x => x == v0) then
          (v0.bind (fun v => d.params.findIdx? (fun y => y == v))).map (fun i => (d.name, i))
        else none)

/-- A fixpoint, not a PASS.  `unaryQROMSegCoh` calls itself, and `gidneyAddMeasured` inherits
    its base from a gadget declared eight blocks later -- so neither declaration order nor a
    single pass is enough.  Fuel is `gs.length + 1`; running out leaves `none`, which refuses the
    caller rather than admitting it. -/
def recBaseIterL (gs : List GadgetDecl) : Nat → List (String × Nat) → List (String × Nat)
  | 0,     t => t
  | k + 1, t => recBaseIterL gs k (recBaseRoundL gs t)

def recBaseTable (gs : List GadgetDecl) : String → Option Nat :=
  let tbl := recBaseIterL gs (gs.length + 1) []
  fun nm => (tbl.find? (fun q => q.1 == nm)).map Prod.snd

/-- **Resolve a program-level record-base argument from surface to physical.**

`GRAMMAR.md` §9.6 rules that a record's physical base "is resolved by the elaborator, **never
written here**", and that the surface index is 0-based and private.  A gadget taking a record-base
parameter is therefore handed a surface offset by its caller, and the elaborator adds the caller's
own base.  This is that addition, for calls made from the program - whose base is its declared `q:`
width.  Gadget bodies are not touched: a gadget's base is its own `cb` parameter, already
relative, and adding a program width to it would be meaningless.

**The two corpora disagreed, and this settles it.**  `Exercise/programs/` wrote the physical
base at the call site (`gidneyAddMeasured(n, 3·n)`, `unaryQROMCoh(..., ctrl+1)`,
`measurePhase(m, 0, rec, rec+m)`), which §9.6 forbids; `FormalRV/QParamSpec/QParam/` writes the
surface base, which it requires.  The checker implemented the legacy reading, so `MeasAdder` and
`Lookup` were refused with *"record origin c[0] is not in this unit's own record band"*.  All
three live call sites are migrated to `0` in the same change.

`.lit 0` is special-cased so a surface base of `0` yields the program's width exactly, not
`w + 0`.  That is what keeps the elaborated `Circ` character-identical to what the legacy spelling
produced - measured against a full pre-migration snapshot of all five live files, not argued. -/
partial def Circ.rebaseRecArgs (rb : String → Option Nat) (base : GExpr) : Circ → Circ
  | .call n args m =>
      let key := if isRev n then dropRev n else n
      match rb key with
      | none   => .call n args m
      | some p =>
          .call n (args.zipIdx.map (fun (a, i) =>
            if i == p then (match a with | .lit 0 => base | _ => .add base a) else a)) m
  | .seq a b             => .seq (Circ.rebaseRecArgs rb base a) (Circ.rebaseRecArgs rb base b)
  | .cif c b             => .cif c (Circ.rebaseRecArgs rb base b)
  | .cifPar v n c q b    => .cifPar v n c q (Circ.rebaseRecArgs rb base b)
  | .ctrl q b            => .ctrl q (Circ.rebaseRecArgs rb base b)
  | .embed o b           => .embed o (Circ.rebaseRecArgs rb base b)
  | .ite p a b           => .ite p (Circ.rebaseRecArgs rb base a) (Circ.rebaseRecArgs rb base b)
  | .forRange v lo hi b  => .forRange v lo hi (Circ.rebaseRecArgs rb base b)
  | .forRangeH v lo hi b => .forRangeH v lo hi (Circ.rebaseRecArgs rb base b)
  | .forRangeDown v hi b => .forRangeDown v hi (Circ.rebaseRecArgs rb base b)
  | c                    => c

/-- **The resolution step, shared.**  Surface record-base arguments ⟶ physical, for every
program (§9.6).  `parseChecked` applies it — and so must any consumer that runs `checkFile` on a
raw `parseFile`, or the checker sees an unresolved surface index and refuses a conforming file.

That is not hypothetical: `ParserCheck.lean`'s acceptance gate calls `parseFile` then
`checkFile` directly, and reported `MeasAdder`/`Lookup`/`Shor` as *"record origin c[0] is not in
this unit's own record band"* — three false refusals of files that `parseChecked` accepts.  It is
not idempotent (a second application would add the base twice), so it belongs in exactly one place
per pipeline. -/
def resolveRecArgs (f : ProgFile) : ProgFile :=
  let rb := recBaseTable f.gadgets
  let ps := f.programs.map (fun (d : ProgramDecl) =>
              { d with body := Circ.rebaseRecArgs rb d.qubits d.body })
  match ps.head? with
  | none   => { f with programs := ps }
  | some d => { f with programs := ps, prog := d.body }



/-- A unit's own record base as the checker sees it.  The program and a gadget genuinely differ
    (`#rec` is substituted for one and stripped for the other, `parseFile` above), so the union is
    written down rather than papered over. -/
inductive RecBase where
  | at (b : GExpr)
  | literal
  | ambiguous
  deriving Repr, DecidableEq

def recBaseOf (rb : String → Option Nat) (d : GadgetDecl) : RecBase :=
  match rb d.name with
  | some p => (match d.params[p]? with | some v => .at (.var v) | none => .ambiguous)
  | none   => (match recBaseVarsOf rb d with
               | []       => .literal
               | v0 :: vs => if vs.all (fun x => x == v0) then .literal else .ambiguous)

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

/-- A record region: `[base, base + width)`.  A literal `measure` is a region of width `1`; a call
    is a region of the callee's own declared width.  `via` names the callee (`""` for a `measure`)
    and exists only so a refusal can say whose band it was. -/
structure RecBand where
  base  : GExpr
  width : GExpr
  via   : String
  deriving Repr, DecidableEq

instance : Inhabited RecBand := ⟨⟨.lit 0, .lit 0, ""⟩⟩

/-- The width of A gadget's own band: its declared `c:` with the record-base parameter set to
    `0`.  `c: K` is a base-relative top of range (§9.6), so `K[cb := 0]` is the count.
    `mxDescending[c: cb + W](W, base, stride, cb)` ⟶ `W`; `lookupPP[c: cb + 2^a - a - 1]` ⟶
    `2^a - a - 1`.  A unit with no record-base parameter has an absolute `c:` and is not
    delegable, so its width is its `c:` outright. -/
def bandWidthOf (rb : String → Option Nat) (d : GadgetDecl) : GExpr :=
  match rb d.name with
  | some p => (match d.params[p]? with
               | some v => normE (d.cwidth.subst [(v, .lit 0)])
               | none   => normE d.cwidth)
  | none   => normE d.cwidth

/-- **Data, not a closure — and that is the whole point, for the second time in this file.**
    `recBaseRoundL`'s docstring records the first: a `let tbl := …; fun nm => …` is free to float
    the table inside the lambda, so every lookup recomputes it.  Written as a closure, this table
    made `CainXu2026.prog` (62 gadgets, several calls per body) stop terminating — measured,
    >200 s against 1 s — because `callBand` looks the callee up once per call site.  A `List`
    cannot be re-derived by anyone. -/
abbrev BandTbl := List (String × Nat × List String × GExpr)

/-- Callee ⟶ (record-base parameter index, formals, band width). -/
def bandTableOf (gs : List GadgetDecl) (rb : String → Option Nat) : BandTbl :=
  gs.filterMap (fun d => (rb d.name).map (fun p => (d.name, p, d.params, bandWidthOf rb d)))

def bandOf (bt : BandTbl) (nm : String) : Option (Nat × List String × GExpr) :=
  (bt.find? (fun q => q.1 == nm)).map (fun q => q.2)

/-- **The consumer rule.**  A unit whose record band is based at a formal it never writes —
    no literal `measure`, no record-bearing call, and at least one `when` — is a consumer: it does
    not own its band, it reads one its caller already filled.  `Gidney2025.prog`'s
    `ventCorrectAt[c: mBase + stride*width](mBase, stride, width, tgtBase, tgtStride)` is the
    shape, and its own comment says so ("it writes nothing, so it is a consumer and owns no
    slots").

    **The dual is what keeps this from being a hole.**  Exempting a consumer's reads only moves
    the obligation; it does not discharge it.  So `uncoveredReads` treats a call to a consumer as a
    read of the callee's whole band at the call site, checked against the CALLER's write bands.
    Dropping that half would let any dead read be laundered through a one-line wrapper. -/
def isConsumerBody (bt : BandTbl) (d : GadgetDecl) : Bool :=
  -- **"Based at a formal" is a conjunct, not a description.**  A caller can only thread a band
  --    into a unit that has a record-base parameter to receive it, and `bandOf` isSome is exactly
  --    that (`recBaseTable` resolves the parameter index or nothing).  Without this, a gadget
  --    reading a literal `c[0]` — nothing to inherit, no caller could ever supply it — would be
  --    exempted as a consumer, which is `ParserCheck` §11b (B3) and a straight vacuity.
  (bandOf bt d.name).isSome
    && (recWrites d.body).isEmpty && !(recReads d.body).isEmpty
    && (callArgSites d.body).all
      (fun q => (bandOf bt (if isRev q.1 then dropRev q.1 else q.1)).isNone)

/-- The names of the file's consumer gadgets.  Computed against the full band table: a consumer
    by definition makes no record-bearing call, so this is a single pass, not a fixpoint. -/
def consumerNames (gs : List GadgetDecl) (bt : BandTbl) : List String :=
  gs.filterMap (fun d => if isConsumerBody bt d then some d.name else none)

/-- The band a call opens, with the callee's formals substituted by the call's arguments.
    Returns `none` for a consumer: a consumer writes nothing, so crediting its band as written
    would be the exact vacuity this layer exists to close. -/
def callBand (bt : BandTbl) (cons : List String)
    (n : String) (args : List GExpr) : Option RecBand :=
  let key := if isRev n then dropRev n else n
  if cons.contains key then none else
  match bandOf bt key with
  | none => none
  | some (p, ps, wdt) =>
      match args[p]? with
      -- Both fields are stored already normalised.  `coverOf` compares a normalised read
      --   against them with raw `==`; re-normalising a band base once per (band, read) pair is
      --   what made `CainXu2026.prog` — 61 gadgets with slot expressions hundreds of nodes
      --   deep — stop terminating.  Measured: >120 s, against 1 s before and after.
      | some a => some ⟨normE a, normE (wdt.subst (ps.zip args)), key⟩
      | none   => none

/-- **A loop's bands, swept.**  Trip `v` of `for lo ≤ v < hi` opens `[B(v), B(v)+W)`.  When
    `B` is affine in `v` with coefficient `c ≥ 1` and the width is exactly `c`, the trips tile and
    the union is `[B(lo), B(lo) + c·(hi−lo))` — the shape `for 0 ≤ k < W: measure … ↦ c[cb+k]`
    satisfies, and `mxDescending`'s body is literally that.

    `c = 0` means every trip opens the same band, so the union is that band (and clause (1d-i)
    refuses the shape anyway).  Anything else returns `none` — claiming nothing is the safe
    direction for a write set. -/
def sweepBand (v : String) (lo hi : GExpr) (bd : RecBand) : Option RecBand :=
  match affineIn v bd.base with
  | none        => none
  | some (c, k) =>
      if c == 0 then some bd
      else if normE bd.width == GExpr.lit c then
        -- `k` first: every `.prog` spells a running base `cb + …`, and `1 + cb` would not match
        --   it structurally.  `normE` has no commutativity.
        some ⟨normE (.add k (.mul (.lit c) lo)), normE (.mul (.lit c) (.sub hi lo)), bd.via⟩
      else none

/-- **Every record region a term opens — `measure` and `.call` alike.**  This is the `.call`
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

/-- The same regions with the loop binders still in scope — no sweep.  Used only to seed a loop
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
    `[y₁, y₂]`.  Not a rewrite: nothing is claimed about `b + (δ − y)`, which is false in ℕ
    when `y > δ`.  The two halves are discharged separately below. -/
partial def peelSubs : GExpr → GExpr × List GExpr
  | .sub a b => let (c, ys) := peelSubs a; (c, ys ++ [b])
  | e        => (e, [])

/-- The offset of `e` over the base `b`, along the `+` spine — the same walk `basedAt` does, but
    returning the offset instead of a Bool.

    **Both arguments must already be `normE`-normalised, and that is a performance contract,
    not a style note.**  The obvious spelling normalises each prefix of the spine as it walks,
    which is `O(size²)` on a left-nested `+` chain — and every running record base in the corpus
    is exactly such a chain.  `CainXu2026.prog` stopped terminating on it (>120 s, from 1 s).
    Normalising once at the top is equivalent: `normE` maps `.add a b` to `.add (normE a)
    (normE b)` except when a side folds to `.lit 0`, and that only shortens the spine. -/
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

/-- `v < min(x, y)` gives both `v < x` and `v < y`.  `min(a,b)` desugars to `.ifLt a b a b`
    (`parseIndexExpr`, `:763`), so this is a syntactic and ℕ-sound widening of the binder table.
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

/-- Three-valued, because a read that cannot be placed and a read that cannot be decided are
    different findings: the first is the dead branch clause (1b) exists to catch, the second is an
    obligation of the same kind the wire clause already returns. -/
inductive Cover where
  | yes
  | no
  | unknown
  deriving Repr, DecidableEq

/-- **Is `r` in `[base, base + width)`?**  Two shapes, and each half is ℕ-sound on its own:

    * `r = base + δ` on the `+` spine ⟹ need `δ < width`.
    * `r = (base + δ) − y` ⟹ **upper** `r ≤ base + δ < base + width` needs only `δ < width`, and
      **lower** `r ≥ base` needs `y ≤ δ`, discharged as `y < δ + 1`.  This is what admits
      `gQftMeasure`'s `c[cb + u − d]` under `1 ≤ d < min(g, u+1)` without any ℕ-subtraction rule.

    More than one subtrahend returns `unknown`: the sum would have to be bounded and `normE`
    cannot form it.

    `r` must arrive `normE`-normalised (`coverBy` does it once) — see `offsetOver`. -/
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
      -- A closed offset against a closed width is **decided**, in both directions.  This is
      --    what keeps the repair from being a weakening: `wr(cb)` opens one slot and `c[cb+500]`
      --    is 500 past its end, so the band refutes the read rather than merely failing to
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

/-- The verdict of the whole write set on one read: `yes` if any band covers it, `unknown` if any
    band could and none does, `no` only when no band even shares its spine.  Short-circuits on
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

/-- **The consumer dual, at one call site.**  Exempting a CONSUMER's reads only moves the
    obligation — so a call to a consumer is itself a read here, of the callee's whole band
    `[a, a + w)` with the callee's formals substituted by this call's arguments.  Both endpoints
    are checked against the CALLER's write set; a symbolic containment becomes an obligation, the
    same as any other undecided offset.

    Without this, any dead read could be laundered through a one-line wrapper gadget.  A call to
    a non-consumer reads nothing (its band is a write, credited by `callBand`). -/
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
          -- the band's last slot is `a + w - 1`; covering both endpoints covers the run between
          let hi := normE (.sub (.add a w) (.lit 1))
          (match coverBy bs wr a with
           | .yes => [] | .unknown => [(a, true)] | .no => [(a, false)])
          ++ (match coverBy bs wr hi with
              | .yes => [] | .unknown => [(hi, true)] | .no => [(hi, false)])

/-- **Clause (1b), with the `.call` arm.**  Walks the term in execution order carrying the
    regions opened so far and returns every `when c[k]:` the write set does not cover, tagged with
    Why: `false` = no band shares its spine (a genuinely dead branch — the finding clause (1b) has
    always made), `true` = a band could cover it but the offset is symbolic and undischarged (an
    obligation, reported as such).

    The consumer dual lives on the `.call` arm: a call to a consumer is a read of the callee's
    whole band, checked against this unit's write set, so the obligation is transferred and never
    dropped.

    **Returns the regions it opened alongside the reads, and that is why.**  The obvious
    spelling calls `recWriteBands` on the left half at every `.seq` node, which re-walks the whole
    prefix once per statement — `O(n²)` traversals, each substituting and normalising expressions
    hundreds of nodes deep.  Threading the regions out of the same traversal makes it one pass. -/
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
  -- a loop's body may read what an earlier trip wrote, so its own regions are in scope with the
  -- binder still bound; what leaves the loop is the swept union.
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

/-- **Clause (1b) at a unit.**  The uncovered reads of a body, under no binders and an empty
    write set.  The obligation is the parse: this is what `checkFile` calls. -/
def uncoveredReads (bt : BandTbl) (cons : List String)
    (body : Circ) : List (GExpr × Bool) :=
  (uncoveredReadsB bt cons [] [] body).1

/-- The check.  Returns the residual report, or the first refusal.

    Three things are decided here and nothing is assumed:
      1. every call resolves against the file's own gadgets, at the right arity;
      2. no body has more measurement sites than its `c:` declares;
      3. every wire expression is compared with the enclosing `q:` — decided when both are closed,
         returned as an obligation otherwise. -/
def checkFile (f : ProgFile) : Except Err CheckReport := do
  let defined := f.gadgets.map (fun d => (d.name, d.params.length))
  -- ── (0) the spec blocks.  Scope first, because an unbound name in a `requires` is not an
  --      error downstream: `GExpr.eval` reads it as 0 and the precondition becomes unsatisfiable.
  if f.params.contains dimVar then throw .specDimDeclared
  -- ── (0a) the `define` table — `SpecTem/GRAMMAR.md` §5, and it comes first because a
  --      `define` is expanded into every `requires` that calls it: a bad table is a bad spec
  --      everywhere, and diagnosing it at the call site would name the wrong line.
  for d in f.defines do
    -- Skip a body that already carries the placeholder.  A `define` whose own body recorded a
    --   refusal (a self-call, a forward reference, a bad arity) was expanded to `#define`, which is
    --   a free name — so the scope clause below would fire on it and report `specDefineFreeName`
    --   for what is really `specDefineRecursive`.  Skipping here, and throwing the recorded
    --   refusal at (0b), is what makes each of these clauses attributable to its own fixture.
    if (d.body.freeVars []).contains defineErrVar then continue
    if (f.defines.filter (fun e => e.name == d.name)).length > 1 then
      -- The `f(0,…)` / `f(k+1,…)` pair lands here too, and `specDefineRecursive` below is the
      --   accurate diagnosis of it — so the non-identifier formal is checked first.
      match d.formals.find? (fun x => !isIdent x) with
      | some _ => throw (.specDefineRecursive d.name)
      | none   => throw (.specDefineDuplicate d.name)
    -- a formal that is not a name is §5's recursive shape (`f(0, …)`, `f(k+1, …)`)
    match d.formals.find? (fun x => !isIdent x) with
    | some _ => throw (.specDefineRecursive d.name)
    | none   => pure ()
    -- Shadowing is not silent.  A formal spelled like a `params`/`arrays` entry, like the
    --   reserved `dim`, or like another formal of the same `define`, has two readings that both
    --   type-check and denote different numbers (`GRAMMAR.md` §4 makes the point for gadgets).
    for x in d.formals do
      if x == dimVar || f.params.contains x || f.arrays.contains x
         || (d.formals.filter (fun y => y == x)).length > 1 then
        throw (.specDefineShadowsParam d.name x)
    -- Scope: A body may name only its own formals.  Earlier `define`s are already expanded
    --   away by the parser, so they leave no free name; a `params` entry is deliberately not in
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
  -- ── (0b) the call-site refusals the parser recorded.  See the `Err` header (§1c) for why
  --      they arrive here rather than as a `parseFile` string: `"parse error"` names no clause.
  match f.defineErrs with
  | e :: _ => throw e
  | []     => pure ()
  for s in f.specs do
    if (f.specs.filter (fun t => t.unit == s.unit)).length > 1 then
      throw (.specDuplicateUnit s.unit)
    -- `GRAMMAR.md` §4: gadget formals are a binder and scope over that gadget's `spec`.
    -- The program's unit name is `f.progName`, not the literal `"program"`.  It defaults to
    --   `"program"`, so the anonymous form is the same test it always was; a named program is now
    --   nameable by its `spec` block, which is what `GRAMMAR.md` §9.1 rules.
    let formals : List String :=
      if f.programs.any (fun d => d.name == s.unit) then []
      else match f.gadgets.find? (fun d => d.name == s.unit) with
           | some d => d.params
           | none   => []
    unless (f.programs.any (fun d => d.name == s.unit))
             || (f.gadgets.any (fun d => d.name == s.unit)) do
      throw (.specUnknownUnit s.unit)
    -- Tolerate the placeholder, exactly as (0a) does for a `define` body.  This reader skips
    --   every `define` body by design, so a `requires` that calls a declared `define` carries
    --   `#define` here.  That is not a free name in the file — it is this reader saying "not my
    --   column".  The spec column's one reader is `QParamParser`, which resolves the call properly
    --   and is what `qparmspec_def` binds.  Without this, `parseChecked` refused every program file
    --   whose precondition calls a `define` — `Lookup` and `Shor` both, and a one-`define`
    --   file reproduces it.  A genuinely unbound name is still refused, because it is not
    --   `#define`.
    -- The block's own prefix binders are in scope, exactly as `GRAMMAR.md` §4's binder
    --   table says: a quantifier binds over the block it heads.
    match (s.requires.freeVars (dimVar :: f.params ++ formals ++ s.binders)).filter
      (· != defineErrVar) with
    | n :: _ => throw (.specFreeName s.unit n)
    | []     => pure ()
    -- An array read is admitted exactly when the file declares the array.  A declared name is
    --   what a consumer's `ArrEnv` can be keyed to (`Exercise/Spec/Lookup.lean`'s `lookupAenv`
    --   supplies `"T"`, matching `arrays T`); an undeclared one has no supplier and `.idx` would
    --   silently read `0`, which is the `specFreeName` vacuity again.
    --   The reserved record supplier is not an array parameter.  A `c[band]` read (§7) reports
    --     `GateLang.recRegsArr` from `arrSyms` — it must, or `gexpr_eval_congr` would be false of
    --     that arm — but it is a reserved key a consumer binds (`GateLang.recRegsEnv`), exactly as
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
  -- §7c: the record-band table and the consumer set, built once for the whole file.
  let bandTbl := bandTableOf f.gadgets recBase
  let consumers := consumerNames f.gadgets bandTbl
  let units : List (String × GExpr × GExpr × Circ × RecBase) :=
    (f.gadgets.map (fun d => (d.name, d.width, d.cwidth, d.body, recBaseOf recBase d)))
      -- the program is listed under its own name, so a width/slot refusal names the unit the
      --   author wrote rather than the generic word `program`.
      -- Every program, each under its own name and base — not just the first.
      ++ f.programs.map (fun d => (d.name, d.qubits, d.records, d.body, RecBase.at d.qubits))
  for (nm, w, cw, body, ownBase) in units do
    -- (1) calls: the callee must exist, at the right arity, and the placement is tallied
    for (callee0, got, m) in callSites body do
      -- a reversed call (`uncompute g(…)`) names `!rev!g`; it resolves against `g`.
      let callee := if isRev callee0 then dropRev callee0 else callee0
      match defined.find? (fun p => p.1 == callee) with
      | none => throw (.unknownGadget nm callee)
      | some (_, expected) =>
          if expected != got then throw (.gadgetArity nm callee expected got)
      -- And this is the check `Circ.inv` could not have.  `Circ.reverse` cannot produce the
      -- adjoint of an `Rz`: `diag(1, e^{−iπ/2^k})` has a fixed sign and no `Rz` denotes its
      -- conjugate, so reversing a region containing one silently yields the wrong circuit.
      -- `Circ.reverseOk` says so, and at a call the checker can close over the callee's body
      -- Transitively — which is precisely what an `inv` node over an arbitrary term could not do,
      -- because at a symbolic `n` it could not know what the term would become.
      if isRev callee0 then
        if !(reverseClosureOk f.gadgets 32 callee) then
          throw (.irreversible nm callee)
      if m.isId then atId := atId + 1 else placed := placed + 1
    -- (1b) the classical register discipline.  Both clauses exist because a record write is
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
    -- The consumer rule.  A unit that writes nothing and reads a band based at one of its
    --      own formals does not own that band — its caller does.  Its reads are therefore not
    --      checked here; they are checked at every call site by `uncoveredCallReads`, which is
    --      the dual and is what makes this a transfer rather than an exemption.
    unless consumers.contains nm do
      for (k, sym) in uncoveredReads bandTbl consumers body do
        if !sym then throw (.slotReadBeforeWrite nm k)
        else obls := obls ++ [{ gadget := nm, wire := k, width := cw, binders := [] }]
    -- (1c) first come, first serve.  Consecutive slots differ by exactly one.  Compared
    --      through `normE`, so `cb+i+1` and `cb+(i+1)` are the same slot and a genuine gap is not
    --      hidden by a spelling.
    let ordered := slotsInOrder body
    -- First come, first serve starts at zero.  Consecutiveness alone let a unit begin at 8.
    match ordered.head? with
    | some first =>
        -- strip the unit's own base, the same way the width comparison does: the program's
        -- slots carry `qubits + k`, a gadget's carry `k` outright.
        let f0 := match first, cw with
          | .add b1 e1, .add b2 _ => if b1 == b2 then e1 else first
          | _, _ => first
        if closedE f0 && f0.eval [] [] != 0 then throw (.slotsDoNotStartAtZero nm f0)
    | none => pure ()
    -- **(1c) now runs over regions, not points — §7c.**  `slotsInOrder` had no `.call` arm,
    --      so a callee-owned band was an invisible gap and two literal `measure`s straddling one
    --      were required to differ by `+1`.  That is the half of the joint unsatisfiability
    --      (1b)'s repair does not cover, and `gLoop4Step` is the witness: `lookupPP` +
    --      `gidneyCompare` own `(2^w4−w4)+f+1` slots between its two literal regions.
    --      A region's successor must start where it ends (`base + width`), and a `measure` is a
    --      region of width `1` — so on a unit that delegates nothing this is the old rule,
    --      character for character.
    let regions := recBandsHere bandTbl consumers body
    for (a, b) in regions.zip (regions.drop 1) do
      let want := normE (.add a.base a.width)
      -- An exact collision is not an ordering fault, and (1d-ii) owns it.  `rel(4); rel(4)`
      --   now has two regions at the same base, which this clause would report as
      --   `slotOutOfOrder` — a true but wrongly-attributed refusal, and `ParserCheck` §11's
      --   control demands `recOriginsCollide`.  Skipping identical bases here leaves the
      --   diagnosis to the clause that names it.  Nothing escapes: a duplicated `measure` is
      --   `slotWrittenTwice` (above) and a duplicated call is `recOriginsCollide` (below).
      if normE b.base == a.base then pure ()
      else if normE b.base != want then
        -- Refuse only what is decided.  Both endpoints closed ⟹ arithmetic, and every refusal
        --   the point-wise rule used to make is one of these (a literal `measure` chain has
        --   `width = 1` throughout).  A symbolic straddle is left alone rather than refused,
        --   because `normE` collects no linear combination: `…+2·ell+1+ell+1` and `…+3·ell+2`
        --   denote the same slot and it cannot see it.  That is strictly more detection than
        --   before, where a call contributed nothing at all — never a false refusal.
        if closedE want && closedE b.base then throw (.slotOutOfOrder nm want b.base)
        else if a.via.isEmpty && b.via.isEmpty then throw (.slotOutOfOrder nm want b.base)
    -- (1d) the record base is anchored, across calls -- which (1c) structurally could not
    --      do, because `slotsInOrder` has no `.call` arm.  Ordered after (1c) so that §9's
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
    -- (1d-i) an origin under a loop must be indexed by that loop.  `for 0 <= i < n:
    --        measure i -> c[0]` used to pass EVERY clause — `recWrites` sees one site, so
    --        `slotWrittenTwice` cannot fire — while writing one record bit `n` times.  This is
    --        the clause that makes `slotsInOrder`'s "trip `i` writes slot `i`" a checked fact
    --        instead of an assumption, and it closes the same hole under `forRangeDown`.
    for o in origs do
      for v in o.loops do
        unless (o.e.freeVars []).contains v do
          throw (.recOriginLoopInvariant nm v o.e)
    -- (1d-ii) two origins that can both run and name the same slot collide.  Compared on
    --        `normE` of the unsubstituted expression, so `g(cb+k)` twice inside one loop counts;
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
    -- (1d-iii) the base itself.  `firstOriginsX` yields one candidate per executable branch, so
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
    -- (2) records: a body that measures must declare a classical width, and a closed declaration
    --     must cover the sites.  `c:` defaults to `0`, so without the first clause a program that
    --     measures would pass by saying nothing.
    let sites := measSites body
    if closedE cw then
      let k := cw.eval [] []
      if 0 < sites && k == 0 then throw (.undeclaredRecords nm sites)
      if k < sites then throw (.tooManyRecords nm k sites)
    -- (2b) slots, against the declared classical width — the same treatment wires get.
    for (bs, slot0) in slotExprsB [] body do
      -- compare local index against local width: both carry the same base, so strip it.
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
        -- A closed width admits no obligation.  `c: 1` says there is exactly one slot; a slot
        -- expression that cannot be shown below it is wrong, not deferred.  Deferring it is what
        -- let `measurePhase[c: 1]` write `c[rec+i]` for `i < n` — the check fired and then filed
        -- the violation as future work.  A symbolic width still yields an obligation (below),
        -- because there the bound genuinely depends on a parameter.
        throw (.slotOutOfWidth nm slot cw 0 (cw.eval [] []))
      else
        obls := obls ++ [{ gadget := nm, wire := slot, width := cw, binders := bs }]
    -- (3) wires, under the binders in scope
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
  -- Surface -> physical for the program's record-base arguments (§9.6).  It happens here
  -- and not in `parseFile` because it needs `recBaseTable`, a fixpoint over the gadget list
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

/-- This must not be `partial`.  A `partial def` is opaque to the kernel, so **no theorem about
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
