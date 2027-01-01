import FormalRV.QParamSpec.Parser.StatementsAndSpecs

/-!
# The file reader and its checks

The reader of a whole file, `parseFile`; the record base of each gadget and `resolveRecArgs`; the
checks of calls, names, records and registers, `checkFile`; `parseChecked`, which does all of it and
is the entry point of every consumer; and the right-nested normal form `nSeq`, under which a printed
and a parsed `Circ.seq` chain are compared.
-/

namespace FormalRV.QParamSpec.ProgParser

open FormalRV.Core.Symbolic FormalRV.QParam.GateLang
open FormalRV.QParamSpec.Core (normE)
open FormalRV.QParamSpec.Core (SpecDecl dimVar)

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-- Parse a whole `.prog` file. -/
partial def parseFile (src : String) : Except String ProgFile := do
  let lines := (src.splitOn "\n").map (fun l => l.replace "\r" "")
  let inHeader (l : String) : Bool :=
    let t := (stripComment l).trimAscii.copy
    !opensUnit t
  let header := logicalLines (lines.takeWhile inHeader)
  let mut ls := lines.dropWhile inHeader
  let mut f : ProgFile := {}
  let union (known new : List String) := known ++ new.filter (fun x => !known.contains x)
  -- Collect the `define` names of the file. A call in a `requires` to one of them is accepted, and
  -- a call to any other name is reported as undeclared.
  let mut defNames : List String := []
  for t in header do
    if t.startsWith "define " then
      let hd := (drp t 7).trimAscii.copy
      match (hd.toList.zipIdx.filter (fun p => p.1 == '(')).head?.map Prod.snd with
      | some i => defNames := defNames ++ [(String.ofList (hd.toList.take i)).trimAscii.copy]
      | none   => pure ()
  -- pass 1: header (`params` / `arrays` / `define` / `map`)
  -- True while the current logical header line is a `define`/`amps` this reader skips.
  --   `QParamParser` owns the `define` column now; this reader keeps `requires` only.
  let mut inSkipped := false
  for t in header do
    -- Accumulate, not replace: with `use` a file legitimately sees two `params` lines (the
    --   used file's and its own).  Assigning dropped the first, so `DJ.prog` lost
    --   `primer`'s `theta, phaseNum, phaseDen`.
    if t.startsWith "params "  then
      inSkipped := false
      f := { f with params := union f.params (splitCommas (drp t 7)) }
    -- The code, the hardware and the sizes of the compiler's checks are no part of a `Circ`.
    else if t.startsWith "code " || t.startsWith "machine" || t.startsWith "witness " then
      inSkipped := false
    else if t.startsWith "arrays "  then
      inSkipped := false
      f := { f with arrays := union f.arrays (splitCommas (drp t 7)) }
    -- A `define` is skipped and not parsed. This reader's `GExpr` has no `Σ`, `sqrt` or `⊕`, and
    -- its only conditional tests `<`. `QParamParser` (`qparmspec_defs`) reads the `define`s.
    else if t.startsWith "define " then
      inSkipped := true
    -- `amps` declares nothing in the `Circ`, but its names are kept (see `ProgFile.amps`).
    else if t.startsWith "amps " then
      inSkipped := true
      f := { f with amps := union f.amps (FormalRV.QParamSpec.Parser.parseNameList (drp t 5)) }
    else if t.startsWith "map "     then
      inSkipped := false
      f := { f with maps := f.maps ++ [← parseMapDef t] }
    -- A program declares its widths in the same bracket form as a gadget (`program[q: …, c: …]:`),
    -- and `checkFile` puts it through the same width and slot checks.
    else if t.startsWith "qubits " || t.startsWith "records " then
      throw s!"`qubits`/`records` header lines are gone — declare them like a gadget: \
               `program[q: <expr>, c: <expr>]:`"
    -- a wrapped `define` continues onto the next line; `inSkipped` is that rule.
    else if !inSkipped then throw s!"unknown header line: {t}"
  -- pass 2: gadget blocks, then the program
  while !ls.isEmpty do
    match ls with
    | [] => break
    | l :: rest =>
      -- A block header wraps too, and pass 2 does not go through `parseBlock`.
      let t0 := (stripComment l).trimAscii.copy
      let (t, rest) :=
        if opensUnit t0 then joinHeaderLine t0 rest else joinOpenBrackets t0 rest
      if t.isEmpty then ls := rest
      else if t.startsWith "program[" || t.startsWith "program " then
        -- A program is a gadget without formals. One without a name is called `program`.
        let decl := if t.startsWith "program[" then t else (drp t 8).trimAscii.copy
        let (name, _, width, slots) ← parseGadgetHead ("gadget " ++ drpR decl 1 ++ "():")
        let (body, rem) ← parseBlock f.maps 0 rest
        if body == Circ.skip then throw s!"program `{name}` has an empty body"
        if f.programs.any (·.name == name) then throw s!"program `{name}` is declared twice"
        f := { f with programs := f.programs ++
                 [{ name := name, qubits := width, records := slots, body := body }] }
        ls := rem
      else if t.startsWith "gadget " then
        let (nm, ps, w, cw) ← parseGadgetHead t
        if f.gadgets.any (fun d => d.name == nm) then throw s!"gadget `{nm}` is declared twice"
        let (bodyC, rem) ← parseBlock f.maps 0 rest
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
        let (inner, rem) := takeIndented rest
        if inner.isEmpty then throw s!"spec `{unit}`: the block is empty"
        f := { f with specs := f.specs ++ [← parseSpecBlock defNames f.amps unit inner] }
        ls := rem
      else throw s!"expected `gadget …:`, `spec …:` or `program[q: …, c: …]:`, got: {t}"
  -- A file of shared cells has no program, and such as `primer.prog`, which other files `use`.
  if f.programs.isEmpty && f.gadgets.isEmpty then
    throw "no `program[q: …, c: …]:` section, and no `gadget` either — the file declares nothing"
  -- The slots of a unit start at `0`. Those of a program lie above its wires, each program above
  -- its own. A gadget does not know the program that calls it: its slots stay relative, and the
  -- caller gives it their base.
  f := { f with programs := f.programs.map (fun (d : ProgramDecl) =>
                  { d with body    := enterWidth d.qubits d.body
                         , records := d.records.subst [(recBaseVar, d.qubits)] })
              , gadgets := f.gadgets.map (fun d =>
                  { d with body := dropRecBase d.body, cwidth := dropRecBaseE d.cwidth }) }
  -- `f.prog` and its companions are the first program; on `GE2021.prog` it is `ge2021Ideal`.
  -- `f.programs` is the complete list and is what `checkFile` walks.
  match f.programs.head? with
  | none   => return f
  | some d => return { f with prog := d.body, qubits := d.qubits, records := d.records
                            , progName := d.name }

/-! ## §7 The checks of a file

`checkFile` refuses a program that has no reading as a `Circ`, or a misleading one: a name without a
declaration (`GExpr.eval` reads it as `0`), a call that does not fit its gadget, records without one
base. It also refuses the mistakes of `GRAMMAR.md` §9.7 that show on numbers; the compiler finds
those that hold at every size (`compiler/lib/prog_to_qppm/prog_check.ml`). What the compiler accepts
is accepted here, except an `uncompute` of a gadget with an `Rz`, which `Circ` cannot invert. -/

/-- The record slots that a term writes. -/
def recWrites : Circ → List GExpr
  | .measure _ c => [c]
  | .seq a b | .ite _ a b => recWrites a ++ recWrites b
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => recWrites b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => recWrites b
  | _ => []

/-- The record slots that a term reads. -/
def recReads : Circ → List GExpr
  | .cif c b => c :: recReads b
  | .cifPar _ _ c _ b => c :: recReads b
  | .seq a b | .ite _ a b => recReads a ++ recReads b
  | .ctrl _ b | .embed _ b => recReads b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => recReads b
  | _ => []

/-- The wires that a term names. The arguments of a call are numbers: the wires of the gadget are
checked against its own `q:`. -/
def wiresOf : Circ → List GExpr
  | .X q | .H q | .Rz q _ | .measure q _ => [q]
  | .CX a b => [a, b]
  | .CCX a b c => [a, b, c]
  | .ctrl c b => c :: wiresOf b
  | .cif _ b | .embed _ b | .cifPar _ _ _ _ b => wiresOf b
  | .seq a b | .ite _ a b => wiresOf a ++ wiresOf b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => wiresOf b
  | _ => []

/-- The gadget that a call names, without the mark of an inverse. -/
def calleeOf (name : String) : String := if isRev name then dropRev name else name

/-- The calls of a term, with their arguments. The name of an inverse has its mark. -/
def callSites : Circ → List (String × List GExpr)
  | .call n args _ => [(n, args)]
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => callSites b
  | .seq a b | .ite _ a b => callSites a ++ callSites b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => callSites b
  | _ => []

/-- Repeat `step` until nothing changes, at most `fuel` times. -/
def untilStable {α : Type} [BEq α] (step : α → α) : Nat → α → α
  | 0, x => x
  | fuel + 1, x => let y := step x; if y == x then x else untilStable step fuel y

/-- The gadgets that `name` reaches by calls, itself included. -/
def reaches (gs : List GadgetDecl) (name : String) : List String :=
  let step (known : List String) : List String :=
    gs.foldl (fun known d =>
      if known.contains d.name then
        (callSites d.body).foldl (fun known (n, _) => known.insert (calleeOf n)) known
      else known) known
  untilStable step (gs.length + 1) [name]

/-- Can the gadget be inverted? Everything it reaches must be free of measurements and of `Rz`. -/
def reversible (gs : List GadgetDecl) (name : String) : Bool :=
  (reaches gs name).all (fun n => gs.any (fun d => d.name == n && d.body.reverseDOk))

/-! ### The base of the records

A gadget takes the base of its records as a formal, which is found here: every slot of the gadget,
and the argument at the base of every gadget that it calls, is that formal plus an offset. -/

/-- The variable an offset expression is based at, the left end of its sums and differences. -/
def baseVarOf : GExpr → Option String
  | .var v   => some v
  | .add a _ => baseVarOf a
  | .sub a _ => baseVarOf a
  | _        => none

/-- The arguments that the calls of a term give for a formal: `position` has its place in the
formals of each gadget. -/
def argumentsAt (position : String → Option Nat) (c : Circ) : List GExpr :=
  (callSites c).filterMap (fun (n, args) => (position (calleeOf n)).bind (args[·]?))

/-- The slots of a term: written, read, and handed to a gadget as its base. `rb` is the position of
that formal. -/
def recordSlots (rb : String → Option Nat) (c : Circ) : List GExpr :=
  recWrites c ++ recReads c ++ argumentsAt rb c

/-- The formal that a slot of a gadget is based at. -/
def recBaseFormal (d : GadgetDecl) (slot : GExpr) : Option String :=
  (baseVarOf (normE slot)).filter d.params.contains

/-- One round of the fixpoint for the record bases: for each gadget the position of its base, as far
as `tbl` shows it. -/
def recBaseRound (gs : List GadgetDecl) (tbl : List (String × Nat)) : List (String × Nat) :=
  gs.filterMap (fun d =>
    match (recordSlots (tbl.lookup ·) d.body).map (recBaseFormal d) with
    | some base :: others =>
        if others.all (· == some base) then (d.params.findIdx? (· == base)).map (d.name, ·)
        else none
    | _ => none)

/-- The gadget with other names for the loop variables that hide a formal or one of `params`, so
that an expression of its body can be compared with its widths. -/
def GadgetDecl.apart (params : List String) (d : GadgetDecl) : GadgetDecl :=
  { d with body := renameLoops (params ++ d.params) none d.body }

/-- The position of the record base of each gadget. A gadget may call itself, or one declared after
it, so one round is not enough. -/
def recBaseTable (gs : List GadgetDecl) : String → Option Nat :=
  let tbl := untilStable (recBaseRound (gs.map (·.apart []))) (gs.length + 1) []
  (tbl.lookup ·)

/-- **Resolve a program-level record-base argument from surface to physical.**

The slots of a program start at `0` (`GRAMMAR.md` §9.6), and its records lie above its wires. So
`base`, the number of its wires, is added to the record argument of each call. The calls in a gadget
stay as they are: their argument is relative to the gadget's own base, a formal.

`.lit 0` becomes `base` and not `base + 0`. -/
partial def Circ.rebaseRecArgs (rb : String → Option Nat) (base : GExpr) : Circ → Circ
  | .call n args m =>
      match rb (calleeOf n) with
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

/-- The record arguments of the calls of every program, relative to the wires
(`Circ.rebaseRecArgs`). `parseChecked` applies it once. A second application would add the base
twice. -/
def resolveRecArgs (f : ProgFile) : ProgFile :=
  let rb := recBaseTable f.gadgets
  let resolve (d : ProgramDecl) : ProgramDecl :=
    { d with body := enterWidth d.qubits (Circ.rebaseRecArgs rb (.var recBaseVar) d.body) }
  let ps := f.programs.map resolve
  { f with programs := ps, prog := (ps.head?.map (·.body)).getD f.prog }

/-! ### A slot is written once

Records start at `0` and a write is an XOR, so a second write destroys both outcomes. Refused is
what is written twice for certain, by the rules of the compiler (`register_diags` in
`compiler/lib/prog_to_qppm/prog_check.ml`). -/

/-- The slots that a term writes on every run, as far as it shows without unfolding a loop.
`openers` are the gadgets that write the first slot of their band on every run, with the position of
their base. -/
def sureWrites (openers : List (String × Nat)) : Circ → List GExpr
  | .measure _ c => [normE c]
  | .seq a b => sureWrites openers a ++ sureWrites openers b
  | .embed _ b => sureWrites openers b
  | .ite _ a b =>
      let other := sureWrites openers b
      (sureWrites openers a).filter other.contains
  | .call n args _ => (((openers.lookup (calleeOf n)).bind (args[·]?)).map normE).toList
  | _ => []

/-- The gadgets that write their record base on every run. -/
def openersOf (gs : List GadgetDecl) (rb : String → Option Nat) : List (String × Nat) :=
  let step (known : List (String × Nat)) : List (String × Nat) :=
    gs.filterMap (fun d => do
      let p ← rb d.name
      let v ← d.params[p]?
      if (sureWrites known d.body).contains (.var v) then some (d.name, p) else none)
  untilStable step (gs.length + 1) []

/-- A loop around a statement. -/
structure Round where
  binder : String
  first  : GExpr
  stop   : GExpr

/-- Does the expression read the variable? -/
private def readsVar (v : String) (e : GExpr) : Bool := (e.freeVars []).contains v

/-- Is the expression a number? -/
private def isNumber (e : GExpr) : Bool := (e.freeVars []).isEmpty && e.arrSyms.isEmpty

/-- The innermost loop whose variable neither the slot nor a loop inside it reads. `inside` are the
loops passed so far. -/
def repeating (slot : GExpr) (inside : List Round) : List Round → Option Round
  | [] => none
  | l :: around =>
      let bounds := inside.flatMap (fun i => [i.first, i.stop])
      if (slot :: bounds).any (readsVar l.binder) then repeating slot (l :: inside) around
      else some l

/-- The loops that still repeat a statement for certain in an arm of a branch with condition `p`. -/
def underBranch (p : GPred) : List Round → List Round :=
  go (p.freeVars [])
where
  go (read : List String) : List Round → List Round
    | [] => []
    | l :: ls =>
        if read.contains l.binder then go (read ++ l.first.freeVars [] ++ l.stop.freeVars []) ls
        else l :: go read ls

/-- No slot is written twice for certain: not by two statements of a block, and not by two rounds of
a loop. `rounds` are the loops that repeat the term for certain, the innermost first. -/
def writesOnce (openers : List (String × Nat)) (unit : String) (rounds : List Round) :
    Circ → Except Err Unit
  | .measure q c => write (.measure q c)
  | .call n args m => write (.call n args m)
  | .seq a b => do writesOnce openers unit rounds a; writesOnce openers unit rounds b
  | .ctrl _ b | .embed _ b => writesOnce openers unit rounds b
  | .cif _ b | .cifPar _ _ _ _ b => do block b; writesOnce openers unit [] b
  | .ite p a b => do
      block a; writesOnce openers unit (underBranch p rounds) a
      block b; writesOnce openers unit (underBranch p rounds) b
  | .forRange v lo hi b | .forRangeH v lo hi b => do
      block b; writesOnce openers unit (⟨v, lo, hi⟩ :: rounds) b
  | .forRangeDown v hi b => do
      block b; writesOnce openers unit (⟨v, .lit 0, hi⟩ :: rounds) b
  | _ => return
where
  write (c : Circ) : Except Err Unit := do
    for slot in sureWrites openers c do
      if let some l := repeating slot [] rounds then
        if isNumber l.first && isNumber l.stop && l.first.eval [] [] + 2 ≤ l.stop.eval [] [] then
          throw (.slotWrittenInEveryRound unit l.binder slot)
  block (c : Circ) : Except Err Unit := firstTwice (sureWrites openers c)
  firstTwice : List GExpr → Except Err Unit
    | [] => return
    | e :: rest => if rest.contains e then throw (.slotWrittenTwice unit e) else firstTwice rest

/-! ### The units of a file -/

/-- Is the index outside a register of this width? Decided where both are numbers, or one base plus
numbers. -/
def outside (index width : GExpr) : Bool :=
  match index, width with
  | .add b i, .add b' w => if b == b' then past i w else past index width
  | _, _ => past index width
where
  past (i w : GExpr) : Bool := isNumber i && isNumber w && w.eval [] [] ≤ i.eval [] []

/-- The calls and the names of a unit. -/
def checkNames (f : ProgFile) (d : GadgetDecl) : Except Err Unit := do
  for (n, args) in callSites d.body do
    let some g := f.gadgets.find? (·.name == calleeOf n)
      | throw (.unknownGadget d.name (calleeOf n))
    unless g.params.length == args.length do
      throw (.gadgetArity d.name g.name g.params.length args.length)
    if isRev n && !reversible f.gadgets g.name then throw (.irreversible d.name g.name)
  let bound := dimVar :: f.params ++ d.params
  for n in d.width.freeVars bound ++ d.cwidth.freeVars bound ++ d.body.freeVars bound do
    throw (.freeName d.name n)
  for n in d.width.arrSyms ++ d.cwidth.arrSyms ++ d.body.arrSyms do
    unless f.arrays.contains n do throw (.freeName d.name n)

/-- The records of a gadget have one base, and it is a formal. -/
def checkRecordBase (rb : String → Option Nat) (d : GadgetDecl) : Except Err Unit := do
  if (rb d.name).isSome then return
  let slots := recordSlots rb d.body
  if let some slot := slots.find? (fun e => (recBaseFormal d e).isNone) then
    throw (.recordAtFixedSlot d.name slot)
  unless slots.isEmpty do throw (.recBaseAmbiguous d.name)

/-- The registers of a unit: its wires lie below `q:` and its slots below `c:`, and no slot is
written twice. A unit without `c:` writes no records and may read those of its caller. -/
def checkRegisters (openers : List (String × Nat)) (d : GadgetDecl) : Except Err Unit := do
  let written := recWrites d.body ++ argumentsAt (openers.lookup ·) d.body
  if d.cwidth == .lit 0 then
    unless written.isEmpty do throw (.undeclaredRecords d.name)
  else
    for slot in written ++ recReads d.body do
      if outside slot d.cwidth then throw (.slotOutOfWidth d.name slot d.cwidth)
  for wire in wiresOf d.body do
    if outside wire d.width then throw (.wireOutOfWidth d.name wire d.width)
  writesOnce.block openers d.name d.body
  writesOnce openers d.name [] d.body

/-- The scope of a `spec` block. `GExpr.eval` reads an unbound name as `0`, so `requires 0 < nn`
with a misspelled name is false everywhere, and every theorem under it says nothing. -/
def checkSpec (f : ProgFile) (s : SpecDecl) : Except Err Unit := do
  if 1 < (f.specs.filter (·.unit == s.unit)).length then throw (.specDuplicateUnit s.unit)
  let formals ← if f.programs.any (·.name == s.unit) then pure []
    else match f.gadgets.find? (·.name == s.unit) with
      | some d => pure d.params
      | none   => throw (.specUnknownUnit s.unit)
  -- `calledDefine` stands for the call of a `define`, which `QParamParser` resolves.
  let bound := calledDefine :: dimVar :: f.params ++ formals ++ s.binders
  for n in s.requires.freeVars bound do throw (.specFreeName s.unit n)
  -- `recRegsArr` is the key of a read `c[band]` of records (`GateLang.recRegsEnv`), which no file
  -- can write as a name.
  for n in s.requires.arrSyms do
    unless n == recRegsArr || f.arrays.contains n do throw (.specArrayRead s.unit n)

/-- A program as a gadget without formals. -/
def ProgramDecl.toGadget (d : ProgramDecl) : GadgetDecl :=
  { name := d.name, params := [], width := d.qubits, cwidth := d.records, body := d.body }

/-- The checks of a file. -/
def checkFile (f : ProgFile) : Except Err Unit := do
  if f.params.contains dimVar then throw .specDimDeclared
  f.specs.forM (checkSpec f)
  let units := f.gadgets ++ f.programs.map (·.toGadget)
  units.forM (checkNames f)
  let rb := recBaseTable f.gadgets
  let gadgets := f.gadgets.map (·.apart f.params)
  gadgets.forM (checkRecordBase rb)
  let openers := openersOf gadgets rb
  units.forM (fun d => checkRegisters openers (d.apart f.params))

/-- Read a file, resolve the records of its programs, and check it. -/
def parseChecked (src : String) : Except String ProgFile := do
  let f := resolveRecArgs (← parseFile src)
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

/-- The right-nested normal form of a `Circ`.

It is written by structural recursion, through `appendSeqS`. A `partial def` is opaque to the
kernel, and the theorems of `FormalRV/QParamSpec/ProgramsQ.lean` §2, which compare `nSeq d.body`
with `nSeq e.body`, close by `rfl`. -/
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

end FormalRV.QParamSpec.ProgParser
