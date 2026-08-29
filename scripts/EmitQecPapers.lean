/-
  scripts/EmitQecPapers.lean — **THE TWO AUDITED PAPERS AS `.qec` TEXT, AT THE PAPER'S OWN DISTANCE.**

      LEAN_NUM_THREADS=2 lake env lean --run scripts/EmitQecPapers.lean [60_GE2021|70_Gidney2025]

  Writes `FormalRV/QEC/Exercises/60_GE2021.qec` (d = 27) and `.../70_Gidney2025.qec` (d = 25) —
  the surface-code lattice-surgery form of each paper's program, over the rotated surface patch the
  paper itself uses.

  ## ★★ WHERE THE DISTANCE COMES FROM, AND WHY IT IS NOT 3

  | artifact | code | source |
  |---|---|---|
  | `60_GE2021` | `Surface [[729,1,27]]` | `Audit/GidneyEkera2021/Infra/PhysicalSyndrome.lean:145` `ge2021Distance := 27`; `Infra/L4_Code.lean:26` |
  | `70_Gidney2025` | `Surface [[625,1,25]]` | `Audit/Gidney2025/L4_Code.lean:29` `{ n := 1352, k := 1, d := 25 }`; `Codegen.lean:51` |

  ⚠ **`[[n,k,d]]` IS THE CODE, NOT THE PATCH FOOTPRINT.**  Both papers quote `2(d+1)²` — 1568 and
  1352 — which counts a patch's syndrome ancillas and its inter-patch spacing.  `CSSCode.n` is the
  DATA qubit count of the rotated patch, `d²`: 729 and 625.  Writing the footprint into `[[n,…]]`
  is refused by `parseCodeType`, and rightly: it would claim `rotatedSurface 27` has 1568 data
  qubits.  Both numbers are true; they are about different things.

  ⚠ `d` IS NOT A LABEL HERE.  It sets `rounds=` on every extract and decode, the syndrome band
  (`rounds × Σ checkCount`, `checkCount = d² − 1` per patch), the seam ancilla `k·d − 1`, and the
  merged block's `Σ n`.  Changing it changes every number in the file.

  ## ⚠⚠ WHY THIS EMITTER AND NOT `EmitQecFromQppm.lean`

  `EmitQecFromQppm` is the STRUCTURE-PRESERVING compiler — a `.qppm` gadget becomes a `.qec` gadget,
  a call stays a call.  It is the right route and it is **BLOCKED UPSTREAM for both papers**, for
  reasons that have nothing to do with the code distance.  Measured by
  `scripts/ProbeGadgetBlockers.lean`, which separates a ROOT refusal from a gadget merely blocked on
  an unreached callee:

    60_GE2021      33 gadgets, 27 lowered, 6 unreached — ONE root: `unaryQROMSegCoh` is
                   SELF-RECURSIVE (it calls itself at `d−1`), and a recursive gadget lowers only by
                   unrolling to a numeral.  The other 5 are victims of that one.
    70_Gidney2025  53 gadgets, 33 lowered, 20 unreached — SEVEN roots, every one a
                   `QParamPPMAST.embed (@ shift(…))`, which has no QEC image: a `.qec` address is
                   `family[block][logical]`, three components, so there is no flat wire space to
                   shift.  The other 13 are victims.

  So this file takes the OTHER route, the one that has no gadget-lowering step to block on:

      .prog --parse--> Circ --toQParamPPMAST--> QParamPPMAST --eventsIn--> PPM --> lattice surgery

  ⚠⚠ **AND THAT ROUTE FLATTENS.**  `QParamPPMAST.eventsIn` INLINES every call, so the emitted `.qec` is
  a straight-line program: no `gadget` blocks, no `for`, one statement per logical measurement.
  That is a real loss — [[a-caller-cites-the-callee-never-inlines-it]] — and it is stated here
  rather than left to be inferred from the line count.  It is the cost of shipping the artifact at
  all while the two upstream holes above are open, and it is exactly what the previously-shipped
  `60_GE2021.qec` (11,082 lines) already was.

  ## ⚠⚠ COVERAGE — MEASURED, AND PRINTED ON EVERY RUN

  A `.qec` file has NO COMMENT CHANNEL (`#` is stripped by the reader and the corpus is written
  without comments), so this is where coverage is recorded.

  **EVERY logical measurement is written.**  It was not always so: an earlier version of this file
  carried a single-axis gate copied from `EmitQecExercises.lean` and dropped **418 of GE2021's 2697**
  and **278 of Gidney2025's 1573** measurements — silently, because a dropped statement leaves no
  trace in a file with no comments.  `File.lean:948-955` had already written that hole down
  (*"873 of 5,485 measurements vanishing … a single-axis gate here would rebuild exactly that
  hole"*) and this emitter rebuilt it anyway.  See `renderMeas` for what the reader actually does.

  ⚠ WHAT IS STILL LOSSY, AND IT IS SMALL: a product on ONE patch with SEVERAL factors becomes
  `extract Q[i][0]`, and a single-patch read carries no axis in this grammar — so the line does not
  say which operator was measured.  Multi-patch products (`k ≥ 2`) keep every factor.  The count is
  printed as `… single-patch multi-factor reads lose their axis`.

  ## ★ WHAT IS CHECKED

  The emitter PARSES ITS OWN OUTPUT with `QParamQEC.File.parseQecFile`, the same reader `qec_def`
  uses.  That reader holds the file to: `[[n,k,d]]` against the constructed code, the declared
  stabilizer group against `rotatedSurface d` generator by generator, a merged block's `n` against
  its operands' data qubits, every `extract` range against `rounds × Σ checkCount`, the
  `program[q:,c:,anc:]` header against the body at the declared witness, and the `resource { … }`
  line against `costOf`.  A file that misstates any of them is REFUSED — so these numbers are held
  to, not decorated.
-/
import FormalRV.QParamSpec.Parser
import FormalRV.QParamSpec.Core.SourceLoad
import FormalRV.Descent.CoherentPPM
import FormalRV.Resource.PPMCount
import FormalRV.QParamQEC.File
import FormalRV.QParamSpecQEC.Spec
import FormalRV.QEC.Gidney21.AdaptiveDispatch

open FormalRV.Shor.Program.GateLang
open FormalRV.Descent.CoherentPPM
open FormalRV.PPM.Prog FormalRV.Resource
open FormalRV.QParamSpec.Core
open FormalRV.QEC FormalRV.QParamQEC FormalRV.QEC.Gidney21

/-- One artifact: where its `.prog` is, the code distance the PAPER uses, the parameter point the
file is honest at, and the PPM data width the lowering allocates. -/
structure Job where
  name  : String
  path  : String
  dist  : Nat
  point : VarEnv
  dataW : Nat

def jobs : List Job :=
  [ { name := "60_GE2021"
    , path := "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog"
    , dist := 27
    , dataW := 68
    , point :=
        [("bits",2),("cm",1),("N",3),("Ninv",3),("pBase",0),("wBase",4),("accBase",8),
         ("addBase",10),("wExp",1),("wMul",1),("W",1),("w",2),("gSep",1),("pieceLen",1),
         ("addrZone",14),("expWire",20),("recBase",24),("numMults",1),("numWin",1),
         ("numWinMul",1),("tSize",2),("ctrl",30),("cb",0),("nA",1),
         ("ehM",2),("ehL",0),("ehD",2),("dim",64)] }
  , { name := "70_Gidney2025"
    , path := "FormalRV/Audit/Gidney2025/70_Gidney2025.prog"
    , dist := 25
    , dataW := 72
    , point :=
        [("P",1),("m",2),("mx",1),("my",1),("D",2),("cl",1),("ell",1),("f",1),
         ("w1",1),("W1",2),("w3",1),("W3a",1),("W3b",1),("w4",1),("W4",1),
         ("trunc",1),("maskBits",1),("gradBits",1),("top",64),("recTop",64),("ehLogD",1),
         ("expBase",0),("dlogBase",8),("accBase",16),("resBase",24),("helpBase",32),
         ("addrBase",40),("ppBase",44),("recBase",48),("gradBase",52),("cb",0),
         ("primeStride",4),("offL1",0),("offL3a",0),("offL3b",0),("offL3c",0),("offL4",0)] } ]

/-! ## §1. `.prog` → PPM.  ★ The chain that has no gadget-lowering step. -/

def ppmGenvOf (pf : Exercise.Parser.ProgFile) : PPMGadgetEnv :=
  pf.gadgets.filterMap (fun g =>
    (Circ.toQParamPPMAST g.body).map (fun b =>
      ({ name := g.name, params := g.params, body := b } : PPMGadget)))

def buildPPM (J : Job) : IO (Except String PPMProg) := do
  let src ← SourceLoad.loadProg J.path
  match Exercise.Parser.parseFile src with
  | .error e => return .error s!"`.prog` PARSE FAILED: {e}"
  | .ok pf0 =>
      let rb := Exercise.Parser.recBaseTable pf0.gadgets
      let pf := { pf0 with prog := Exercise.Parser.Circ.rebaseRecArgs rb pf0.qubits pf0.prog }
      match Circ.toQParamPPMAST pf.prog with
      | none   => return .error "`Circ.toQParamPPMAST` REFUSED the program body"
      | some p => return .ok (alloc J.dataW ⟨J.dataW + 1, 0, [], 0⟩
                                (QParamPPMAST.eventsIn (ppmGenvOf pf) J.point [] 0 p)).1

/-! ## §2. One logical measurement → its `.qec` statements. -/

def kindLetter (k : PKind) : String :=
  if k == PKind.x then "X" else if k == PKind.z then "Z" else "Y"

/-- The distinct patches a Pauli product touches, in order. -/
def productPatches (P : PauliProduct) : List PFactor :=
  P.foldl (fun acc f => if acc.any (fun g => g.qubit == f.qubit) then acc else acc ++ [f]) []

/-- **THE SEAM ANCILLA — `Lower.lean`'s `chainAncTiles`, not a second formula.**

`ResourceModel.chainAncData w = w - 1` over `mergeWt = Σ xWtAt`, and `RotatedLogical.lean:79` pins
`(logicalXSupp d).length = d`, so `k` rotated patches give `mergeWt = k·d` and `k·d − 1` data
ancillas.  ⚠ The older `EmitQecExercises.lean` used `(k−1)(d+2)` instead — obtained by
generalising the `d = 3` example, agreeing there (5 and 5) and disagreeing everywhere else (at
`d = 27, k = 2`: 53 versus 29).  This is the derived one. -/
def chainAncTiles (d k : Nat) : Nat := k * d - 1

/-- The merged type a `k`-patch seam binds: `merged<k> [[k·d², k−1, d]]`.

★ `k − 1` logicals, not `k`: the merge measures one joint parity, which is the logical the merged
block LOSES.  `ex_DJ.qec`'s `merged3 [[27,2,3]]` and `merged2 [[18,1,3]]` are this at `d = 3`. -/
def mergedName (k : Nat) : String := s!"merged{k}"

/-- Render one measurement.  Returns the lines, the advanced `c`/`anc` counters, and the merged
arity it used (`0` = a single-patch read, no seam).

## ⚠⚠ THERE IS NO MIXED-AXIS GATE HERE, AND THERE MUST NOT BE ONE

An earlier version refused any product whose factors were not all on one axis, on the belief that
`merge` takes one axis for all factors.  **That belief is false for the reader that runs.**
`File.lean:948-955` says it in as many words:

  > **ONE FACTOR, WITH ITS OWN AXIS.**  ⚠⚠ `commonAxisE` (§1) IS NOT USED HERE, AND ITS DOCSTRING
  > IS WRONG.  `LFactor` carries `kind` PER FACTOR … `Lower.lean:22-24` measures 873 of 5,485
  > measurements vanishing from the corpus because `commonAxis` refuses them, *leaving no line at
  > all*.  A single-axis gate here would rebuild exactly that hole.
  > `merge Z[A[i][0]] X[B[0][2]]` is LEGAL.

`commonAxis` lives on the OLDER `Parser.parseProgram` path (`ParserProgram.lean:388`), not on
`File.parseQecFile`.  The shipped corpus is full of mixed-axis merges that parse — 11 in `10_DJ`,
13 in `30_MeasAdder`, 16 in `gidney`, and `01_primer` writes
`merge Z[Q[0][0]] X[Q[1][0]] Z[Q[1][0]]`.  The gate cost this emitter 418 of GE2021's 2697
measurements and 278 of Gidney2025's 1573, and it rebuilt precisely the hole the tree had already
paid for once.

## ★★ EVERY FACTOR IS WRITTEN; ONLY THE PATCH COUNT IS DEDUPLICATED

The two are different, and conflating them is the OTHER half of this defect.

* The `merge` line carries **every factor of the product, in order** — dropping a second factor on
  an already-named patch would change which operator is measured.
* `k` — which fixes the merged type, the seam ancilla and the syndrome width — is the number of
  **DISTINCT PATCHES**, because that is what the reader counts: `groundPatches` (`File.lean:1062`)
  is `.eraseDups` over `(family, block)`, and both `obMergedN` (`:1255`) and `obExtract` (`:1340`)
  go through it.  An intra-block merge over two logicals of ONE patch holds that patch's data
  qubits ONCE.

★ `merged<k> [[k·d², k−1, d]]`: `k−1` because `k' = Σ kₚ − t` with `t = 1` product measured
(`File.lean:1269-1282`). -/
def renderMeas (d idx : Nat) (P : PauliProduct) (cLo ancLo : Nat)
    : List String × Nat × Nat × Nat :=
  let checks := d * d - 1
  -- ★ DISTINCT PATCHES — the reader's own `groundPatches` deduplication, not the factor count.
  let ps := productPatches P
  let k  := ps.length
  -- ★ EVERY FACTOR, in order.  ⚠ NOT `ps`: two factors on one patch are two factors.
  let factors := String.intercalate " "
                   (P.map (fun f => s!"{kindLetter f.kind}[Q[{f.qubit}][0]]"))
  if k ≤ 1 then
    -- ★ A SINGLE-PATCH READ IS AN `extract`, NOT A MERGE.  No seam, so no `alloc` and no type.
    let bits := d * checks
    let addr := match ps with | [f] => s!"Q[{f.qubit}][0]" | _ => "Q[0][0]"
    ([ s!"  extract {addr} rounds={d} -> c[{cLo},{cLo + bits})"
     , s!"  decode rounds={d} c[{cLo},{cLo + bits})" ], cLo + bits, ancLo, 0)
  else
    let bits := d * (checks * k)
    let anc  := chainAncTiles d k
    ([ s!"  alloc anc[{ancLo},{ancLo + anc})"
     , s!"  {mergedName k} T{idx} = merge {factors} with anc[{ancLo},{ancLo + anc})"
     , s!"  extract T{idx}[0][0] rounds={d} -> c[{cLo},{cLo + bits})"
     , s!"  decode rounds={d} c[{cLo},{cLo + bits})"
     , s!"  {factors} = split T{idx}" ], cLo + bits, ancLo + anc, k)

/-! ## §3. The `codes:` block. -/

def pauliW (p : File.PauliW) : String :=
  String.join (p.map (fun f => kindLetter f.1 ++ "[" ++ toString f.2 ++ "]"))

/-- **THE STABILIZER GROUP IS DERIVED FROM THE CONSTRUCTION, NEVER PASTED.**

`File.declOfCode` computes the block from `rotatedSurface d`; the READER then checks the printed
block back against that same construction, generator by generator (`declMatchesCode`), and holds the
whole declaration to `stabOK` — GF(2) rank `n − k`, pairwise commutation, and the logical basis
condition.  So a wrong derivation cannot ship quietly. -/
def codesBlock (d : Nat) (arities : List Nat) : List String :=
  let n := d * d
  let stab :=
    match File.declOfCode (Codes.Surface.rotatedSurface d) with
    | none    => []
    | some sd =>
      sd.stabs.map (fun p => "    stab    " ++ pauliW p)
        ++ sd.logX.map (fun p => s!"    logX[{p.1}] " ++ pauliW p.2)
        ++ sd.logZ.map (fun p => s!"    logZ[{p.1}] " ++ pauliW p.2)
  "codes:" :: (s!"  Surface [[{n},1,{d}]]:" :: stab)
    -- ★ DECLARED-ONLY, and that is not a gap: nothing constructs a merged code, so its `n` is
    --   checked where it CAN be — at the merge site, by `obMergedN`, against the operands.
    ++ arities.map (fun k => s!"  {mergedName k} [[{k * n},{k - 1},{d}]]")

/-! ## §4. The file. -/

def emitOne (J : Job) : IO Bool := do
  match ← buildPPM J with
  | .error e => IO.println s!"{J.name}: {e}"; return false
  | .ok prog =>
    let patches := max 1 (PPMProg.width prog)
    let mut body : List String := []
    let mut cLo := 0
    let mut ancLo := 0
    let mut mi := 0
    let mut spelt := 0
    let mut mixedAxis := 0
    let mut intraLost := 0
    let mut arities : List Nat := []
    let mut magic := 0
    -- ★★ THE PROGRAM IS WALKED IN ORDER, not `programMeasurements`, which FLATTENS to a list of
    --    Pauli products and so loses where each one sat — a magic draw could then not be placed
    --    among the merges even once the grammar could express it.
    for s in prog do
      for P in stmtMeasurements s do
        let (ls, c', a', k) := renderMeas J.dist mi P cLo ancLo
        body := body ++ ls; cLo := c'; ancLo := a'; mi := mi + 1
        spelt := spelt + 1
        if k ≥ 2 && !arities.contains k then arities := arities ++ [k]
        -- ★ MIXED-AXIS PRODUCTS ARE NOW SPELT, so this is a CENSUS, not a drop count.  It is kept
        --   because "0 mixed-axis" and "mixed-axis handled" are indistinguishable without it — and
        --   the old emitter's 418 were invisible for exactly that reason.
        if !(P.all (fun g => P.head?.all (fun f => g.kind == f.kind))) then
          mixedAxis := mixedAxis + 1
        -- ⚠ THE ONE CASE THAT STILL LOSES OPERATOR CONTENT.  A product on ONE patch with SEVERAL
        --   factors becomes `extract Q[i][0]`, and a single-patch read carries no axis in this
        --   grammar — so which operator was measured is not recovered from the line.  Counted so
        --   it cannot be silent.  (`k ≥ 2` products keep every factor.)
        if k ≤ 1 && P.length > 1 then intraLost := intraLost + 1
      -- ★ THE MAGIC DRAW, at the point the program makes it.  `<count> magic <species> ->
      --   anc[lo,hi)` — the count reads FIRST (owner, 2026-08-25).
      -- ⚠⚠ THE DESTINATION BAND IS **NOT OPTIONAL** IN THE FILE, even though `.magic` can carry
      --   `none`: the reader's arm requires an `->` (`(l.splitOn "->").length == 2`) and then owes
      --   `obCovered` — a draw must land in a band some enclosing `alloc` holds.  So the draw is
      --   preceded by its own one-slot `alloc`, which is also why `anc:` grows by one per draw.
      --   Emitting the bare `1 magic |T>` form got the whole file refused at line 817.
      let drawInto : List String :=
        [ s!"  alloc anc[{ancLo},{ancLo + 1})" ]
      match s with
      | .useT _       =>
          body := body ++ drawInto ++ [s!"  1 magic |T> -> anc[{ancLo},{ancLo + 1})"]
          ancLo := ancLo + 1; magic := magic + 1
      | .useCCZ _ _ _ =>
          body := body ++ drawInto ++ [s!"  1 magic |CCZ> -> anc[{ancLo},{ancLo + 1})"]
          ancLo := ancLo + 1; magic := magic + 1
      | _ => pure ()
    let hdr :=
      [ "params  " ++ String.intercalate ", " (J.point.map Prod.fst)
      , "witness " ++ String.intercalate ", " (J.point.map (fun b => s!"{b.1}={b.2}"))
      , "" ]
      ++ codesBlock J.dist arities.mergeSort
      ++ [ ""
         , s!"program[q: {patches}, c: {cLo}, anc: {ancLo}] (Surface[{patches}] Q):" ]
    let txt0 := String.intercalate "\n" (hdr ++ body) ++ "\n"
    -- ★★★ THE `resource` LINE IS COUNTED OFF THE PARSE OF THIS VERY TEXT, not beside it.  Counting
    --     from the emitter's own bookkeeping was wrong on two keys the last time it was tried, and
    --     `QParamSpecQEC` refused it — which is what that layer is for.  Parsing the text back and
    --     reading the canonical columns off the statements makes the claim and the program the same
    --     object by construction.
    -- ⚠ `allocs` IS CLAIMED: `alloc anc[lo,hi)` is recorded by the reader for the header check and
    --   emits no `QECStmt`, so the column reads 0 on a `.qec` — a `0` here is evidence of nothing
    --   and is written only because the reader recomputes it the same way.
    match File.parseQecFile txt0 with
    | .error e =>
        IO.println s!"{J.name}: ⚠ EMITTED TEXT IS REFUSED BY THE READER — {e.take 400}"
        IO.FS.writeFile s!"FormalRV/QEC/Exercises/{J.name}.qec" txt0
        return false
    | .ok f =>
      let env0 : String → Nat := fun v => ((J.point.find? (fun p => p.1 == v)).map Prod.snd).getD 0
      match File.resolveProg f.gadgets f.prog with
      | .error e => IO.println s!"{J.name}: INTERNAL — cannot resolve its own output: {e}"
                    return false
      | .ok rp =>
        let res :=
          s!"resource \{ merges: {Kernel.Resource.progMerges env0 rp}, \
extracts: {Kernel.Decode.progExtracts env0 rp}, \
decodes: {Kernel.Decode.progDecodes env0 rp}, \
allocs: {Kernel.Resource.progAllocs env0 rp}, \
magic: {Kernel.Resource.progMagic env0 rp} }"
        let txt := txt0 ++ "\n" ++ res ++ "\n"
        IO.FS.writeFile s!"FormalRV/QEC/Exercises/{J.name}.qec" txt
        -- ★ PARSE IT BACK, WITH the resource line.  The emitter is not trusted; the reader is.
        match File.parseQecFile txt with
        | .error e =>
            IO.println s!"{J.name}: ⚠ the `resource` line is REFUSED — {e.take 400}"
            return false
        | .ok _ =>
            IO.println s!"{J.name}: ok — d={J.dist} [[{J.dist * J.dist},1,{J.dist}]], \
q={patches} c={cLo} anc={ancLo}, {spelt}/{spelt} measurements spelt \
(of which {mixedAxis} MIXED-AXIS, all written), \
{intraLost} single-patch multi-factor reads lose their axis, \
{magic} magic draws, merged arities {arities.mergeSort}"
            return true

def main (args : List String) : IO Unit := do
  let sel := args.filter (fun a => !a.startsWith "-")
  let js := if sel.isEmpty then jobs else jobs.filter (fun j => sel.contains j.name)
  if js.isEmpty then
    IO.println s!"no job matches {sel} — known: {jobs.map Job.name}"
    return
  let mut ok := 0
  for J in js do
    if ← emitOne J then ok := ok + 1
  IO.println ""
  IO.println s!"--- {ok} / {js.length} artifacts emitted AND accepted by the reader. \
A file the reader refuses is not an artifact. ---"
