/-
  scripts/EmitQecExercises.lean — RENDER THE COMPILED CORPUS AS READABLE `.qec` PROGRAMS.

      LEAN_NUM_THREADS=4 lake env lean --run scripts/EmitQecExercises.lean

  Writes `FormalRV/QEC/Exercises/*.qec`: each corpus example, taken `.prog` → `Circ` → PPM →
  d=27 surface-code lattice surgery, written out in the SAME surface syntax as
  `FormalRV/QEC/Examples/*.qec` so it can be read side by side with them — and PARSED BACK.

  ★ THE EMITTER PARSES ITS OWN OUTPUT.  `QParamQEC/Parser` checks the `[[n,k,d]]` against the
  constructed code, that a merged block's `n` equals its operands' data qubits, that every
  `extract` range is exactly `rounds × checks`, and that the `program[q:,c:,anc:]` header matches
  the body.  A file that misstates any of them is REFUSED, so these numbers are held to, not
  decorated.

  ⚠ THE ANCILLA COLUMN IS A STATED CONVENTION, NOT A DERIVED COUNT.  `07_merge_two_blocks.qec`
  allocates 5 for a two-patch d=3 seam; this generalises that to `d + 2` per adjacent pair and
  nothing more.  `06_merge_cheap_logicals_one_block.qec` already warns "prices only the operator
  weight, do not quote a total from this file" — the same caveat applies here, and the open
  one-basis/two-basis extraction-ancilla decision sits underneath it.
-/
import FormalRV.QParamSpec.Parser
import FormalRV.QParamSpec.Core.SourceLoad
import FormalRV.Descent.CoherentPPM
import FormalRV.Resource.PPMCount
import FormalRV.QParamQEC.FromQec
import FormalRV.QEC.Gidney21.AdaptiveDispatch
import FormalRV.QParamSpecQEC.Spec

open FormalRV.Shor.Program.GateLang
open FormalRV.Descent.CoherentPPM
open FormalRV.PPM.Prog FormalRV.Resource
open FormalRV.QParamSpec.Core
open FormalRV.QEC.Gidney21

/-- d = 27 is what `compileToQEC` verifies against. -/
def DIST : Nat := 27
def PATCH_N : Nat := DIST * DIST          -- 729
def PATCH_CK : Nat := PATCH_N - 1         -- 728 checks

def ppmGenvOf (pf : Exercise.Parser.ProgFile) : PPMGadgetEnv :=
  pf.gadgets.filterMap (fun g =>
    (Circ.toQParamPPMAST g.body).map (fun b =>
      ({ name := g.name, params := g.params, body := b } : PPMGadget)))

def buildPPM (nm : String) (env : VarEnv) (dataW : Nat) : IO (Option PPMProg) := do
  let src ← SourceLoad.loadProg s!"FormalRV/QParamSpec/QParam/{nm}.prog"
  match Exercise.Parser.parseFile src with
  | .error _ => return none
  | .ok pf0 =>
      let rb := Exercise.Parser.recBaseTable pf0.gadgets
      let pf := { pf0 with prog := Exercise.Parser.Circ.rebaseRecArgs rb pf0.qubits pf0.prog }
      match Circ.toQParamPPMAST pf.prog with
      | none   => return none
      | some p => return some (alloc dataW ⟨dataW + 1, 0, [], 0⟩
                                 (QParamPPMAST.eventsIn (ppmGenvOf pf) env [] 0 p)).1

def kindLetter : PKind → String
  | .x => "X" | .y => "Y" | .z => "Z"

/-- The distinct patches a Pauli product touches, in order. -/
def productPatches (P : PauliProduct) : List PFactor :=
  P.foldl (fun acc f => if acc.any (fun g => g.qubit == f.qubit) then acc else acc ++ [f]) []

/-- Is every factor on the same axis?  The `.qec` `merge` production requires it
    (`parseFactors >>= commonAxis`), and a MIXED product has no single-seam spelling here. -/
def sameAxis (P : PauliProduct) : Bool :=
  match P with
  | []      => true
  | f :: fs => fs.all (fun g => g.kind == f.kind)

/-- Render one measurement.  Returns the lines, the advanced counters, and whether it was
    EXPRESSIBLE as a `.qec` statement. -/
def renderMeas (idx : Nat) (P : PauliProduct) (cLo ancLo : Nat)
    : List String × Nat × Nat × Bool :=
  let fs := productPatches P
  let k  := fs.length
  let factors := String.intercalate " "
                   (fs.map (fun f => s!"{kindLetter f.kind}[Q[{f.qubit}][0]]"))
  if k ≤ 1 then
    let bits := DIST * PATCH_CK
    let addr := match fs with | [f] => s!"Q[{f.qubit}][0]" | _ => "Q[0][0]"
    ([ s!"  extract {addr} rounds={DIST} -> c[{cLo},{cLo + bits})"
     , s!"  decode rounds={DIST} c[{cLo},{cLo + bits})"
     , "" ], cLo + bits, ancLo, true)
  else if !sameAxis P then
    -- ⚠ NOT EXPRESSIBLE.  Written out as a comment rather than dropped: the compiler DOES route
    -- this product (`Gidney21.mixedMerge`, one gadget over a twisted composite code), but the
    -- `.qec` `merge` production takes ONE axis for all factors, so there is no statement here
    -- that means it.  Silently omitting it would make this file look complete.
    ([ s!"  # MIXED-AXIS, NOT EXPRESSIBLE IN THIS SURFACE: {factors}"
     , s!"  #   compiled by `mixedMerge` as ONE gadget over a twisted composite code;"
     , s!"  #   the `.qec` `merge` production is single-axis (`commonAxis`)."
     , "" ], cLo, ancLo, false)
  else
    let bits := DIST * (PATCH_CK * k)
    let anc  := (k - 1) * (DIST + 2)
    ([ s!"  alloc anc[{ancLo},{ancLo + anc})"
     , s!"  mergedSurface[[{PATCH_N * k},1,{DIST}]] T{idx} = merge {factors} with anc[{ancLo},{ancLo + anc})"
     , s!"  extract T{idx}[0][0] rounds={DIST} -> c[{cLo},{cLo + bits})"
     , s!"  {factors} = split T{idx}"
     , s!"  decode rounds={DIST} c[{cLo},{cLo + bits})"
     , "" ], cLo + bits, ancLo + anc, true)

/-- **STRIP THE COMMENTS.**  Owner directive: these exercise artifacts are to be read as PROGRAMS,
not as essays about themselves.  Every `#` line is dropped and runs of blank lines collapse to one.

⚠ Safe HERE and not in general: the `.ppm` and `.qec` readers treat `#` as a comment to the end of
line and carry no data in one.  `.sysprog` is DIFFERENT -- its `# schedule` / `# holds` / `# cycle`
lines are parsed, so the same strip there would delete the machine parameter point. -/
def stripComments (s : String) : String :=
  let keep := (s.splitOn "
").filter (fun l => !(l.trim.startsWith "#"))
  -- ⚠ ACCUMULATOR, NOT HEAD RECURSION: a `.qec` exercise is thousands of lines and the obvious
  --   `a :: squash rest` overflowed the interpreter stack on the first run.
  let squash := keep.foldl (fun acc l =>
    match acc with
    | prev :: _ => if prev.trim.isEmpty && l.trim.isEmpty then acc else l :: acc
    | [] => [l]) []
  String.intercalate "
" squash.reverse

def emit (nm : String) (env : VarEnv) (dataW : Nat) : IO Unit := do
  match ← buildPPM nm env dataW with
  | none => IO.println s!"{nm}: no PPM (the arrow refused the program)"
  | some prog =>
      let ms      := programMeasurements prog
      let patches := max 1 (PPMProg.width prog)
      let mut body : List String := []
      let mut cLo := 0
      let mut ancLo := 0
      let mut spelt := 0
      let mut singles := 0
      let mut mixed := 0
      let mut mi := 0
      let mut magicDraws := 0
      -- ★★ THE PROGRAM IS WALKED IN ORDER, NOT `programMeasurements`.
      --   `programMeasurements` FLATTENS the program to a list of Pauli products, which loses
      --   where each one sat — so a magic draw could not be placed among the merges even once the
      --   grammar could express it.  Walking statement by statement keeps the position.
      for s in prog do
        for P in stmtMeasurements s do
          let (ls, c', a', ok) := renderMeas mi P cLo ancLo
          body := body ++ ls; cLo := c'; ancLo := a'; mi := mi + 1
          if ok then
            spelt := spelt + 1
            -- a single-patch read emits `extract`+`decode` but NO merge and NO alloc
            if (productPatches P).length ≤ 1 then singles := singles + 1
          else mixed := mixed + 1
        -- ★ THE MAGIC DRAW, at the point the program makes it.
        match s with
        | .useT _ =>
            body := body ++ ["  syscall magic |T> x1", ""]; magicDraws := magicDraws + 1
        | .useCCZ _ _ _ =>
            body := body ++ ["  syscall magic |CCZ> x1", ""]; magicDraws := magicDraws + 1
        | _ => pure ()
      let hdr :=
        s!"# {nm} — COMPILED TO SURFACE-CODE LATTICE SURGERY (d = {DIST}).\n" ++
        s!"# GENERATED from FormalRV/QParamSpec/QParam/{nm}.prog — do not edit; regenerate with\n" ++
        s!"# scripts/EmitQecExercises.lean.  Parameter point: {env}.\n" ++
        "#\n" ++
        s!"# THE CHAIN.  .prog --parse--> Circ --toQParamPPMAST--> QParamPPMAST --eventsIn--> PPM ({prog.length} stmts)\n" ++
        s!"#   --Gidney21.compileToQEC--> {ms.length} verified merges, one per logical measurement.\n" ++
        "#\n" ++
        "# WHAT IS PROVEN.  `compileToQEC`'s `hcorrect` field is `ScheduleFullyCorrect`: every merge\n" ++
        "# has correct syndrome extraction AND measures its target logical.  It is discharged for\n" ++
        "# EVERY input by `fullSchedule_fully_correct`, so it is a TOTAL proof — and a total proof is\n" ++
        "# worth exactly its COVERAGE, which is why the next line is here and not omitted.\n" ++
        "#\n" ++
        s!"# ⚠ COVERAGE.  {ms.length} logical measurements; the compiler gives one verified merge each.
" ++
        s!"#   OF THOSE, {spelt} are written below as `.qec` statements and {mixed} are MIXED-AXIS and
" ++
        s!"#   appear ONLY as comments — the `.qec` `merge` production is single-axis (`commonAxis`),
" ++
        s!"#   while `Gidney21.mixedMerge` routes a mixed product as ONE gadget over a twisted
" ++
        s!"#   composite code.  The gap is in this SURFACE SYNTAX, not in the compiler.
" ++
        s!"#   T/CCZ magic injections in this program: {countMagicT prog + countMagicCCZ prog}.
" ++
        (if countMagicT prog + countMagicCCZ prog == 0 then
           "#   Zero, so the schedule covers the whole program.\n"
         else
           s!"#   ★ ALL {countMagicT prog + countMagicCCZ prog} ARE SCHEDULED, as `syscall magic` draws at the point\n" ++
           "#   the program makes them, and the `resource` line's `magic:` key counts them.\n" ++
           "#   ⚠ WHAT IS STILL MISSING IS THEIR MERGE.  A T teleportation is a joint Z̄⊗Z̄ merge\n" ++
           "#   against the magic patch, and `PPMStmt.useT q` names only `q` — the magic patch has\n" ++
           "#   no index in that IR, so no honest Pauli product exists for `stmtMeasurements` to\n" ++
           "#   return and `Gidney21.programUnrouted` counts each one as UNROUTED.  The draw is\n" ++
           "#   charged here; the seam that consumes it is not yet written.\n") ++
        "#\n" ++
        "# ⚠ The `anc:` column is a STATED CONVENTION — (k-1)*(d+2) per k-patch seam, generalising\n" ++
        "#   07_merge_two_blocks.qec's 5 at d=3.  It is not a derived count; do not quote it.\n" ++
        "\n" ++
        "codes:\n" ++
        s!"  Q : {patches} x rotatedSurface[[{PATCH_N},1,{DIST}]]\n" ++
        "\n" ++
        s!"program[q: {patches}, c: {cLo}, anc: {ancLo}]:\n"
      -- ★★★ THE `resource` LINE IS COUNTED OFF THE PARSE OF THIS VERY FILE, not computed beside
      --     it.  My first attempt counted from the emitter's own bookkeeping and was WRONG on two
      --     keys — `QParamSpecQEC` refused it, which is exactly what that layer is for.  Parsing
      --     the text back and reading `costOf` off the statements makes the claim and the program
      --     the same object by construction.
      -- ⚠ `allocs` is deliberately NOT claimed: `alloc anc[lo,hi)` is recorded by the parser for
      --   the header check and emits NO `QECStmt`, so the key reads 0 on every `.qec` file and a
      --   `allocs: 0` claim would be evidence of nothing.
      let txt0 := hdr ++ String.intercalate "\n" body
      let res :=
        match FormalRV.QParamQEC.Parser.parseProgram txt0 with
        | .error _ => ""
        | .ok (_, sts, _, _) =>
            let c := FormalRV.QParamSpecQEC.costOf sts
            s!"\n  resource \{ merges: {c.merges}, extracts: {c.extracts}, decodes: {c.decodes}, magic: {c.magic} }\n"
      let txt := txt0 ++ res
      IO.FS.writeFile s!"FormalRV/QEC/Exercises/{nm}.qec" (stripComments (txt))
      -- ★ PARSE IT BACK.  The emitter is not trusted; the parser is.
      match FormalRV.QParamQEC.Parser.parseProgram txt with
      | .error e => IO.println s!"{nm}: ⚠ EMITTED BUT REFUSED BY THE PARSER — {e.take 160}"
      | .ok _    => IO.println s!"{nm}: ok — {ms.length} merges, q={patches} c={cLo} anc={ancLo}"

def main : IO Unit := do
  IO.FS.createDirAll "FormalRV/QEC/Exercises"
  emit "10_DJ"        [("theta",1),("phaseNum",1),("phaseDen",2),("n",3),("a",5)] 12
  emit "20_Grover"    [("n",2),("k",1),("s",1),("anc",8),("rec",16)] 24
  emit "30_MeasAdder" [("n",3)] 16
  emit "40_Lookup"    [("d",2),("W",4),("addrBase",0),("ancBase",8),("posBase",16),
                       ("posStride",1),("ctlW",20)] 28
  -- ⚠⚠ `60_GE2021` AND `70_Gidney2025` ARE **NOT EMITTED HERE ANY MORE.**  They are owned by
  --    `scripts/EmitQecPapers.lean`, which writes the SAME two paths — and two owners for one path
  --    is not a redundancy, it is a race whose loser is whichever ran last.
  --
  --    The two differ in a way that is not cosmetic:
  --      · `EmitQecPapers` emits at the PAPER'S distance (d = 27 and d = 25); this file is `DIST = 27`
  --        for everything, which is wrong for Gidney2025.
  --      · `EmitQecPapers` writes EVERY factor of every measured product.  `renderMeas` here still
  --        carries a single-axis pre-filter (`sameAxis`, §`renderMeas`) that turns a mixed-axis
  --        product into a `#` COMMENT — and comments are then stripped, so the statement leaves no
  --        trace.  Measured on these two programs: 418 of GE2021's 2697 and 278 of Gidney2025's
  --        1573 measurements.  `File.lean:948-955` records that a single-axis gate is exactly the
  --        hole that lost 873 of 5,485 measurements once already.
  --      · this file validates with `Parser.parseProgram`, the OLDER reader, which DOES refuse a
  --        mixed axis (`ParserProgram.lean:388` → `Parser.commonAxis`) — so it would report its own
  --        output as good while the reader that actually binds these files rejects the premise.
  --
  --    ★ The four `emit` calls above are left as they are: they are the teaching corpus, they are
  --      all `d = 3`… except that `DIST = 27` here too, which is why nothing above is regenerated
  --      from this file either.  It is kept for the `.prog → PPM → surgery` chain it documents.

#eval main
