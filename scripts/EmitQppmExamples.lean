/-
  scripts/EmitQppmExamples.lean — THE CORPUS AT PPM LEVEL, WITH ITS STRUCTURE INTACT.

      LEAN_NUM_THREADS=4 lake env lean --run scripts/EmitQppmExamples.lean

  Writes `FormalRV/PPM/Examples/*.qppm`: each `.prog` compiled to PPM by lowering ONLY THE LEAVES.

  ⚠⚠ THIS REPLACES AN EMITTER THAT INLINED.  The previous `.ppm` corpus went through
  `QParamPPMAST.eventsIn`, which substitutes every gadget call and unrolls every loop: `20_Grover.prog`'s
  SEVEN gadgets and ELEVEN loops came out as ZERO and ZERO.  The artifact was a flattened trace of
  one parameter point, not a compilation of the program.

  ★ `Circ.toQParamPPMAST` is the correct arrow and needs no help: `.call -> .call`, `forRange ->
  forRange`, and only the leaves move -- `H q` to three `rot` (Z-X-Z), `Rz q k` to one, `X`/`CX`/
  `CCX` to `gate`, `measure` to `meas`, `cif` to `cond`.

  ★ THE EMITTER PARSES ITS OWN OUTPUT.  Nothing is written unless `QParamPPM.File.parseFile` reads
  it back and returns the same gadget count, loop count and program.
-/
import FormalRV.QParamSpec.Parser
import FormalRV.QParamSpec.Core.SourceLoad
import FormalRV.QParamPPM.Render
import FormalRV.QParamPPM.File
import FormalRV.QParamSpecPPM.SourceSpecs
import FormalRV.Descent.CoherentPPM

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.Core
open FormalRV.QParamPPM
-- ★ ONE COPY OF THE SOURCE SLICER.  `specBlocksOf`/`srcOf` moved to
--   `FormalRV/QParamSpecPPM/SourceSpecs.lean` so the emitter and
--   `scripts/CheckQppmClauseTransfer.lean` cut the source the SAME way -- two copies of a
--   four-rule line slicer is how a checker ends up agreeing with the bug it should catch.
open FormalRV.QParamSpecPPM.SourceSpecs

/-- Count gadget calls and loops, so the round-trip compares STRUCTURE and not just bytes. -/
partial def shape : QParamPPMAST → Nat × Nat
  | .call _ _ _        => (1, 0)
  | .forRange _ _ _ b  => let (c, l) := shape b; (c, l + 1)
  | .forRangeH _ _ _ b => let (c, l) := shape b; (c, l + 1)
  | .forRangeDown _ _ b => let (c, l) := shape b; (c, l + 1)
  | .app a b           => let (c1, l1) := shape a; let (c2, l2) := shape b; (c1 + c2, l1 + l2)
  | .cond _ b          => shape b
  | .embed _ b         => shape b
  | .ite _ x y         => let (c1, l1) := shape x; let (c2, l2) := shape y; (c1 + c2, l1 + l2)
  | _                  => (0, 0)

def emit (nm : String) : IO Unit := do
  -- ⚠⚠ A MISSING OR UNREADABLE SOURCE MUST REFUSE **THIS FILE**, NOT KILL THE RUN.
  --   Two failures hid here at once.  When the corpus moved to `Corpus/<Subject>/`, `srcOf` still
  --   pointed at the old directory and the emitter wrote NOTHING while reporting nothing — a
  --   missing source read as empty text.  Then `10_DJ.prog`'s `use 01_primer.prog`, which the move
  --   also broke, threw an UNCAUGHT exception that ended the whole run after the first file, so
  --   thirteen files silently kept their stale contents.
  --   Now: caught, named, and the remaining files still emit.
  let src ← try SourceLoad.loadProg (srcOf nm) catch e => pure s!"\x00{e}"
  if src.isEmpty then
    IO.println s!"{nm}: ⚠ SOURCE UNREADABLE — {srcOf nm} is empty or absent"
    return
  if src.startsWith "\x00" then
    IO.println s!"{nm}: ⚠ SOURCE REFUSED — {(src.drop 1).take 110}"
    return
  match Exercise.Parser.parseFile src with
  | .error e => IO.println s!"{nm}: .prog REFUSED — {e.take 90}"
  | .ok pf0 =>
    -- ★★★★ **§9.6 SURFACE → PHYSICAL.**  `parseChecked` — the ONLY documented door into this tree —
    --   is `parseFile` PLUS `resolveRecArgs`.  Skipping it compiles a DIFFERENT circuit than
    --   `prog_def` binds for every program whose top-level call passes a RECORD BASE:
    --     30_MeasAdder  `gidneyAddMeasured` arg `cb`:  0  should be  3*n
    --     40_Lookup     `unaryQROMCoh`      arg `cb`:  0  should be  ctlW + 1
    --   ⚠ NOT `parseChecked` itself: that also runs `checkFile`, whose refusals would newly gate
    --     emission for unrelated reasons.  ⚠ `resolveRecArgs` is NOT idempotent — exactly one
    --     application per pipeline, and this is it.
    let pf := Exercise.Parser.resolveRecArgs pf0
    -- every gadget body, lowered LOCALLY; nothing inlined
    -- ★★ `compileGates` IS THE "TO PPM" STEP.  `toQParamPPMAST` keeps the structure and lowers the
    --   leaves to `gate`/`rot`; a `gate CX q[a], q[b]` is still an UNCOMPILED GATE sitting in a PPM
    --   program.  This turns each one into the Pauli rotations it is -- a CNOT is three π/4
    --   rotations -- using the symbolic mirror of the repo's verified `GateDictionary`.
    let gs : List PPMGadget := pf.gadgets.filterMap (fun g =>
      (Circ.toQParamPPMAST g.body).map (fun b => ⟨g.name, g.params, b⟩))
    match Circ.toQParamPPMAST pf.prog with
    | none => IO.println s!"{nm}: toQParamPPMAST refused the top-level program"
    | some prog =>
      -- ★★ THE QParamSpecPPM SPEC, DERIVED FROM THE PROGRAM -- never hand-written.
      --   Every key is COUNTED off the parametric program with calls resolved through the gadget
      --   memo, so the file states what it actually costs rather than what someone believed.
      let memo := buildMemo gs
      let c := (prog.countsWith memo).fold
      let rec_ := recursiveGadgets gs
      -- ⚠ A RECURSIVE GADGET MAKES THE FIGURE A LOWER BOUND, and the file must say so rather
      --   than print a number that looks exact.  `unaryQROMSegCoh` calls itself.
      -- ⚠⚠ A LIBRARY HAS NO ENTRY POINT, SO ITS TOP-LEVEL COUNT IS ZERO — AND `meas: 0, frame: 0,
      --   magicT: 0` IS TRIVIALLY TRUE.  `cuccaro`, `gidney` and `modmult` define gadgets and no
      --   program; their cost lives in the gadgets, which nothing calls from inside the file.
      --   Shipping the zeros unlabelled would put a vacuous claim next to thirteen real ones and
      --   make the corpus look uniformly specified.  The label says which it is.
      let isLib := (Render.renderBody 2 prog).isEmpty
      let bound := if isLib then "library-no-entry-point"
                   else if rec_.isEmpty then "exact" else "lower-bound"
      let resource : List (String × String) :=
        [ ("meas",   c.meas.pretty)
        , ("frame",  c.frame.pretty)
        , ("magicT", c.magicT.pretty)
        , ("synthEps", (foldE c.synthEps).pretty)
        , ("bound",  bound) ]
      -- ★★ ONE SPEC PER UNIT, WITH ITS SEMANTICS — not resource alone.
      --
      -- ★ THE SEMANTIC CLAUSES ARE INHERITED VERBATIM, and that is correctness, not laziness:
      --   `toQParamPPMAST` compiles the SAME circuit, so the states a gadget assumes and ensures are
      --   unchanged by lowering it.  Re-deriving them here would be inventing a second statement
      --   of the same thing — the duplication this project forbids.
      --
      -- ★★ TWO CLAUSES ARE ADDED, AND THEY ARE WHAT MAKES A PPM SPEC DIFFERENT FROM A CIRCUIT ONE:
      --
      --   `within` — AT PPM EVERY STATE IS APPROXIMATE.  A π/8 rotation is performed by consuming
      --     a DISTILLED state, and distillation leaves an infidelity `epsT`.  So `ensures` cannot
      --     be claimed exactly; it holds to within the accumulated error, and by subadditivity of
      --     trace distance that is at most one `epsT` per state consumed — a figure this file
      --     already counts rather than assumes.
      --
      --   `paths`  — A PPM PROGRAM IS MEASUREMENT-DRIVEN, so it has no single execution.  Every
      --     `measure` splits it, and the `when m[k]:` frame corrections exist precisely to make
      --     the branches agree.  `ensures` must therefore hold on EVERY outcome assignment, not
      --     on some path: `all` is a universal quantifier over `2^meas` branches, and it is what
      --     makes those corrections load-bearing instead of decorative.
      -- ⚠⚠ PARENTHESISE BOTH.  `·` binds tighter than `+`, so `7+(n-2-1)·7·epsT` reads as
      --   `7 + ((n-3)·7·epsT)` — NOT the budget — and `2^14+(n-2-1)·14` reads as `(2^14) + …`
      --   rather than `2^(…)`. The same silent-precedence defect the `.prog` `if` production
      --   already had: a well-formed expression that means something else.
      let paren (e : GExpr) : String :=
        let s := (foldE e).pretty
        match foldE e with
        | .lit _ => s
        | .var _ => s
        | _      => "(" ++ s ++ ")"
      -- ★★ **THE ERROR RIDES ON `ensures`, AND IT COMES FROM DECOMPOSITION.**
      --
      -- ⚠⚠ IT IS NOT magicT·epsT.  A distilled |T> is PERFECT, so injecting one is EXACT and
      --   π/2, π/4, π/8 all compile with zero error -- a gadget full of Toffolis approximates
      --   NOTHING.  Charging error per magic state was the wrong model and made almost every
      --   gadget look approximate when almost every gadget is exact.
      --
      -- ★ THE ERROR ENTERS WHERE A ROTATION HAS NO EXACT Clifford+T FORM and must be synthesised
      --   into a finite sequence -- `ExactSynthesisImpossible.QFTinv_not_exactly_cliffordT` is the
      --   theorem that no such form exists.  That is `ppmRot`, and only `ppmRot`.
      --
      -- ★ THE MEASURE IS THE REPO'S OWN: `||.||` is the L2 operator norm
      --   (`Matrix.Norms.L2Operator`), which is what `Core/ApproxQFT.lean` and
      --   `Descent/ApproxError.lean` state every approximation result in --
      --     dropRotationError_le  : ||e^{i0} - 1|| <= |0|     the per-rotation term
      --     prod_dist_le          : errors inside a product ADD
      --     aqft_circuit_error_le : the assembled circuit bound
      --   which is exactly why the budget here is a SUM of per-instance `synthEps[e]`.
      --
      -- ★ AN EXACT POSTCONDITION CARRIES NO SUFFIX, and now that is the COMMON case.
      let specLines (unitCounts : PPMCounts) (inherited : List String) : List String :=
        let e := foldE unitCounts.synthEps
        if e.pretty == "0" then inherited
        else
          let bnd := "  within ||.|| <= " ++ paren e
          if inherited.any (fun l => l.trim.startsWith "ensures") then
            inherited.map (fun l => if l.trim.startsWith "ensures" then l ++ bnd else l)
          else inherited ++ ["  ensures    unspecified" ++ bnd]
      -- the source `.prog`'s own spec blocks, by unit, kept as text
      let srcSpecs := specBlocksOf src
      -- ★★★★ THE `amps` LINE AND THE `define` TABLE, CARRIED INTO THE ARTIFACT.
      -- ⚠⚠ WITHOUT THEM EVERY SPEC CITING A DECLARED NAME DENOTES THE ZERO VECTOR, silently:
      --   `SExpr.evalF`'s `.app` arm is `| none => 0`.  `SpecParse.blockOf` now REFUSES such a
      --   block, so the omission is a hard error rather than a vacuous "proof".
      let (ampsL, defsL) := headerTablesOf src
      let file : QppmFile :=
        { params := pf.params, qubits := pf.qubits, cwidth := pf.records,
          amps := ampsL, defines := defsL,
          gadgets := gs, prog := prog, resource? := some resource,
          specs :=
            -- ★ one block per GADGET, then the program's
            (gs.map (fun g =>
              let gc := (g.body.countsWith memo).fold
              let inh := (srcSpecs.find? (fun s => s.1 == g.name)).map Prod.snd |>.getD []
              (g.name,
                 specLines gc inh
                 ++ ["  resource   { meas: " ++ gc.meas.pretty
                       ++ ", frame: " ++ gc.frame.pretty
                       ++ ", magicT: " ++ gc.magicT.pretty
                       ++ ", synthEps: " ++ (foldE gc.synthEps).pretty ++ " }"])))
            ++ [("program",
                 specLines c ((srcSpecs.find? (fun s => s.1 == pf.progName)).map Prod.snd
                                |>.getD ((srcSpecs.find? (fun s => s.1 == "program")).map Prod.snd
                                |>.getD []))
                 ++ ["  resource   { meas: " ++ c.meas.pretty
                       ++ ", frame: " ++ c.frame.pretty
                       ++ ", magicT: " ++ c.magicT.pretty
                       ++ ", synthEps: " ++ (foldE c.synthEps).pretty
                       ++ ", bound: " ++ bound ++ " }"])] }
      -- ★★ THE Clifford+T GATE, AT THE POINT OF PRODUCTION.  Not a separate `check_*.py`: a
      --   rename silently disables one of those, and this invariant is the owner's central rule.
      --   Nothing is written if any rotation is neither π/2, π/4 nor π/8.
      -- ★★ **PPM HAS NO ROTATION INSTRUCTION.**  The only physical operation is a joint Pauli
      --   measurement; a Clifford is commuted into the frame, never executed.  `rot Z q[i] by
      --   pi/2^2` in an artifact wrote an S-type Clifford as if the hardware had one.  1165 such
      --   lines were being emitted.  Nothing is written if a single one survives.
      let stray := prog.strayRots ++ gs.flatMap (fun g => g.body.strayRots)
      if !stray.isEmpty then
        IO.println s!"{nm}: ⚠ ROTATIONS SURVIVE — {stray.length}, exps = {(stray.map (fun r => r.exp.pretty)).eraseDups.take 5}"
      else
      let txt := Render.renderFile file
      let (calls, loops) := shape prog
      let gloops := (gs.map (fun g => (shape g.body).2)).foldl (· + ·) 0
      match Parser.parseFile txt with
      | .error e => IO.println s!"{nm}: ⚠ EMITTED BUT REFUSED BY ITS OWN READER — {e.take 110}"
      | .ok back =>
        -- ★★ **THE GATE IS THE FIXPOINT `render (parse t) = t`, NOT A TALLY.**
        --
        -- ⚠⚠ IT USED TO COMPARE `back.gadgets.length != gs.length` — a GADGET COUNT.  That is
        --   blind to everything that goes wrong INSIDE a gadget, and something did: `parseCall`
        --   returned an empty remainder, so a gadget call TRUNCATED its block and every statement
        --   after it was dropped.  The gadget count stayed exactly right while all FOURTEEN
        --   artifacts lost lines — `70_Gidney2025` 1158 → 1000, `40_Lookup` 138 → 110.  The spec
        --   column is derived from the PARSED program, so those numbers described a program that
        --   was not the one on disk.
        --
        -- ★ The fixpoint needs no second printer and no notion of what a difference MEANS: if the
        --   reader drops it or the printer respells it, the text moves, and the text is checked.
        let round := Render.renderFile back
        if round != txt then
          let ls := txt.splitOn "\n"
          let bs := round.splitOn "\n"
          let d := (ls.zip bs).findSome? (fun (x, y) => if x == y then none else some (x, y))
          IO.println s!"{nm}: ⚠ DOES NOT ROUND-TRIP — {ls.length} lines -> {bs.length}; \
first divergence {d}"
        else
          IO.FS.writeFile (dstOf nm) txt
          IO.println s!"{nm}: {gs.length} gadgets, {calls} calls, {loops + gloops} loops, \
{(txt.splitOn "\n").length} lines"

/-- ⚠ **A CONTROL THAT CANNOT FIRE IS NOT A CONTROL.**  `nonCliffordT` returns `[]` on the whole
corpus, which is the RESULT -- and is also exactly what a detector that never looks would return.
So it is shown catching both violations it exists for before the corpus is trusted to pass it. -/
def selfTest : IO Bool := do
  let fineR  : RotSym := ⟨false, .lit 3, [⟨.var "q", .z, .q⟩]⟩
  let fine   := QParamPPMAST.rot fineR                                             -- π/8: legal
  let deep   := QParamPPMAST.rot ⟨false, .lit 5, [⟨.var "q", .z, .q⟩]⟩              -- π/32: closed, NOT primitive
  let param  := QParamPPMAST.rot ⟨false, .var "k", [⟨.var "q", .z, .q⟩]⟩            -- parametric: should be ppmRot
  let buried := QParamPPMAST.forRange "i" (.lit 0) (.var "n") (.cond ⟨.lit 0, .c⟩ deep)  -- and it looks INSIDE
  let ok := fine.nonCliffordT.isEmpty && deep.nonCliffordT.length == 1
            && param.nonCliffordT.length == 1 && buried.nonCliffordT.length == 1
  -- ★★ AND THE NO-ROTATION GATE.  PPM has no rotation instruction, so `strayRots` returning `[]`
  --   on the corpus is the RESULT -- and also what a detector that never looked would return.
  --   Each angle class the pass must remove is shown BEING removed, and the detector is shown
  --   SEEING one before the pass runs.
  let pauliR : RotSym := ⟨false, .lit 1, [⟨.var "q", .z, .q⟩]⟩             -- π/2: the Pauli itself
  let sTypeR : RotSym := ⟨true,  .lit 2, [⟨.var "q", .z, .q⟩]⟩             -- π/4: S-type Clifford
  let pauli  := QParamPPMAST.rot pauliR
  let sType  := QParamPPMAST.rot sTypeR
  let nested := QParamPPMAST.forRange "i" (.lit 0) (.var "n") (.cond ⟨.lit 0, .c⟩ sType)
  let sees   := pauli.strayRots.length == 1 && sType.strayRots.length == 1
                && fine.strayRots.length == 1 && nested.strayRots.length == 1
  -- ⚠ `clears` USED TO APPLY `injectT`, A SWEEP OVER AN ALREADY-BUILT TREE.  There is no such
  --   sweep now: `rotToPPM` is applied at the leaf as the program is emitted, so the check is
  --   that the RULE clears each angle class, and that it still does so under a loop and a cond.
  let clears := (rotToPPM pauliR).strayRots.isEmpty && (rotToPPM sTypeR).strayRots.isEmpty
                && (rotToPPM fineR).strayRots.isEmpty
                && (QParamPPMAST.forRange "i" (.lit 0) (.var "n")
                      (.cond ⟨.lit 0, .c⟩ (rotToPPM sTypeR))).strayRots.isEmpty
  let v1 := if ok then "4/4 OK" else "FAILED"
  let v2 := if sees && clears then "8/8 OK" else "FAILED"
  IO.println s!"[self-test] Clifford+T detector: {v1}"
  IO.println s!"[self-test] no-rotation gate — sees π/2, π/4, π/8 and one under a loop+cond, \
and the pass clears all four: {v2}"
  pure (ok && sees && clears)

/-- ★ TARGETED RE-EMISSION.  `… --run scripts/EmitQppmExamples.lean 92_PauliLoop` emits ONE
artifact; with no argument it emits all of them.

⚠⚠ NOT A CONVENIENCE.  A whole-corpus run compiles from whatever every `.prog` happens to contain
AT THAT MOMENT, so on a tree where other sessions edit `.prog` files it silently bakes somebody
else's half-finished state into an artifact — and no gate can see it, because the checker compares
the artifact to the CURRENT source, which by then agrees.  Target the file you actually changed. -/
def main (args : List String) : IO Unit := do
  unless ← selfTest do
    IO.println "⚠ detector self-test FAILED — refusing to emit"
    return
  -- ★★ EVERY `.prog` IN THE TREE, not the six this script was originally handed.  A hand-written
  --   list cannot answer "do all the Examples compile?" -- the ones it omits are the ones that fail.
  let allUnits : List String :=
    [ "01_primer", "10_DJ", "20_Grover", "30_MeasAdder", "40_Lookup", "50_Shor"
    , "60_GE2021", "70_Gidney2025", "80_CainXu2026"
    , "cuccaro", "gidney", "modmult"
    , "ex_DJ", "ex_Grover", "ex_Lookup", "ex_MeasAdder", "ex_Shor"
    -- ★ the small Pauli-only ladder
    , "90_Pauli", "91_PauliSeq", "92_PauliLoop", "93_PauliCond", "94_PauliCall" ]
  let targets := if args.isEmpty then allUnits else args
  -- ⚠ an unknown name is REFUSED rather than silently emitting nothing — a no-op run that prints
  --   success is how this corpus went stale twice before.
  match targets.find? (fun a => !allUnits.contains a) with
  | some bad => IO.println s!"⚠ UNKNOWN UNIT `{bad}` — refusing to emit.  Known: {allUnits}"
  | none => for nm in targets do emit nm
