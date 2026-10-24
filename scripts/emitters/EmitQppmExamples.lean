/-
  scripts/emitters/EmitQppmExamples.lean — THE CORPUS AT PPM LEVEL, WITH ITS STRUCTURE INTACT.

      LEAN_NUM_THREADS=4 lake env lean --run scripts/emitters/EmitQppmExamples.lean

  Writes `FormalRV/PPM/Examples/*.qppm`: each `.prog` compiled to PPM by lowering ONLY THE LEAVES.

  ⚠⚠ THIS REPLACES AN EMITTER THAT INLINED.  The previous `.ppm` corpus went through
  `QParamPPMAST.eventsIn`, which substitutes every gadget call and unrolls every loop: `Grover.prog`'s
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
import FormalRV.QParamPPM.CanonExprs
import FormalRV.QParamPPM.File
import FormalRV.QParamSpecPPM.Surface.SourceSpecs
import FormalRV.QParamSpecPPM.Surface.CompilationChecks
import FormalRV.QParamSpecPPM.Surface.SpecParse
import FormalRV.QParamSpecPPM.Surface.OutcomeErrorEmission
import FormalRV.QParamSpecPPM.ErrorRows.SpecErrorSurface
import FormalRV.QParamSpecPPM.Resources.BoundContract
import FormalRV.QParamSpecPPM.Resources.ResourceExpressions
import FormalRV.QParamSpecPPM.RecursiveResources.RecursiveResourceExpressions
import FormalRV.QParamSpecPPM.Surface.ReverseGadgets
import FormalRV.Descent.CoherentPPM
import FormalRV.Descent.CtrlGadget
import FormalRV.Audit.Textbook.Semantic.Composition.CtrlDescend
import FormalRV.QParamSpec.Core.ProgramSource

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.Core
open FormalRV.QParamPPM
open FormalRV.Descent.CtrlGadget
-- ★ ONE COPY OF THE SOURCE SLICER.  `specBlocksOf`/`srcOf` moved to
--   `FormalRV/QParamSpecPPM/SourceSpecs.lean` so the emitter and
--   `scripts/lean_checks/CheckQppmClauseTransfer.lean` cut the source the SAME way -- two copies of a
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
  | .condNot _ b       => shape b
  | .embed _ b         => shape b
  | .ite _ x y         => let (c1, l1) := shape x; let (c2, l2) := shape y; (c1 + c2, l1 + l2)
  | _                  => (0, 0)

/-- Put a quantum error bound at the end of a whole logical assertion. -/
def annotateQuantum (error : String) (inherited : List String) : List String :=
  let lines := FormalRV.QParamSpec.QParamSpec.Parser.logicalLines
    (FormalRV.QParamSpec.QParamSpec.Parser.specKeywords ++ ["∀", "∃", "verify"]) inherited
  let lines := lines.map (fun line => "  " ++ line.trimAscii.toString)
  if error == "0" then lines
  else
    let suffix := "  within ||.|| <= (" ++ error ++ ")"
    lines.map (fun line ↦
      if line.trimAscii.toString.startsWith "ensures" then line ++ suffix else line)

-- This legacy exact-source helper retains its public API. Production below uses the checked
-- SpecErrorSurface transformation to compose existing source bounds and preserve their clauses.

#guard match FormalRV.QParamSpecPPM.SpecParse.semanticLines
    (annotateQuantum "eps"
      ["  requires 0 = 0", "  ensures {{ |0⟩_q[0]", "    ⊗ |0⟩_q[1] }}"]) with
  | (lines, [budget]) =>
      budget == "(eps)" &&
      (FormalRV.QParamSpec.QParamSpec.Parser.parseSpecBlock {} "control" lines).isOk
  | _ => false

open FormalRV.QParamSpecPPM
open FormalRV.QParamSpec.QParamSpec

/-- The finite call graph decides which error functions can be identically zero.
This does not evaluate recursive count equations or choose a synthesis implementation. -/
def synthesisUnits (gs : List PPMGadget) : List String := Id.run do
  let mut reached := gs.filterMap fun g => if requests g.body then some g.name else none
  for _ in List.range gs.length do
    reached := reached ++ gs.filterMap fun g =>
      if !reached.contains g.name && g.body.calleesOf.any reached.contains
      then some g.name else none
  return reached
where
  requests : QParamPPMAST → Bool
    | .ppmRot .. => true
    | .app a b | .ite _ a b => requests a || requests b
    | .cond _ b | .embed _ b | .forRange _ _ _ b | .forRangeH _ _ _ b
    | .forRangeDown _ _ b => requests b
    | .condNot _ b => requests b
    | _ => false

def resourceLine (fields : List (String × String)) : String :=
  "  resource { " ++ String.intercalate ", "
    (fields.map fun (key, value) => key ++ ": " ++ value) ++ " }"

def inheritedSpec (specs : List (String × List String)) (unit : String) :
    Except String (List String) :=
  match specs.filter (fun s => s.1 == unit) with
  | [(_, lines)] =>
      if lines.any (fun l => l.trimAscii.toString.startsWith "ensures") then pure lines
      else throw s!"source spec `{unit}` has no postcondition"
  | [] => throw s!"missing source spec `{unit}`"
  | _ => throw s!"duplicate source spec `{unit}`"

def overwriteAllowed (replaceContracts : Bool) (existing generated : String) : Bool :=
  replaceContracts || existing == generated

#guard overwriteAllowed false "same contract" "same contract"
#guard !overwriteAllowed false "stronger authored contract" "source-derived contract"
#guard overwriteAllowed true "authored contract" "reviewed replacement"

def reachableUnits (gs : List PPMGadget) (prog : QParamPPMAST) : List String := Id.run do
  let mut reached := prog.calleesOf.eraseDups
  for _ in List.range gs.length do
    reached := (reached ++ gs.flatMap (fun g =>
      if reached.contains g.name then g.body.calleesOf else [])).eraseDups
  return reached

/-- All resource expressions and pending reservations are declared in the existing language.
The pending mode exports proof demands, not successful allocation or synthesis certificates. -/
def resourceFile (pending : Bool) (pf : Exercise.Parser.ProgFile)
    (gs : List PPMGadget) (prog : QParamPPMAST)
    (specs : List (String × List String)) (amps defs : List String) :
    Except String QppmFile := do
  let missing := gs.filter (fun g => !specs.any (fun s => s.1 == g.name))
  if !missing.isEmpty then
    let reached := reachableUnits gs prog
    throw s!"missing source specs (name, reachable): \
{missing.map (fun g => (g.name, reached.contains g.name))}"
  let defineNames := defs.filterMap fun line =>
    if line.startsWith "define " then
      some (((line.drop 7).toString.splitOn "(").headD "").trimAscii.toString
    else none
  let (_, pdefs) ← SpecParse.envOf { amps := amps, defines := defs }
  let pc : FormalRV.QParamSpec.QParamSpec.Parser.PCtx := { amps := amps, pdefs := pdefs }
  let binderNames ← (specs.flatMap fun row =>
      FormalRV.QParamSpec.QParamSpec.Parser.logicalLines
        (FormalRV.QParamSpec.QParamSpec.Parser.specKeywords ++ ["∀", "∃", "verify"]) row.2).mapM
    fun line => do
      let (binders, _) ← FormalRV.QParamSpec.QParamSpec.Parser.peelBinders pc line
      return binders.map Prod.fst
  let avoid := pf.params ++ amps ++ defineNames ++
    gs.flatMap (fun g => g.name :: (g.params ++ g.body.scalarNames)) ++ prog.scalarNames ++
    binderNames.flatten
  let unitNames := gs.map (·.name) ++ ["program"]
  let suffixes := ["SynthesisMeas", "SynthesisFrame", "SynthesisError"] ++
    unitNames.flatMap (fun unit =>
      ["Meas_", "Frame_", "MagicT_", "Error_", "DataEnd_", "AncillaReservation_",
        "RecordReservation_", "ResourceContinuity_", "ReadoutContinuity_"].map (· ++ unit))
  let candidates := (List.range (avoid.length+1)).map (fun i => "ppm" ++ toString i ++ "_")
  let some stemPrefix := candidates.find? (fun stem =>
      suffixes.all (fun suffix => !avoid.contains (stem ++ suffix)))
    | throw "cannot choose fresh resource names"
  let synth := synthesisUnits gs
  let functions : List ResourceExpressions.Functions := gs.map fun g =>
    { unit := g.name, params := g.params, meas := stemPrefix ++ "Meas_" ++ g.name,
      frame := stemPrefix ++ "Frame_" ++ g.name, magicT := stemPrefix ++ "MagicT_" ++ g.name,
      synthEps := stemPrefix ++ "Error_" ++ g.name,
      synthesis := synth.contains g.name }
  let profiles : ResourceExpressions.SynthesisNames :=
    ⟨stemPrefix ++ "SynthesisMeas", stemPrefix ++ "SynthesisFrame", stemPrefix ++ "SynthesisError"⟩
  let requests := if pending then some profiles else none
  let cycles := ResourceExpressions.recursiveUnits gs
  let mut declared := if pending then [profiles.meas, profiles.frame, profiles.error] else []
  let mut equations : List String := []
  let mut rows : List (String × List String) := []
  let mut units := gs.map fun g => (g.name, g.params, g.body)
  let hasProgram := !(Render.renderBody 2 prog).isEmpty
  if hasProgram then units := units ++ [("program", pf.params, prog)]
  for (unit, params, body) in units do
    let counts ← ResourceExpressions.deriveRecursive cycles functions requests body
    let names : ResourceExpressions.Functions ← if unit == "program" then
        pure {
          unit, params
          meas := stemPrefix ++ "Meas_program"
          frame := stemPrefix ++ "Frame_program"
          magicT := stemPrefix ++ "MagicT_program"
          synthEps := stemPrefix ++ "Error_program"
          synthesis := synthesisUnits.requests prog || prog.calleesOf.any synth.contains }
      else match functions.find? (fun f => f.unit == unit) with
        | some f => pure f
        | none => throw s!"missing resource function names for `{unit}`"
    -- A retained guard around two zero error branches is still an exact compilation.
    -- Use the existing transitive synthesis analysis to keep that zero explicit.
    let synthesisError := if names.synthesis then counts.synthEps else SExpr.lit 0
    let fields := [(names.meas, counts.meas), (names.frame, counts.frame),
      (names.magicT, counts.magicT), (names.synthEps, synthesisError)]
    for (name, value) in fields do
      equations := equations ++ ["define " ++ name ++ "(" ++
        String.intercalate ", " params ++ ") = " ++ (← ResourceExpressions.render value)]
    let call (name : String) : SExpr := .app name (params.map SExpr.var)
    let error := match synthesisError with
      | .lit 0 => SExpr.lit 0
      | _ => call names.synthEps
    let ancName := stemPrefix ++ "AncillaReservation_" ++ unit
    let recordName := stemPrefix ++ "RecordReservation_" ++ unit
    let dataName := stemPrefix ++ "DataEnd_" ++ unit
    let dataEnd : SExpr ← if unit == "program" then
        ResourceExpressions.index (.add pf.qubits pf.records)
      else do
        declared := declared ++ [dataName]
        pure (.var dataName)
    let (ancilla, record) ← if pending then do
        declared := declared ++ [ancName, recordName]
        pure (SExpr.var ancName, SExpr.var recordName)
      else do
        let some (expanded, width) := ScopedCalls.inlineCallsScoped gs 256 body
          | throw s!"`{unit}`: scoped allocation needs specialization or a proved reservation"
        pure (← ResourceExpressions.index width,
          ← ResourceExpressions.index (ToCirc.mWidth expanded))
    let sourceUnit := if unit == "program" then
        if specs.any (fun s => s.1 == pf.progName) then pf.progName else "program"
      else unit
    let inherited ← inheritedSpec specs sourceUnit
    let sourceRow ← SpecErrorSurface.read pc unit inherited
    let continuity ← if sourceRow.quantumText.isSome then do
        let name := stemPrefix ++ "ResourceContinuity_" ++ unit
        declared := declared ++ [name]
        pure name
      else pure "1"
    let readoutContinuity ← if (SpecErrorSurface.optional error).isSome then
        match sourceRow.block.outcomes with
        | .none => pure none
        | _ => do
          let basis := match sourceRow.block.assumes with
            | some { ket := .w w, .. } =>
                FormalRV.QParamSpec.QParamSpec.Meaning.isBasisWriter w
            | _ => false
          if basis then pure none else do
            let name := stemPrefix ++ "ReadoutContinuity_" ++ unit
            declared := declared ++ [name]
            pure (some name)
      else pure none
    let compilerError ← ResourceExpressions.render error
    let emitted ← SpecErrorSurface.annotate pc unit compilerError continuity inherited
      readoutContinuity
    let resource ← [("meas", call names.meas), ("frame", call names.frame),
      ("magicT", call names.magicT), ("synthEps", error), ("ancilla", ancilla),
      ("record", record), ("parity", .lit 1),
      ("embedding", .add (.add (.add dataEnd ancilla) record) (.lit 1))].mapM
        fun (key, value) => return (key, ← ResourceExpressions.render value)
    -- `counts.synthEps` is a candidate expression. `verify error-budget` must prove the actual
    -- local-certificate recurrence is bounded by it; summing requests is not that proof.
    -- `synthEps` continues to describe compilation resources. The `ensures` suffix separately
    -- includes inherited source approximation; the generated proof must establish their link.
    rows := rows ++ [(unit, emitted.lines ++ [resourceLine (resource ++ [("bound", "upper")])])]
  return {
    params := pf.params ++ declared
    qubits := pf.qubits
    cwidth := pf.records
    amps := amps
    defines := defs ++ equations
    gadgets := gs
    prog := prog
    specs := rows }

private def errorEmissionTestFile : Exercise.Parser.ProgFile :=
  { params := ["dim", "sourceE", "sourceP"], qubits := .lit 1, records := .lit 1 }

private def errorEmissionTestBody : QParamPPMAST :=
  rotToPPM (.lit 0) ⟨false, .lit 4, [⟨.lit 0, .z, .q⟩]⟩

-- These exercise the production resource/row emitter without writing any example artifact.
#guard (resourceFile true errorEmissionTestFile [] errorEmissionTestBody
  [("program", ["requires 0 = 0", "assumes {{ |0⟩_q[0] }}",
    "ensures {{ |0⟩_q[0] }}", "outcomes none"])] [] []).isOk

#guard match resourceFile true errorEmissionTestFile [] errorEmissionTestBody
    [("program", ["requires 0 = 0", "assumes {{ |0⟩_q[0] }}",
      "ensures {{ |0⟩_q[0] }} within ||.|| <= sourceE",
      "outcomes Pr[ c[0] = 0 ] = 1 within probability <= sourceP"])] [] [] with
  | .error _ => false
  | .ok f =>
      f.params.contains "ppm0_ResourceContinuity_program" &&
      (BoundContract.parseAllAuthored "generated-error-test.qppm" (Render.renderFile f)).isOk

#guard match resourceFile true errorEmissionTestFile [] errorEmissionTestBody
    [("program", ["∀ ppm0_ResourceContinuity_program < 2 .", "requires 0 = 0",
      "assumes {{ |0⟩_q[0] }}", "ensures {{ |0⟩_q[0] }} within ||.|| <= sourceE",
      "outcomes none"])] [] [] with
  | .error _ => false
  | .ok f => f.params.contains "ppm1_ResourceContinuity_program" &&
      !f.params.contains "ppm0_ResourceContinuity_program"

#guard !(resourceFile true errorEmissionTestFile [] errorEmissionTestBody
  [("program", ["requires 0 = 0", "ensures {{ |0⟩_q[0] }} within ||.|| <= first",
    "  within ||.|| <= second", "outcomes none"])] [] []).isOk

/-- **THE CONTROL PRE-PASS, PER PROGRAM.**

`Circ.toQParamPPMAST` accepts exactly one controlled form, `ctrl _ (Rz _ _)`.  A control over a
gadget CALL -- `Shor.prog`'s controlled modular multiplication -- is refused, and the escape is
`elimCtrlG`: it rewrites the call to a controlled TWIN and CNOT-copies the control into the window,
with the gadget calls and the loop still standing.

WARNING: **THE SLOT TABLE IS AN INPUT, NOT A DERIVATION, AND THAT IS WHY THIS IS A TABLE.**  A slot
is NOT `declared width + 1`: `Shor.prog`'s `[q: ...]` bounds are conservative and do not nest, and
at the naive value the inner copy address collides with the outer -- the emitted instruction becomes
`CX q q`, which CLEARS the wire, so the control is silently zeroed and the multiplier never fires
(`Audit/Vanilla/CtrlDescend.lean` §1, guard `N3c`).  Each slot is chosen against the band that
gadget's own `assumes`/`ensures` names, and Shor's is the one that has been validated.

A program with no entry here is NOT silently passed through: `none` means "no pre-pass", and the
caller then reports the refusal exactly as before. -/
def ctrlPrePass (nm : String) (pf : Exercise.Parser.ProgFile) :
    Option (Circ × List Exercise.Parser.GadgetDecl) :=
  if nm == "Shor" || nm == "ShorLegacy" then
    let slots := FormalRV.Audit.Vanilla.CtrlDescend.shSlots
    let anc   := FormalRV.Audit.Vanilla.CtrlDescend.shAnc
    let genv0 : GadgetEnv := pf.gadgets.map (fun g => ⟨g.name, g.params, g.body, ""⟩)
    match elimCtrlG slots anc pf.prog, ctlClose slots genv0 64 ["modMulMCP"] with
    | some prog', some closed =>
        let extra := closed.filter (fun d => (GadgetEnv.find genv0 d.name).isNone)
        some (prog', extra.map (fun d => ⟨d.name, d.params, .lit 0, .lit 0, d.body⟩))
    | _, _ => none
  else none

def emit (pending replaceContracts : Bool) (nm : String) : IO Unit := do
  -- ⚠⚠ A MISSING OR UNREADABLE SOURCE MUST REFUSE **THIS FILE**, NOT KILL THE RUN.
  --   Two failures hid here at once.  When the corpus moved to `Corpus/<Subject>/`, `srcOf` still
  --   pointed at the old directory and the emitter wrote NOTHING while reporting nothing — a
  --   missing source read as empty text.  Then `DJ.prog`'s `use primer.prog`, which the move
  --   also broke, threw an UNCAUGHT exception that ended the whole run after the first file, so
  --   thirteen files silently kept their stale contents.
  --   Now: caught, named, and the remaining files still emit.
  let src ← try SourceLoad.loadProg (srcOf nm) catch e => pure s!"\x00{e}"
  if src.isEmpty then
    throw <| IO.userError s!"{nm}: SOURCE UNREADABLE — {srcOf nm} is empty or absent"
  if src.startsWith "\x00" then
    throw <| IO.userError s!"{nm}: SOURCE REFUSED — {(src.drop 1).take 110}"
  match Exercise.Parser.parseFile src with
  | .error e => throw <| IO.userError s!"{nm}: .prog REFUSED — {e}"
  | .ok pf0 =>
    -- ★★★★ **§9.6 SURFACE → PHYSICAL.**  `parseChecked` — the ONLY documented door into this tree —
    --   is `parseFile` PLUS `resolveRecArgs`.  Skipping it compiles a DIFFERENT circuit than
    --   `prog_def` binds for every program whose top-level call passes a RECORD BASE:
    --     MeasAdder  `gidneyAddMeasured` arg `cb`:  0  should be  3*n
    --     Lookup     `unaryQROMCoh`      arg `cb`:  0  should be  ctlW + 1
    --   ⚠ NOT `parseChecked` itself: that also runs `checkFile`, whose refusals would newly gate
    --     emission for unrelated reasons.  ⚠ `resolveRecArgs` is NOT idempotent — exactly one
    --     application per pipeline, and this is it.
    let pf := Exercise.Parser.resolveRecArgs pf0
    -- every gadget body, lowered LOCALLY; nothing inlined
    -- ★★ `compileGates` IS THE "TO PPM" STEP.  `toQParamPPMAST` keeps the structure and lowers the
    --   leaves to `gate`/`rot`; a `gate CX q[a], q[b]` is still an UNCOMPILED GATE sitting in a PPM
    --   program.  This turns each one into the Pauli rotations it is -- a CNOT is three π/4
    --   rotations -- using the symbolic mirror of the repo's verified `GateDictionary`.
    -- ★★★ THE CONTROL PRE-PASS RUNS ONLY IF THE PROGRAM IS REFUSED AS WRITTEN.  A program the
    --   emitter already accepts is passed through UNTOUCHED, so wiring this in cannot change any
    --   artifact that was compiling before.
    let (progC, extraG) :=
      match Circ.toQParamPPMAST pf.prog with
      | some _ => (pf.prog, ([] : List Exercise.Parser.GadgetDecl))
      | none   => match ctrlPrePass nm pf with
                  | some (p', xs) => (p', xs)
                  | none          => (pf.prog, [])
    let forwardG := pf.gadgets ++ extraG
    let reversed := FormalRV.QParamSpecPPM.ReverseGadgets.materialize forwardG progC
    let .ok reverseG := reversed
      | throw <| IO.userError s!"{nm}: reverse gadget generation refused — {reprStr reversed}"
    let allG := forwardG ++ reverseG
    -- ⚠⚠ **A REFUSED GADGET BODY IS REPORTED, NOT DROPPED.**  This was `pf.gadgets.filterMap`,
    --   which discards a `none` with no message — while a `.call` to the dropped gadget SURVIVES
    --   in the program, so the file still writes, still round-trips, and the cost simply vanishes
    --   from the `resource` line.  `CompileAllProgs.lean:70` has had this check all along.
    let refusedG := allG.filter (fun g => (Circ.toQParamPPMAST g.body).isNone)
    if !refusedG.isEmpty then
      throw <| IO.userError s!"{nm}: {refusedG.length} GADGET BODIES REFUSED — {refusedG.map (·.name)}"
    let some gs := allG.mapM (fun g =>
      (Circ.toQParamPPMAST g.body).map (fun b => (⟨g.name, g.params, b⟩ : PPMGadget)))
      | throw <| IO.userError s!"{nm}: gadget compilation refused"
    match Circ.toQParamPPMAST progC with
    | none => throw <| IO.userError s!"{nm}: toQParamPPMAST refused the top-level program"
    | some prog =>
      if !extraG.isEmpty then
        IO.println s!"{nm}: control pre-pass supplied {extraG.length} controlled twins"
      let reached := reachableUnits gs prog
      let kept := if (Render.renderBody 2 prog).isEmpty then gs
        else gs.filter (fun g => reached.contains g.name)
      let omitted := gs.filter (fun g => !kept.any (fun k => k.name == g.name))
      let rootsClosed := prog.calleesOf.all (fun name => kept.any (fun g => g.name == name))
      let callsClosed := kept.all (fun g =>
        g.body.calleesOf.all (fun name => kept.any (fun target => target.name == name)))
      if !rootsClosed || !callsClosed then
        throw <| IO.userError s!"{nm}: retained gadget graph is not closed under actual calls"
      if !omitted.isEmpty then
        IO.println s!"{nm}: omitted unreachable imported gadgets: {omitted.map (·.name)}"
      let gs := kept
      let srcSpecs := specBlocksOf src
      let (ampsL, defsL) := headerTablesOf src
      let file ← match resourceFile pending pf gs prog srcSpecs ampsL defsL with
        | .ok file => pure file
        | .error e => throw <| IO.userError s!"{nm}: resource emission refused: {e}"
      -- Both independent error columns were already composed and parsed by SpecErrorSurface.
      -- A second suffix pass would lose its source/target transformation guarantee.
      -- ★★ THE Clifford+T GATE, AT THE POINT OF PRODUCTION.  Not a separate `check_*.py`: a
      --   rename silently disables one of those, and this invariant is the owner's central rule.
      --   Nothing is written if any rotation is neither π/2, π/4 nor π/8.
      -- ★★ **PPM HAS NO ROTATION INSTRUCTION.**  The only physical operation is a joint Pauli
      --   measurement; a Clifford is commuted into the frame, never executed.  `rot Z q[i] by
      --   pi/2^2` in an artifact wrote an S-type Clifford as if the hardware had one.  1165 such
      --   lines were being emitted.  Nothing is written if a single one survives.
      let stray := prog.strayRots ++ gs.flatMap (fun g => g.body.strayRots)
      if !stray.isEmpty then
        throw <| IO.userError s!"{nm}: ROTATIONS SURVIVE — {stray.length}, exps = {(stray.map (fun r => r.exp.pretty)).eraseDups.take 5}"
      else
      -- ★ THE SIMPLIFICATION PASS (plan §3.7): every index expression is re-spelled in the shared
      --   canonical form before printing — `QppmFile.canonExprs`, value-preserving by
      --   `GExpr.canonOrSelf_eval`.  The OCaml compiler runs the same pass by default; the two
      --   emitters print the same spelling.  Spec blocks are text and stay as authored.
      let file := file.canonExprs
      let txt := Render.renderFile file
      let (calls, loops) := shape prog
      let gloops := (gs.map (fun g => (shape g.body).2)).foldl (· + ·) 0
      match Parser.parseFile txt with
      | .error e => throw <| IO.userError s!"{nm}: REFUSED BY ITS OWN READER — {e}"
      | .ok back =>
        -- ★★ **THE GATE IS THE FIXPOINT `render (parse t) = t`, NOT A TALLY.**
        --
        -- ⚠⚠ IT USED TO COMPARE `back.gadgets.length != gs.length` — a GADGET COUNT.  That is
        --   blind to everything that goes wrong INSIDE a gadget, and something did: `parseCall`
        --   returned an empty remainder, so a gadget call TRUNCATED its block and every statement
        --   after it was dropped.  The gadget count stayed exactly right while all FOURTEEN
        --   artifacts lost lines — `Gidney2025` 1158 → 1000, `Lookup` 138 → 110.  The spec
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
          throw <| IO.userError s!"{nm}: DOES NOT ROUND-TRIP — {ls.length} lines -> {bs.length}; \
first divergence {d}"
        else
          match FormalRV.QParamSpecPPM.BoundContract.parseAllAuthored (dstOf nm) txt with
          | .ok _ => pure ()
          | .error e => throw <| IO.userError s!"{nm}: strict binding refused: {e}"
          if (← System.FilePath.pathExists (dstOf nm)) && !replaceContracts then
            let existing ← FormalRV.ProgramSource.readText (dstOf nm)
            if !overwriteAllowed replaceContracts existing txt then
              throw <| IO.userError s!"{nm}: existing .qppm contracts differ; preserving them. \
Use --replace-contracts only to deliberately replace authored rows with source-derived rows."
          FormalRV.ProgramSource.writeText (dstOf nm) txt
          if pending then
            IO.println s!"{nm}: PENDING synthesis/layout obligations; no physical certificate emitted"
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
  let clears := (rotToPPM (.lit 0) pauliR).strayRots.isEmpty && (rotToPPM (.lit 0) sTypeR).strayRots.isEmpty
                && (rotToPPM (.lit 0) fineR).strayRots.isEmpty
                && (QParamPPMAST.forRange "i" (.lit 0) (.var "n")
                      (.cond ⟨.lit 0, .c⟩ (rotToPPM (.lit 0) sTypeR))).strayRots.isEmpty
  let v1 := if ok then "4/4 OK" else "FAILED"
  let v2 := if sees && clears then "8/8 OK" else "FAILED"
  IO.println s!"[self-test] Clifford+T detector: {v1}"
  IO.println s!"[self-test] no-rotation gate — sees π/2, π/4, π/8 and one under a loop+cond, \
and the pass clears all four: {v2}"
  pure (ok && sees && clears)

/-- Targeted emission accepts `--pending` for explicit unresolved obligations. Existing files
are protected unless unchanged or `--replace-contracts` explicitly requests source-derived rows.

⚠⚠ NOT A CONVENIENCE.  A whole-corpus run compiles from whatever every `.prog` happens to contain
AT THAT MOMENT, so on a tree where other sessions edit `.prog` files it silently bakes somebody
else's half-finished state into an artifact — and no gate can see it, because the checker compares
the artifact to the CURRENT source, which by then agrees.  Target the file you actually changed. -/
def main (args : List String) : IO UInt32 := do
  unless ← selfTest do
    IO.println "⚠ detector self-test FAILED — refusing to emit"
    return 1
  -- ★★ EVERY `.prog` IN THE TREE, not the six this script was originally handed.  A hand-written
  --   list cannot answer "do all the Examples compile?" -- the ones it omits are the ones that fail.
  -- ★★ ONE LIST, IN `SourceSpecs` BESIDE `srcOf`/`dstOf`.  It used to be written out here AND
  --   retyped in seven `scripts/Check*.lean`, and every one of those copies had drifted to 14 —
  --   so `Shor`, `ShorLegacy`, `CainXu2026` and the `9x` ladder were emitted here and checked
  --   by no gate at all.  Adding a program to `srcOf`/`dstOf` now adds it everywhere.
  let allUnits : List String := corpusUnits
  let pending := args.contains "--pending"
  let replaceContracts := args.contains "--replace-contracts"
  let selected := args.filter (fun a => a != "--pending" && a != "--replace-contracts")
  let targets := if selected.isEmpty then allUnits else selected
  -- ⚠ an unknown name is REFUSED rather than silently emitting nothing — a no-op run that prints
  --   success is how this corpus went stale twice before.
  match targets.find? (fun a => !allUnits.contains a) with
  | some bad =>
      IO.eprintln s!"UNKNOWN UNIT `{bad}` — refusing to emit. Known: {allUnits}"
      return 1
  | none =>
      let mut failed := false
      for nm in targets do
        try emit pending replaceContracts nm
        catch e =>
          failed := true
          IO.eprintln s!"{nm}: export failed: {e}"
      return if failed then 1 else 0
