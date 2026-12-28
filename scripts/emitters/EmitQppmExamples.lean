/-
Compile `.prog` programs to `.qppm` programs with `Circ.toQParamPPMAST` and write the files.

For each named unit (default: every unit in `corpusUnits`) the program lowers the main program and
the gadgets, keeps gadget calls and loops as they are, derives the resource expressions, and copies
the clauses of the source specifications. It writes the file `dstOf UNIT` only if no Pauli rotation
is left, the text is a fixpoint of parsing and printing, and every spec block binds to its gadget.

* `--pending` writes rows whose synthesis costs and register sizes are open parameters.
* `--replace-contracts` allows a file whose text differs to be overwritten.

It exits with 1 if the self-test or an export fails or a unit is unknown. It does not prove that the
result has the meaning of the source. The OCaml compiler writes `.qppm` files too, with trace-norm
error bounds; `--replace-contracts` replaces such a file by one with other rows.

Run: lake env lean --run scripts/emitters/EmitQppmExamples.lean [UNIT…] [--pending]
[--replace-contracts]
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
-- `specBlocksOf` and `srcOf` are shared with `scripts/lean_checks/CheckQppmClauseTransfer.lean`.
open FormalRV.QParamSpecPPM.SourceSpecs

/-- The number of gadget calls and of loops in a program body, for the report. -/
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

/-- Append the bound `within ||.|| <= (error)` to the `ensures` line, unless `error` is `0`. -/
def annotateQuantum (error : String) (inherited : List String) : List String :=
  let lines := FormalRV.QParamSpec.QParamSpec.Parser.logicalLines
    (FormalRV.QParamSpec.QParamSpec.Parser.specKeywords ++ ["∀", "∃", "verify"]) inherited
  let lines := lines.map (fun line => "  " ++ line.trimAscii.toString)
  if error == "0" then lines
  else
    let suffix := "  within ||.|| <= (" ++ error ++ ")"
    lines.map (fun line ↦
      if line.trimAscii.toString.startsWith "ensures" then line ++ suffix else line)

-- `annotateQuantum` is used only by this check. The rows below are written by
-- `SpecErrorSurface.annotate`, which also combines the bound with an error bound of the source.

#guard match FormalRV.QParamSpecPPM.SpecParse.semanticLines
    (annotateQuantum "eps"
      ["  requires 0 = 0", "  ensures {{ |0⟩_q[0]", "    ⊗ |0⟩_q[1] }}"]) with
  | (lines, [budget]) =>
      budget == "(eps)" &&
      (FormalRV.QParamSpec.QParamSpec.Parser.parseSpecBlock {} "control" lines).isOk
  | _ => false

open FormalRV.QParamSpecPPM
open FormalRV.QParamSpec.QParamSpec

/-- The gadgets that need rotation synthesis: those with a `.ppmRot` in the body and those that call
such a gadget. The error function of any other gadget is zero. -/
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

/-- The `.qppm` file for a lowered program: the resource expressions as `define` lines and one spec
block for each gadget and for the main program. With `pending`, the synthesis costs, the numbers of
ancillas and the numbers of records become parameters; these are open obligations, not proved
values. -/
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
    -- Without a synthesized rotation the error is written as the literal 0. The counted expression
    -- can be a conditional with two zero branches.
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
    -- `synthEps` is the error that this compilation adds. The bound in `ensures` also contains the
    -- error bound of the source. That the bound holds is not proved here; it is the obligation
    -- `CompilationChecks.errorBudget`.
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

-- These checks build rows in memory and write no file.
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

/-- Remove the control of a gadget call, for the programs that have one.

`Circ.toQParamPPMAST` accepts only controls of the form `ctrl _ (Rz _ _)`. `elimCtrlG` replaces a
controlled call by a call of a controlled twin of the gadget and copies the control into the window
of the call with CNOTs. `ctlClose` supplies the twins.

The table of slots is an input. A slot is not the declared width plus 1, because the declared widths
in `Shor.prog` do not nest: with that value the copy address can equal the control, and the
instruction `CX q q` clears the wire (`CtrlDescend.lean` §1 in
`FormalRV/Audit/Textbook/Semantic/Composition`). `none` means that the program has no table; the
caller then reports the refusal of the compiler. -/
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
  -- A source that is missing or unreadable fails this unit only. `main` goes on with the next one.
  let src ← try SourceLoad.loadProg (srcOf nm) catch e => pure s!"\x00{e}"
  if src.isEmpty then
    throw <| IO.userError s!"{nm}: SOURCE UNREADABLE — {srcOf nm} is empty or absent"
  if src.startsWith "\x00" then
    throw <| IO.userError s!"{nm}: SOURCE REFUSED — {(src.drop 1).take 110}"
  match Exercise.Parser.parseFile src with
  | .error e => throw <| IO.userError s!"{nm}: .prog REFUSED — {e}"
  | .ok pf0 =>
    -- `resolveRecArgs` replaces the record-base arguments of calls by physical record bases, as
    -- `parseChecked` does for `prog_def`. It is not idempotent, so it must run exactly once. The
    -- checks of `checkFile` are not run here.
    let pf := Exercise.Parser.resolveRecArgs pf0
    -- The control is removed only if the compiler refuses the program as it is written.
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
    -- Refuse the program if a gadget body does not compile. A call to a missing gadget would still
    -- parse, and its cost would be missing from the `resource` row.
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
      -- A `.qppm` program has no rotation instruction, so nothing is written if a `.rot` is left.
      -- The error bounds are already in the rows; do not add a suffix again.
      let stray := prog.strayRots ++ gs.flatMap (fun g => g.body.strayRots)
      if !stray.isEmpty then
        throw <| IO.userError s!"{nm}: ROTATIONS SURVIVE — {stray.length}, exps = {(stray.map (fun r => r.exp.pretty)).eraseDups.take 5}"
      else
      -- Write every index expression in the canonical form of `QppmFile.canonExprs`, which keeps
      -- its value (`GExpr.canonOrSelf_eval`). The spec blocks are text and stay as they are.
      let file := file.canonExprs
      let txt := Render.renderFile file
      let (calls, loops) := shape prog
      let gloops := (gs.map (fun g => (shape g.body).2)).foldl (· + ·) 0
      match Parser.parseFile txt with
      | .error e => throw <| IO.userError s!"{nm}: REFUSED BY ITS OWN READER — {e}"
      | .ok back =>
        -- The printed text must be a fixpoint of parsing and printing. Comparing the numbers of
        -- gadgets would miss a statement that the parser drops inside a gadget.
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

/-- Self-test of the two detectors `nonCliffordT` and `strayRots`: each must find the rotations it
is made for, also inside a loop and a `.cond`, and `rotToPPM` must leave no rotation. -/
def selfTest : IO Bool := do
  let fineR  : RotSym := ⟨false, .lit 3, [⟨.var "q", .z, .q⟩]⟩
  let fine   := QParamPPMAST.rot fineR                                             -- π/8: primitive
  let deep   := QParamPPMAST.rot ⟨false, .lit 5, [⟨.var "q", .z, .q⟩]⟩  -- π/32: not primitive
  let param  := QParamPPMAST.rot ⟨false, .var "k", [⟨.var "q", .z, .q⟩]⟩  -- parametric angle
  let buried := QParamPPMAST.forRange "i" (.lit 0) (.var "n") (.cond ⟨.lit 0, .c⟩ deep)
  let ok := fine.nonCliffordT.isEmpty && deep.nonCliffordT.length == 1
            && param.nonCliffordT.length == 1 && buried.nonCliffordT.length == 1
  -- `strayRots` must find a rotation of every angle.
  let pauliR : RotSym := ⟨false, .lit 1, [⟨.var "q", .z, .q⟩]⟩             -- π/2: a Pauli
  let sTypeR : RotSym := ⟨true,  .lit 2, [⟨.var "q", .z, .q⟩]⟩  -- π/4: an S-type Clifford
  let pauli  := QParamPPMAST.rot pauliR
  let sType  := QParamPPMAST.rot sTypeR
  let nested := QParamPPMAST.forRange "i" (.lit 0) (.var "n") (.cond ⟨.lit 0, .c⟩ sType)
  let sees   := pauli.strayRots.length == 1 && sType.strayRots.length == 1
                && fine.strayRots.length == 1 && nested.strayRots.length == 1
  -- The compiler applies `rotToPPM` to each leaf. It must leave no rotation for any of the three
  -- angles, nor inside a loop and a `.cond`.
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

/-- Emit the named units, or all units if none is named. The program compiles the `.prog` files as
they are at that moment, so name the units whose sources have changed. A file whose text would
change is kept unless `--replace-contracts` is given. -/
def main (args : List String) : IO UInt32 := do
  unless ← selfTest do
    IO.println "⚠ detector self-test FAILED — refusing to emit"
    return 1
  -- The units with an entry in `srcOf` and `dstOf`.
  let allUnits : List String := corpusUnits
  let pending := args.contains "--pending"
  let replaceContracts := args.contains "--replace-contracts"
  let selected := args.filter (fun a => a != "--pending" && a != "--replace-contracts")
  let targets := if selected.isEmpty then allUnits else selected
  -- An unknown name is an error, since a run that writes nothing must not look like a success.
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
