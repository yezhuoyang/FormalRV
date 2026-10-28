import FormalRV.QParamSpecPPM.ErrorRows.SpecErrorEmission
import FormalRV.QParamSpecPPM.Surface.OutcomeErrorEmission
import FormalRV.QParamSpecPPM.Surface.SpecParse
import FormalRV.QParamSpecPPM.Surface.SpecSyntaxEquality

/-!
# Checked source-row error emission

This module emits source rows with error budgets. The parsers read both ends (`readQuantum`, `read`,
`ParsedRow`), and structural equality checks that the emitted row is exactly the parsed approximation
transformation: an `Emission` carries `Emission.sameClauses`, `Emission.eight_obligations` and
`Emission.totalErrorMatches`, and `checkRecurrence` and `annotate` produce one. These checks preserve
clauses; they do not prove local compilation, continuity, resource counts or the error recurrence.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.SpecErrorSurface

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Parser
open FormalRV.QParamSpec.QParamSpec.Meaning

def marker : String := "within ||.|| <="

/-- Refuse a duplicate, misplaced or malformed quantum suffix before the permissive source
slicer can hide it. One bound belongs to the entire logical `ensures` assertion. -/
def readQuantum (pc : PCtx) (lines : List String) :
    Except String (List String × Option SExpr × Option String) := do
  let joined := logicalLines (specKeywords ++ ["∀", "∃", "verify"]) lines
  let mut output := []
  let mut budget := none
  let mut text := none
  let mut ensures := 0
  for line in joined do
    let t := line.trimAscii.toString
    let (_, rest) ← peelBinders pc t
    let isEnsures := rest.trimAscii.toString.startsWith "ensures"
    if isEnsures then ensures := ensures + 1
    if (t.splitOn "within ||.||").length > 1 then
      if !isEnsures then throw "quantum budget is outside the ensures clause"
      if budget.isSome then throw "duplicate quantum budget"
      let (before, error, spelling) ← splitQuantumError pc t
      output := output ++ [before]
      budget := error
      text := spelling
    else output := output ++ [t]
  if ensures != 1 then throw "source row must have exactly one ensures clause"
  return (output, budget, text)

structure ParsedRow where
  block : SpecBlock
  probability : Option SExpr
  quantumText : Option String
  probabilityText : Option String
  bare : List String

/-- One parser path for source and emitted rows. Resource columns remain separately bound by
`BoundContract`; this parser handles all semantic clauses and the two approximation suffixes. -/
def read (pc : PCtx) (unit : String) (lines : List String) : Except String ParsedRow := do
  let checks ← CompilationChecks.read lines
  if !checks.isEmpty then
    let _ ← CompilationChecks.readComplete lines
  let logical := logicalLines (specKeywords ++ ["∀", "∃", "verify"]) lines
  let (noProbability, probability) ← OutcomeErrorSurface.read pc logical
  let (bare, quantum, quantumText) ← readQuantum pc noProbability
  let probabilityText := logical.findSome? fun line =>
    match line.splitOn OutcomeErrorSurface.marker with
    | [_, after] => some after.trimAscii.toString
    | _ => none
  let b ← parseSpecBlock pc unit (SpecParse.semanticLines bare).1
  let some post := b.ensures | throw "source row has no parsed postcondition"
  return ⟨{ b with ensures := some { post with err := quantum } }, probability,
    quantumText, probabilityText, bare⟩

def optional (e : SExpr) : Option SExpr := SpecErrorEmission.compilerOption e

def combineText (compiler : Option String) (continuity : String) (source : Option String) :
    Option String :=
  match compiler, source with
  | none, none => none
  | some e, none => some e
  | none, some e => some ("(" ++ continuity ++ " * (" ++ e ++ "))")
  | some e, some s => some ("(" ++ e ++ " + (" ++ continuity ++ " * (" ++ s ++ ")))")

def appendBudget (pc : PCtx) (clause marker : String) (budget : Option String) (lines : List String) :
    List String :=
  lines.map fun line =>
    let starts := match peelBinders pc line with
      | .ok (_, rest) => rest.trimAscii.toString.startsWith clause
      | .error _ => false
    if starts then
    match budget with
    | none => "  " ++ line
    | some text => "  " ++ line ++ "  " ++ marker ++ " " ++ text
    else "  " ++ line

structure Emission (pc : PCtx) (unit : String) (original : List String) where
  source : ParsedRow
  source_pin : read pc unit original = .ok source
  compilerExpression : SExpr
  compiler : Option SExpr
  compiler_pin : compiler = SpecErrorEmission.compilerOption compilerExpression
  continuity : SExpr
  probabilityCompiler : Option SExpr
  lines : List String
  target : ParsedRow
  target_pin : read pc unit lines = .ok target
  transformation : target.block = SpecErrorEmission.block compiler continuity source.block
  probability_transformation : target.probability =
    SpecErrorEmission.combine probabilityCompiler (.lit 1) source.probability
  checks : List CompilationChecks.Check
  checks_pin : CompilationChecks.readComplete lines = .ok checks
  checks_complete : CompilationChecks.complete checks = true

/-- Successful emission proves preservation of the actual parsed source and target clauses. -/
theorem Emission.sameClauses {pc : PCtx} {unit : String} {original : List String}
    (e : Emission pc unit original) : ApproximateSpec.SameClauses e.source.block e.target.block := by
  rw [e.transformation]
  exact SpecErrorEmission.sameClauses e.compiler e.continuity e.source.block

/-- Every emitted check is a written obligation. This theorem does not assert that the eight
semantic proof goals have been discharged by merely printing their names. -/
theorem Emission.eight_obligations {pc : PCtx} {unit : String} {original : List String}
    (e : Emission pc unit original) (k : CompilationChecks.Check) : k ∈ e.checks :=
  CompilationChecks.complete_covers e.checks_complete k

/-- The resource synthesis bound and total postcondition remain separate, connected by the
additive binding rather than the legacy exact-source equality. -/
theorem Emission.totalErrorMatches {pc : PCtx} {unit : String} {original : List String}
    (e : Emission pc unit original) (source target : Assertion)
    (hs : e.source.block.ensures = some source) (ht : e.target.block.ensures = some target) :
    SpecErrorEmission.TotalErrorMatches source e.compilerExpression e.continuity target := by
  have h := congrArg SpecBlock.ensures e.transformation
  simp only [SpecErrorEmission.block, hs, Option.map_some, ht] at h
  have ht' := Option.some.inj h
  rw [ht', SpecErrorEmission.TotalErrorMatches, SpecErrorEmission.assertion, e.compiler_pin]

/-- Validate an independently rendered candidate against the exact parsed transformation.
This is a structural recurrence check, not a decision procedure for arbitrary real inequalities.
The probability increment remains an explicit input to its separate proof column. -/
def checkRecurrence (pc : PCtx) (unit : String) (compilerExpr continuity : SExpr)
    (probabilityCompiler : Option SExpr) (original lines : List String) :
    Except String (Emission pc unit original) := do
  match hchecks : CompilationChecks.readComplete lines with
  | .error e => throw e
  | .ok checks =>
    if hcomplete : CompilationChecks.complete checks = true then
      checkBody hchecks hcomplete
    else throw "incomplete compilation proof obligations"
where
  checkBody {checks : List CompilationChecks.Check}
      (hchecks : CompilationChecks.readComplete lines = .ok checks)
      (hcomplete : CompilationChecks.complete checks = true) :
      Except String (Emission pc unit original) := do
    match hs : read pc unit original with
    | .error e => throw e
    | .ok source =>
      match ht : read pc unit lines with
      | .error e => throw ("generated row did not parse: " ++ e)
      | .ok target =>
        let compiler := optional compilerExpr
        if h : target.block = SpecErrorEmission.block compiler continuity source.block then
          if hp : target.probability =
              SpecErrorEmission.combine probabilityCompiler (.lit 1) source.probability then
            return ⟨source, hs, compilerExpr, compiler, rfl, continuity, probabilityCompiler,
              lines, target, ht, h, hp, checks, hchecks, hcomplete⟩
          else throw "generated probability budget differs from its parsed recurrence"
        else throw "generated row changed a source semantic clause or its quantum recurrence"

/-- Compose quantum and probability annotations, retaining each authored source allowance.
The default readout continuity `2^(2*dim)` requires a basis-writer input; otherwise callers must
supply an explicit bound whose proof remains an obligation. All eight checks stay in the row. -/
def annotate (pc : PCtx) (unit compilerText continuityText : String)
    (original : List String) (readoutContinuity : Option String := none) :
    Except String (Emission pc unit original) := do
  match hs : read pc unit original with
  | .error e => throw e
  | .ok source =>
    let compilerExpr ← parseExpr pc (SpecParse.normOps compilerText)
    let continuity ← parseExpr pc (SpecParse.normOps continuityText)
    let compiler := optional compilerExpr
    let quantumText := combineText (compiler.map fun _ => "(" ++ compilerText ++ ")")
      ("(" ++ continuityText ++ ")") source.quantumText
    let mut probabilityCompiler : Option SExpr := none
    let mut probabilityCompilerText : Option String := none
    if compiler.isSome then
      match source.block.outcomes with
      | .none => pure ()
      | _ =>
        let factorText ← match readoutContinuity with
          | some text => pure text
          | none => do
            let some pre := source.block.assumes
              | throw "probability emission requires an explicit readout continuity bound"
            let basis := match pre.ket with | .w w => isBasisWriter w | _ => false
            if !basis then
              throw "non-basis input requires an explicit readout continuity bound"
            pure "2^(2*dim)"
        let factor ← parseExpr pc (SpecParse.normOps factorText)
        probabilityCompiler := compiler.map (SExpr.mul factor)
        probabilityCompilerText := some ("((" ++ factorText ++ ") * (" ++ compilerText ++ "))")
    let probabilityText := combineText probabilityCompilerText "1" source.probabilityText
    let lines := CompilationChecks.attach <|
      appendBudget pc "outcomes" OutcomeErrorSurface.marker probabilityText <|
        (appendBudget pc "ensures" marker quantumText source.bare).map (·.trimAscii.toString)
    checkRecurrence pc unit compilerExpr continuity probabilityCompiler original lines

#verify_clean Emission.sameClauses
#verify_clean Emission.eight_obligations
#verify_clean Emission.totalErrorMatches

private def exactSource : List String :=
  ["requires 0 = 0", "assumes {{ |0⟩_q[0] }}", "ensures {{ |0⟩_q[0] }}",
   "outcomes Pr[ c[0] = 0 ] = 1"]

#guard (annotate {} "unit" "0" "1" exactSource).isOk
#guard (annotate {} "unit" "compilerE" "junkL" exactSource).isOk
#guard (annotate {} "unit" "compilerE" "junkL"
  ["requires 0 = 0", "assumes {{ |0⟩_q[0] }}",
   "ensures {{ |0⟩_q[0] }} within ||.|| <= sourceE",
   "outcomes Pr[ c[0] = 0 ] = 1 within probability <= sourceP"]).isOk
#guard (annotate {} "unit" "compilerE" "junkL"
  ["∀ u < 2 .", "requires 0 = 0", "assumes {{ |u⟩_q[0] }}",
   "ensures {{ |u⟩_q[0] ∧ c[0] = u }} within ||.|| <= sourceE",
   "outcomes Pr[ c[0] = u ] = 1 within probability <= sourceP"]).isOk
#guard !(annotate {} "unit" "compilerE" "junkL"
  ["ensures {{ |0⟩_q[0] }} within ||.|| <= first within ||.|| <= second"]).isOk
#guard !(annotate {} "unit" "compilerE" "junkL"
  ["ensures {{ |0⟩_q[0] }} within ||.|| <= (broken"]).isOk
#guard !(annotate {} "unit" "compilerE" "junkL"
  ["assumes {{ |0⟩_q[0] }} within ||.|| <= misplaced",
   "ensures {{ |0⟩_q[0] }}"]).isOk

-- The checker rejects a smaller budget and a changed outcome instead of blessing the text.
#guard !(checkRecurrence {} "unit" (.lit 1) (.lit 3) none
  ["requires 0 = 0", "ensures {{ |0⟩_q[0] }} within ||.|| <= 2", "outcomes none"]
  (CompilationChecks.attach
    ["requires 0 = 0", "ensures {{ |0⟩_q[0] }} within ||.|| <= 6", "outcomes none"])).isOk
#guard (checkRecurrence {} "unit" (.lit 1) (.lit 3) none
  ["requires 0 = 0", "ensures {{ |0⟩_q[0] }} within ||.|| <= 2", "outcomes none"]
  (CompilationChecks.attach
    ["requires 0 = 0", "ensures {{ |0⟩_q[0] }} within ||.|| <= (1 + (3 * 2))",
     "outcomes none"])).isOk
#guard !(checkRecurrence {} "unit" (.lit 0) (.lit 1) none exactSource
  (CompilationChecks.attach
    ["requires 0 = 0", "assumes {{ |0⟩_q[0] }}", "ensures {{ |0⟩_q[0] }}",
     "outcomes Pr[ c[0] = 1 ] = 1"])).isOk
-- A row carries no `verify` line: the exact source is accepted as its own emission, and a row
-- with a `verify` line is refused as not specification syntax.
#guard (checkRecurrence {} "unit" (.lit 0) (.lit 1) none exactSource exactSource).isOk
#guard !(checkRecurrence {} "unit" (.lit 0) (.lit 1) none exactSource
  (exactSource ++ ["verify local-compilation"])).isOk

end FormalRV.QParamSpecPPM.SpecErrorSurface
