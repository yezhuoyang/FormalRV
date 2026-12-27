import FormalRV.Examples.CompilerExport.AllFixtures
import FormalRV.Compile.Lowering.Scoped.ScopedFactors
import FormalRV.Compile.Execution.CheckedExecution

/-! Source-name agreement for an actual R1 call inside a parametric loop. The generated
resource-base bindings differ from the source environment, while source operands stay exact. -/
namespace FormalRV.CompilerExportTests.CallScopeCorrect

open FormalRV.Compile FormalRV.QParamPPM FormalRV.QParamQEC.Syntax
open TranslationValidation
open FormalRV.QEC.Parametric (IdxExpr)
open ParametricLoopCall
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

def code : CodeBlock := target.codes[0]
def gadget : PPMGadget := source.gadgets[0]
def targetGadget : Gadget := target.gadgets[0]
def actualArgs : List IdxExpr := match target.body with
  | .forRange _ _ _ (.call _ args) => args
  | _ => []
def caller (count trip : Nat) : Environment := { vars := [("i", trip), ("n", count)] }
def sourceInside (count trip : Nat) : Instrument.Context :=
  (CheckedExecution.sourceContext (caller count trip)).called gadget
    [.var "i", .var "i"] (.gen (.var "#i"))
def hidden (trip : Nat) : List (String × Nat) :=
  ValidationTraversal.hiddenScalarFormals.zip [0, trip * 31, 0, trip * 24, trip * 6]
def inside (count trip : Nat) : Environment :=
  { vars := [("wire", trip), ("record", trip)] ++ hidden trip ++ (caller count trip).vars }
def targetInside (count trip : Nat) : TargetExecution.Context :=
  { environment := inside count trip, logicalFamily := "LogicalAncilla",
    frame := ⟨trip * 31, 0, trip * 24, trip * 6⟩ }
def protocol : Protocol := ((readPrefix targetGadget.gbody.spine).get (by decide)).1

theorem actual_call (count trip : Nat) :
    TargetExecution.called target.gadgets (CheckedExecution.targetContext (caller count trip))
      "resetWire" actualArgs = .ok (targetInside count trip, targetGadget) := by
  simp [TargetExecution.called, target, actualArgs, targetGadget, targetInside, inside, hidden,
    caller, CheckedExecution.targetContext, ValidationTraversal.hiddenScalarFormals,
    Environment.eval, nexpr_eval, List.lookup, Bind.bind, Except.bind,
    Pure.pure, Except.pure]
  rfl

theorem agreement (count trip : Nat) :
    SourceScope.Agrees ["wire", "record", "i", "n"]
      (sourceInside count trip).env (inside count trip).vars := by
  have outer : SourceScope.Agrees ["i", "n"] (caller count trip).vars
      (caller count trip).vars := by intro _ _; rfl
  have h := SourceScope.called ["i", "n"] (caller count trip).vars (caller count trip).vars
    [("wire", trip), ("record", trip)] (hidden trip) outer (by
      simp [hidden, ValidationTraversal.hiddenScalarFormals])
  simpa [sourceInside, CheckedExecution.sourceContext, Instrument.Context.called,
    Instrument.Context.index, nexpr_eval, gadget, source,
    caller, inside] using! h

theorem generated_name_differs (count trip : Nat) (positive : 0 < trip) :
    SourceScope.scalar (sourceInside count trip).env "rv_ancillabase" ≠
      SourceScope.scalar (inside count trip).vars "rv_ancillabase" := by
  simp [SourceScope.scalar, sourceInside, CheckedExecution.sourceContext, Instrument.Context.called,
    gadget, source, caller, inside, hidden, ValidationTraversal.hiddenScalarFormals]
  omega

def reference : LTarget :=
  [⟨"LogicData", .div (.add (.var "rv_database") (.var "wire")) (.lit 1),
    .mod (.add (.var "rv_database") (.var "wire")) (.lit 1), .z, 0⟩]

theorem factors (count trip : Nat) :
    ExecutionMatch.groundSource code {} (sourceInside count trip)
      [⟨.var "wire", .z, .q⟩] = some (groundTarget (inside count trip) protocol.target) := by
  have indexed : SourceScope.Agrees ((FormalRV.Shor.Program.GateLang.GExpr.var "wire").freeVars [])
      (sourceInside count trip).env (inside count trip).vars := by
    intro name hn
    apply agreement count trip name
    have same : name = "wire" := by
      simpa [FormalRV.Symbolic.NExpr.freeVars] using! hn
    simp [same]
  have placed : AffinePlacement.AtBase (sourceInside count trip)
      ((inside count trip).eval (.var "rv_database")) := by
    apply AffinePlacement.called
    intro i
    simp [CheckedExecution.sourceContext, caller, inside, hidden,
      ValidationTraversal.hiddenScalarFormals,
      Environment.eval, nexpr_eval, List.lookup]
  have h := ScopedFactors.sound code (by decide) (inside count trip) (sourceInside count trip)
    ({} : GuardedPreparationCursor.Cursor) (.var "rv_database") []
    [⟨.var "wire", .z, .q⟩] reference (by simpa using! indexed) rfl placed
    (SymbolicPorts.Tracks.empty _ _ _) (by rfl)
  simpa [reference, protocol, targetGadget, target, Prog.spine, readPrefix,
    groundTarget, groundFactor, Environment.eval, nexpr_eval, Nat.mod_one] using! h

#verify_clean actual_call
#verify_clean agreement
#verify_clean generated_name_differs
#verify_clean factors

end FormalRV.CompilerExportTests.CallScopeCorrect
