import FormalRV.Examples.CompilerExport.GuardCompositionFixtures
import FormalRV.Compile.Execution.Guarded.GuardedCycle
import FormalRV.Compile.Execution.Parametric.ParametricExpansion
import FormalRV.Compile.Execution.CheckedExecution
import FormalRV.Compile.FileCertificate.DynamicFileStructure

/-! Uniform replay of the actual parsed guarded preparation/measurement loop. The branch
cursor invariant is inductive in the trip count and allows different active ports at entry. -/
namespace FormalRV.CompilerExportTests.GuardComposition.Loop

open FormalRV.Compile FormalRV.QParamPPM FormalRV.QParamQEC.Syntax
open TranslationValidation
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Shor.Program.GateLang (GExpr)
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def code : CodeBlock := target.codes[0]
def targetBody : Prog := match target.body with | .forRange _ _ _ body => body | _ => .skip
def raw : Protocol := ((readPrefix (targetBody.spine.drop 2)).get (by decide)).1
def protocol : Protocol := ({} : ValidationTraversal.CallFrame).protocol "LogicalAncilla" raw
def environment (count : Nat) : Environment := { vars := [("n", count)] }
def inside (count trip : Nat) : Environment := { vars := [("i", trip), ("n", count)] }
def context (count trip : Nat) := CheckedExecution.sourceContext (inside count trip)
def site : CSite := ⟨.var "i", .c⟩

theorem local_checked (count trip : Nat) :
    protocol.check code target.mergedDecls (inside count trip) = true := by
  simp [protocol, raw, targetBody, target, code, Prog.spine, readPrefix,
    ValidationTraversal.CallFrame.protocol, ValidationTraversal.CallFrame.target,
    ValidationTraversal.CallFrame.factor, ValidationTraversal.CallFrame.address,
    ValidationTraversal.CallFrame.classical, ValidationTraversal.offsetBand,
    Protocol.check, Protocol.Valid, Environment.eval, inside, nexpr_eval,
    groundTarget, groundFactor, factorsCommute, parents, Band.at, disjoint,
    List.lookup, List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop]
  <;> omega

theorem factors (count trip : Nat) : groundTarget (inside count trip) protocol.target =
    [("LogicalAncilla", trip * 2, 0, .z)] := by
  simp [protocol, raw, targetBody, target, Prog.spine, readPrefix,
    ValidationTraversal.CallFrame.protocol, ValidationTraversal.CallFrame.target,
    ValidationTraversal.CallFrame.factor, groundTarget, groundFactor, Environment.eval,
    inside, nexpr_eval]

theorem final_pair (count trip : Nat) : ExecutionMatch.finalPair (inside count trip) protocol =
    (trip * 2, trip * 2 + 2) := by
  simp [ExecutionMatch.finalPair, protocol, raw, targetBody, target, Prog.spine, readPrefix,
    ValidationTraversal.CallFrame.protocol, ValidationTraversal.offsetBand, Band.at,
    Environment.eval, inside, nexpr_eval]

def bodyTree (count trip : Nat) :=
  GuardedCycle.targetBody "LogicalAncilla" (trip * 2) (inside count trip) protocol

def cursors (count : Nat) : Nat → List GuardedPreparationCursor.Cursor
  | 0 => [DynamicFileStructure.initialCursor (environment count)]
  | trip + 1 => GuardedCycle.outputs (context count trip) site
      (ExecutionMatch.finalPair (inside count trip) protocol) (cursors count trip)

theorem ready (count trip : Nat) : ∀ c ∈ cursors count trip,
    GuardedCycle.Ready "LogicalAncilla" (trip * 2) (trip * 2) c := by
  induction trip with
  | zero =>
      simp [cursors, GuardedCycle.Ready, DynamicFileStructure.initialCursor]
  | succ trip ih =>
      have h := GuardedCycle.outputs_ready "LogicalAncilla" (trip * 2) (trip * 2)
        (context count trip) site (ExecutionMatch.finalPair (inside count trip) protocol)
        (by rw [final_pair]; simp) (cursors count trip) ih
      simpa only [cursors, final_pair, Nat.add_mul, Nat.one_mul] using! h

def step (count trip : Nat) : DynamicReplay.Plan code target.mergedDecls (cursors count trip)
    (GuardedCycle.body (context count trip) site)
    (DynamicPreparationMatch.spine (bodyTree count trip)) (cursors count (trip + 1)) :=
  GuardedCycle.plan code target.mergedDecls (by decide) "LogicalAncilla" (trip * 2) (trip * 2)
    (context count trip) site (inside count trip) protocol (local_checked count trip)
    (factors count trip) (by rw [final_pair]; simp) (cursors count trip) (ready count trip)

#verify_clean local_checked
#verify_clean factors
#verify_clean final_pair
#verify_clean ready
#verify_clean step

end FormalRV.CompilerExportTests.GuardComposition.Loop
