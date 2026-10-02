import FormalRV.QParamSpecPPM.SourceSpecs
import FormalRV.QParamSpec.QParamFromProg
import FormalRV.QParamSpecPPM.SpecSyntaxEquality
import FormalRV.Verifier.ProofGate

/-!
Regression for a blank line or comment ending an active source specification. Synthetic
boundaries are tested at runtime. The actual MeasAdder source is independently parsed
whole and through the repaired shared slicer, then the reflected ASTs are compared in the kernel.
Only the documented source resource field and declaration-header width lie outside this semantic
text slice. This is a clause-retention proof, not a resource or compilation correctness theorem.
The actual-file reads use the repository's standard parser/reflection frontend boundary.
-/

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.SourceSpecSlicing

open FormalRV.QParamSpecPPM.SourceSpecs
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Parser

def blankLines : String := String.intercalate "\n"
  ["spec first:", "  requires 1 ≤ dim", "", "   ", "# commentary at column zero",
   "  assumes {{ |0⟩_q[0] }}", "  # indented commentary", "",
   "  ensures {{ |0⟩_q[0] }}", "", "  outcomes none", ""]

#guard specBlocksOf blankLines ==
    [("first", ["  requires 1 ≤ dim", "  assumes {{ |0⟩_q[0] }}",
      "  ensures {{ |0⟩_q[0] }}", "  outcomes none"])]

def resourceLines : String := String.intercalate "\n"
  ["spec first:", "  requires 1 ≤ dim", "  resource { toffoli: 0,", "",
   "# } is commentary, not the end of the resource", "  # }", "  clifford: 1", "  }",
   "", "  ensures {{ |0⟩_q[0] }}", "  outcomes none"]

#guard specBlocksOf resourceLines ==
    [("first", ["  requires 1 ≤ dim", "  ensures {{ |0⟩_q[0] }}",
      "  outcomes none"])]

def nextBlock : String := String.intercalate "\n"
  ["spec first:", "  requires 1 ≤ dim", "", "# still first",
   "  ensures {{ |0⟩_q[0] }}", "gadget second[q:1]():", "  H(0)",
   "  ensures this line is not in a spec", "", "spec second:",
   "  requires 2 ≤ dim", "  ensures {{ |1⟩_q[0] }}"]

#guard specBlocksOf nextBlock ==
    [("first", ["  requires 1 ≤ dim", "  ensures {{ |0⟩_q[0] }}"]),
     ("second", ["  requires 2 ≤ dim", "  ensures {{ |1⟩_q[0] }}"])]

#guard specBlocksOf
    "spec first:\r\n  requires 1 ≤ dim\r\n\r\n# comment\r\n  outcomes none\r\n" ==
    [("first", ["  requires 1 ≤ dim", "  outcomes none"])]

qparmspec_def original from "FormalRV/Examples/MeasAdder/MeasAdder.prog" for "gidneyInterior"

open Lean Lean.Elab Lean.Elab.Command in
run_cmd do
  let text ← liftM (m := IO) (FormalRV.QParamSpec.Core.SourceLoad.loadProg
    "FormalRV/Examples/MeasAdder/MeasAdder.prog")
  let file ← match parseSpecFile text with
    | .ok file => pure file
    | .error e => throwError "{e}"
  let some (_, lines) := (specBlocksOf text).find? (fun row ↦ row.1 == "gidneyInterior")
    | throwError "shared slicer omitted gidneyInterior"
  let sliced ← match parseSpecBlock { amps := file.amps, pdefs := file.pdefenv }
      "gidneyInterior" lines with
    | .ok sliced => pure sliced
    | .error e => throwError "{e}"
  liftTermElabM do
    Lean.addAndCompile (.defnDecl {
      name := (← getCurrNamespace) ++ `sliced, levelParams := [],
      type := mkConst ``SpecBlock, value := toExpr sliced, hints := .abbrev, safety := .safe })

theorem actual_source_semantic_row_retained :
    sliced = { original with resource := [], qWidth := none } := rfl

theorem actual_quantum_clauses_present :
    sliced.assumes.isSome = true ∧ sliced.ensures.isSome = true := ⟨rfl, rfl⟩

#verify_clean actual_source_semantic_row_retained
#verify_clean actual_quantum_clauses_present

end FormalRV.Audit.CompilationApproximation_2026_09_05.SourceSpecSlicing
