import FormalRV.Verifier.ProofGate

/-!
# The verifier's fixed compilation obligations

A QParamSpecPPM spec block holds specification clauses only: `requires`, `assumes`, `ensures`,
`outcomes`, `resource`. A `verify …` line is not specification syntax, and the reader rejects it.

The eight obligations below belong to the verifier, not to the artifact. Every compilation proof
demands all of them (`all`), whatever the artifact says, and their semantic interpretation lives in
`CheckedCompilation`. The properties they establish about the program are the spec's explicit
clauses: the `assumes` state (clean ancillas), and the `ensures … within ||Tr_anc(.)||_1 <= E`
bound (frame and error budget).
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CompilationChecks

inductive Check where
  | sourceSpec | parameterBindings | executionPins | localCompilation
  | cleanResources | localFrame | errorBudget | preservedClauses
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

instance : Lean.ToExpr Check where
  toTypeExpr := Lean.mkConst ``Check
  toExpr
    | .sourceSpec => Lean.mkConst ``Check.sourceSpec
    | .parameterBindings => Lean.mkConst ``Check.parameterBindings
    | .executionPins => Lean.mkConst ``Check.executionPins
    | .localCompilation => Lean.mkConst ``Check.localCompilation
    | .cleanResources => Lean.mkConst ``Check.cleanResources
    | .localFrame => Lean.mkConst ``Check.localFrame
    | .errorBudget => Lean.mkConst ``Check.errorBudget
    | .preservedClauses => Lean.mkConst ``Check.preservedClauses

def all : List Check :=
  [.sourceSpec, .parameterBindings, .executionPins, .localCompilation,
    .cleanResources, .localFrame, .errorBudget, .preservedClauses]

def Check.text : Check → String
  | .sourceSpec => "source-spec"
  | .parameterBindings => "parameter-bindings"
  | .executionPins => "execution-pins"
  | .localCompilation => "local-compilation"
  | .cleanResources => "clean-resources"
  | .localFrame => "local-frame"
  | .errorBudget => "error-budget"
  | .preservedClauses => "preserved-clauses"

def Check.line (c : Check) : String := "  verify " ++ c.text

def isCheckLine (l : String) : Bool := l.trimAscii.toString.startsWith "verify"

/-- An artifact's spec block carries no obligation lines. -/
def render : List String := []

/-- The obligations of a spec block: always all eight. A `verify` line is rejected, because it is
not specification syntax. -/
def read (lines : List String) : Except String (List Check) := do
  for l in lines do
    if isCheckLine l then
      throw s!"`{l.trimAscii.toString}`: a `verify` line is not specification syntax"
  return all

def complete (cs : List Check) : Bool := all.all cs.contains

/-- The entry used by the compilation proof endpoint; the same as `read`. -/
def readComplete (lines : List String) : Except String (List Check) := read lines

/-- The specification clauses of a spec block. -/
def semanticPart (lines : List String) : List String := lines.filter (!isCheckLine ·)

/-- A spec block with any obligation lines removed. -/
def attach (lines : List String) : List String := semanticPart lines ++ render

theorem all_mem (k : Check) : k ∈ all := by cases k <;> simp [all]

theorem complete_covers {cs : List Check} (h : complete cs = true) (k : Check) : k ∈ cs := by
  have hh := List.all_eq_true.mp h k (all_mem k)
  exact List.contains_iff_mem.mp hh

theorem emitted_complete : complete all = true := by decide
/-- A spec block with no obligation lines demands every obligation. -/
theorem absent_demands_all : readComplete [] = .ok all := rfl

-- Runtime parser regressions are not used as mathematical premises.
#guard (read render).toOption == some all
#guard (readComplete render).toOption == some all
#guard !(read ["  verify trust-me"]).isOk
#guard !(read ["  verify source-spec"]).isOk
#guard !(read ["  ensures {{ |0⟩_q[0,1) }}", "  verify error-budget"]).isOk

/-- A proof interpretation cannot satisfy just the convenient subset of declared obligations. -/
def Satisfies (meaning : Check → Prop) (cs : List Check) : Prop :=
  complete cs = true ∧ ∀ k ∈ cs, meaning k

theorem Satisfies.get {meaning : Check → Prop} {cs : List Check}
    (h : Satisfies meaning cs) (k : Check) : meaning k := h.2 k (complete_covers h.1 k)

#verify_clean FormalRV.QParamSpecPPM.CompilationChecks.emitted_complete
#verify_clean FormalRV.QParamSpecPPM.CompilationChecks.absent_demands_all
#verify_clean FormalRV.QParamSpecPPM.CompilationChecks.Satisfies.get

end FormalRV.QParamSpecPPM.CompilationChecks
