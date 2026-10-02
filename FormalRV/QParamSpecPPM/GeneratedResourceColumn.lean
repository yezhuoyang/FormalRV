import FormalRV.QParamSpecPPM.ResourceDerivationSoundness
import FormalRV.QParamSpecPPM.AuthoredResourceColumn
import FormalRV.QParamSpecPPM.SpecErrorEmission

/-! Generate and prove all numerical fields of a resource column for resolved, scoped PPM.
The compiler budget remains an explicit input: resource counting cannot prove a channel
approximation bound. Its relationship to inherited source error uses the existing additive
specification transformation, so the total target error is never confused with synthesis cost. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace FormalRV.QParamSpecPPM.GeneratedResourceColumn

open FormalRV.QParamPPM FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang (GExpr VarEnv ArrEnv)
open ResourceExpressions

def emit (p : QParamPPMAST) (ancWidth dataEnd : GExpr) (compiler : SExpr) :
    Except String AuthoredResourceColumn.Column := do
  let counts ← derive [] none p
  let anc ← index ancWidth
  let record ← index (ToCirc.mWidth p)
  let data ← index dataEnd
  pure {
    meas := counts.meas, frame := counts.frame, magicT := counts.magicT,
    synthEps := compiler, bound := .upper, ancilla := anc, record := record,
    parity := .lit 1, embedding := .add (.add (.add data anc) record) (.lit 1) }

/-- Explicit input agreement for the count and layout expressions; the compiler's real
error expression is not an index and is deliberately absent from these natural inputs. -/
structure Inputs (env : VarEnv) (ae : ArrEnv) (context : Ctx)
    (p : QParamPPMAST) (ancWidth dataEnd : GExpr) : Prop where
  counts : ResourceInputs env ae context p
  ancilla : IndexInputs env ae context ancWidth
  record : IndexInputs env ae context (ToCirc.mWidth p)
  data : IndexInputs env ae context dataEnd

theorem Inputs.ofContext {env : VarEnv} {ae : ArrEnv} {context : Ctx}
    (hc : IndexContext env ae context) (p : QParamPPMAST) (ancWidth dataEnd : GExpr) :
    Inputs env ae context p ancWidth dataEnd :=
  ⟨hc.resourceInputs p, hc.inputs ancWidth, hc.inputs (ToCirc.mWidth p), hc.inputs dataEnd⟩

/-- The generated compiler budget is preserved syntactically, regardless of context values. -/
theorem compiler_expression (p : QParamPPMAST) (ancWidth dataEnd : GExpr) (compiler : SExpr)
    (column : AuthoredResourceColumn.Column)
    (emitted : emit p ancWidth dataEnd compiler = .ok column) : column.synthEps = compiler := by
  cases hd : derive [] none p <;> cases ha : index ancWidth <;>
    cases hr : index (ToCirc.mWidth p) <;> cases he : index dataEnd <;>
    simp [emit, hd, ha, hr, he, bind, Except.bind] at emitted
  cases emitted
  rfl

/-- All numerical fields follow from agreement only on the count and layout inputs. -/
theorem correctAt_local (p : QParamPPMAST) (ancWidth dataEnd : GExpr) (compiler : SExpr)
    (column : AuthoredResourceColumn.Column) (emitted : emit p ancWidth dataEnd compiler = .ok column)
    (de : DefEnv) (fuel : Nat) (env : VarEnv) (ae : ArrEnv) (context : Ctx)
    (hc : Inputs env ae context p ancWidth dataEnd) :
    column.bound = .upper ∧ column.synthEps = compiler ∧ ResourceUsage.supported p = true ∧
      AuthoredResourceColumn.CorrectAt column de fuel context p ancWidth dataEnd env ae := by
  cases hd : derive [] none p <;> cases ha : index ancWidth <;>
    cases hr : index (ToCirc.mWidth p) <;> cases he : index dataEnd <;>
    simp [emit, hd, ha, hr, he, bind, Except.bind] at emitted
  cases emitted
  have counts := derive_value_local p _ hd de fuel env ae context hc.counts
  have anc := index_value_local ancWidth _ ha de fuel env ae context hc.ancilla
  have record := index_value_local (ToCirc.mWidth p) _ hr de fuel env ae context hc.record
  have data := index_value_local dataEnd _ he de fuel env ae context hc.data
  refine ⟨rfl, rfl, counts.1, counts.2.1, counts.2.2.1, counts.2.2.2.1,
    anc, record, by simpa using evalF_lit_any de fuel context 1, ?_⟩
  simp only [evalF_add_any, evalF_lit_any, data, anc, record, Nat.cast_add, Nat.cast_one]

/-- One theorem discharges every emitted numerical field against the actual instruction
counter and existing scoper/record widths. It makes no assumption about the target counts. -/
theorem correctAt (p : QParamPPMAST) (ancWidth dataEnd : GExpr) (compiler : SExpr)
    (column : AuthoredResourceColumn.Column) (emitted : emit p ancWidth dataEnd compiler = .ok column)
    (de : DefEnv) (fuel : Nat) (env : VarEnv) (ae : ArrEnv) (context : Ctx)
    (hc : IndexContext env ae context) :
    column.bound = .upper ∧ column.synthEps = compiler ∧ ResourceUsage.supported p = true ∧
      AuthoredResourceColumn.CorrectAt column de fuel context p ancWidth dataEnd env ae :=
  correctAt_local p ancWidth dataEnd compiler column emitted de fuel env ae context
    (Inputs.ofContext hc p ancWidth dataEnd)

/-- Total error evaluation imposes no natural-valued restriction on specification budgets. -/
theorem total_error_local (p : QParamPPMAST) (ancWidth dataEnd : GExpr) (compiler : SExpr)
    (column : AuthoredResourceColumn.Column) (emitted : emit p ancWidth dataEnd compiler = .ok column)
    (de : DefEnv) (fuel : Nat) (context : Ctx) (source : Assertion) (continuity : SExpr)
    (hreal : (SExpr.evalF de fuel context continuity).im = 0) :
    ApproximateSpec.errorValue de fuel context
      (SpecErrorEmission.assertion (SpecErrorEmission.compilerOption compiler) continuity source) =
      (SExpr.evalF de fuel context column.synthEps).re +
        (SExpr.evalF de fuel context continuity).re *
          ApproximateSpec.errorValue de fuel context source := by
  rw [compiler_expression p ancWidth dataEnd compiler column emitted]
  rw [SpecErrorEmission.error_value de fuel context source
    (SpecErrorEmission.compilerOption compiler) continuity hreal,
    SpecErrorEmission.compiler_value]

/-- The resource error bounds compilation alone; the target assertion also carries inherited
source error, scaled by the continuity bound from the same compilation certificate. -/
theorem total_error (p : QParamPPMAST) (ancWidth dataEnd : GExpr) (compiler : SExpr)
    (column : AuthoredResourceColumn.Column) (emitted : emit p ancWidth dataEnd compiler = .ok column)
    (de : DefEnv) (fuel : Nat) (env : VarEnv) (ae : ArrEnv) (context : Ctx)
    (hc : IndexContext env ae context) (source : Assertion) (continuity : SExpr)
    (hreal : (SExpr.evalF de fuel context continuity).im = 0) :
    ApproximateSpec.errorValue de fuel context
      (SpecErrorEmission.assertion (SpecErrorEmission.compilerOption compiler) continuity source) =
      (SExpr.evalF de fuel context column.synthEps).re +
        (SExpr.evalF de fuel context continuity).re *
          ApproximateSpec.errorValue de fuel context source := by
  rw [(correctAt p ancWidth dataEnd compiler column emitted de fuel env ae context hc).2.1]
  rw [SpecErrorEmission.error_value de fuel context source
    (SpecErrorEmission.compilerOption compiler) continuity hreal,
    SpecErrorEmission.compiler_value]

#verify_clean Inputs.ofContext
#verify_clean compiler_expression
#verify_clean correctAt_local
#verify_clean correctAt
#verify_clean total_error_local
#verify_clean total_error

end FormalRV.QParamSpecPPM.GeneratedResourceColumn
