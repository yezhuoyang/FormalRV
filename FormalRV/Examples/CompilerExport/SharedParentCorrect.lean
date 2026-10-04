import FormalRV.Examples.CompilerExport.SharedParentFixture
import FormalRV.Compile.Lowering.Walk.SurgeryComposition
import FormalRV.Compile.Code.CodeInterpretation

/-! Actual OCaml output for a [[4,2,2]] declaration. The first two operands are different
logical qubits of one parent. The third aliases that parent exactly when i=j. -/
namespace FormalRV.CompilerExportTests.SharedParentCorrect

open FormalRV.Compile FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open TranslationValidation
open FormalRV.QEC.Parametric (IdxExpr)
open SharedParentFixture (source target)

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def code : CodeBlock := target.codes[0]
def protocol : Protocol := (read target.body).get (by decide)
def environment (i j : Nat) : Environment := { vars := [("i", i), ("j", j)] }

theorem recognized : read target.body = some protocol := rfl

theorem code_checked : CodeInterpretation.checkCode code = true := by decide +kernel

theorem parent_width (i j : Nat) :
    (environment i j).eval protocol.extraction.edst.hi = if i = j then 4 else 8 := by
  have quotient : (i * 2 + 1) / 2 = i := by omega
  have flag : 1 - (1 - (j - i + (i - j))) = if i = j then 0 else 1 := by
    split <;> omega
  simp [protocol, TranslationValidation.read, readPrefix, SharedParentFixture.target, Prog.spine,
    environment, Environment.eval, nexpr_eval, List.lookup, Nat.mul_comm,
    quotient, flag]
  split <;> simp_all

theorem actual_checked (i j : Nat) :
    protocol.check code target.mergedDecls (environment i j) = true := by
  have quotient : (i * 2 + 1) / 2 = i := by omega
  have remainder : (i * 2 + 1) % 2 = 1 := by omega
  by_cases same : i = j
  · subst j
    simp [Protocol.check, Protocol.Valid, protocol, TranslationValidation.read, readPrefix, code,
      SharedParentFixture.target, Prog.spine, environment, Environment.eval, nexpr_eval,
      List.lookup, Nat.mul_comm, quotient, remainder, Band.at, parents, groundTarget,
      groundFactor, factorsCommute, disjoint, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop]
  · have different : j ≠ i := Ne.symm same
    have unequal : 1 - (j - i + (i - j)) = 0 := by omega
    have distinct : (("LogicData", j) == ("LogicData", i)) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro h
      exact different (congrArg Prod.snd h)
    simp [Protocol.check, Protocol.Valid, protocol, TranslationValidation.read, readPrefix, code,
      SharedParentFixture.target, Prog.spine, environment, Environment.eval, nexpr_eval,
      List.lookup, Nat.mul_comm, quotient, remainder, Band.at, parents, groundTarget,
      groundFactor, factorsCommute, disjoint, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop, distinct, unequal]

def context (i j : Nat) : Instrument.Context := { env := (environment i j).vars }

theorem source_matched (i j : Nat) :
    ExecutionMatch.Atom code target.mergedDecls {} {}
      (.leaf (context i j) (source.progBody.getD .nop))
      (.measurement (environment i j) protocol)
      (({} : ExecutionSimulation.Records).bind .c 0 (2, 4)) := by
  apply ExecutionMatch.Atom.measP (actual_checked i j)
  · simp [ExecutionMatch.groundSource, ExecutionMatch.groundSourceFactor, code,
      SharedParentFixture.target, context,
      Instrument.Context.site, Instrument.Context.index, protocol, TranslationValidation.read,
      readPrefix, Prog.spine, environment, Environment.eval, nexpr_eval, groundTarget, groundFactor,
      Except.toOption, Option.bind, List.lookup]
  · simp

/-- Deleting the helper's explicit plus preparation breaks the actual protocol at every value. -/
theorem missing_plus_refused : readPrefix (protocol.instructions.eraseIdx 1) = none := rfl

#verify_clean recognized
#verify_clean code_checked
#verify_clean parent_width
#verify_clean actual_checked
#verify_clean source_matched
#verify_clean missing_plus_refused

end FormalRV.CompilerExportTests.SharedParentCorrect
