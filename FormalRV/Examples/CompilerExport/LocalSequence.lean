import FormalRV.Compile.Lowering.Walk.Local.LocalLoweringTarget
import FormalRV.Examples.CompilerExport.LocalSequenceFixture
import FormalRV.Compile.FileCertificate.CertifiedFuel

/-! Actual OCaml source/output regression for the local lowering induction. It overwrites
one CCZ port, writes both record namespaces, then overwrites c[0] before the final guard.
The reference walk is checked independently; literal OCaml/reference refinement remains open. -/
namespace FormalRV.CompilerExportTests.LocalSequence

open FormalRV.Compile FormalRV.QParamPPM
open TranslationValidation LocalLowering LocalSequenceFixture
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def cfg : Config := { code := target.codes[0] }
def body := source.progBody.getD .nop
def lowering := lower cfg {} body

theorem accepted : lowering.toOption.isSome = true := by decide +kernel
def result : Result := lowering.toOption.get accepted

theorem lowers : lower cfg {} body = .ok result := by
  have good := accepted
  cases hl : lower cfg {} body with
  | error error => simp [lowering, hl, Except.toOption] at good
  | ok output => simp [result, lowering, hl, Except.toOption]

instance (op : Op) (env : Environment) :
    Decidable (LocalConditions cfg env target.mergedDecls op) :=
  by cases op <;> unfold LocalConditions <;> infer_instance

theorem conditions (env : Environment) : result.Conditions cfg env target.mergedDecls := by
  have checked : result.items.all
      (fun item ↦ decide (LocalConditions cfg env target.mergedDecls item.op)) = true := by
    change result.items.all
      (fun item ↦ decide (LocalConditions cfg {} target.mergedDecls item.op)) = true
    decide +kernel
  intro item member
  exact of_decide_eq_true (List.all_eq_true.mp checked item member)

def environment (i : Nat) : Environment := { vars := [("i", i)] }

theorem entry (i : Nat) : Invariant cfg (environment i)
    (CheckedExecution.sourceContext (environment i)) {}
    (DynamicFileStructure.initialCursor (environment i)) := by
  refine ⟨⟨⟨?_, rfl, ?_, SymbolicPorts.Tracks.empty _ _ _⟩,
    RecordComposition.Tracks.empty _ _, rfl⟩, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · funext name
    by_cases same : name = "i"
    · simp [CheckedExecution.sourceContext, environment, List.lookup, same]
    · have different : (name == "i") = false := beq_eq_false_iff_ne.mpr same
      simp [CheckedExecution.sourceContext, environment, List.lookup, same, Ne.symm, different]
  · intro wire
    rfl
  · intro pair member
    simp [DynamicFileStructure.initialCursor] at member
  · intro pair member
    simp [environment] at member
  · intro pair member
    simp [environment] at member
  · intro pair member
    simp [environment] at member
  · intro serial
    intro equal
    have length := congrArg String.length equal
    simp [cfg, String.length_append] at length
    change 15 + serial.repr.length = 14 at length
    omega

noncomputable def constructed (i fuel : Nat) :=
  compilation cfg (environment i) (CheckedExecution.sourceContext (environment i))
    target.mergedDecls source.gadgets target.gadgets fuel {} body
    [DynamicFileStructure.initialCursor (environment i)] result (by decide) (by decide)
    lowers (conditions _) (by
      intro c hc
      rcases List.mem_singleton.mp hc with rfl
      exact entry i)

theorem reservation : result.after.bindings.next.eval (fun (_ : String) ↦ 0) [] = 4 := by decide +kernel
theorem records : result.after.record.eval (fun (_ : String) ↦ 0) [] = 6 := by decide +kernel

def place : AddressedPauliMatrix.Placement :=
  fun address _ ↦ if address.1 = "LogicData" then 0 else 1 + address.2
def inventory : List GroundFactor :=
  [("LogicData", 0, 0, .z), ("LogicalAncilla", 0, 0, .z), ("LogicalAncilla", 1, 0, .z),
    ("LogicalAncilla", 2, 0, .z), ("LogicalAncilla", 3, 0, .z)]

def produced := DynamicFileQuantum.certify source target (environment 0) rfl
  5 1 4 place inventory 192 8 192
theorem quantum_accepted : produced.toOption.isSome = true := by decide +kernel
def certificate := produced.toOption.get quantum_accepted

#verify_clean accepted
#verify_clean lowers
#verify_clean conditions
#verify_clean entry
#verify_clean constructed
#verify_clean reservation
#verify_clean records
#verify_clean quantum_accepted

end FormalRV.CompilerExportTests.LocalSequence
