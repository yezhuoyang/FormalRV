import FormalRV.Examples.CompilerExport.ScopedLoopParentsFixture
import FormalRV.Compile.Lowering.Resources.ScopedParentCount
import FormalRV.Compile.Code.CodeInterpretation

/-! Regression for an imported magic block and a fresh loop-local block that both had temporary
index zero. The actual Steane export must allocate two parents' checks after relocation. -/
namespace FormalRV.CompilerExportTests.ScopedLoopParents

open FormalRV.Compile FormalRV.QParamQEC.Syntax
open TranslationValidation
open ScopedLoopParentsFixture (source target)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def body : Prog := match (target.body.spine[2]? : Option Prog) with
  | some (.forRange _ _ _ inside) => inside
  | _ => .skip

def parsed := readPrefix (body.spine.drop 2)

theorem recognized : parsed.isSome = true := by decide +kernel

def protocol : Protocol := (parsed.get recognized).1

def code : CodeBlock := target.codes[0]

def environment : Environment := { vars := [("i", 0)] }

theorem exact_prefix : readPrefix (body.spine.drop 2) = some (protocol, []) := rfl

theorem code_checked : CodeInterpretation.checkCode code = true := by decide +kernel

theorem two_parents : parents environment protocol.target =
    [("LogicalAncilla", 0), ("LogicalAncilla", 1)] := by decide +kernel

theorem syndrome_width : protocol.extraction.edst.at environment = (0, 36) := rfl

theorem workspace : protocol.extraction.eanc.map (fun b ↦ b.at environment) = some (7, 43) := rfl

theorem actual_checked : protocol.check code target.mergedDecls environment = true :=
  by decide +kernel

/-- Restore the old one-parent bands, consistently including the corresponding decoder. -/
def undersized : Protocol :=
  { protocol with
    extraction :=
      { protocol.extraction with
        edst := ⟨.lit 0, .lit 18⟩
        eanc := some ⟨.lit 7, .lit 25⟩ }
    parentDecodeBand := ⟨.lit 0, .lit 18⟩ }

theorem old_allocation_refused : undersized.check code target.mergedDecls environment = false :=
  by decide +kernel

theorem helper_prepared : protocol.preparedData = protocol.allocatedData := rfl

#verify_clean recognized
#verify_clean exact_prefix
#verify_clean code_checked
#verify_clean two_parents
#verify_clean syndrome_width
#verify_clean workspace
#verify_clean actual_checked
#verify_clean old_allocation_refused
#verify_clean helper_prepared

end FormalRV.CompilerExportTests.ScopedLoopParents
