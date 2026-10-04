import FormalRV.Compile.Artifact.ArtifactSurface

/-! A nonempty program must not bypass its code, parameter, or witness declarations. -/

namespace FormalRV.Examples.CompilerExport.ArtifactHeaderControls

open FormalRV.Compile
open FormalRV.QParamQEC.Syntax

def source : SourceFile where
  params := ["n"]
  gadgets := []
  progQubits := some (.lit 1)
  progBits := some (.lit 0)
  progBody := some (.frameP [⟨.lit 0, .z, .q⟩])
  codeDecl := some ("surface", 1)
  witnessDecl := some [("n", 2)]
  codes := []

def expected : List String :=
  ["code surface d=1", "params n", "witness n=2",
    "program[q: 1, c: 0]:", "  frame Z data[0]"]

theorem program_retains_headers : ArtifactSurface.sourceLines source = some expected := by
  decide +kernel

theorem complete_source_accepted :
    ArtifactSurface.checkSource (String.intercalate "\n" expected) source = true := by
  decide +kernel

theorem omitted_headers_refused :
    ArtifactSurface.checkSource (String.intercalate "\n" (expected.drop 3)) source = false := by
  decide +kernel

theorem wrong_witness_refused :
    ArtifactSurface.checkSource (String.intercalate "\n" expected)
      { source with witnessDecl := some [("n", 3)], codes := [] } = false := by
  decide +kernel

#verify_clean program_retains_headers
#verify_clean complete_source_accepted
#verify_clean omitted_headers_refused
#verify_clean wrong_witness_refused

end FormalRV.Examples.CompilerExport.ArtifactHeaderControls
