import FormalRV.Compile.Artifact.ArtifactRead
import FormalRV.QParamQEC.TableMax

/-!
# Surface controls for QEC-only table maxima

This module checks raw surface controls for QEC-only finite table maxima, including commas nested
inside headers and half-open bands (`header_fields`, `band_read`, `nested_bound`, `malformed_band`).
Source expressions must refuse the target-only constructor (`source_refuses`,
`source_nested_refuses`).
-/

namespace FormalRV.Compile.TableMaxReadControls

open FormalRV.QEC.Parametric (IdxExpr)
open ArtifactRead

theorem source_refuses : sourceExpr "tablemax(cost, n)".toList = none := by decide +kernel

theorem source_nested_refuses : sourceExpr "2 + tablemax(cost, n)".toList = none := by
  decide +kernel

theorem header_fields :
    pieces ',' "LogicData: n, c: tablemax(bits, n), ancilla: tablemax(anc, n + 1)".toList =
      ["LogicData: n".toList, "c: tablemax(bits, n)".toList,
        "ancilla: tablemax(anc, n + 1)".toList] := by decide +kernel

theorem band_read :
    readBand "[tablemax(anc, n),tablemax(anc, n + 1)) tail".toList =
      some (⟨.tableMax "anc" (.var "n"),
        .tableMax "anc" (.add (.var "n") (.lit 1))⟩, "tail".toList) := by decide +kernel

theorem nested_bound :
    FormalRV.QParamQEC.parseIdx "tablemax(anc, tablemax(bits, n) + 1)" =
      some (.tableMax "anc" (.add (.tableMax "bits" (.var "n")) (.lit 1))) := by
  decide +kernel

theorem malformed_band : readBand "[0,tablemax(anc, n, 2))".toList = none := by
  decide +kernel

#verify_clean source_refuses
#verify_clean source_nested_refuses
#verify_clean header_fields
#verify_clean band_read
#verify_clean nested_bound
#verify_clean malformed_band

end FormalRV.Compile.TableMaxReadControls
