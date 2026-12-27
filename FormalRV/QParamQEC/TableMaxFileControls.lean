import FormalRV.QParamQEC.StringPrefix
import FormalRV.QParamQEC.File
import FormalRV.Verifier.ProofGate

/-!
# Nested-comma controls for the full-file QEC reader

This module checks that the full-file reader uses the same nested-comma rules as the independent AST
reader: `range_read` and `header_read` read ranges and headers that contain `tablemax`, and
`malformed_range_refused` refuses a malformed range.
-/

namespace FormalRV.QParamQEC.TableMaxFileControls

open File FormalRV.QEC.Parametric

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem range_read :
    parseRangeE "anc" "ancilla[tablemax(a, n), tablemax(a, n + 1))" =
      some ⟨.tableMax "a" (.var "n"), .tableMax "a" (.add (.var "n") (.lit 1))⟩ := by
  cbv

theorem header_read :
    parseHeaderE "program[LogicData: 1, c: tablemax(c, n), ancilla: tablemax(a, n)]:" =
      some (.lit 1, .tableMax "c" (.var "n"), .tableMax "a" (.var "n")) := by
  have fields :
      splitProgHeader "program[LogicData: 1, c: tablemax(c, n), ancilla: tablemax(a, n)]:" =
        some ("LogicData: 1, c: tablemax(c, n), ancilla: tablemax(a, n)", "") := by cbv
  have parts : splitTop ',' "LogicData: 1, c: tablemax(c, n), ancilla: tablemax(a, n)" =
      ["LogicData: 1", "c: tablemax(c, n)", "ancilla: tablemax(a, n)"] := by cbv
  simp only [parseHeaderE, StringPrefix.startsWith]
  simp only [fields, parts, List.find?_cons, List.find?_nil,
    String.reduceAppend, String.reduceToList]
  simp [List.isPrefixOf_cons_cons]
  decide +kernel

theorem malformed_range_refused :
    parseRangeE "anc" "ancilla[0, tablemax(a, n, 2))" = none := by cbv

#verify_clean StringPrefix.startsWith
#verify_clean range_read
#verify_clean header_read
#verify_clean malformed_range_refused

end FormalRV.QParamQEC.TableMaxFileControls
