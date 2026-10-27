import FormalRV.Shor.VerifiedShor.Windowed.Window2Gates.ArithmeticSpecsAndInterfaces
import FormalRV.Shor.VerifiedShor.Windowed.Window2Gates.CasesV1V2AndComposedGate
import FormalRV.Shor.VerifiedShor.Windowed.Window2Gates.WindowBitPreservation
import FormalRV.Shor.VerifiedShor.Windowed.Window2Gates.WorkspaceAndBitExtraction
import FormalRV.Shor.VerifiedShor.Windowed.Window2Gates.AboveLayoutHelper

/-!
# Windowed-lookup arithmetic and the toy window-2 selected-add gates

This module imports the parts of the windowed-lookup development at window size 2: the arithmetic
specs and interfaces with the case-3 gate (`ArithmeticSpecsAndInterfaces`), the case-1 and case-2
gates and the composed gate (`CasesV1V2AndComposedGate`), and the case-3 state-equality helpers
(`WindowBitPreservation`, `WorkspaceAndBitExtraction`, `AboveLayoutHelper`). All parts share the
namespace `FormalRV.Shor.VerifiedShor.Windowed`, so importers get every declaration from this one
module.
-/
