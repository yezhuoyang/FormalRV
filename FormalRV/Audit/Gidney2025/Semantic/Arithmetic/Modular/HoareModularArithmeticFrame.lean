import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.HoareAdderReadoutChain
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.HoareModAddBackPlacement

/-!
# Modular-arithmetic module boundary

This module declares nothing: it imports the adder readout chain and the placed add-back as the boundary of
the modular-arithmetic proofs. Proofs that used callee-body locality are not here; the whole-parent
composition is open and is to be rebuilt through parsed pre/postconditions.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareModularArithmeticFrame

open FormalRV.Framework FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame
open HoareReadoutContracts


end FormalRV.Audit.Gidney2025.HoareModularArithmeticFrame
