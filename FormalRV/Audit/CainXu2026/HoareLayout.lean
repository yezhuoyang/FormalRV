import FormalRV.QParamSpec.QParamFromProg
import FormalRV.QParamSpec.FromProg
import FormalRV.QParamSpec.QParamMeaning
import FormalRV.Verifier.ProofGate

/-!
# Source layout obligations needed by the program's Hoare chain

The program's `q:` width locates its classical records. It must leave room for those records
inside the ambient density dimension. The IQFT workspace precedes the exponent band in the
actual caller layout; its precondition must use that same order.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace FormalRV.Audit.CainXu2026.HoareLayout

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning

prog_env checkedGadgets from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog"
qparmspec_def topSpec from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "cainxu2026"
qparmspec_def iqftSpec from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "cxIQFT"

/-- Record slot zero starts just after the actual quantum allocation. -/
theorem program_quantum_width :
    topSpec.qWidth = some ((SExpr.var "ctrlWire").add (.lit 1)) := rfl

/-- The parsed program precondition reserves its entire record region. -/
theorem program_record_bound (de : DefEnv) (fuel : Nat) (c : Ctx)
    (hreq : SProp'.holds de fuel c topSpec.requires) :
    SProp'.holds de fuel c
      (.cmp .le (((SExpr.var "ctrlWire").add (.lit 1)).add (.var "recSlots"))
        (.var "dim")) := by
  unfold topSpec at hreq
  simp only [SProp'.holds] at hreq ⊢
  tauto

/-- The IQFT precondition follows the caller's workspace-before-exponent order. -/
theorem iqft_workspace_before_exponent (de : DefEnv) (fuel : Nat) (c : Ctx)
    (hreq : SProp'.holds de fuel c iqftSpec.requires) :
    SProp'.holds de fuel c
      (.cmp .le ((SExpr.var "addrZone").add
        ((SExpr.var "numWinMul").mul (.app "zoneStride" [.var "wExp", .var "wMul"])))
        (.var "expWire")) := by
  unfold iqftSpec at hreq
  simp only [SProp'.holds] at hreq ⊢
  tauto

/-- The final exponent wire remains within the ambient density dimension. -/
theorem iqft_exponent_bound (de : DefEnv) (fuel : Nat) (c : Ctx)
    (hreq : SProp'.holds de fuel c iqftSpec.requires) :
    SProp'.holds de fuel c
      (.cmp .le ((SExpr.var "expWire").add
        ((SExpr.var "numMults").mul (.var "wExp"))) (.var "dim")) := by
  unfold iqftSpec at hreq
  simp only [SProp'.holds] at hreq ⊢
  tauto

#verify_clean FormalRV.Audit.CainXu2026.HoareLayout.program_record_bound
#verify_clean FormalRV.Audit.CainXu2026.HoareLayout.iqft_workspace_before_exponent
#verify_clean FormalRV.Audit.CainXu2026.HoareLayout.iqft_exponent_bound

end FormalRV.Audit.CainXu2026.HoareLayout
