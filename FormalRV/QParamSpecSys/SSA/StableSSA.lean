import FormalRV.QParamSpecSys.SSA.WholeTraceSSA
import FormalRV.QParamSpecSys.Core.StableSort

/-! Check the complete SSA identity history using the existing kernel-reducible stable
sort. Caching identity codes avoids repeatedly traversing large source operations. The exact
history equation is mandatory; this does not assume compiler SSA preservation. -/
namespace FormalRV.QParamSpecSys.StableSSA
open FormalRV.System.SysProg WholeTraceSSA
set_option autoImplicit false

theorem ofCodes {env : String → Nat} {ops : List SysOp} (codes : List Nat)
    (exactCodes : (identities env ops).map Identity.code = codes)
    (accepted : ascending (StableSort.sort (· ≤ ·) codes) = true) :
    WholeTraceSSA.check env ops = true := by
  unfold WholeTraceSSA.check
  rw [exactCodes, ← StableSort.sort_eq]
  exact accepted

theorem repeated_identity_rejected :
    ascending (StableSort.sort (· ≤ ·) [7, 2, 7]) = false := by decide +kernel

theorem distinct_namespaces_accepted :
    ascending (StableSort.sort (· ≤ ·) [5, 1, 2, 4]) = true := by decide +kernel

#verify_clean ofCodes
#verify_clean repeated_identity_rejected
#verify_clean distinct_namespaces_accepted
end FormalRV.QParamSpecSys.StableSSA
