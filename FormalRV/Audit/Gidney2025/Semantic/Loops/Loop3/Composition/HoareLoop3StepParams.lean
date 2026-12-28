import Init

/-!
# Formal parameters of the third-loop step

This module defines `params`, the formal parameter names of the third-loop step, shared by its
call-site proofs.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareLoop3StepCall

def params : List String := ["w3", "ell", "modulus", "dlogBase", "resBase", "addrBase",
  "ppBase", "helpBase", "j", "k", "tOff", "rslot", "cb"]

end FormalRV.Audit.Gidney2025.HoareLoop3StepCall
