import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3ParentSyntax

/-!
# Argument environment of the third loop's outer iteration

This module defines `outerEnv`, the outer iteration's argument environment (the parent environment extended
with `j`), independent of a step implementation.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareLoop3InnerInvariant

open FormalRV.Shor.Program.GateLang
open HoareLoop3StepUse (parentEnv)

def outerEnv (v : String → Nat) (j : Nat) : VarEnv := ("j", j) :: parentEnv v

end FormalRV.Audit.Gidney2025.HoareLoop3InnerInvariant
