import Mathlib.Tactic.Eval
import FormalRV.Audit.Textbook.Semantic.Compilation.ArtifactIsTheCompilation

/-!
# The control-eliminated unit, spelled

`elaborated` (`Examples/Shor/ArtifactIsTheCompilation.lean`) is the unit control elimination makes
of `Shor.prog`: a computed term.  The admission proofs read gadget bodies, so this module spells
the unit as literals, `vaLib` (the 25 source gadgets, then the 21 controlled twins) and `vaMain`,
and pins both to the computed unit by the kernel (`lib_eq`, `main_eq`).  The literals are produced
by evaluating `elaborated` when this file is elaborated; what is trusted is the kernel's check of
the two equations, not the evaluation.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.Vanilla.Compilation.Admission

open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Shor.Compilation (elaborated)

open Lean in
/-- A gadget definition reflected with its `doc` (the shared instance reflects it as `""`; a
controlled twin carries one). -/
local instance (priority := high) : ToExpr GadgetDef where
  toExpr d := mkApp4 (mkConst ``GadgetDef.mk) (toExpr d.name) (toExpr d.params) (toExpr d.body)
    (toExpr d.doc)
  toTypeExpr := mkConst ``GadgetDef

/-- The control-eliminated library, as a literal. -/
def vaLib : List GadgetDef := eval% elaborated.1

/-- The control-eliminated program body, as a literal. -/
def vaMain : Circ := eval% elaborated.2

/-- ★★ The literal library is the library control elimination produces. -/
theorem lib_eq : elaborated.1 = vaLib := by qppm_kernel_rfl

/-- ★★ The literal body is the body control elimination produces. -/
theorem main_eq : elaborated.2 = vaMain := by qppm_kernel_rfl

/-- Anti-vacuity: 46 gadgets. -/
theorem lib_length : vaLib.length = 46 := by decide

#verify_clean lib_eq
#verify_clean main_eq

end FormalRV.Audit.Vanilla.Compilation.Admission
