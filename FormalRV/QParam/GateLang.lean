import FormalRV.QParam.GateLang.ExprsAndWireMaps
import FormalRV.QParam.GateLang.CircAndGadgets
import FormalRV.QParam.GateLang.GuardsAndSemantics
import FormalRV.QParam.GateLang.CostAndInstantiation

/-!
# The parametric circuit language `Circ`

This module defines the general parametric circuit language in namespace
`FormalRV.Shor.Program.GateLang`, in which Shor's algorithm and its gadgets are written as programs.
`ExprsAndWireMaps` defines the parameter expressions `GExpr`, predicates `GPred` and wire maps
`MapExpr`. `CircAndGadgets` defines the circuit syntax `Circ`, its basis-state semantics
`Circ.applyNat` and named gadget definitions with reversal as a gadget name. `GuardsAndSemantics`
gives the decidable guards, the bit-value semantics and the lowering to `Gate`.
`CostAndInstantiation` gives the resource cost walk and `Circ.instantiate`.
-/
