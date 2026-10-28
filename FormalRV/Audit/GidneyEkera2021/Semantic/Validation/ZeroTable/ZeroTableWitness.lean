import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Bindings

/-!
# Zero-table regression: the witness environment

This module defines the zero-table input environment of GE2021: `dim = 279`, the scalar parameters
`params` (`bits = 4`, `N = 15`), the all-zero tables `arrays` and the shared `context` built from
`geTopReq`. The modulus is `15 = 3 * 5`, and both factor roots are nontrivial. The source's requirements
reject this environment; its actual execution is a regression for the original missing requirements, and
`ZeroTableLoop`, `ZeroTableOutcome` and `ZeroTablePreparation` build on it.
-/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.GidneyEkera2021.ZeroTableWitness

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.GidneyEkera2021.ResourceProof

def dim : Nat := 279

/-- One shared environment for the parsed program and its specification. -/
def params : VarEnv :=
  [("dim", dim), ("bits", 4), ("cm", 4), ("N", 15), ("Ninv", 15),
    ("pBase", 0), ("wBase", 9), ("accBase", 50), ("addBase", 54),
    ("wExp", 1), ("wMul", 1), ("W", 1), ("w", 2), ("gSep", 4), ("pieceLen", 4),
    ("addrZone", 18), ("expWire", 59), ("recBase", 65), ("numMults", 6),
    ("numWin", 1), ("numWinMul", 4), ("tSize", 4), ("ctrl", 71), ("cb", 0),
    ("nA", 5), ("ehM", 4), ("ehL", 1), ("ehD", 8), ("recSlots", 207)]

def arrays : ArrEnv := [("T", fun _ => 0), ("Tbar", fun _ => 0)]

/-- The source declaration supplies the physical record origin. -/
noncomputable def context : Ctx :=
  { ctxOf geTopReq dim params with
    arrs := arrays.map (fun p => (p.1, fun i => ((p.2 i : Nat) : ℂ))) }


end FormalRV.Audit.GidneyEkera2021.ZeroTableWitness
