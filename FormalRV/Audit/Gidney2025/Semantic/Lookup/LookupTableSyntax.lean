import FormalRV.QParam.Elab

/-!
# Circuit syntax of the ANF lookup table

This module defines the ANF table's three circuit syntax constructors, shared by costs and
semantics: the parsed inner cell `tblCellCirc`, the inner loop `tblInnerCirc` and the whole loop
`tblLoopCirc`. `Tanf` is an array name, not a variable, so substitution never touches it.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.TableLoop

open FormalRV.Shor.Program.GateLang

/-- the parsed inner cell, verbatim.  `Tanf` is an array name, not a variable: `substE` never
touches it, so it stays literal even after the call is inlined. -/
def tblCellCirc (pbE poE psE toE : GExpr) : Circ :=
  Circ.ite
    (GPred.testBit (GExpr.idx "Tanf" (toE.add (GExpr.var "S"))) (GExpr.var "jOut"))
    (Circ.CX (pbE.add (GExpr.var "S")) (poE.add (psE.mul (GExpr.var "jOut"))))
    Circ.skip

def tblInnerCirc (WE pbE poE psE toE : GExpr) : Circ :=
  Circ.forRange "jOut" (GExpr.lit 0) WE (tblCellCirc pbE poE psE toE)

def tblLoopCirc (aE WE pbE poE psE toE : GExpr) : Circ :=
  Circ.forRange "S" (GExpr.lit 0) ((GExpr.lit 2).pow aE) (tblInnerCirc WE pbE poE psE toE)

end FormalRV.Audit.Gidney2025.TableLoop
