/-
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies
  ══════════════════════════════════════════════════════════════════════════════
  SYNTAX tier.  SHARED SUPPORT: the two exponent-read ASTs, and the `rfl` anchors binding each to
  the gadget library.  **Discharges no obligation.**

  Same role as the sibling `ExpArm/Bodies.lean` does for the recycled program: the certificate
  column (`QFTSwap.lean`), the wire column (`Resource.lean`) and the gate-cost column (`Cost.lean`)
  each need to name the same two terms, and none of them should have to import another's proofs to
  do it.  Extracting the bodies here is what keeps `Cost.lean` at SYNTAX tier — a cost is a property
  of the EMITTED TERM and must not depend on any certificate (`scripts/check_layering.py` R10).

  ⚠ The anchors are the load-bearing part.  Without them every downstream theorem would be about a
  local transcription, and a transcription that silently drifts from the library is worse than no
  certificate at all.
-/
import FormalRV.Shor.Program.GE2021IdealQFT
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GE2021Paper (ge2021Gadgets)
open FormalRV.Shor.Program.GE2021IdealQFT (ge2021IdealQFTGadgets)
open GExpr Circ

set_option autoImplicit false

/-! ## §1. The two exponent-read ASTs -/

/-- The IDEAL (coherent) ladder for one exponent group: a `cphase` fold controlled by LIVE exponent
qubits, then the closing Hadamard.  No measurement. -/
def idealReadBody : Circ :=
  forRange "i" (lit 0) (var "wExp")
    ( forRange "t" (mul (div (mul (var "m") (var "wExp")) (var "nA")) (var "nA"))
          (add (mul (var "m") (var "wExp")) (var "i"))
        (Circ.cphase (add (var "expWire") (var "t"))
                     (add (var "expWire") (add (mul (var "m") (var "wExp")) (var "i")))
                     (sub (add (mul (var "m") (var "wExp")) (var "i")) (var "t")))
      ⨾ Circ.H (add (var "expWire") (add (mul (var "m") (var "wExp")) (var "i"))) )

/-- The SHIPPED semi-classical ladder for one exponent group (`GE2021Paper.lean:497-505`): a
`cphaseC` fold controlled by RECORDED measurement outcomes, the closing Hadamard, then
measure-record-reset — which is what frees the qubit for the next group. -/
def shippedReadBody : Circ :=
  forRange "i" (lit 0) (var "wExp")
    ( forRange "t" (mul (div (mul (var "m") (var "wExp")) (var "nA")) (var "nA"))
          (add (mul (var "m") (var "wExp")) (var "i"))
        (Circ.cphaseC (add (var "recBase") (var "t"))
                      (add (var "expWire") (var "i"))
                      (sub (add (mul (var "m") (var "wExp")) (var "i")) (var "t")))
      ⨾ Circ.H (add (var "expWire") (var "i"))
      ⨾ Circ.mzRecord (add (var "expWire") (var "i"))
                      (add (add (var "recBase") (mul (var "m") (var "wExp"))) (var "i")) )

/-! ## §2. Anchors — the terms above ARE the library's -/

theorem idealReadBody_is_library :
    ((ge2021IdealQFTGadgets.find "gIdealIQFTRead").map (·.body)) = some idealReadBody := rfl

theorem shippedReadBody_is_library :
    ((ge2021Gadgets.find "gExpWindowRead").map (·.body)) = some shippedReadBody := rfl

theorem idealIQFT_is_library :
    ((ge2021IdealQFTGadgets.find "gIdealIQFT").map (·.body))
      = some (forRange "m" (lit 0) (var "numMults")
                (Circ.call "gIdealIQFTRead"
                  [var "wExp", var "expWire", var "m", var "nA"] MapExpr.idM)) := rfl

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies.idealReadBody_is_library
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies.shippedReadBody_is_library
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies.idealIQFT_is_library

end FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies
