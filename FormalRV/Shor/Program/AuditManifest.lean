import FormalRV.Shor.Program.ShorFull

/-!
# Build-time digest of the frozen parametric Shor program

This module holds `#guard`s that fail the build if the frozen parametric Shor program `shorProgram`
or the gadget library it calls (`shorGadgets`) is edited, and that its expansion
`Circ.expand shorGadgets 16 shorProgram` leaves no `call`. Because the program is a closed
parametric term (loops over symbolic parameters), the digest freezes the generator itself rather
than one unrolled instance.
-/

namespace FormalRV.Shor.Program.Manifest

open FormalRV.QParam.GateLang FormalRV.Shor.Program FormalRV.Shor.Program.Gadgets
open FormalRV.QParam.GateLang.GExpr FormalRV.QParam.GateLang.Circ

-- **Structural digest of the parametric program** (freezes the generator, not an instance).
#guard shorProgram
  = (prim "npar_H" [var "m"]
      ⨾ forRange "j" (lit 0) (var "m")
          (ctrl (var "j")
            (Circ.embed (var "m")
              (call "modMulMCP"
                [ var "bits", var "N"
                , mod (pow (var "a")    (pow (lit 2) revIdx)) (var "N")
                , mod (pow (var "ainv") (pow (lit 2) revIdx)) (var "N") ] MapExpr.idM)))
      ⨾ prim "QFTinv" [var "m"]
      ⨾ prim "measure_phase" [var "m"])

-- **Gadget-library digest**: the set of gadget names the program may call is fixed.
#guard shorGadgets.map (·.name)
  = ["MAJ","UMA","MAJinv","majChain","majChainInv","umaChainRev","adder",
     "prepConst","prepMasked","addConst","condAdd","condSub",
     "compareConst","ctrlCompare","cAddModN",
     "qubitSwap","swapAccMult","revRegSwap","encodeAdapter",
     "modMulConst","modMulInPlace","modMulMCP"]

-- Every gadget the program calls must be defined in the library (no dangling calls after
-- expansion).
#guard (Circ.expand shorGadgets 16 shorProgram).noCall

end FormalRV.Shor.Program.Manifest
