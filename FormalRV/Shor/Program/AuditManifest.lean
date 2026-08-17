/-
  FormalRV.Shor.Program.AuditManifest — the frozen-program build-time digest.

  Anti-cheat (B1.3): these `#guard`s fail the build if the frozen parametric Shor program or the
  gadget it calls is edited. Because the program is a CLOSED PARAMETRIC term (loops + symbolic
  parameters), the digest freezes the *generator itself* (B1.2), not one unrolled instance.
-/
import FormalRV.Shor.Program.ShorFull

namespace FormalRV.Shor.Program.Manifest

open FormalRV.Shor.Program.GateLang FormalRV.Shor.Program FormalRV.Shor.Program.Gadgets
open GExpr Circ

-- **Structural digest of the PARAMETRIC program** (freezes the generator, not an instance).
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

-- Every gadget the program calls must be DEFINED in the library (no dangling calls after expansion).
#guard (Circ.expand shorGadgets 16 shorProgram).noCall

end FormalRV.Shor.Program.Manifest
