import FormalRV.Shor.Program.Gadgets

/-!
# The parametric Shor order-finding program in the circuit language

This module defines `shorProgram : Circ`, vanilla Shor order finding written with gadget calls and
parametric in `m`, `bits`, `N`, `a` and `ainv`: `npar_H`, then for each phase qubit `j` a controlled
`modMulMCP` at the LSB-first exponent `revIdx = m - 1 - j`, then `QFTinv`, matching `QPE_var_lsb`.
`shorProgram_shape` records this structure, and `shorProgramExpanded` is its inlining by
`Circ.expand shorGadgets 16` down to `X`, `CX` and `CCX`. `npar_H`, `QFTinv` and `measure_phase` are
named primitives whose meaning is given by the matrix and Born layer `DenoteU`, which maps them to
the repository's own definitions and proves the composition equals `SQIRPort.QPE_var_lsb`.
-/

namespace FormalRV.Shor.Program

open FormalRV.Shor.Program.GateLang FormalRV.Shor.Program.Gadgets
open GExpr Circ

/-- The exponent at phase qubit `j` under the LSB-first convention: `revIndex m j = m-1-j`. -/
def revIdx : GExpr := sub (sub (var "m") (lit 1)) (var "j")

/-- **The parametric Shor order-finding program.** Frozen spec. -/
def shorProgram : Circ :=
  prim "npar_H" [var "m"]
    ⨾ forRange "j" (lit 0) (var "m")
        (ctrl (var "j")
          (Circ.embed (var "m")
            (call "modMulMCP"
              [ var "bits", var "N"
              , mod (pow (var "a")    (pow (lit 2) revIdx)) (var "N")
              , mod (pow (var "ainv") (pow (lit 2) revIdx)) (var "N") ] MapExpr.idM)))
    ⨾ prim "QFTinv" [var "m"]
    ⨾ prim "measure_phase" [var "m"]

/-- **Structural shape** of the frozen program (checkable by `rfl`). -/
theorem shorProgram_shape :
    shorProgram
      = (prim "npar_H" [var "m"]
          ⨾ forRange "j" (lit 0) (var "m")
              (ctrl (var "j")
                (Circ.embed (var "m")
                  (call "modMulMCP"
                    [ var "bits", var "N"
                    , mod (pow (var "a")    (pow (lit 2) revIdx)) (var "N")
                    , mod (pow (var "ainv") (pow (lit 2) revIdx)) (var "N") ] MapExpr.idM)))
          ⨾ prim "QFTinv" [var "m"]
          ⨾ prim "measure_phase" [var "m"]) := rfl

/-- The program with every gadget call inlined to elementary gates (depth 16 covers the library). -/
def shorProgramExpanded : Circ := Circ.expand shorGadgets 16 shorProgram

end FormalRV.Shor.Program

open FormalRV.Shor.Program.GateLang in
#eval IO.println ("\n════ shorProgram : Circ  (gadget level; parametric in m, bits, N, a, ainv) ════\n"
  ++ Circ.prettyG FormalRV.Shor.Program.Gadgets.shorGadgets FormalRV.Shor.Program.shorProgram)

open FormalRV.Shor.Program.GateLang in
#eval IO.println ("\n════ EXPANDED to elementary gates (first 22 lines) ════\n"
  ++ String.intercalate "\n"
      ((Circ.render "" FormalRV.Shor.Program.shorProgramExpanded).take 22))

open FormalRV.Shor.Program.GateLang in
#eval IO.println ("\n════ GADGET LIBRARY (every gadget defined exactly once) ════\n"
  ++ GadgetEnv.pretty FormalRV.Shor.Program.Gadgets.shorGadgets)
