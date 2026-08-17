/-
  FormalRV.Shor.Program.ShorFull — THE parametric Shor program, written with GADGET CALLS.

  `shorProgram : Circ` is vanilla Shor order-finding DEFINED in the circuit language, parametric in
  `m`, `bits`, `N`, `a`, `ainv`. It reads at gadget level (`modMulMCP(off=m, bits=bits, …)`), and
  every gadget it calls is defined once in `Gadgets.shorGadgets`; `Circ.expand` inlines the calls
  down to X/CX/CCX, so the readable program and the elementary circuit are ONE object.

  Structure, matching the repo's definition (QuantumPrimitives.lean:157):

      QPE_var     m anc f = npar_H m ; controlled_powers (map_qubits (·+m) ∘ f) m ; QFTinv m
      QPE_var_lsb m anc f = QPE_var m anc (fun j => f (revIndex m j))     revIndex m j = m-1-j
      f i                 = modmult_MCP_gate bits N (a^(2^i) mod N) (ainv^(2^i) mod N)

  `npar_H`, `QFTinv`, `measure_phase` are NAMED PRIMITIVES: they are not reversible-basis-state
  gadgets, so their meaning belongs to the matrix/Born denotation layer, not to `applyNat`/`toGate`.
  That layer is `FormalRV.Shor.Program.DenoteU`, which maps them to the repo's OWN definitions —
  `Framework.BaseUCom.npar_H`, `Framework.BaseUCom.QFTinv` (which IS gate-decomposed: bit-reversal
  SWAP cascade + controlled-Rz ladders + H, `QPE/QPE.lean:84`), and the Born-rule sum — and PROVES
  their composition is `SQIRPort.QPE_var_lsb`. Every ARITHMETIC part is fully expandable here.
-/
import FormalRV.Shor.Program.Gadgets

namespace FormalRV.Shor.Program

open FormalRV.Shor.Program.GateLang FormalRV.Shor.Program.Gadgets
open GExpr Circ

/-- The exponent at phase qubit `j` under the LSB-first convention: `revIndex m j = m-1-j`. -/
def revIdx : GExpr := sub (sub (var "m") (lit 1)) (var "j")

/-- **THE parametric Shor order-finding program.** FROZEN spec. -/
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
