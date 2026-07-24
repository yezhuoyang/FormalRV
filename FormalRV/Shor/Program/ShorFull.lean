/-
  FormalRV.Shor.Program.ShorFull — THE fully-constructed parametric Shor program.

  `shorProgram : Circ` is the complete vanilla Shor order-finding algorithm DEFINED in the general
  circuit language, parametric in every input (`m`, `bits`, `N`, `a`, `ainv`) — down to X/CX/CCX
  through the arithmetic gadgets of `Arith.lean`. This is the frozen spec (ARCHITECTURE.md §3): the
  object the correctness proof is to operate on.

  Structure, matching the repo's definition (QuantumPrimitives.lean:157):

      QPE_var     m anc f = npar_H m ; controlled_powers (map_qubits (·+m) ∘ f) m ; QFTinv m
      QPE_var_lsb m anc f = QPE_var m anc (fun j => f (revIndex m j))      revIndex m j = m-1-j
      f i                 = modmult_MCP_gate bits N (a^(2^i) mod N) (ainv^(2^i) mod N)

  so here:
      prim "npar_H" [m]                    the Hadamard layer on the phase register [0,m)
      for j in 0..<m:  ctrl j (shift m (modMult … at exponent m-1-j))   controlled powers (LSB)
      prim "QFTinv" [m]                    the inverse QFT — a NAMED primitive unitary, exactly as
                                           the repo treats it for vanilla Shor (not gate-decomposed)
      prim "measure_phase" [m]             the phase-register measurement of probability_of_success

  `npar_H`, `QFTinv`, `measure_phase` are named primitives whose meaning belongs to the matrix /
  Born-rule denotation layer; every ARITHMETIC part is fully expanded to elementary gates here.
-/
import FormalRV.Shor.Program.Arith

namespace FormalRV.Shor.Program

open FormalRV.Shor.Program.GateLang FormalRV.Shor.Program.Arith
open GExpr Circ

/-- The exponent used at phase qubit `j` under the LSB-first convention: `revIndex m j = m-1-j`. -/
def revIdx : GExpr := sub (sub (var "m") (lit 1)) (var "j")

/-- The oracle at phase qubit `j`: multiply by `a^(2^(m-1-j)) mod N` (inverse `ainv^(2^(m-1-j))`),
    embedded above the phase register (`shift m`) and controlled by phase qubit `j`. -/
def gControlledPower : Circ :=
  ctrl (var "j")
    (Circ.shift (var "m")
      (gModMultMCP (var "bits") (var "N")
        (mod (pow (var "a")    (pow (lit 2) revIdx)) (var "N"))
        (mod (pow (var "ainv") (pow (lit 2) revIdx)) (var "N"))))

/-- **THE parametric Shor order-finding program** — fully constructed, symbolic in
    `m`, `bits`, `N`, `a`, `ainv`. FROZEN spec. -/
def shorProgram : Circ :=
  prim "npar_H" [var "m"]
    ⨾ forRange "j" (lit 0) (var "m") gControlledPower
    ⨾ prim "QFTinv" [var "m"]
    ⨾ prim "measure_phase" [var "m"]

/-- **Structural shape** of the frozen program (checkable by `rfl`). -/
theorem shorProgram_shape :
    shorProgram
      = (prim "npar_H" [var "m"]
          ⨾ forRange "j" (lit 0) (var "m") gControlledPower
          ⨾ prim "QFTinv" [var "m"]
          ⨾ prim "measure_phase" [var "m"]) := rfl

end FormalRV.Shor.Program

-- The fully-constructed PARAMETRIC Shor program, rendered from its own definition:
#eval IO.println ("\n════ shorProgram : Circ  (fully parametric: m, bits, N, a, ainv) ════\n"
    ++ FormalRV.Shor.Program.GateLang.Circ.pretty FormalRV.Shor.Program.shorProgram)
