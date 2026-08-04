/-
  FormalRV.Shor.ProgramAdapters.ConcreteCircuit — the FAITHFUL full-detail view: the repo's ACTUAL
  vanilla-Shor circuit, rendered by the repo's OWN emitter (nothing re-invented here).

  How the repo actually defines vanilla Shor
  (QuantumPrimitives.lean:157 docstring; ShorStatesAndHeadlineStatements):

      probability_of_success … f   measures   QPE_var_lsb m (n+anc) f   on the initial state, where
        QPE_var m anc f  =  npar_H m  ;  controlled_powers (map_qubits (·+m) ∘ f) m  ;  QFTinv m
        QPE_var_lsb m anc f  =  QPE_var m anc (fun j => f (revIndex m j))     -- revIndex m j = m-1-j

  So the repo's skeleton is exactly: Hadamards ; controlled powers of the oracle `f` ; inverse QFT.
  Two faithfulness facts that matter:

    • `QFTinv` (the inverse QFT) is a PRIMITIVE unitary here — the repo does NOT gate-decompose it
      for vanilla Shor. (So a textbook "H + controlled-rotations" QFT is NOT what the repo defines.)
    • The ONLY part decomposed to elementary gates is the oracle:
          f = f_modmult_circuit_verified_bits a ainv N bits
            = Gate.toUCom (bits+…) (modmult_MCP_gate bits N (a^(2^i)%N) (ainv^(2^i)%N))
      and `modmult_MCP_gate : Gate` is built from ONLY  X | CX (=CNOT) | CCX (=Toffoli) | seq.

  This module renders THAT object. Standalone demo (off the default build): building this file prints
  the full X/CX/CCX gate list. Full gate detail needs concrete parameters (the count is data-
  dependent: 258 gates at bits=2, 567 at bits=3).
-/
import FormalRV.Codegen.GateQasm
import FormalRV.Arithmetic.ModMult.ModMultDef

namespace FormalRV.Shor.ProgramAdapters.Concrete

-- These modules previously LIVED in `FormalRV.Shor.Program`, so the frozen layer's names
-- (`shorProgram`, `shorGadgets`, `revIdx`, …) resolved by namespace.  They are adapters and
-- now live in `ProgramAdapters`; the frozen names must therefore be opened explicitly.
open FormalRV.Shor.Program
open FormalRV.BQAlgo FormalRV.Codegen

/-- The repo's actual modular multiplier `x ↦ (a·x) mod N` (inverse `ainv`) — the concrete meaning
    of one `cmul` op — as an X/CX/CCX gate term. This IS `modmult_MCP_gate`, re-exposed. -/
abbrev shorModMul (bits N a ainv : Nat) := modmult_MCP_gate bits N a ainv

-- Gate count (data-dependent; this is why "full gate detail" requires concrete parameters):
#eval s!"repo modmult_MCP_gate (bits=2, N=3): {(emitNative (shorModMul 2 3 2 2)).length} X/CX/CCX gates"
#eval s!"repo modmult_MCP_gate (bits=3, N=3): {(emitNative (shorModMul 3 3 2 2)).length} X/CX/CCX gates"

-- THE FULL gate list of the repo's actual modular multiplier (bits=2 instance):
#eval IO.println ("\n── modmult_MCP_gate 2 3 2 2  (the repo's actual oracle U, full X/CX/CCX detail) ──\n"
    ++ String.intercalate "\n" (emitNative (shorModMul 2 3 2 2)))

end FormalRV.Shor.ProgramAdapters.Concrete