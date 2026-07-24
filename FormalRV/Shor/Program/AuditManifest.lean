/-
  FormalRV.Shor.Program.AuditManifest — the frozen-program build-time digest + rendered view.

  Anti-cheat (B1.3): the `#guard` fails the build if the frozen `orderFindingProgram` generator is
  edited. The rendered skeleton matches the repo's actual definition (see `ConcreteCircuit.lean`):
      QPE_var = npar_H m ; controlled_powers(f) m ; QFTinv m   (QFTinv is a PRIMITIVE unitary),
  with the oracle `f = modmult_MCP_gate` decomposed to X/CX/CCX (rendered in `ConcreteCircuit.lean`).
-/
import FormalRV.Shor.Program.OrderFinding

namespace FormalRV.Shor.Program.Manifest

open FormalRV.ShorLanguage FormalRV.Shor.Program

-- **Structural digest of the PARAMETRIC generator** (freezes the generator, not an instance).
#guard orderFindingProgram
  = (.prepare ⨾ .forRange "i" (.lit 0) (.var "m") (.cmul (.var "i")) ⨾ .iqft ⨾ .measure)

-- The high-level algorithm skeleton (parametric in m). Correspondence to the repo:
--   H⊗ᵐ            = npar_H m                         (prepare the phase register)
--   cmul i (loop)  = controlled_powers(f) m           (f = modmult_MCP_gate; LSB revIndex m j = m-1-j)
--   QFT⁻¹          = QFTinv m                          (PRIMITIVE inverse-QFT unitary — not gate-decomposed)
--   measure        = the measurement in probability_of_success
-- The full X/CX/CCX detail of the oracle `cmul` (= modmult_MCP_gate) is in ConcreteCircuit.lean.
#eval IO.println ("\n── orderFindingProgram : ShorProg   (skeleton, parametric in m) ──\n"
    ++ ShorProg.pretty orderFindingProgram)

end FormalRV.Shor.Program.Manifest
