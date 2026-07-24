/-
  FormalRV.Shor.Program.AuditManifest — the frozen-program build-time digest + rendered views.

  Anti-cheat (B1.3): the `#guard` fails the build if the frozen `orderFindingProgram` generator
  is edited. The `#eval`s render three auditable, PARAMETRIC views: the high-level algorithm
  skeleton, and the gate-level decompositions of its two primitives (inverse QFT, controlled-U).
-/
import FormalRV.Shor.Program.OrderFinding
import FormalRV.Shor.Program.QFT
import FormalRV.Shor.Program.ModMul

namespace FormalRV.Shor.Program.Manifest

open FormalRV.ShorLanguage FormalRV.Shor.Program

-- **Structural digest of the PARAMETRIC generator** (freezes the generator, not an instance).
#guard orderFindingProgram
  = (.prepare ⨾ .forRange "i" (.lit 0) (.var "m") (.cmul (.var "i")) ⨾ .iqft ⨾ .measure)

-- View 1 — the high-level algorithm skeleton (parametric in m).
#eval IO.println ("\n── orderFindingProgram : ShorProg   (skeleton, parametric in m) ──\n"
    ++ ShorProg.pretty orderFindingProgram)

-- View 2 — the detailed inverse QFT (what `iqft` decomposes to), parametric in m.
#eval IO.println ("\n── iqft  ⇒  QFT⁻¹ on m qubits (detailed) ──\n"
    ++ ShorProg.pretty (iqftProgram (.var "m")))

-- View 3 — the detailed controlled-U^(2^i) (what `cmul i` decomposes to), parametric in n, i.
#eval IO.println ("\n── cmul i  ⇒  controlled-U^(2^i) = ×(a^(2^i) mod N) on n data qubits (detailed) ──\n"
    ++ ShorProg.pretty (ctrlModMulProgram (.var "n") (.var "i")))

end FormalRV.Shor.Program.Manifest
