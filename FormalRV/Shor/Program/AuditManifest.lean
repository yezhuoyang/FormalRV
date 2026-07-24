/-
  FormalRV.Shor.Program.AuditManifest — the frozen-program build-time digest + canaries.

  Anti-cheat (B1.3): these `#guard`s fail the build if the frozen `orderFindingProgram` is
  edited. Structural digest pins the exact op list; the shape canary pins that the program
  genuinely calls `controlled-U^(2^i)` for each `i < m` (so "correctness" cannot come from a
  degenerate op list). A *semantic* digest over `denote`/`ShorPre`/`ShorPost` is the next
  extension once those are defined (they are not, for this vanilla pass).
-/
import FormalRV.Shor.Program.OrderFinding

namespace FormalRV.Shor.Program.Manifest

open FormalRV.ShorLanguage FormalRV.ShorLanguage.ShorOp FormalRV.Shor.Program

-- **Structural digest.** The exact audited order-finding AST at `m = 4`; any op
-- added/removed/reordered breaks this at build time.
#guard orderFindingProgram 4 =
  [preparePhase, controlledModMul 0, controlledModMul 1, controlledModMul 2,
   controlledModMul 3, inverseQFT, measurePhase]

-- **Shape canary.** The program genuinely calls `controlled-U^(2^i)` for each `i < m`.
#guard modMulPowers (orderFindingProgram 7) = List.range 7

-- The human-auditable rendering (generated from the AST, never maintained by hand).
#eval IO.println ("\n── orderFindingProgram (m = 4), the audited vanilla Shor AST ──\n"
    ++ ShorProg.pretty (orderFindingProgram 4))

end FormalRV.Shor.Program.Manifest
