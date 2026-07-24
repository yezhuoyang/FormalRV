/-
  FormalRV.Shor.Program.AuditManifest — the frozen-program build-time digest + canary.

  Anti-cheat (B1.3): these `#guard`s fail the build if the frozen `orderFindingProgram` is
  edited. Because the program is a CLOSED PARAMETRIC term (loop + symbolic `m`), the digest
  freezes the *generator itself* (B1.2), not one unrolled instance. A *semantic* digest over
  `denote`/`ShorPre`/`ShorPost` is the next extension once those are defined.
-/
import FormalRV.Shor.Program.OrderFinding

namespace FormalRV.Shor.Program.Manifest

open FormalRV.ShorLanguage FormalRV.Shor.Program

-- **Structural digest of the PARAMETRIC generator.** Any op added/removed/reordered, or any
-- change to the loop variable / bound / body, breaks this at build time.
#guard orderFindingProgram
  = (.prepare ⨾ .forRange "i" (.var "m") (.cmul (.var "i")) ⨾ .iqft ⨾ .measure)

-- The human-auditable rendering (generated from the AST) — the PARAMETRIC program, `m` symbolic.
#eval IO.println ("\n── orderFindingProgram : ShorProg   (parametric in m) ──\n"
    ++ ShorProg.pretty orderFindingProgram)

-- The native Lean AST term (the frozen data object itself).
#eval IO.println ("\n── native Lean AST term ──\n" ++ reprStr orderFindingProgram)

end FormalRV.Shor.Program.Manifest
