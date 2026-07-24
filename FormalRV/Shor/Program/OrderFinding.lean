/-
  FormalRV.Shor.Program.OrderFinding — the frozen vanilla Shor order-finding PROGRAM.

  FROZEN boundary (ARCHITECTURE.md §3): the exact audited algorithm-as-data. Every theorem about
  "vanilla Shor order finding" refers to THIS closed, PARAMETRIC term (`m` is symbolic — the
  register size is a syntactic parameter, not a fixed number). Imports only the syntax.

  Pretty-printed (via `ShorProg.pretty`):

      H⊗ᵐ
      for i in 0 ..< m do
        ctrl-U^(2^i)
      QFT⁻¹
      measure
-/
import FormalRV.ShorLanguage.Syntax

namespace FormalRV.Shor.Program

open FormalRV.ShorLanguage

/-- The vanilla Shor order-finding program: prepare the phase register, then for each phase
    qubit `i` apply `controlled-U^(2^i)`, inverse-QFT, measure. A CLOSED, PARAMETRIC term:
    the register size `m` and loop variable `i` are symbolic. FROZEN. -/
def orderFindingProgram : ShorProg :=
  .prepare ⨾ .forRange "i" (.lit 0) (.var "m") (.cmul (.var "i")) ⨾ .iqft ⨾ .measure

/-- **Structural shape** (proven piece 1): the program is exactly prepare, the `i`-loop of
    `controlled-U^(2^i)` over `0 ..< m`, inverse-QFT, measure — checkable by `rfl`. The
    `controlled-U` call is inside the `forRange "i" 0 m` loop, indexed by `i` — this is what makes
    it *order finding*. -/
theorem orderFindingProgram_shape :
    orderFindingProgram
      = (.prepare ⨾ .forRange "i" (.lit 0) (.var "m") (.cmul (.var "i")) ⨾ .iqft ⨾ .measure) := rfl

end FormalRV.Shor.Program
