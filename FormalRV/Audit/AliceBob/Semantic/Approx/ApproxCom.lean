import FormalRV.Audit.AliceBob.Semantic.Primes.LoopCom
import FormalRV.Audit.Gidney2025.Semantic.Composition.ApproxModexp.ApproxRow

/-!
# The lowered body of `abApproxModexp`

`abApproxModexp` runs the mask on the accumulator (`scatterBand`), the prime loop `abPrimes` and
the tail `tailAfterPrimes`. This module names the command they lower to, in the parsed order:
`abACmd TB u aenv tb`. It is Gidney2025's `aCmd` with the loop `abLoopC` in place of `loopC`; the
mask and the tail are that program's commands.
-/

set_option autoImplicit false

namespace FormalRV.Audit.AliceBob.Semantic.Approx

open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.ApproxFramed (tv)
open ScatterBandFramed (wire)
open FormalRV.QParam.Ex1W (hBandComW)
open FormalRV.Audit.AliceBob.Semantic.Primes (abLoopC)
open HoareDlogTables (Tables)
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang (ArrEnv)

/-- the body's lowering, in the parsed order: the mask, the prime loop, the tail -/
noncomputable def abACmd (TB : Tables) (u : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat) :
    BaseCom (u "dim") :=
  .useq (hBandComW (u "dim") (wire (u "accBase")) (u "maskBits"))
    (.useq (abLoopC TB u aenv tb (u "P"))
      (HoareTailRow.command (tv u) aenv tb : BaseCom (u "dim")))

end FormalRV.Audit.AliceBob.Semantic.Approx
