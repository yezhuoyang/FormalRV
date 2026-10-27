import FormalRV.Arithmetic.ModMult
import FormalRV.Shor.VerifiedShor.RelaxedSetting

namespace FormalRV.Shor.VerifiedShor
open FormalRV.SQIRPort
open FormalRV.Arithmetic
open FormalRV.Framework (Gate)
open FormalRV.Arithmetic
open FormalRV.Framework (Gate update)
open FormalRV.Arithmetic
open FormalRV.Framework (Gate)
open FormalRV.Arithmetic
open FormalRV.Framework (Gate)
open FormalRV.SQIRPort
open FormalRV.Arithmetic
open FormalRV.Framework (Gate)
open FormalRV.SQIRPort
open FormalRV.Arithmetic
open FormalRV.Framework (Gate)
open FormalRV.Arithmetic
open FormalRV.Framework (Gate update)


/-! ## Public predicates -/

/-- **Shor setting** for verified Shor (relaxed — no upper register
bound on `n`).  Mathematical content matches `BasicSettingRelaxed`
but the name is the public stable alias. -/
abbrev ShorSetting := FormalRV.Arithmetic.BasicSettingRelaxed

/-- **Verified-circuit sizing**: data register has at least 1 bit, holds
`N`, and is wide enough for `2*N`.  Public stable alias for
`VerifiedCircuitSizing`. -/
abbrev CircuitSizing := FormalRV.Arithmetic.VerifiedCircuitSizing

end FormalRV.Shor.VerifiedShor
