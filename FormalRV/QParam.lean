-- The canonical elaboration `Circ → Circ` (`instantiate`, aliased `elabAt`).  Not a semantics:
-- that is exactly why elaboration lives here rather than in a rail.
import FormalRV.QParam.Elab
-- The canonical `Circ → Option (BaseUCom …)` extractor: elab ⨟ toBaseCom ⨟ comUnitary, with
-- `circUnitary?_sound`.  Retires `ProgramAdapters.DenoteU`.
import FormalRV.QParam.Unitary
-- `Circ.embed o b` lowers exactly as `Circ.place (MapExpr.shift o) b`: in cost without conditions,
-- and in `toBaseCom` under three stated side conditions.
import FormalRV.QParam.EmbedIsAMap

-- The worked exercises (16)
import FormalRV.QParam.Ex1ParallelH
import FormalRV.QParam.ExAReversible
import FormalRV.QParam.ExBHPhase
import FormalRV.QParam.ExELoops
import FormalRV.QParam.ExGNestedShape
import FormalRV.QParam.ExHQFT
import FormalRV.QParam.ExJKModExp
-- The depth merge: `ExA.circDepth?`, `ExB.gateDepth` and `ExH.circDepth` are one function,
-- proved equal to `Layering.circDepth?`.  Must be in the build, or the merge is a claim.
import FormalRV.QParam.DepthOne

/-!
# Aggregator of the canonical circuit-language suite

This module imports the circuit-language suite under `FormalRV/QParam/` so that it is in the build
closure of `FormalRV.lean`: the elaborator `Elab`, the unitary extractor `Unitary`, `EmbedIsAMap`,
`DepthOne` and the worked exercises (`Ex1ParallelH`, `ExAReversible`, `ExBHPhase`, `ExELoops`,
`ExGNestedShape`, `ExHQFT`, `ExJKModExp`). The canonical path they cover is described in
`FormalRV/QParam/CANONICAL.md`.
-/
