-- The canonical elaboration `Circ → Circ` (`instantiate`, aliased `elabAt`).  NOT a semantics:
-- that is exactly why elaboration lives here rather than in a rail.
import FormalRV.QParam.Elab
-- The canonical `Circ → Option (BaseUCom …)` extractor: elab ⨟ toBaseCom ⨟ comUnitary, with
-- `circUnitary?_sound`.  Retires `ProgramAdapters.DenoteU`.
import FormalRV.QParam.Unitary
-- MIGRATION THEOREM 1 of 4 for the `Circ.call`-carries-a-`MapExpr` refactor: `Circ.embed o b`
-- lowers exactly as `Circ.place (MapExpr.shift o) b`, in COST (unconditionally) and in
-- `toBaseCom` (under three stated side conditions) — plus the proved refutation on the `runAt`
-- and `denote` rails, which is the reason `embed` cannot simply be deleted everywhere.
import FormalRV.QParam.EmbedIsAMap

-- ── The worked exercises (16) ────────────────────────────────────────────────
import FormalRV.QParam.Ex1_ParallelH
import FormalRV.QParam.ExA_Reversible
import FormalRV.QParam.ExB_HPhase
import FormalRV.QParam.ExE_Loops
import FormalRV.QParam.ExG_NestedShape
import FormalRV.QParam.ExH_QFT
import FormalRV.QParam.ExJK_ModExp
-- The depth merge: `ExA.circDepth?`, `ExB.gateDepth` and `ExH.circDepth` are ONE function,
-- proved equal to `Layering.circDepth?`.  Must be in the build, or the merge is a claim.
import FormalRV.QParam.DepthOne

/-!
# Aggregator of the canonical circuit-language suite

This module imports the circuit-language suite under `FormalRV/QParam/` so that it is in the build
closure of `FormalRV.lean`: the elaborator `Elab`, the unitary extractor `Unitary`, `EmbedIsAMap`,
`DepthOne` and the worked exercises (`Ex1_ParallelH`, `ExA_Reversible`, `ExB_HPhase`, `ExE_Loops`,
`ExG_NestedShape`, `ExH_QFT`, `ExJK_ModExp`). The canonical path they cover is described in
`FormalRV/QParam/CANONICAL.md`.
-/
