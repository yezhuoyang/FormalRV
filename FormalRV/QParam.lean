/-
  FormalRV.QParam — THE CANONICAL CIRCUIT-LANGUAGE SUITE, aggregated.

  ⚠ WHY THIS FILE EXISTS (gap M10).  Every module below was written, certified and reported
  green — and NONE of them was in the build closure of `FormalRV.lean`, the sole
  `defaultTarget`.  Nothing outside `FormalRV/QParam/` imported a `Lang` module, so `lake build`
  never compiled the suite and CI never ran one of its 915 `#verify_clean` gates.  A
  certification that CI cannot rebuild licenses nothing: if someone later breaks the canonical
  path (`Circ --instantiate--> Circ --toBaseCom--> BaseCom --c_eval--> state`, see
  `FormalRV/QParam/CANONICAL.md`), no build would fail.  That is the same defect recorded for
  `Arithmetic/ControlledModAdd.lean` and for the Gidney welds; this aggregator closes it for the
  language suite.  Imported from `FormalRV.lean`.

  Contents: the elaborator, the unitary extractor, and the 16 worked exercises that between
  them cover 16 of the 18 `Circ` constructors on the canonical path (`ctrl` PARTIAL, `prim` a
  GAP — `CANONICAL.md` is authoritative).
-/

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
import FormalRV.QParam.Ex2_Adder
import FormalRV.QParam.Ex2_AdderCorrect
import FormalRV.QParam.Ex3_MeasUncompute
import FormalRV.QParam.Ex4_CtrlInvEmbed
import FormalRV.QParam.Ex5_CallCapture
import FormalRV.QParam.ExA_Reversible
import FormalRV.QParam.ExB_HPhase
import FormalRV.QParam.ExC_MeasCif
import FormalRV.QParam.ExD_CtrlEmbedIte
import FormalRV.QParam.ExE_Loops
import FormalRV.QParam.ExF_CallInvPrim
import FormalRV.QParam.ExG_NestedShape
import FormalRV.QParam.ExH_QFT
import FormalRV.QParam.ExI_Adder
import FormalRV.QParam.ExJK_ModExp
-- ★ The depth merge: `ExA.circDepth?`, `ExB.gateDepth` and `ExH.circDepth` are ONE function,
-- proved equal to `Layering.circDepth?`.  Must be in the build, or the merge is a claim.
import FormalRV.QParam.DepthOne
