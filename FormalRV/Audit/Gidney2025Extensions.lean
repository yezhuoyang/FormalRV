/-
  FormalRV.Audit.Gidney2025Extensions
  ==============================================================================
  ON-DEMAND extensions to the Gidney 2025 audit — NOT part of the fast core build
  (`Gidney2025Core`).  These are kept in the repo, INDEPENDENT of and CONSISTENT
  with the core (they import core objects; they are not stale forks), and are
  built only when needed:

      lake build FormalRV.Audit.Gidney2025Extensions -j 6

  Contents (current deliverables kept off the fast path + future PPM/QEC-lowering
  candidates + audited exploratory variants):
    * detailed Gray/Babbush resource count (Resource/*), value-correctness
      (Value/*), density weld (Density/MeasuredDensityWeld), EH-transport
      variants (Transport/*), deferred-measurement primitive (Loop4Coh/*);
    * per-prime coset / Hstep / discharge / fold variants retained for the
      future descent down to PPM/QEC (do NOT delete — see Gidney2025Core header).

  Building this target verifies the extensions still compile against the current
  core (the consistency guardrail).
-/
import FormalRV.Audit.Gidney2025.Capstone.Density.MeasuredDensityWeld
import FormalRV.Audit.Gidney2025.Capstone.FoldInv.CleanFoldInvStep
import FormalRV.Audit.Gidney2025.Capstone.FoldInv.CleanFoldInvStepFull
import FormalRV.Audit.Gidney2025.Capstone.Stages.CleanBodySwapAbove
import FormalRV.Audit.Gidney2025.Modexp.Assembly.RealModexpMetricBridge
import FormalRV.Audit.Gidney2025.Modexp.Assembly.RealModexpReducedTable
import FormalRV.Audit.Gidney2025.Modexp.Assembly.RealModexpTruncBound
import FormalRV.Audit.Gidney2025.Modexp.Coset.RealModexpCosetCleanBase
import FormalRV.Audit.Gidney2025.Modexp.Coset.RealModexpCosetConnect
import FormalRV.Audit.Gidney2025.Modexp.Coset.RealModexpCosetHsrcbit
import FormalRV.Audit.Gidney2025.Modexp.Coset.RealModexpPerPrimeCoset
import FormalRV.Audit.Gidney2025.Modexp.Coset.RealModexpPerPrimeCosetFixed
import FormalRV.Audit.Gidney2025.Modexp.Discharge.RealModexpApproxCapstone
import FormalRV.Audit.Gidney2025.Modexp.Discharge.RealModexpConcreteObjDischarge
import FormalRV.Audit.Gidney2025.Modexp.Discharge.RealModexpConcreteObjDischarge2
import FormalRV.Audit.Gidney2025.Modexp.Discharge.RealModexpConcreteObjDischarge3
import FormalRV.Audit.Gidney2025.Modexp.Discharge.RealModexpConcreteObjDischarge5
import FormalRV.Audit.Gidney2025.Modexp.Fold.RealModexpFoldWeld
import FormalRV.Audit.Gidney2025.Modexp.Fold.RealModexpFoldWeldWrap
import FormalRV.Audit.Gidney2025.Modexp.Hstep.RealModexpHstepAssembler
import FormalRV.Audit.Gidney2025.Modexp.Hstep.RealModexpHstepAssemblerV2
import FormalRV.Audit.Gidney2025.Modexp.Hstep.RealModexpHstepCleanBase
import FormalRV.Audit.Gidney2025.Modexp.Hstep.RealModexpHstepExpHeld
import FormalRV.Audit.Gidney2025.Modexp.Hstep.RealModexpHstepInitBlock
import FormalRV.Audit.Gidney2025.Modexp.Hstep.RealModexpHstepSeamConnect
import FormalRV.Audit.Gidney2025.Modexp.Loop1.Loop1MultiTargetAND
import FormalRV.Audit.Gidney2025.Modexp.Loop1.Loop1PaperFaithfulGap
import FormalRV.Audit.Gidney2025.Modexp.Loop3.RealModexpLoop3CohClear
import FormalRV.Audit.Gidney2025.Modexp.Loop4.RealModexpLoop4ModN
import FormalRV.Audit.Gidney2025.Modexp.Loop4Coh.BorrowPhaseCircuit
import FormalRV.Audit.Gidney2025.Modexp.Loop4Coh.DeferredMeasureLoop4
import FormalRV.Audit.Gidney2025.Modexp.Loop4Coh.DeferredMeasurePhaseup
import FormalRV.Audit.Gidney2025.Modexp.Loop4Coh.DeferredMeasurePrimitive
import FormalRV.Audit.Gidney2025.Modexp.Loop4Coh.Loop4CohReduce
import FormalRV.Audit.Gidney2025.Modexp.Loop4Coh.Loop4MzDensityChannel
import FormalRV.Audit.Gidney2025.Modexp.Loop4Coh.Loop4WindowCohChannel
import FormalRV.Audit.Gidney2025.Modexp.Transport.RealModexpEHTransport
import FormalRV.Audit.Gidney2025.Modexp.Transport.RealModexpEHTransportConcrete
import FormalRV.Audit.Gidney2025.Modexp.Transport.RealModexpEHTransportReal
import FormalRV.Audit.Gidney2025.Modexp.Transport.RealModexpResidualAccArrow2
import FormalRV.Audit.Gidney2025.Modexp.Transport.RealModexpResidualAccReindex
import FormalRV.Audit.Gidney2025.Modexp.Transport.RealModexpResidualAccWrap
import FormalRV.Audit.Gidney2025.Modexp.Value.RealModexpCRTReconstruction
import FormalRV.Audit.Gidney2025.Modexp.Value.RealModexpValueCorrect
import FormalRV.Audit.Gidney2025.Modexp.Value.RealModexpValueCorrectSingleObject
import FormalRV.Audit.Gidney2025.Resource.GAP2ResourceCount
import FormalRV.Audit.Gidney2025.Resource.GrayLoop3Stage
import FormalRV.Audit.Gidney2025.Resource.GrayLoop3Step
import FormalRV.Audit.Gidney2025.Resource.ModexpBranchResource
import FormalRV.Audit.Gidney2025.Resource.ModexpBranchResourceGray
