/-
  FormalRV.Audit.Gidney2025Extensions
  ==============================================================================
  ON-DEMAND extensions to the Gidney 2025 audit — NOT part of the fast core build
  (`Gidney2025Core`).  These are kept in the repo, INDEPENDENT of and CONSISTENT
  with the core (they import core objects; they are not stale forks), and are
  built only when needed:

      lake build FormalRV.Audit.Gidney2025Extensions

  ## What survives here, and why

  This umbrella was pruned on 2026-07-25 from 50 imports to 13.  The 37 modules
  that were removed were the ABANDONED experimental arcs — the stacked-layout
  `Hstep/*` assembler (each prime its own block, ~1.88 M qubits, superseded by the
  reused-layout `*Contig*` rebuild), the `Transport/*` EH value-weld (whose weld
  was later shown FALSE for `w4 > 1`), the `Value/*` shells, the `Coset/*` and
  `Discharge/*` scaffolding, and the Gray resource variants.  They were deleted,
  not merely unlinked; `git log` has them.

  What remains is the material that has NO live equivalent and is more
  paper-faithful than the live chain in one specific respect:

    * `Loop4Coh/*` + `DeferredMeasure*` — the paper's ACTUAL uncomputation
      schedule.  `main.tex:1289`: "Measurement based uncomputations begin with a
      call to `qpu.mx_rz` or `qpu.del_measure_x`.  For each qubit in the quint,
      these methods measure the qubit in the X basis."  The live `*Contig*` chain
      uses the Z-basis `EGate.mz`, which decoheres a superposed control; this
      layer supplies the coherence-preserving twin (`coherentClearBit`,
      `coherentClearWord`, `coherentClearWord_qrom`) and discharges its deferred
      phase with the paper's own vent phaseup (`main.tex:1307`, `qpu.z(V[Q_b])`).
    * the density weld, the clean-fold invariant step, the swap-above stage, and
      loop3's coherent clear — all built on live objects, none duplicated live.

  Building this target verifies the extensions still compile against the current
  core (the consistency guardrail).
-/
import FormalRV.Audit.Gidney2025.Capstone.Density.MeasuredDensityWeld
import FormalRV.Audit.Gidney2025.Capstone.FoldInv.CleanFoldInvStep
import FormalRV.Audit.Gidney2025.Capstone.FoldInv.CleanFoldInvStepFull
import FormalRV.Audit.Gidney2025.Capstone.Stages.CleanBodySwapAbove
import FormalRV.Audit.Gidney2025.Modexp.Loop3.RealModexpLoop3CohClear
import FormalRV.Audit.Gidney2025.Modexp.Loop4Coh.BorrowPhaseCircuit
import FormalRV.Audit.Gidney2025.Modexp.Loop4Coh.DeferredMeasureLoop4
import FormalRV.Audit.Gidney2025.Modexp.Loop4Coh.DeferredMeasurePhaseup
import FormalRV.Audit.Gidney2025.Modexp.Loop4Coh.DeferredMeasurePrimitive
import FormalRV.Audit.Gidney2025.Modexp.Loop4Coh.Loop4CohReduce
import FormalRV.Audit.Gidney2025.Modexp.Loop4Coh.Loop4MzDensityChannel
import FormalRV.Audit.Gidney2025.Modexp.Loop4Coh.Loop4WindowCohChannel
