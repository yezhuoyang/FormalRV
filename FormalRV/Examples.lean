/-
  FormalRV.Examples
  ─────────────────
  **THE WORKED EXAMPLES, ONE FOLDER EACH.**

  Every example owns `FormalRV/Examples/<Example>/`, holding its `.prog`, `.qppm`, `.qec`,
  `.sysprog` and all of its proofs.  This file is the aggregator that makes them reachable.

  ⚠⚠ IT MUST LIST EVERY MODULE.  `lakefile.toml` has ONE `lean_lib` rooted at `FormalRV.lean`
  and NO glob, so a module no root reaches is NEVER COMPILED and can be false indefinitely
  with no red signal.  Nine modules were orphaned for exactly one commit when the example
  imports left `FormalRV/QParamSpec.lean` and only the moved 41 were re-registered here.

  ★ 41 of these used to live in `FormalRV/QParamSpec/` and were imported by
  `FormalRV/QParamSpec.lean`, which made the LANE ROOT depend on its own examples.  The
  general rail they were tangled with -- the cost algebra (including `popcN`), the
  ancilla-freshness calculus, `BasisAct`, the `ZeroAt` transport -- was extracted to
  `FormalRV/QParamSpec/Basis/` first, so the language lane no longer imports any of this.
-/

-- DJ
import FormalRV.Examples.DJ.ArtifactIsTheCompilation
import FormalRV.Examples.DJ.Demo
import FormalRV.Examples.DJ.GadgetSpec
import FormalRV.Examples.DJ.PPMProof
import FormalRV.Examples.DJ.PPMResource
import FormalRV.Examples.DJ.Parsed
import FormalRV.Examples.DJ.Proof
import FormalRV.Examples.DJ.Resource
import FormalRV.Examples.DJ.SpecTargets

-- Grover
import FormalRV.Examples.Grover.Ancilla
import FormalRV.Examples.Grover.ArtifactIsTheCompilation
import FormalRV.Examples.Grover.Assembly
import FormalRV.Examples.Grover.BandSpan
import FormalRV.Examples.Grover.Bridge
import FormalRV.Examples.Grover.ClosedForm
import FormalRV.Examples.Grover.Depth
import FormalRV.Examples.Grover.Diffusion
import FormalRV.Examples.Grover.FuelPin
import FormalRV.Examples.Grover.GadgetSpec
import FormalRV.Examples.Grover.Gadgets
import FormalRV.Examples.Grover.Init
import FormalRV.Examples.Grover.Iterate
import FormalRV.Examples.Grover.L2
import FormalRV.Examples.Grover.Mcz
import FormalRV.Examples.Grover.Parsed
import FormalRV.Examples.Grover.Proof
import FormalRV.Examples.Grover.Read
import FormalRV.Examples.Grover.Readout
import FormalRV.Examples.Grover.Resource
import FormalRV.Examples.Grover.SClose
import FormalRV.Examples.Grover.SpecTargets

-- Lookup
import FormalRV.Examples.Lookup.ArtifactIsTheCompilation
import FormalRV.Examples.Lookup.CohD2
import FormalRV.Examples.Lookup.Depth
import FormalRV.Examples.Lookup.GadgetSpec
import FormalRV.Examples.Lookup.ListDriver
import FormalRV.Examples.Lookup.LookupChannel
import FormalRV.Examples.Lookup.LookupD1
import FormalRV.Examples.Lookup.LookupD1Run
import FormalRV.Examples.Lookup.LookupGeneric
import FormalRV.Examples.Lookup.Parsed
import FormalRV.Examples.Lookup.Proof
import FormalRV.Examples.Lookup.RealiserGeneric
import FormalRV.Examples.Lookup.Resource
import FormalRV.Examples.Lookup.Rows
import FormalRV.Examples.Lookup.SegCohArbCtx
import FormalRV.Examples.Lookup.SegCohAssemble
import FormalRV.Examples.Lookup.SegCohCtxCongr
import FormalRV.Examples.Lookup.SegCohD2
import FormalRV.Examples.Lookup.SegCohD2Run
import FormalRV.Examples.Lookup.SegCohFreeOffsets
import FormalRV.Examples.Lookup.SegCohGenLayout
import FormalRV.Examples.Lookup.SegCohGeneric
import FormalRV.Examples.Lookup.SegCohInclusion
import FormalRV.Examples.Lookup.SegCohLowering
import FormalRV.Examples.Lookup.SegCohNonConst
import FormalRV.Examples.Lookup.SegCohSpecSide
import FormalRV.Examples.Lookup.SegCohStride
import FormalRV.Examples.Lookup.SegCohStridedLeaf
import FormalRV.Examples.Lookup.Structure

-- MeasAdder
import FormalRV.Examples.MeasAdder.Ancilla
import FormalRV.Examples.MeasAdder.ArtifactIsTheCompilation
import FormalRV.Examples.MeasAdder.Classical
import FormalRV.Examples.MeasAdder.Depth
import FormalRV.Examples.MeasAdder.GadgetSpec
import FormalRV.Examples.MeasAdder.Gadgets
import FormalRV.Examples.MeasAdder.Parsed
import FormalRV.Examples.MeasAdder.Proof
import FormalRV.Examples.MeasAdder.Resource
import FormalRV.Examples.MeasAdder.Shift
import FormalRV.Examples.MeasAdder.ShiftedLedger
import FormalRV.Examples.MeasAdder.Space
import FormalRV.Examples.MeasAdder.State
import FormalRV.Examples.MeasAdder.Structure

-- Pauli
import FormalRV.Examples.Pauli.PPMSpecSat
import FormalRV.Examples.Pauli.Proof
import FormalRV.Examples.Pauli.Resource

-- PauliCall
import FormalRV.Examples.PauliCall.PPMSpecSat
import FormalRV.Examples.PauliCall.Proof
import FormalRV.Examples.PauliCall.Resource

-- PauliCond
import FormalRV.Examples.PauliCond.PPMSpecSat
import FormalRV.Examples.PauliCond.Proof
import FormalRV.Examples.PauliCond.Resource

-- (root)
import FormalRV.Examples.PauliLadder

-- PauliLoop
import FormalRV.Examples.PauliLoop.PPMSpecSat
import FormalRV.Examples.PauliLoop.Proof
import FormalRV.Examples.PauliLoop.Resource

-- PauliSeq
import FormalRV.Examples.PauliSeq.PPMSpecSat
import FormalRV.Examples.PauliSeq.Proof
import FormalRV.Examples.PauliSeq.Resource

-- Primer
import FormalRV.Examples.Primer.ArtifactIsTheCompilation
import FormalRV.Examples.Primer.MzPPMSpecSat
import FormalRV.Examples.Primer.Proof
import FormalRV.Examples.Primer.Resource
import FormalRV.Examples.Primer.SpecTargets
import FormalRV.Examples.Primer.StabArm

-- QECLanguage
import FormalRV.Examples.QECLanguage.Proof

-- Shor
import FormalRV.Examples.Shor.GadgetSpec
import FormalRV.Examples.Shor.NF4
import FormalRV.Examples.Shor.R
import FormalRV.Examples.Shor.Slots
import FormalRV.Examples.Shor.Structure

-- SystemDemos
import FormalRV.Examples.SystemDemos.Proof
