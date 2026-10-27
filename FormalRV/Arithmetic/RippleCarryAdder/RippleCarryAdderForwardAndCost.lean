import FormalRV.Arithmetic.RippleCarryAdder.ForwardAndCost.SkeletonCost
import FormalRV.Arithmetic.RippleCarryAdder.ForwardAndCost.InteriorBit
import FormalRV.Arithmetic.RippleCarryAdder.ForwardAndCost.FirstBit
import FormalRV.Arithmetic.RippleCarryAdder.ForwardAndCost.LastBitAndSkeletonRev
import FormalRV.Arithmetic.RippleCarryAdder.ForwardAndCost.FaithfulBackbone

/-!
# Forward cascade correctness and cost of the Gidney adder

This module re-exports the `ForwardAndCost/` submodules: `SkeletonCost` (T and gate counts of the
cost-only skeleton), `InteriorBit`, `FirstBit` and `LastBitAndSkeletonRev` (the faithful bit steps and
skeleton reversibility), and `FaithfulBackbone`, which holds the faithful forward correctness,
reversibility and T-count results. It keeps this import path for the Shor, resource and classical-bridge
modules that import it.
-/
