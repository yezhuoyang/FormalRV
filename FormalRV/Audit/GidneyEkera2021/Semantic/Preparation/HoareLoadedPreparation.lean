import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedNormalization
import FormalRV.Audit.GidneyEkera2021.Semantic.Bindings.HoareBindings
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.PosDistinct
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Outcomes.ReadoutOutcomes
import FormalRV.QParamSpec.Hoare.Measure.ExpMeasureSupport
import FormalRV.QParamSpec.Hoare.Readout.Readout
import FormalRV.Audit.GidneyEkera2021.Semantic.Preparation.CosetPrep
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Fourier.IdealIQFTRead
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.PhaseProducts.HoarePPReleaseCoh
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.PhaseProducts.HoarePowerProductCoh
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.Runway.HoareRunwayValue
import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.ChainUnlookup
import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.HoareUnlookPhaseupCoh
import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.SegCohTransport
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedArithmetic
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedLoop
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedSupport
import FormalRV.Audit.GidneyEkera2021.Semantic.Preparation.HoareCopyWindow

/-!
# The prepared two-coset vector of the loaded arithmetic

This module defines `preparedVector`, the coherent two-coset family the loaded arithmetic analysis
starts from, with the program's actual initial residues and control set. It is a sum of `f_to_vec`
basis vectors of `twoCosetBasis` with uniform coefficients, built from the existing Hadamard and
arithmetic interpretations and the `writeBits` operation.
-/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.GidneyEkera2021.HoareLoadedPreparation

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Arithmetic
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.BasisMulConst
open FormalRV.QParamSpec.BasisCosetPrep FormalRV.QParamSpec.BasisCosetReadout
open FormalRV.QParamSpec.BasisEncodingValidity
open FormalRV.QParam.Ex1
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.GidneyEkera2021.SemanticProof (iqr_writeBits_eq_bandOverW)
open FormalRV.Audit.GidneyEkera2021.HoareLoadedNormalization

/-- The existing two-coset family, with the program's actual initial residues and control. -/
noncomputable def preparedVector (dim bits cm N pb wb EW expBits ctrl : Nat) :
    Matrix (Fin (2 ^ dim)) (Fin 1) ℂ :=
  ∑ a, ((1 / (2 ^ cm : Nat) : ℂ) * (Real.sqrt 2 / 2 : ℂ) ^ expBits) •
    f_to_vec dim (twoCosetBasis bits cm N pb wb EW expBits
      (update (fun _ ↦ false) ctrl true) (fun _ ↦ 1) (fun _ ↦ 0) a)

end FormalRV.Audit.GidneyEkera2021.HoareLoadedPreparation
