import FormalRV.Audit.Semantic.Shared.Readout.Fourier.HoareIQFTFamily
import FormalRV.Audit.SharedGadgets.Semantic.Preparation.HoareLoadedPreparation
import FormalRV.Audit.SharedGadgets.Semantic.Readout.Fourier.ChainIdealIQFT
import FormalRV.QParamSpec.Hoare.MarginalComposition

/-!
# Coherent preparation contracts of the GE2021 source: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.Preparation.HoareCoherentPrepRows` that read no
program: `amplitudeOver`. CainXu2026 and GidneyEkera2021 use them.
`FormalRV.Audit.GidneyEkera2021.Semantic.Preparation.HoareCoherentPrepRows` keeps the rows that read
`GE2021.prog`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.GidneyEkera2021.HoareCoherentPrepRows

open scoped BigOperators
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisCosetPrep (cosetCom)
open FormalRV.QParamSpec.BasisCosetReadout (write_bands_commute)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (iqr_writeBits_eq_bandOverW)

open Matrix

/-! ### §2a The syntax, pinned -/

/-- `α(z) * (1/sqrt(2^v))` — the coefficient shape both rows share. -/
def amplitudeOver (v : String) : SExpr :=
  (SExpr.amp "α" (.var "z")).mul ((SExpr.lit 1).div (((SExpr.lit 2).pow (.var v)).sqrt))

end FormalRV.Audit.GidneyEkera2021.HoareCoherentPrepRows
