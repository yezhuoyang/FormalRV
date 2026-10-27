import FormalRV.Audit.CainXu2026.Semantic.Readout.Fourier.HoareIQFT
import FormalRV.Audit.Semantic.Shared.Readout.Fourier.HoareIQFTFamily
import FormalRV.QParamSpec.Congr.BlockFieldCongr
import FormalRV.QParamSpec.Congr.DefEnvCongr
import FormalRV.QParamSpec.Hoare.MarginalComposition
import FormalRV.Audit.CainXu2026.Semantic.Composition.HoareProgram

/-!
# Cain–Xu IQFT contract: define dependencies

This module lists the source `define`s (`definitions`: `rev` and `bit`) that the coherent Cain–Xu IQFT row
reads, for reusing the existing GE circuit proof of that row through the shared IQFT family.
-/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.CainXu2026.HoareIQFTContract

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.DefCongr FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.GidneyEkera2021.SemanticProof
open FormalRV.Audit.GidneyEkera2021.HoareIQFTFamily
open HoareLayout HoareProof SemanticProof

def definitions : List String := ["rev", "bit"]

end FormalRV.Audit.CainXu2026.HoareIQFTContract
