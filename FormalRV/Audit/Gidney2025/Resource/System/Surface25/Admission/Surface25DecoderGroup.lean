import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Source.Surface25LocalSource
import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Admission.Surface25LocalServices
import FormalRV.QParamSpecSys.PrimitiveSourceAssembly

/-! The explicit post-extraction decoder, admitted as one primitive source group. This data
construction is independent of the opaque extraction contract's runtime constructors. -/
namespace FormalRV.Audit.SystemPaperInputs.Surface25DecoderGroup
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open Surface25Completion Surface25LocalSource
set_option maxRecDepth 200000
set_option maxHeartbeats 64000000

def block : SourceServices.Block timing program.gadgets program.witness fields
    Surface25LocalServices.extra [] [] 0 (.op decoder) :=
  PrimitiveSourceAssembly.block (.op (by decide +kernel)) rfl

#verify_clean block
end FormalRV.Audit.SystemPaperInputs.Surface25DecoderGroup
