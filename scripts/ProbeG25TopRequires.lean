import FormalRV.Audit.Gidney2025.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.QParamSpec.QParamSpec.Meaning

namespace FormalRV.Audit.Gidney2025.ResourceProof

/-- count the leaves of the `.and` spine -/
def andLeaves : SProp' → Nat
  | .and l r => andLeaves l + andLeaves r
  | _        => 1

#eval andLeaves gTopReq.requires

#eval (repr gTopReq.requires).pretty 110

end FormalRV.Audit.Gidney2025.ResourceProof
