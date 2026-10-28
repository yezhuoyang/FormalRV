import FormalRV.QParamSpec.QParam.QParamAst

/-!
# Named state fields extracted from parsed source writers

This module extracts named state fields from parsed Gidney source writers. `writerTemplate` inspects the
writer template under the binders of a coherent family, and `accumulatorLeaf` finds the accumulator's
value by its band, independent of tensor association or extra workspace fields elsewhere in the source
assertion. The extraction is syntax only; state meaning remains `Ket.denote`, and callers certify the
extracted expressions against the actual source with equality lemmas.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareSourceFields

open FormalRV.QParamSpec.QParamSpec

/-- Inspect the writer template under the binders of a coherent family.
This is syntax extraction only; state meaning remains `Ket.denote`. -/
def writerTemplate : Ket → Option Writer
  | .w w => some w
  | .sum _ _ k | .smul _ k => writerTemplate k
  | _ => none

/-- Find the accumulator's value by its band, independent of tensor association
or extra workspace fields elsewhere in the source assertion. -/
def accumulatorLeaf : Writer → Option SExpr
  | .ketE e (.strided .q (.add (.var "accBase") (.lit 1))
      (.add (.add (.var "accBase") (.mul (.lit 3) (.add (.var "f") (.lit 1)))) (.lit 1))
      (.lit 3)) => some e
  | .tensor l r => (accumulatorLeaf l).orElse (fun _ ↦ accumulatorLeaf r)
  | _ => none

end FormalRV.Audit.Gidney2025.HoareSourceFields
