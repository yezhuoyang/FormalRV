import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Bindings

/-!
# GE2021 top padding guard

This module extracts the padding clause from the parsed GE2021 top `requires`: `paddingClause` is the
source's integer budget `4^(ehB+1) · 2·numMults · (pieceCount(bits, gSep)·numWinMul + 2) ≤ 2^cm`, which
reserves `2^{-ehB}` for the finite-coset approximation loss, and `requires_padding` derives it from
`geTopReq.requires` for every completion of the context, tables included. The guard excludes the
small-padding diagnostic geometries; it does not assert circuit correctness or rely on the floating-point
diagnostics.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace FormalRV.Audit.GidneyEkera2021.PaddingRegression

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Audit.GidneyEkera2021.ResourceProof (geTopReq)

/-- The source's integer budget reserves `2^{-ehB}` for the finite-coset approximation loss. -/
def paddingClause : SProp' :=
  .cmp .le
    (((SExpr.lit 4).pow ((SExpr.var "ehB").add (.lit 1))).mul
      (((SExpr.lit 2).mul (.var "numMults")).mul
      (((SExpr.app "pieceCount" [.var "bits", .var "gSep"]).mul (.var "numWinMul")).add
        (.lit 2))))
    ((SExpr.lit 2).pow (.var "cm"))

/-- Extraction is from the actual parsed conjunction, independently of its other clauses. -/
theorem requires_padding (de : DefEnv) (fuel : Nat) (c : Ctx)
    (h : SProp'.holds de fuel c geTopReq.requires) :
    SProp'.holds de fuel c paddingClause := by
  unfold geTopReq at h
  simp only [SProp'.holds, paddingClause] at h ⊢
  tauto

#verify_clean requires_padding

end FormalRV.Audit.GidneyEkera2021.PaddingRegression
