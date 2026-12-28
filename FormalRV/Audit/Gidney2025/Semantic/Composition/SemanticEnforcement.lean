import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Bindings
import FormalRV.Audit.Semantic.Shared.Composition.SemanticEnforcement

/-!
# The idle circuit satisfies Gidney2025's quantum row

Gidney2025's parsed top row (`gTopReq`) has the binders, `assumes` and `ensures` that
`gTopPre`/`gTopPost` spell (`gTop_binders`, `gTop_assumes`, `gTop_ensures`), and the idle command
satisfies its quantum part (`cskip_satisfies_the_gidney2025_row`): only the outcomes column
(`TrivialCircuitFailsTheOutcomesColumn`) rules it out.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.SemanticEnforcement

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open Matrix
open FormalRV.Audit.Gidney2025.ResourceProof (gDefs gTopReq)

/-! ## Gidney2025's top row -/

/-- `gidney2025`'s `ensures` writer, as parsed. -/
def gTopPost : Writer :=
  .tensor
    (.ketConst false (.strided .q
      (((SExpr.var "dlogBase").add ((SExpr.lit 3).mul (.var "gradBits"))).add (.lit 1))
      (((SExpr.var "dlogBase").add ((SExpr.lit 3).mul (.var "D"))).add (.lit 1)) (.lit 3)))
    (.ketConst false (.strided .q ((SExpr.var "accBase").add (.lit 1))
      (((SExpr.var "accBase").add ((SExpr.lit 3).mul ((SExpr.var "f").add (.lit 1)))).add (.lit 1))
      (.lit 3)))

/-- `gidney2025`'s `assumes` writer: the whole register at `|0⟩`. -/
def gTopPre : Writer := .ketConst false (.range .q (.lit 0) (.var "dim"))

theorem gTop_binders : gTopReq.binders = [] := rfl
theorem gTop_assumes : gTopReq.assumes = some { ket := .w gTopPre } := rfl
theorem gTop_ensures : gTopReq.ensures = some { ket := .w gTopPost } := rfl

/-- **The empty circuit satisfies `Gidney2025.prog`'s top-level row.**

`hwires` is the only hypothesis, and it is implied by the block's own `requires` (every wire
the `ensures` names is a wire of the register).  Under it, `Com.cskip` — which computes nothing —
discharges the semantic column of the paper's headline program.

This is not a defect in `specTriple`.  The obligation is exactly what the artifact wrote: the
`ensures` names all-`|0⟩` bands and the `assumes` already put them at `|0⟩`.  **The artifact asks
for cleanliness, so cleanliness is all a green row can mean.**  The algorithmic content lives in
`outcomes` (`Pr[ehGoodPair(…)] ≥ 1/8`), which `specTriple` does not read — and in
`MultiplyCircuitProperty`, which no `ensures` in the three papers currently names. -/
theorem cskip_satisfies_the_gidney2025_row (F : Nat) (c : Ctx) (dim : Nat)
    (hwires : ∀ p ∈ writerCells gDefs F c gTopPost, p.1 < dim) :
    specTriple gTopReq gDefs F c dim Com.cskip := by
  refine cskip_satisfies_allZero_row gTopReq gDefs F c dim gTopPre gTopPost
    gTop_binders gTop_assumes gTop_ensures rfl rfl ?_ ?_
  · funext w
    exact foldl_setAt_false_forall _ (fun _ => false) (fun _ => rfl) w
  · intro p hp
    refine ⟨hwires p hp, ?_⟩
    -- every cell of a `ketConst false` writer demands `false`, by construction
    rcases List.mem_append.mp hp with h | h <;>
      · simp only [writerCells, List.mem_map] at h
        obtain ⟨q, _, rfl⟩ := h
        rfl

open FormalRV.SQIRPort (MultiplyCircuitProperty ModMulImpl)

end FormalRV.Audit.SemanticEnforcement
