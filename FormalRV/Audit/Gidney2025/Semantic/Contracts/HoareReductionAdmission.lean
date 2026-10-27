import FormalRV.Audit.Gidney2025.Semantic.Readout.Fourier.HoareQftAdmission

/-!
# Reduction-to-exponentiation width handoff

This module reads the reduction-to-exponentiation width handoff off the source top guard. The guard
states it per prime, propagated verbatim from `spec gApproxModexp` with `W3a*w3 ≤ cl`, as the bounded
clause `reductionWidthClause`; `reduction_width_of_top` gives the complete bounded-index width clause
required by both arithmetic rows, whose conclusion concerns the actual parsed `pyLoop2` expression, not a
surrogate.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 500000

namespace FormalRV.Audit.Gidney2025.HoareReductionAdmission
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs gTopReq)

def reductionWidthClause : SProp' := .allLt "i" (.var "P")
  (.allLt "x0" (.mul (.sub (.app "pAt" [.var "i"]) (.lit 1))
    (.pow (.lit 2) (.sub (.var "D") (.var "cl"))))
    (.cmp .lt (.mod (.app "pyLoop2" [.var "D", .var "cl",
      .sub (.app "pAt" [.var "i"]) (.lit 1), .var "x0"])
      (.pow (.lit 2) (.var "cl")))
      (.pow (.lit 2) (.mul (.var "W3a") (.var "w3")))))

/-- The complete bounded-index width clause required by both arithmetic rows.
Its conclusion concerns the actual parsed `pyLoop2` expression, not a surrogate. -/
theorem reduction_width_of_top (F : Nat) (c : Ctx) (v : String → Nat)
    (_hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (htop : SProp'.holds gDefs F c gTopReq.requires) :
    SProp'.holds gDefs F c reductionWidthClause := by
  unfold gTopReq at htop
  simp only [reductionWidthClause, SProp'.holds] at htop ⊢
  intro i hi
  repeat' first
    | (have hp := hfield i hi
       exact hp.2.2.2.2.2.2.1)
    | obtain ⟨hfield, htop⟩ := htop

#verify_clean reduction_width_of_top
end FormalRV.Audit.Gidney2025.HoareReductionAdmission
