import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Locality.HoareLoop3CallerLayout

/-!
# Relative-origin guard for saved third-loop records

The actual prime parent supplies the relative-origin guard for all saved loop records. `originGuard` is the
guard, `source_origin` reads it from the source, and `caller_origin` and `caller_origin_clause` establish it
at the caller.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareLoop3CallerOrigin

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs gOnePrimeReq)
open HoareLoop3CallerLayout (values)
open HoareDlogTables (Tables)
open HoareUnloop3RecordSource (forwardBase)

def originGuard : SProp' := .cmp .le (.var "top") (.var "cb")

theorem source_origin (F : Nat) (c : Ctx)
    (hr : SProp'.holds gDefs F c gOnePrimeReq.requires) :
    SProp'.holds gDefs F c originGuard := by
  unfold gOnePrimeReq originGuard at *
  simp only [SProp'.holds] at *
  tauto

theorem caller_origin (F : Nat) (c : Ctx) (v : String → Nat) (T : Tables)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs F c gOnePrimeReq.requires) :
    values T v "top" ≤ values T v "cb" := by
  have ht : v "top" ≤ v "cb" :=
    le_of_holds gDefs F c (.var "top") (.var "cb") _ _
      (valN_var _ _ _ _ _ (hv "top")) (valN_var _ _ _ _ _ (hv "cb"))
      (source_origin F c hr)
  change v "top" ≤ forwardBase v
  unfold forwardBase
  omega

theorem caller_origin_clause (F : Nat) (c cs : Ctx) (v : String → Nat) (T : Tables)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hvs : ∀ s, cs.lookupVar s = (values T v s : ℂ))
    (hr : SProp'.holds gDefs F c gOnePrimeReq.requires) :
    SProp'.holds gDefs F cs originGuard :=
  holds_le gDefs F cs (.var "top") (.var "cb") _ _
    (valN_var _ _ _ _ _ (hvs "top")) (valN_var _ _ _ _ _ (hvs "cb"))
    (caller_origin F c v T hv hr)

#verify_clean source_origin
#verify_clean caller_origin
#verify_clean caller_origin_clause

end FormalRV.Audit.Gidney2025.HoareLoop3CallerOrigin
