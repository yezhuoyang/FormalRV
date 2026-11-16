import FormalRV.Audit.AliceBob.Semantic.OnePrime.ReqVal
import FormalRV.Audit.AliceBob.Semantic.OnePrime.ReqCall4
import FormalRV.Audit.AliceBob.Semantic.OnePrime.ReqCall5
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.OnePrimeRow.OnePrimeRun

/-!
# The `abOnePrime` unit's `requires` at its own fuel

This module collects what the unit's `requires` gives at the unit's fuel `unitFuel` and at the call
contexts built from the unit's own (`unit_req`, with the facts gathered in `UnitReq`): the scalar facts
`ABNum`, the value facts `OPVal`, the bounds on the unit's prime, and the `requires` of every call that
has a row, each at its own fuel. It follows the part of Gidney2025's `OnePrimeRun` that discharges the
hypotheses of the call-by-call run from the unit's `requires`; the fuels `unitFuel`, `o1` to `o5` and
their alignments `fuel1` to `fuel6` are Gidney2025's.

Five calls are read as in `gOnePrime`: the first loop at `ctx1`, the reduction and its inverse at `ctx2`
on the record bases `cb2` and `cb6`, the third loop at `ctx3` and the reverse third loop at `ctx5`, at
every reading. The fourth loop is read at `ctx4Low`, where `ell` is bound to `ell - 1`; its fuel does not
read `ell` (`fuel4_low`). The two calls of `accYSwapG` have no clause here.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.AliceBob.Semantic.OnePrime

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.OnePrimeFramed
open HoareDlogTables (Tables)
open ResourceProof (gDefs gL1Req gL4Req)

/-- the fourth loop's fuel at `ell - 1` is the unit's fuel -/
theorem fuel4_low (F : Nat) (v : String → Nat) :
    HoareLoop4StepCells.fuel (unitFuel F v - o4 v) (w4v' v) = unitFuel F v := by
  rw [w4v'_fuel]
  exact fuel4 F v

/-- what the unit's `requires` gives at the unit's fuel: its scalar and value facts, its prime's
bounds, and each call's `requires` at the call's context and fuel -/
structure UnitReq (F : Nat) (c : Ctx) (TB : Tables) (v : String → Nat) : Prop where
  num : ABNum v
  val : OPVal TB v
  prime : 2 ≤ TB.pr (v "i") ∧ TB.pr (v "i") - 1 < 2 ^ v "cl" ∧ TB.pr (v "i") ≤ 2 ^ v "ell"
  loop1 : ∀ α, SProp'.holds gDefs (HoareLoop1Contract.fuel (unitFuel F v - o1 v) (w1v v))
    (HoareLoop1Contract.ampCtx (ctx1 c v) (w1v v) α) gL1Req.requires
  reduce : ∀ α, SProp'.holds gDefs
    (HoareLoop2Coherent.fuel (unitFuel F v - o2 v) (v "D") (v "cl"))
    (ampC (ctx2 TB c v (cb2 v)) α) HoareLoop2Coherent.loopRow.requires
  loop3 : ∀ (k : Nat) α, SProp'.holds HoareLoop3Coherent.l3Defs
    (HoareLoop3Coherent.rowFuel (unitFuel F v - o3 v) (Symbolic.Env.update (w3v TB v) "rec" k))
    (ampC ((ctx3 TB c v).withVar "rec" (k : ℂ)) α) HoareLoop3Coherent.draft.requires
  loop4 : ∀ α, SProp'.holds gDefs (HoareLoop4StepCells.fuel (unitFuel F v - o4 v) (w4v' v))
    (ampC (ctx4Low c v) α) gL4Req.requires
  unloop3 : ∀ (m : Nat) α, SProp'.holds HoareUnloop3Coherent.l3Defs
    (HoareUnloop3Coherent.tpFuel (unitFuel F v - o5 v) (Symbolic.Env.update (w5v TB v) "rec" m))
    (ampC ((ctx5 TB c v).withVar "rec" (m : ℂ)) α) HoareUnloop3Coherent.draftTop.requires
  unreduce : ∀ α, SProp'.holds gDefs
    (HoareUnloop2Coherent.fuel (unitFuel F v - o2 v) (v "D") (v "cl"))
    (ampC (ctx2 TB c v (cb6 v)) α) HoareUnloop2Coherent.loopRow.requires

/-- the unit's `requires` at its own fuel gives every call's `requires` -/
theorem unit_req (F : Nat) (c : Ctx) (TB : Tables) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (hT : TB.At c)
    (hr : SProp'.holds gDefs (unitFuel F v) c abrow.requires) : UnitReq F c TB v := by
  set FL := unitFuel F v with hFL
  have h2 : 2 ≤ FL := unitFuel_two F v
  have N : ABNum v := ab_num (FL - 1) c v hv (by rw [Nat.sub_add_cancel (by omega)]; exact hr)
  have Vv : OPVal TB v := op_val (F + ovh v) c TB v hv hT hr
  refine ⟨N, Vv, op_p FL h2 c TB v hv hT hr, fun α ↦ ?_, fun α ↦ ?_, fun k α ↦ ?_, fun α ↦ ?_,
    fun m α ↦ ?_, fun α ↦ ?_⟩
  · rw [fuel1 F v]; exact req1 FL c v hv N hr α
  · rw [fuel2 F v]; exact req2 FL h2 c TB v hv hT N hr α
  · rw [fuel3 F TB v k]; exact req3 FL h2 c TB v hv hT N hr k α
  · rw [fuel4_low F v]; exact req4 FL h2 c v hv N hr α
  · rw [fuel5 F TB v m]; exact req5 FL h2 c TB v hv hT N hr m α
  · rw [fuel6 F v]; exact req6 FL h2 c TB v hv hT N hr α

#verify_clean unit_req

end FormalRV.Audit.AliceBob.Semantic.OnePrime
