import FormalRV.Audit.AliceBob.Semantic.OnePrime.Chain
import FormalRV.Audit.AliceBob.Semantic.OnePrime.ReqUnit

/-!
# The `abOnePrime` unit's body at its own context

This module runs the unit's body at its own context: each call's context built from the unit's, each
call's fuel aligned with the unit's fuel `unitFuel`, and every hypothesis of the call-by-call run
`ab_one_prime_chain` discharged from the unit's `requires` by `unit_req`. `ab_one_prime_run` states that
once every call's records are forgotten, each member of the master family holds the next prime's dlog
word and its accumulator plus the prime's contributions, modulo `trunc`.

The fuels `unitFuel`, `o1` to `o5`, the forgotten wires `unitRecs` and the call contexts `ctx1`, `ctx2`,
`ctx3`, `ctx5` are Gidney2025's. The fourth loop is read at `ctx4Low`, Gidney2025's `ctx4` with `ell`
bound to `ell - 1`; that context carries the valuation `w4v' v` of the call-by-call run
(`ctx4Low_values`). The two swaps have no context: they have no row.

It follows Gidney2025's `OnePrimeRow/OnePrimeRun` (`one_prime_run`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.AliceBob.Semantic.OnePrime

open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.OnePrimeFramed
open HoareDlogTables (Tables)
open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open ResourceProof (gDefs)

/-- the unit's body at its own context: once every call's records are forgotten, each member of
the master family holds the next prime's dlog word and its accumulator plus the prime's
contributions, modulo `trunc` -/
theorem ab_one_prime_run (F : Nat) (c : Ctx) (TB : Tables) (v : String → Nat) (aenv : ArrEnv)
    (tb : Nat → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hT : TB.At c)
    (hr : SProp'.holds gDefs (unitFuel F v) c abrow.requires)
    (S : Finset (Nat × Nat × Nat)) (a : Nat × Nat × Nat → ℂ)
    (hS : ∀ x ∈ S, x.2.1 < 2 ^ v "m" ∧ x.2.2 < v "trunc") :
    forgetRest (v "dim") (unitRecs F c TB v)
        (c_eval (abBody TB v aenv tb) (superOf (v "dim") S a (L0 TB v (dAf TB v)))) =
      forgetRest (v "dim") (unitRecs F c TB v)
        (superOf (v "dim") S a (fun x ↦ oneLab v [] x.1 x.2.1 (dAf1 TB v x.2.1)
          ((x.2.2 + accSum TB v (TB.gr (v "i") ^ dAf1 TB v x.2.1 % TB.pr (v "i")) (v "W4")) %
            v "trunc") 0 0)) := by
  set FL := unitFuel F v with hFL
  have U := unit_req F c TB v hv hT hr
  obtain ⟨hp, hpc, hpl⟩ := U.prime
  have hA (c' : Ctx) (x : Ctx) (hx : x.arrs = c'.arrs) (s : String) (n : Nat) :
      x.lookupArr s n = c'.lookupArr s n := by simp only [Ctx.lookupArr, hx]
  unfold unitRecs
  exact ab_one_prime_chain TB v U.num U.val hp hpl hpc (FL - o1 v) (FL - o2 v) (FL - o3 v)
    (FL - o4 v) (FL - o5 v) (FL - o2 v) aenv tb (ctx1 c v) (ctx1_values c v hv)
    (fun n ↦ (hA c _ rfl "Tanf" n).trans (ht n)) hT U.loop1
    (ctx2 TB c v (cb2 v)) (ctx2_Values TB c v hv _) U.reduce
    (ctx3 TB c v) (ctx3_values TB c v hv) (fun n ↦ (hA c _ rfl "Tanf" n).trans (ht n)) hT
    U.loop3 (ctx3_recBase TB c v)
    (ctx4Low c v) (ctx4Low_values c v hv) (fun n ↦ (hA c _ rfl "Tanf" n).trans (ht n))
    (fun n ↦ (hA c _ rfl "Tbar" n).trans (hb n)) hT U.loop4
    (ctx5 TB c v) (ctx5_values TB c v hv) (fun n ↦ (hA c _ rfl "Tanf" n).trans (ht n))
    (fun n ↦ (hA c _ rfl "Tbar" n).trans (hb n)) hT U.unloop3
    (ctx2 TB c v (cb6 v)) (ctx6_Values TB c v hv _) U.unreduce S a hS

#verify_clean ab_one_prime_run

end FormalRV.Audit.AliceBob.Semantic.OnePrime
