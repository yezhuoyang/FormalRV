import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Requires.OnePrimeCallReq5

/-!
# The `gOnePrime` unit's body at its own context

This module runs the unit's body at its own context: each call's context built from the unit's, each call's
fuel aligned with the unit's fuel `unitFuel` (`fuel1` to `fuel6`), and every hypothesis of the call-by-call
run discharged from the unit's `requires`. `one_prime_run` states that once every call's records are
forgotten, each member of the master family holds the next prime's dlog word and its accumulator plus the
prime's contributions, modulo `trunc`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025.OnePrimeFramed

open HoareDlogTables (Tables)
open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open ResourceProof (gDefs)

/-! ### Each call's fuel beyond its own `F` -/

def o1 (v : String → Nat) : Nat :=
  v "W1" + 2 + AnfFold.anfFuel (v "w1") (v "D") (2 ^ v "w1") + 2 + v "w1" + 7
def o2 (v : String → Nat) : Nat := 2 * (v "D" - v "cl") + 6
def o3 (v : String → Nat) : Nat :=
  2 * v "W3a" + 2 * v "W3b" + 40 + AnfFold.anfFuel (2 * v "w3") (v "ell" + 1) (2 ^ (2 * v "w3")) + 4
def o4 (v : String → Nat) : Nat := AnfFold.anfFuel (v "w4") (v "f" + 1) (2 ^ v "w4") + v "w4" + 8
def o5 (v : String → Nat) : Nat :=
  2 * v "W3a" + 2 * v "W3b" + 31 + 2 * v "W3b" + 9 +
    AnfFold.anfFuel (2 * v "w3") (v "ell" + 1) (2 ^ (2 * v "w3")) + 3

/-- room above every call's fuel -/
def ovh (v : String → Nat) : Nat := o1 v + o2 v + o3 v + o4 v + o5 v + v "w4"

/-- the unit's fuel -/
def unitFuel (F : Nat) (v : String → Nat) : Nat := opFuel (F + ovh v) v

section fuel
variable (F : Nat) (TB : Tables) (v : String → Nat)

theorem fuel1 : HoareLoop1Contract.fuel (unitFuel F v - o1 v) (w1v v) = unitFuel F v := by
  have e1 : w1v v "W1" = v "W1" := rfl
  have e2 : w1v v "w1" = v "w1" := rfl
  have e3 : w1v v "D" = v "D" := rfl
  unfold HoareLoop1Contract.fuel HoareLoop1LookupAgreement.fuel
  rw [e1, e2, e3]
  unfold unitFuel opFuel ovh o1
  omega

theorem fuel2 : HoareLoop2Coherent.fuel (unitFuel F v - o2 v) (v "D") (v "cl") = unitFuel F v := by
  unfold HoareLoop2Coherent.fuel unitFuel opFuel ovh o2
  omega

theorem fuel6 :
    HoareUnloop2Coherent.fuel (unitFuel F v - o2 v) (v "D") (v "cl") = unitFuel F v := by
  unfold HoareUnloop2Coherent.fuel unitFuel opFuel ovh o2
  omega

theorem fuel3 (k : Nat) :
    HoareLoop3Coherent.rowFuel (unitFuel F v - o3 v) (Symbolic.Env.update (w3v TB v) "rec" k) =
      unitFuel F v := by
  have e1 : Symbolic.Env.update (w3v TB v) "rec" k "W3a" = v "W3a" := rfl
  have e2 : Symbolic.Env.update (w3v TB v) "rec" k "W3b" = v "W3b" := rfl
  have e3 : Symbolic.Env.update (w3v TB v) "rec" k "w3" = v "w3" := rfl
  have e4 : Symbolic.Env.update (w3v TB v) "rec" k "ell" = v "ell" := rfl
  unfold HoareLoop3Coherent.rowFuel HoareLoop3TableAgreement.fuel
  rw [e1, e2, e3, e4]
  unfold unitFuel opFuel ovh o3
  omega

theorem fuel4 : HoareLoop4StepCells.fuel (unitFuel F v - o4 v) (w4v v) = unitFuel F v := by
  have e1 : w4v v "w4" = v "w4" := rfl
  have e2 : w4v v "f" = v "f" := rfl
  unfold HoareLoop4StepCells.fuel
  rw [e1, e2]
  unfold unitFuel opFuel ovh o4
  omega

theorem fuel5 (m : Nat) :
    HoareUnloop3Coherent.tpFuel (unitFuel F v - o5 v) (Symbolic.Env.update (w5v TB v) "rec" m) =
      unitFuel F v := by
  have e1 : Symbolic.Env.update (w5v TB v) "rec" m "W3a" = v "W3a" := rfl
  have e2 : Symbolic.Env.update (w5v TB v) "rec" m "W3b" = v "W3b" := rfl
  have e3 : Symbolic.Env.update (w5v TB v) "rec" m "w3" = v "w3" := rfl
  have e4 : Symbolic.Env.update (w5v TB v) "rec" m "ell" = v "ell" := rfl
  unfold HoareUnloop3Coherent.tpFuel HoareUnloop3Coherent.rsFuel HoareUnloop3Coherent.roundFuel
    FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel
  rw [e1, e2, e3, e4]
  unfold unitFuel opFuel ovh o5
  omega

theorem unitFuel_two : 2 ≤ unitFuel F v := by unfold unitFuel opFuel; omega

end fuel

/-- the records the unit's calls forget, at the unit's own call contexts -/
noncomputable def unitRecs (F : Nat) (c : Ctx) (TB : Tables) (v : String → Nat) : List Nat :=
  allRecs TB v (unitFuel F v - o1 v) (unitFuel F v - o2 v) (unitFuel F v - o5 v)
    (unitFuel F v - o2 v) (ctx1 c v) (ctx2 TB c v (cb2 v)) (ctx5 TB c v) (ctx2 TB c v (cb6 v))

/-- the unit's body at its own context: once every call's records are forgotten, each member of
the master family holds the next prime's dlog word and its accumulator plus the prime's
contributions, modulo `trunc` -/
theorem one_prime_run (F : Nat) (c : Ctx) (TB : Tables) (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hT : TB.At c)
    (hr : SProp'.holds gDefs (unitFuel F v) c oprow.requires)
    (S : Finset (Nat × Nat × Nat)) (a : Nat × Nat × Nat → ℂ)
    (hS : ∀ x ∈ S, x.2.1 < 2 ^ v "m" ∧ x.2.2 < v "trunc") :
    forgetRest (v "dim") (unitRecs F c TB v)
        (c_eval (body TB v aenv tb) (superOf (v "dim") S a (L0 TB v (dAf TB v)))) =
      forgetRest (v "dim") (unitRecs F c TB v)
        (superOf (v "dim") S a (fun x ↦ oneLab v [] x.1 x.2.1 (dAf1 TB v x.2.1)
          ((x.2.2 + accSum TB v (TB.gr (v "i") ^ dAf1 TB v x.2.1 % TB.pr (v "i")) (v "W4")) %
            v "trunc") 0 0)) := by
  set FL := unitFuel F v with hFL
  have h2 : 2 ≤ FL := unitFuel_two F v
  have N : OPNum v := op_num (FL - 1) c v hv (by rw [Nat.sub_add_cancel (by omega)]; exact hr)
  have Vv : OPVal TB v := op_val (F + ovh v) c TB v hv hT hr
  obtain ⟨hp, hpc, hpl⟩ := op_p FL h2 c TB v hv hT hr
  have hA (c' : Ctx) (x : Ctx) (hx : x.arrs = c'.arrs) (s : String) (n : Nat) :
      x.lookupArr s n = c'.lookupArr s n := by simp only [Ctx.lookupArr, hx]
  unfold unitRecs
  refine one_prime_chain TB v N Vv hp hpl hpc (FL - o1 v) (FL - o2 v) (FL - o3 v) (FL - o4 v)
    (FL - o5 v) (FL - o2 v) aenv tb (ctx1 c v) (ctx1_values c v hv)
    (fun n ↦ (hA c _ rfl "Tanf" n).trans (ht n)) hT (fun α ↦ ?_)
    (ctx2 TB c v (cb2 v)) (ctx2_Values TB c v hv _) (fun α ↦ ?_)
    (ctx3 TB c v) (ctx3_values TB c v hv) (fun n ↦ (hA c _ rfl "Tanf" n).trans (ht n)) hT
    (fun k α ↦ ?_) (ctx3_recBase TB c v)
    (ctx4 c v) (ctx4_values c v hv) (fun n ↦ (hA c _ rfl "Tanf" n).trans (ht n))
    (fun n ↦ (hA c _ rfl "Tbar" n).trans (hb n)) hT (fun α ↦ ?_)
    (ctx5 TB c v) (ctx5_values TB c v hv) (fun n ↦ (hA c _ rfl "Tanf" n).trans (ht n))
    (fun n ↦ (hA c _ rfl "Tbar" n).trans (hb n)) hT (fun m α ↦ ?_)
    (ctx2 TB c v (cb6 v)) (ctx6_Values TB c v hv _) (fun α ↦ ?_) S a hS
  · rw [fuel1 F v]; exact req1 FL c v hv N hr α
  · rw [fuel2 F v]; exact req2 FL h2 c TB v hv hT N hr α
  · rw [fuel3 F TB v k]; exact req3 FL h2 c TB v hv hT N hr k α
  · rw [fuel4 F v]; exact req4 FL h2 c v hv N hr α
  · rw [fuel5 F TB v m]; exact req5 FL h2 c TB v hv hT N hr m α
  · rw [fuel6 F v]; exact req6 FL h2 c TB v hv hT N hr α

end FormalRV.Audit.Gidney2025.OnePrimeFramed
