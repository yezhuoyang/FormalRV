import FormalRV.Audit.AliceBob.Semantic.OnePrime.ReqUnit
import FormalRV.Audit.AliceBob.Semantic.OnePrime.ChainRests

/-!
# The records the `abOnePrime` unit's calls forget

The body of `abOnePrime` is run on its master family up to the records its calls forget, Gidney2025's
list `unitRecs` at the unit's own call contexts. This module shows that every wire of that list is one of
this prime's records: a wire of the prime's record band `[cb, cb + pW)` or of its saved band
`[rb, rb + rs)` (`unitRecs_mem`). It follows the lemma `unitRecs_mem` of Gidney2025's
`OnePrimeRow/OnePrimeRowFinal`, with each call's `requires` taken from this unit's `requires` by
`unit_req`.

The first loop and the two reduction gadgets forget the bands Gidney2025's `rest1`, `rest2` and `rest6`
state, the third loop forgets wires of its record span `[cb3, cb4)` (`rest3` of `ChainRests`), and its
given records lie where `w3_given4` puts them. The reverse third loop forgets wires of its record band
`[cb5, cb6)` only (`rest5` of `ChainRests`). The two swaps forget nothing, and the fourth loop's records
are the band `[cb4, cb5)`, whose width does not read `ell`. The four `requires` read here (the first
loop's, the two reduction gadgets' and the reverse third loop's) and the two band lemmas read neither of
the two bounds that `ABNum` weakens (`W3a*w3 ≤ cl + 1`, `ell ≤ W4*w4`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.AliceBob.Semantic.OnePrime

open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.OnePrimeFramed
open HoareDlogTables (Tables)
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open ResourceProof (gDefs)
open HoareLoop4Admission (stepSize)

/-- every record the unit's calls forget is this prime's: a wire of its record band or of its
saved band -/
theorem unitRecs_mem (F : Nat) (c : Ctx) (TB : Tables) (v : String → Nat) (aenv : ArrEnv)
    (tb : Nat → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hT : TB.At c)
    (hr : SProp'.holds gDefs (unitFuel F v) c abrow.requires)
    (w : Nat) (hw : w ∈ unitRecs F c TB v) :
    (v "cb" ≤ w ∧ w < v "cb" + pW v) ∨ (rb v ≤ w ∧ w < rb v + rs v) := by
  have U := unit_req F c TB v hv hT hr
  have N := U.num
  obtain ⟨hp, -, -⟩ := U.prime
  have g := N.geo
  have hc := cb6_end v
  have hcs : v "cb" ≤ cb2 v ∧ cb2 v ≤ cb3 v ∧ cb3 v ≤ cb4 v ∧ cb4 v ≤ cb5 v ∧ cb5 v ≤ cb6 v := by
    exact ⟨by unfold cb2; omega, by unfold cb3; omega, by unfold cb4; omega, by unfold cb5; omega,
      by unfold cb6; omega⟩
  have hrs : rs v = (v "W3a" - 2) * v "W3b" + 2 := rfl
  have hband : v "W4" * stepSize (w4v v) = HoareUnloop3RecordSource.fourthWidth v := rfl
  have h45 : cb5 v = cb4 v + HoareUnloop3RecordSource.fourthWidth v := rfl
  unfold unitRecs allRecs at hw
  simp only [List.mem_append, List.not_mem_nil, or_false] at hw
  rcases hw with h | h | h | h | h | h | h
  · have := rest6 _ (ctx2 TB c v (cb6 v)) v _ (ctx6_Values TB c v hv _) U.unreduce w h
    omega
  · rcases w3_given4 TB v N hp w h with h' | h' <;> omega
  · have := (rest5 _ (ctx5 TB c v) TB v N hp aenv tb (ctx5_values TB c v hv)
      (fun n ↦ by simpa [ctx5, Ctx.withVar, Ctx.lookupArr] using! ht n)
      (fun n ↦ by simpa [ctx5, Ctx.withVar, Ctx.lookupArr] using! hb n) hT U.unloop3 w h).1
    omega
  · rw [HoareAddNoCarryCoherent.mem_recs] at h
    obtain ⟨k, hk, rfl⟩ := h
    omega
  · have := rest3 TB v N hp w h
    omega
  · have := rest2 _ (ctx2 TB c v (cb2 v)) v _ (ctx2_Values TB c v hv _) U.reduce w h
    omega
  · have := rest1 _ (ctx1 c v) v (ctx1_values c v hv) U.loop1 w h
    omega

#verify_clean unitRecs_mem

end FormalRV.Audit.AliceBob.Semantic.OnePrime
