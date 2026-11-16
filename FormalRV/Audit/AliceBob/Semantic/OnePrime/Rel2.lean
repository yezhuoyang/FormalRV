import FormalRV.Audit.AliceBob.Semantic.OnePrime.Rel
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Body.OnePrimeRel2

/-!
# The unit's calls against its master label

This module derives, from the `abOnePrime` unit's own `requires` read as `ABNum`, the relations the label
lemmas take for each call of the unit against its master label: `w1_rel` for the first loop, `w3_rel` for
the third loop and `w5_rel` for the reverse third loop, with the third loop's span and record positions
(`w3_end`, `w3_given4`). It follows Gidney2025's `OnePrimeRel2`.

The three calls are `gOnePrime`'s, on the same arguments and record bands, so the call values are
Gidney2025's `w1v`, `w3v` and `w5v` and the relations are its structures `L1Rel`, `L3Rel` and `U3Rel`.
The reverse loop reads the forward loop's records by Gidney2025's `w5_recw`, which takes no hypothesis.
None of the three relations reads the bound of `W3a*w3` against `cl` or the fourth loop's window.

The fourth loop's relation is not stated here. Gidney2025's `w4_rel` relates the call values `w4v v`,
at which the fourth loop's row requires `ell + 1 ≤ W4*w4`; this unit's `requires` gives that row's
`requires` at the call values with `ell - 1` (`ReqCall4`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.AliceBob.Semantic.OnePrime

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.OnePrimeFramed
open HoareDlogTables (Tables)
open HoareLoop3Coherent (givenW savedN spanN endN mzB recPosV nRec)
open HoareUnloop3Coherent (recWires recNN recPosW cbFN CWFN lkN owN swN topW allW RWn)
open HoareUnloop3RoundsCells (withU2)

/-- the third loop against the master label -/
theorem w3_rel (TB : Tables) (v : String → Nat) (N : ABNum v) (hp : 2 ≤ TB.pr (v "i")) :
    L3Rel v (w3v TB v) := by
  have L := w3_layout TB v N hp
  have gr := HoareLoop3FinalReadout.geometry (w3v TB v) L
  have hle := w3_localEnd TB v
  have hsp := HoareLoop3Coherent.span_eq (w3v TB v) L
  have hmz : mzB (w3v TB v) + (v "ell" + 1) = cb4 v := by rw [← hle]; exact gr.2.1
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, N.pp_top3, N.addr_pp3,
    N.w3D, hmz, gr.2.2, HoareLoop3Coherent.givenW_nodup (w3v TB v) L, w3_given TB v N hp⟩
  · rw [← hle]; exact hsp
  · show (v "W3a" - 2) * v "W3b" ≤ rs v
    unfold rs; omega

/-- the third loop's record span ends before its saved records -/
theorem w3_end (TB : Tables) (v : String → Nat) (N : ABNum v) (hp : 2 ≤ TB.pr (v "i")) :
    endN (w3v TB v) ≤ w3v TB v "recBase" := by
  have L := w3_layout TB v N hp
  have hsp := HoareLoop3Coherent.span_eq (w3v TB v) L
  show w3v TB v "cb" + spanN (w3v TB v) ≤ w3v TB v "recBase"
  rw [hsp]; exact L.local_before_persistent

/-- the third loop's given records lie in its saved band or its record span -/
theorem w3_given4 (TB : Tables) (v : String → Nat) (N : ABNum v) (hp : 2 ≤ TB.pr (v "i")) (q : Nat)
    (hq : q ∈ givenW (w3v TB v)) :
    (rb v ≤ q ∧ q < rb v + (v "W3a" - 2) * v "W3b") ∨ (cb3 v ≤ q ∧ q < cb4 v) := by
  have R := w3_rel TB v N hp
  have := R.mz
  rcases w3_given TB v N hp q hq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h.1, by omega⟩

/-- the first loop against the master label -/
theorem w1_rel (TB : Tables) (v : String → Nat) (N : ABNum v) (hp : 2 ≤ TB.pr (v "i")) :
    L1Rel v (w1v v) (givenW (w3v TB v)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, N.addr_pp1, N.pp_top1, w3_given4 TB v N hp⟩

/-- the reverse third loop against the master label -/
theorem w5_rel (TB : Tables) (v : String → Nat) (N : ABNum v) (hp : 2 ≤ TB.pr (v "i")) :
    U3Rel v (w5v TB v) (givenW (w3v TB v)) := by
  have g := N.geo
  have := g.res_help; have := N.resW
  have hRW := HoareUnloop3Coherent.RWn_cases (w5v TB v)
  have htop : topW (w5v TB v) = u3W v := by
    show (v "W3a" - 2) * (2 * v "W3b" * (2 * (2 ^ (2 * v "w3") - 2 * v "w3" - 1) + 5 * v "ell" +
      5 + 2 * (2 ^ v "w3" - v "w3" - 1))) + (2 * v "ell" + 2 + 2 * (2 ^ v "w3" - v "w3" - 1)) =
      u3W v
    unfold u3W; omega
  have hc6 := cb6_end v
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, N.W3a2, w5_recw TB v,
    HoareLoop3Coherent.givenW_nodup (w3v TB v) (w3_layout TB v N hp),
    fun q hq ↦ w3_given4 TB v N hp q hq, ?_, ?_, ?_, N.pp_top3, N.addr_pp3, N.w3D⟩
  · show cb4 v ≤ cb5 v; unfold cb5; omega
  · show cb5 v + topW (w5v TB v) ≤ v "cb" + pW v
    rw [htop]; unfold cb6 at hc6; omega
  · show v "resBase" + 3 * RWn (w5v TB v) ≤ v "helpBase"
    rcases hRW with h | h <;> rw [h] <;>
      first
      | (show v "resBase" + 3 * (v "ell" + 1) ≤ v "helpBase"; omega)
      | (show v "resBase" + 3 * (v "W3b" * v "w3") ≤ v "helpBase"; omega)

#verify_clean w3_rel
#verify_clean w3_end
#verify_clean w3_given4
#verify_clean w1_rel
#verify_clean w5_rel

end FormalRV.Audit.AliceBob.Semantic.OnePrime
