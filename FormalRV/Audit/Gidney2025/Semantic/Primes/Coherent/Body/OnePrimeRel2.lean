import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Body.OnePrimeRel
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Body.OnePrimeRunC
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Labels.OnePrimeLab5

/-!
# The unit's calls against its master label

This module derives, from the unit's own `requires`, the relations the label lemmas take for each call of
the unit against its master label: `w1_rel` for the first loop, `w3_rel` for the third loop, `w4_rel` for
the fourth loop and `w5_rel` for the reverse third loop.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025.OnePrimeFramed

open HoareDlogTables (Tables)
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.BasisRail
open HoareLoop3Coherent (givenW savedN spanN endN mzB recPosV nRec)
open HoareUnloop3Coherent (recWires recNN recPosW cbFN CWFN lkN owN swN topW allW RWn)
open HoareUnloop3RoundsCells (withU2)
open HoareLoop4Admission (stepSize)

/-- the fourth loop's call values -/
def w4v (v : String → Nat) : String → Nat
  | "tOff" => v "i" * v "primeStride" + v "offL4"
  | "cb" => cb4 v
  | s => v s

section rel2
variable (TB : Tables) (v : String → Nat) (N : OPNum v) (hp : 2 ≤ TB.pr (v "i"))
include N hp

/-- the third loop against the master label -/
theorem w3_rel : L3Rel v (w3v TB v) := by
  have L := w3_layout TB v N hp
  have gr := HoareLoop3FinalReadout.geometry (w3v TB v) L
  have hle := w3_localEnd TB v N
  have hsp := HoareLoop3Coherent.span_eq (w3v TB v) L
  have hmz : mzB (w3v TB v) + (v "ell" + 1) = cb4 v := by rw [← hle]; exact gr.2.1
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, N.pp_top3, N.addr_pp3,
    N.w3D, hmz, gr.2.2, HoareLoop3Coherent.givenW_nodup (w3v TB v) L, w3_given TB v N hp⟩
  · rw [← hle]; exact hsp
  · show (v "W3a" - 2) * v "W3b" ≤ rs v
    unfold rs; omega

/-- the third loop's record span ends before its saved records -/
theorem w3_end : endN (w3v TB v) ≤ w3v TB v "recBase" := by
  have L := w3_layout TB v N hp
  have hsp := HoareLoop3Coherent.span_eq (w3v TB v) L
  show w3v TB v "cb" + spanN (w3v TB v) ≤ w3v TB v "recBase"
  rw [hsp]; exact L.local_before_persistent

/-- the third loop's given records lie in its saved band or its record span -/
theorem w3_given4 (q : Nat) (hq : q ∈ givenW (w3v TB v)) :
    (rb v ≤ q ∧ q < rb v + (v "W3a" - 2) * v "W3b") ∨ (cb3 v ≤ q ∧ q < cb4 v) := by
  have R := w3_rel TB v N hp
  have := R.mz
  rcases w3_given TB v N hp q hq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h.1, by omega⟩

/-- the first loop against the master label -/
theorem w1_rel : L1Rel v (w1v v) (givenW (w3v TB v)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, N.addr_pp1, N.pp_top1, w3_given4 TB v N hp⟩

/-- the fourth loop against the master label -/
theorem w4_rel : L4Rel v (w4v v) (givenW (w3v TB v)) := by
  have hW4 : 0 < v "W4" := by
    rcases Nat.eq_zero_or_pos (v "W4") with h0 | h0
    · have := N.ellW4; rw [h0, Nat.zero_mul] at this; omega
    · exact h0
  have := N.res_pad; have := N.geo.addr_top
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hW4, ?_, N.addr_pp4, N.pp_top4,
    w3_given4 TB v N hp⟩
  show v "resBase" + 3 * (v "W4" * v "w4") ≤ v "top"
  omega

omit N hp in
/-- the reverse loop reads the forward loop's records -/
theorem w5_recw : recWires (withU2 (w5v TB v) 0) = givenW (w3v TB v) := by
  unfold recWires givenW
  have hn : recNN (withU2 (w5v TB v) 0) = nRec (w3v TB v) := by
    show (v "W3a" - 2) * (v "W3b" + v "ell" + 1) = (v "W3a" - 2) * (v "W3b" + (v "ell" + 1))
    rw [Nat.add_assoc]
  have hcbF : cbFN (withU2 (w5v TB v) 0) = cb3 v := by
    show cb5 v - 0 * _ - CWFN (withU2 (w5v TB v) 0) - HoareUnloop3RecordSource.fourthWidth (withU2 (w5v TB v) 0) = cb3 v
    have e1 : CWFN (withU2 (w5v TB v) 0) = HoareLoop3Coherent.spanN v := rfl
    have e2 : HoareUnloop3RecordSource.fourthWidth (withU2 (w5v TB v) 0) = HoareUnloop3RecordSource.fourthWidth v := rfl
    rw [e1, e2, Nat.zero_mul, Nat.sub_zero]
    unfold cb5 cb4; omega
  rw [hn]
  congr 1
  funext t
  unfold recPosW HoareLoop3Coherent.recPosV
  rw [hcbF]
  rfl

/-- the reverse third loop against the master label -/
theorem w5_rel : U3Rel v (w5v TB v) (givenW (w3v TB v)) := by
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

end rel2

#verify_clean w3_rel
#verify_clean w1_rel
#verify_clean w4_rel
#verify_clean w5_rel

end FormalRV.Audit.Gidney2025.OnePrimeFramed
