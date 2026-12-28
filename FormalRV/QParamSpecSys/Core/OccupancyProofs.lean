import FormalRV.QParamSpecSys.Core.Schedule
import FormalRV.Verifier.ProofGate

/-!
# Soundness of the pairwise occupancy check

This module proves the pairwise occupancy check sound, including every index of an inclusive site
range: `occDisjoint_iff_pairwise`, `occDisjoint_overlap_pairs`, `siteExclusive_sound` and
`siteExclusive_overlap_pairs`, with the examples `range_overlap_refused`, `task_sites_expand_range`
and `count_allocation_overlap_refused`. The checking view expands ranges only at the supplied finite
parameter point, so its list size grows with those evaluated widths while the program AST stays
parametric. `occsOf` excludes background extraction and uses representative-loop windows, so it does
not certify every program iteration.
-/

namespace FormalRV.QParamSpecSys.OccupancyProofs

open FormalRV.System.SysProg

/-- Two projected occupancies are separated in time or have no common named site. -/
def Separated (x y : Occ) : Prop :=
  x.2.1 ≤ y.1 ∨ y.2.1 ≤ x.1 ∨ List.Disjoint x.2.2 y.2.2

/-- The Boolean checker decides exactly the pairwise separation property. -/
theorem occDisjoint_iff_pairwise (ws : List Occ) :
    occDisjoint ws = true ↔ ws.Pairwise Separated := by
  induction ws with
  | nil => simp [occDisjoint]
  | cons x xs ih =>
      obtain ⟨s, e, qs⟩ := x
      simp [occDisjoint, List.pairwise_cons, ih, Separated, List.disjoint_right, or_assoc]

/-- Overlap eliminates both temporal alternatives, leaving disjoint sites. -/
theorem separated_overlap {x y : Occ} (h : Separated x y)
    (hxy : x.1 < y.2.1) (hyx : y.1 < x.2.1) : List.Disjoint x.2.2 y.2.2 := by
  rcases h with h | h | h
  · omega
  · omega
  · exact h

/-- Every later overlapping occupancy is disjoint from the head occupancy. -/
theorem occDisjoint_head {x y : Occ} {rest : List Occ}
    (h : occDisjoint (x :: rest) = true) (hy : y ∈ rest)
    (hxy : x.1 < y.2.1) (hyx : y.1 < x.2.1) : List.Disjoint x.2.2 y.2.2 :=
  separated_overlap ((List.pairwise_cons.mp (occDisjoint_iff_pairwise _ |>.mp h)).1 y hy)
    hxy hyx

/-- Acceptance applies to every pair in list order, including pairs below the head. -/
theorem occDisjoint_overlap_pairs {ws : List Occ} (h : occDisjoint ws = true) :
    ws.Pairwise (fun x y ↦
      x.1 < y.2.1 → y.1 < x.2.1 → List.Disjoint x.2.2 y.2.2) :=
  (occDisjoint_iff_pairwise ws |>.mp h).imp (fun hxy ↦ separated_overlap hxy)

/-- The actual program checker implies separation of its projected occupancies. -/
theorem siteExclusive_sound {P : SysParams} {env : String → Nat} {p : SysProg}
    (h : siteExclusive P env p = true) : (occsOf P env p).Pairwise Separated :=
  (occDisjoint_iff_pairwise _).mp h

/-- The same connection states the overlapping-pair guarantee directly. -/
theorem siteExclusive_overlap_pairs {P : SysParams} {env : String → Nat} {p : SysProg}
    (h : siteExclusive P env p = true) :
    (occsOf P env p).Pairwise (fun x y ↦
      x.1 < y.2.1 → y.1 < x.2.1 → List.Disjoint x.2.2 y.2.2) :=
  occDisjoint_overlap_pairs h

/-- Inclusive membership of an ordinary operand, treating an omitted `hi` as a singleton. -/
def inSiteRange (env : String → Nat) (q : Reg × Nat) (s : Site) : Prop :=
  q.1 = s.reg ∧ s.idx.eval env ≤ q.2 ∧ q.2 ≤ (s.hi.getD s.idx).eval env

/-- Membership in the expanded ordinary operand list is exactly inclusive range membership. -/
theorem mem_siteKeysAt_one (env : String → Nat) (q : Reg × Nat) (s : Site) :
    q ∈ siteKeysAt env 1 s ↔ inSiteRange env q s := by
  obtain ⟨r, i⟩ := q
  obtain ⟨sr, lo, hi, pauli⟩ := s
  cases hi with
  | none =>
      simp [siteKeysAt, inSiteRange]
      omega
  | some hi =>
      simp only [siteKeysAt, inSiteRange, Option.getD_some, List.mem_map, List.mem_range]
      constructor
      · rintro ⟨j, hj, heq⟩
        simp only [Prod.mk.injEq] at heq
        exact ⟨heq.1.symm, by omega, by omega⟩
      · rintro ⟨hr, hlo, hhi⟩
        refine ⟨i - lo.eval env, ?_, ?_⟩
        · omega
        · simp only [Prod.mk.injEq]
          exact ⟨hr.symm, by omega⟩

private def rangeTiming : SysParams := ⟨1, 1, 1, 1, 1, 1, 1, 1⟩
private def rangeEnv : String → Nat := fun _ ↦ 0
private def rangeMeasure : SysOp :=
  { kind := .measure 0, qubits := [⟨.data, .lit 0, some (.lit 2), none⟩]
    startAt := ⟨.lit 0, .ns⟩ }
private def singleMeasure : SysOp :=
  { kind := .measure 0, qubits := [Site.dataAt (.lit 1)]
    startAt := ⟨.lit 0, .ns⟩ }
private def rangeProgram : SysProg := .seq (.op rangeMeasure) (.op singleMeasure)

/-- The checker rejects simultaneous measurements of a shared range element even when their
base indices differ. Both declarations contain physical data qubit 1. -/
theorem range_overlap_refused :
    siteExclusive rangeTiming rangeEnv rangeProgram = false ∧
    windows rangeTiming rangeEnv rangeProgram =
      [(0, 1, rangeMeasure), (0, 1, singleMeasure)] ∧
    (∃ s ∈ rangeMeasure.qubits, inSiteRange rangeEnv (.data, 1) s) ∧
    (∃ s ∈ singleMeasure.qubits, inSiteRange rangeEnv (.data, 1) s) := by
  simp [siteExclusive, occsOf, windows, windows.go, rangeProgram, rangeMeasure, singleMeasure,
    rangeTiming, inSiteRange, Time.toNs, nexpr_eval,
    opHoldNsAt, opHoldNs, occDisjoint, Site.dataAt, operandKeysAt, siteKeysAt]

/-- Scheduling tasks use the same expansion, retaining the shared interior physical qubit. -/
theorem task_sites_expand_range :
    (.data, 1) ∈ (Sched.taskOfOp rangeTiming rangeEnv 0 0 rangeMeasure).sites ∧
    (.data, 1) ∈ (Sched.taskOfOp rangeTiming rangeEnv 1 0 singleMeasure).sites := by
  decide

private def countAllocation : SysOp :=
  { kind := .requestAncilla (.lit 2), qubits := [Site.dataAt (.lit 0)]
    startAt := ⟨.lit 0, .ns⟩ }

/-- A count-only allocation reserves its whole reset range, even without an explicit `hi`. -/
theorem count_allocation_overlap_refused :
    siteExclusive rangeTiming rangeEnv (.seq (.op countAllocation) (.op singleMeasure)) = false ∧
    (.data, 1) ∈ (Sched.taskOfOp rangeTiming rangeEnv 0 0 countAllocation).sites := by
  simp [siteExclusive, occsOf, windows, windows.go, countAllocation, singleMeasure,
    rangeTiming, Time.toNs, nexpr_eval,
    opHoldNsAt, opHoldNs, occDisjoint, Site.dataAt, operandKeysAt, siteKeysAt,
    Sched.taskOfOp, Sched.siteKeys]

#verify_clean occDisjoint_iff_pairwise
#verify_clean separated_overlap
#verify_clean occDisjoint_head
#verify_clean occDisjoint_overlap_pairs
#verify_clean siteExclusive_sound
#verify_clean siteExclusive_overlap_pairs
#verify_clean mem_siteKeysAt_one
#verify_clean range_overlap_refused
#verify_clean task_sites_expand_range
#verify_clean count_allocation_overlap_refused

end FormalRV.QParamSpecSys.OccupancyProofs
