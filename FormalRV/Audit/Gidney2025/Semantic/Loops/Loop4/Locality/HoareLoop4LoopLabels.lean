import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Locality.HoareLoop4StepRecordConsume
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.HoareLoop4LoopAdmission

/-!
# Coherent family labels of the fourth loop

This module gives the coherent family invariant for the fourth loop, before binding its source writer.
`accumulator` and `label` are a member's accumulator and label and `canon` its canonical reading
(`canon_mem`); `inputLabel_canon` and `outputLabel_canon` read the step's labels canonically, and
`lab0_meets_output` and `lab0_off_output` relate the label to the output cells.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareLoop4LoopLabels

open HoareDlogTables (Tables)

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs)
open HoareLoop4Family (Index indices mem_indices)
open HoareLoop4Admission (stepValues stepSize prefixAccumulator)
open HoareLoop4StepCoherent (lab0)
open HoareLoop4StepContract (contribution)
open HoareLoop4StepCells (fuel)

noncomputable def accumulator (T : Tables) (v : String → Nat) (p : Index) : Nat → Nat
  | 0 => p.2.2
  | j + 1 => (accumulator T v p j + contribution T (stepValues v j 0) p.2.1) % v "trunc"

def label (v : String → Nat) (p : Index) (a : Nat) : Nat → Bool :=
  lab0 v (fun q ↦ p.1.testBit q) a p.2.1

noncomputable def canon (T : Tables) (v : String → Nat) (p : Index) (j : Nat) : Index :=
  (p.1, p.2.1, accumulator T v p j)

theorem accumulator_lt (T : Tables) (v : String → Nat) (p : Index) (hp : p ∈ indices v)
    (ht : 0 < v "trunc") : ∀ j, accumulator T v p j < v "trunc"
  | 0 => ((mem_indices v p).mp hp).2.2
  | _ + 1 => Nat.mod_lt _ ht

theorem canon_mem (T : Tables) (v : String → Nat) (p : Index) (hp : p ∈ indices v)
    (ht : 0 < v "trunc") (j : Nat) : canon T v p j ∈ indices (stepValues v j 0) := by
  obtain ⟨hz, hr, ha⟩ := (mem_indices v p).mp hp
  apply (mem_indices _ _).mpr
  refine ⟨?_, hr, accumulator_lt T v p hp ht j⟩
  exact hz.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))

theorem lab0_stepValues (v : String → Nat) (z a r j b : Nat) (hz : z < 2 ^ v "cb") :
    lab0 (stepValues v j b) (fun q ↦ z.testBit q) a r =
      lab0 v (fun q ↦ z.testBit q) a r := by
  funext q
  have hs : stepSize (stepValues v j b) = stepSize v := rfl
  simp only [lab0, hs,
    show stepValues v j b "accBase" = v "accBase" from rfl,
    show stepValues v j b "f" = v "f" from rfl,
    show stepValues v j b "resBase" = v "resBase" from rfl,
    show stepValues v j b "W4" = v "W4" from rfl,
    show stepValues v j b "w4" = v "w4" from rfl,
    show stepValues v j b "addrBase" = v "addrBase" from rfl,
    show stepValues v j b "ppBase" = v "ppBase" from rfl,
    show stepValues v j b "cb" = v "cb" + j * stepSize v from rfl]
  by_cases hq : q < v "cb"
  · have h0 : ¬ (v "cb" ≤ q ∧ q < v "cb" + stepSize v) := by omega
    have h1 : ¬ (v "cb" + j * stepSize v ≤ q ∧
        q < v "cb" + j * stepSize v + stepSize v) := by omega
    simp only [h0, h1, if_false]
  · have hzq : z.testBit q = false := Nat.testBit_eq_false_of_lt
      (hz.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    simp only [hzq, ite_self]

theorem inputLabel_canon (T : Tables) (v : String → Nat) (p : Index) (hp : p ∈ indices v) (j : Nat) :
    HoareLoop4StepConsume.inputLabel (stepValues v j 0) (canon T v p j) =
      label v p (accumulator T v p j) :=
  lab0_stepValues v p.1 _ p.2.1 j 0 ((mem_indices v p).mp hp).1

theorem outputLabel_canon (T : Tables) (v : String → Nat) (p : Index) (hp : p ∈ indices v) (j : Nat) :
    HoareLoop4StepConsume.outputLabel T (stepValues v j 0) (canon T v p j) =
      label v p (accumulator T v p (j + 1)) :=
  lab0_stepValues v p.1 _ p.2.1 j 0 ((mem_indices v p).mp hp).1

theorem lab0_zero_records (v : String → Nat)
    (h : HoareLoop4StepCells.Layout (stepValues v 0 0))
    (z a r q : Nat) (hz : z < 2 ^ v "cb") (hq : v "cb" ≤ q) :
    lab0 v (fun k ↦ z.testBit k) a r q = false := by
  rw [← lab0_stepValues v z a r 0 0 hz]
  have hz' : z < 2 ^ stepValues v 0 0 "cb" := by
    simpa only [stepValues, Nat.zero_mul, Nat.add_zero] using hz
  by_cases hb : q < stepValues v 0 0 "cb" + stepSize (stepValues v 0 0)
  · exact HoareLoop4StepCoherent.lab0_rec _ _ _ _ h q
      ⟨by simpa only [stepValues, Nat.zero_mul, Nat.add_zero] using hq, hb⟩
  · exact HoareLoop4StepRecordConsume.lab0_zero_above _ h z a r q hz' (by omega)

theorem lab0_meets_output (v : String → Nat)
    (h : HoareLoop4StepCells.Layout (stepValues v 0 0))
    (z a r : Nat) (hz : z < 2 ^ v "cb") :
    ∀ p ∈ HoareLoop4Family.outputCells v a r,
      lab0 v (fun q ↦ z.testBit q) a r p.1 = p.2 := by
  intro p hp
  have hp' : p ∈ HoareLoop4Family.outputCells (stepValues v 0 0) a r := hp
  have hm := HoareLoop4Family.lab0_meets_state _ h (fun q ↦ z.testBit q) a r p
    ((HoareLoop4Family.state_output_split _ a r p).mpr (Or.inl hp'))
  rw [lab0_stepValues v z a r 0 0 hz] at hm
  exact hm

theorem lab0_off_output (v : String → Nat)
    (h : HoareLoop4StepCells.Layout (stepValues v 0 0))
    (z a r q : Nat) (hz : z < 2 ^ v "cb")
    (hq : q ∉ (HoareLoop4Family.outputCells v a r).map Prod.fst) :
    lab0 v (fun k ↦ z.testBit k) a r q = z.testBit q := by
  by_cases hs : q ∈ (HoareLoop4Window.state v r a 0).map Prod.fst
  · obtain ⟨p, hp, he⟩ := List.mem_map.mp hs
    have hr := ((HoareLoop4Family.state_output_split v a r p).mp hp).resolve_left
      (fun hh ↦ hq (List.mem_map.mpr ⟨p, hh, he⟩))
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
    dsimp only at he
    subst q
    rw [lab0_zero_records v h z a r _ hz (Nat.le_add_right _ _)]
    exact (Nat.testBit_eq_false_of_lt
      (hz.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)))).symm
  · exact HoareLoop4StepCoherent.lab0_out v _ _ _ q
      (HoareLoop4Family.outside_of_not_state v a r q hs)
#verify_clean accumulator_lt
#verify_clean canon_mem
#verify_clean lab0_stepValues
#verify_clean inputLabel_canon
#verify_clean outputLabel_canon
#verify_clean lab0_zero_records
#verify_clean lab0_meets_output
#verify_clean lab0_off_output

end FormalRV.Audit.Gidney2025.HoareLoop4LoopLabels
