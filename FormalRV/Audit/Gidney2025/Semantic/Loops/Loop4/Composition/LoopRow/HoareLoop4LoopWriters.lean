import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.LoopRow.HoareLoop4LoopFamily
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.LoopRow.HoareLoop4LoopCoherent

/-!
# Fourth-loop invariant as the parsed input and output writers

This module identifies the fourth-loop invariant with the literal parsed input and output writers.
`input_basis` and `output_basis` read the writers' labels, `accumulator_eq_prefix` relates the output
accumulator to the prefix sum, and `source_input_mem` and `source_output_mem` give the named wires.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace FormalRV.Audit.Gidney2025.HoareLoop4LoopWriters

open HoareDlogTables (Tables)

open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.QParamSpec.CallFrame (writerCells_tensor)
open ResourceProof (gDefs)
open HoareLoop4Admission (LoopGuard stepValues stepSize prefixAccumulator)
open HoareLoop4StepCells (fuel rail0 rail1 ppZ resW)
open HoareLoop4Window (withSpectator)
open HoareLoop4LoopCells (family input output)
open HoareLoop4LoopFamily (context values context_values family_mem)
open HoareLoop4Family (Index indices mem_indices outputCells)
open HoareLoop4StepCoherent (lab0)
open HoareLoop4LoopLabels (accumulator label lab0_zero_records lab0_meets_output lab0_off_output)
open HoareLoop4LoopCoherent (step_layout trunc_pos)

theorem input_cells_split (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (p : Nat × Bool) :
    p ∈ writerCells gDefs F c input ↔ p ∈ outputCells v (v "acc0") (v "res") ∨
      p ∈ zeroBandCells (v "cb") (v "W4" * stepSize v) := by
  rw [HoareLoop4LoopCells.input_cells F c v hv]
  simp only [outputCells, rail0, rail1, ppZ, resW, List.mem_append]
  tauto

theorem output_cells_mem (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (ht : 0 < v "trunc") (p : Nat × Bool) :
    p ∈ writerCells gDefs F c output ↔
      p ∈ outputCells v (prefixAccumulator F c v (v "W4")) (v "res") := by
  rw [HoareLoop4LoopCells.output_cells F c v hv ht]
  simp only [outputCells, rail0, rail1, ppZ, resW, List.mem_append]
  tauto

theorem windows_pos (v : String → Nat) (h : LoopGuard v) : 0 < v "W4" := by
  have hw := h.2.2.1
  by_contra hn
  have hz : v "W4" = 0 := by omega
  rw [hz, Nat.zero_mul] at hw
  omega

theorem basis_from_cells (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (h : LoopGuard v) (htp : 0 < v "trunc") (w : Writer)
    (hw : isBasisWriter w = true) (z a r : Nat) (hz : c.lookupVar "z" = (z : ℂ))
    (hzb : z < 2 ^ v "cb")
    (hcontains : ∀ p ∈ outputCells v a r, p ∈ writerCells gDefs F c w)
    (hmeets : ∀ p ∈ writerCells gDefs F c w, lab0 v (fun q ↦ z.testBit q) a r p.1 = p.2) :
    basisOf gDefs F c (withSpectator w) (fun _ ↦ false) =
      lab0 v (fun q ↦ z.testBit q) a r := by
  rw [HoareLoop4Family.withSpectator_basis, HoareLoop4Family.spectator_basis F c v hv z hz hzb,
    basisOf_eq_foldl _ _ _ _ hw]
  funext q
  rw [foldl_setAt_cells _ _ _ hmeets]
  split_ifs with hq
  · rfl
  · apply (lab0_off_output v (step_layout v h htp 0 (windows_pos v h)) z a r q hzb ?_).symm
    intro hm
    obtain ⟨p, hp, he⟩ := List.mem_map.mp hm
    exact hq (List.mem_map.mpr ⟨p, hcontains p hp, he⟩)

theorem input_basis (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (h : LoopGuard v) (htp : 0 < v "trunc") (z : Nat)
    (hz : c.lookupVar "z" = (z : ℂ)) (hzb : z < 2 ^ v "cb") :
    basisOf gDefs F c (withSpectator input) (fun _ ↦ false) =
      lab0 v (fun q ↦ z.testBit q) (v "acc0") (v "res") := by
  apply basis_from_cells F c v hv h htp input rfl z _ _ hz hzb
  · intro p hp
    exact (input_cells_split F c v hv p).mpr (Or.inl hp)
  · intro p hp
    have hl := step_layout v h htp 0 (windows_pos v h)
    rcases (input_cells_split F c v hv p).mp hp with ho | hr
    · exact lab0_meets_output v hl z _ _ hzb p ho
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
      exact lab0_zero_records v hl z _ _ _ hzb (Nat.le_add_right _ _)

theorem output_basis (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (h : LoopGuard v) (htp : 0 < v "trunc") (z : Nat)
    (hz : c.lookupVar "z" = (z : ℂ)) (hzb : z < 2 ^ v "cb") :
    basisOf gDefs F c (withSpectator output) (fun _ ↦ false) =
      lab0 v (fun q ↦ z.testBit q) (prefixAccumulator F c v (v "W4")) (v "res") := by
  apply basis_from_cells F c v hv h htp output rfl z _ _ hz hzb
  · intro p hp
    exact (output_cells_mem F c v hv (trunc_pos v h htp) p).mpr hp
  · intro p hp
    exact lab0_meets_output v (step_layout v h htp 0 (windows_pos v h)) z _ _ hzb p
      ((output_cells_mem F c v hv (trunc_pos v h htp) p).mp hp)

theorem accumulator_eq_prefix (F : Nat) (c : Ctx) (T : Tables) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (hT : T.At c) (p : Index) (hp : p ∈ indices v) :
    ∀ j, accumulator T v p j =
      prefixAccumulator (fuel F v) (context c p) (values v p) j
  | 0 => by
    exact (HoareLoop4Admission.prefix_accumulator_zero (fuel F v) (context c p) (values v p)
      ((mem_indices v p).mp hp).2.2).symm
  | j + 1 => by
    have hc := HoareLoop4StepContract.contribution_value F
      (HoareLoop4Admission.stepCtx (context c p) (values v p) j 0)
      (stepValues (values v p) j 0)
      (HoareLoop4Admission.step_values _ _ j 0 (context_values c v p hv)) T hT
    change SExpr.evalF gDefs (fuel F v)
        (HoareLoop4Admission.stepCtx (context c p) (values v p) j 0)
        HoareLoop4Admission.lookupBody = (HoareLoop4StepContract.contribution T
          (stepValues v j 0) p.2.1 : ℂ) at hc
    rw [HoareLoop4Admission.lookup_step_context] at hc
    have hs := HoareLoop4Admission.prefix_accumulator_succ
      (fuel F v) (context c p) (values v p) j
    rw [hc, toN_natCast] at hs
    simpa only [accumulator, accumulator_eq_prefix F c T v hv hT p hp j] using! hs

theorem output_below (v : String → Nat) (h : LoopGuard v) (htp : 0 < v "trunc") (a r : Nat) :
    ∀ p ∈ outputCells v a r, p.1 < v "cb" := by
  have ht := HoareLoop4Family.output_cells_below (stepValues v 0 0)
    (step_layout v h htp 0 (windows_pos v h)) a r
  simpa only [outputCells, stepValues, Nat.zero_mul, Nat.add_zero] using! ht

theorem input_wires_mem (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (h : LoopGuard v) (htp : 0 < v "trunc") (q : Nat) :
    q ∈ Writer.wires gDefs F c (withSpectator input) ↔
      q < v "cb" + v "W4" * stepSize v := by
  rw [HoareLoop4Family.withSpectator_wires, wires_range_zero _ _ _ _ _
    (valN_var _ _ _ _ _ (hv "cb")), List.mem_append, List.mem_range,
    ← writerCells_map_fst _ _ _ _ rfl]
  constructor
  · rintro (hq | hq)
    · omega
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      rcases (input_cells_split F c v hv p).mp hp with ho | hr
      · have := output_below v h htp _ _ p ho
        omega
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
        have hk := List.mem_range.mp hk
        dsimp only
        omega
  · intro hq
    by_cases hc : q < v "cb"
    · exact Or.inl hc
    · right
      refine List.mem_map.mpr ⟨(q, false), ?_, rfl⟩
      apply (input_cells_split F c v hv _).mpr
      right
      exact List.mem_map.mpr ⟨q - v "cb", List.mem_range.mpr (by omega), by
        simp only [Prod.mk.injEq, and_true]; omega⟩

theorem output_wires_mem (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (h : LoopGuard v) (htp : 0 < v "trunc") (q : Nat) :
    q ∈ Writer.wires gDefs F c (withSpectator output) ↔ q < v "cb" := by
  rw [HoareLoop4Family.withSpectator_wires, wires_range_zero _ _ _ _ _
    (valN_var _ _ _ _ _ (hv "cb")), List.mem_append, List.mem_range,
    ← writerCells_map_fst _ _ _ _ rfl]
  constructor
  · rintro (hq | hq)
    · exact hq
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      exact output_below v h htp _ _ p ((output_cells_mem F c v hv (trunc_pos v h htp) p).mp hp)
  · exact Or.inl

theorem source_input_mem (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (h : LoopGuard v) (htp : 0 < v "trunc") (q : Nat) :
    q ∈ Ket.wires gDefs F c (family input) ↔ q < v "cb" + v "W4" * stepSize v := by
  rw [family_mem F c v hv]
  constructor
  · rintro ⟨p, hp, hq⟩
    exact (input_wires_mem F _ (values v p) (context_values c v p hv) h htp q).mp hq
  · intro hq
    refine ⟨(0, 0, 0), (mem_indices v _).mpr
      ⟨Nat.two_pow_pos _, Nat.two_pow_pos _, trunc_pos v h htp⟩, ?_⟩
    exact (input_wires_mem F _ (values v _) (context_values c v _ hv) h htp q).mpr hq

theorem source_output_mem (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (h : LoopGuard v) (htp : 0 < v "trunc") (q : Nat) :
    q ∈ Ket.wires gDefs F c (family output) ↔ q < v "cb" := by
  rw [family_mem F c v hv]
  constructor
  · rintro ⟨p, hp, hq⟩
    exact (output_wires_mem F _ (values v p) (context_values c v p hv) h htp q).mp hq
  · intro hq
    refine ⟨(0, 0, 0), (mem_indices v _).mpr
      ⟨Nat.two_pow_pos _, Nat.two_pow_pos _, trunc_pos v h htp⟩, ?_⟩
    exact (output_wires_mem F _ (values v _) (context_values c v _ hv) h htp q).mpr hq

#verify_clean input_cells_split
#verify_clean output_cells_mem
#verify_clean basis_from_cells
#verify_clean input_basis
#verify_clean output_basis
#verify_clean accumulator_eq_prefix
#verify_clean source_input_mem
#verify_clean source_output_mem

end FormalRV.Audit.Gidney2025.HoareLoop4LoopWriters
