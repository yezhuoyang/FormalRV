import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Lowering.HoareLoop3A2Family
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3WriterAlgebra

/-!
# Pointwise admission of the A2 candidate's spectator family

This module proves the pointwise admission of the A2 candidate's spectator family. `withSpectator` prepends
the spectator word `z` over the whole register to a writer, and `input_shape` identifies
`HoareLoop3A2Family.input` as the step writer with that spectator. The original basis writer supplies the
declared cells and the leading spectator word supplies its otherwise untouched wires (`spectator_basis`);
`input_meets` shows that the input meets every cell of the step state. No relation between different
amplitudes is assumed.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
set_option maxErrors 8

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2Input

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.BasisRail
open HoareLoop3LookupContract (StepLayout)
open HoareLoop3State
open HoareLoop1CopyCells (wordCells)
open HoareAddNoCarry
open ResourceProof (gDefs)

def withSpectator : Writer → Writer
  | .tensor l r => (withSpectator l).tensor r
  | w => (Writer.ketE (.var "z") (.range .q (.lit 0) (.var "dim"))).tensor w

theorem input_shape : HoareLoop3A2Family.input =
    withSpectator HoareLoop3StepWriters.input := rfl

theorem spectator_basis (F : Nat) (c : Ctx) (w : Writer) (g : BasisFn) :
    basisOf gDefs F c (withSpectator w) g = basisOf gDefs F c w
      (basisOf gDefs F c (.ketE (.var "z") (.range .q (.lit 0) (.var "dim"))) g) := by
  induction w with
  | tensor l r ih _ => simp only [withSpectator, basisOf, ih]
  | ketE _ _ | ketConst _ _ | ketPlus _ | ketMinus _ => rfl

theorem state_consistent (v : String → Nat) (h : StepLayout v) (x y ad b : Nat) :
    Consistent (state v true x y ad b) := by
  have hd := h.dlog_residue
  have hr := h.residue_helper
  have hh := h.helper_address
  have ha := h.address_product
  have hp := h.product_records
  have hpc : v "ppBase" ≤ v "cb" := Nat.le_trans (Nat.le_add_right _ _) hp
  have hs := h.arithmetic.scratch_before_slot
  have hb := record_end v
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  simp only [Nat.add_mul, Nat.one_mul] at hd hr
  intro p hm q hn he
  simp only [state, data, HoareModAddBackPlacement.output, HoareModAddBackPlacement.data,
    dataCellsAt, dataCells, rail, rider, registers, controls, address, products, records,
    wordCells, zeroBandCells, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
    List.map_append, List.map_map, Function.comp_def, List.not_mem_nil, or_false,
    ite_true, Nat.zero_testBit, Nat.one_mul] at hm hn
  rcases hm with (rfl | ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩)) |
    (((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) |
    (⟨i, hi, rfl⟩ | rfl)
  all_goals
    rcases hn with (rfl | ((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩)) |
      (((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) |
      (⟨j, hj, rfl⟩ | rfl)
  all_goals try simp only [Prod.fst, Prod.snd, ModAddBackRow.flagW] at he ⊢
  all_goals first | rfl | omega | (congr 1 <;> omega)

theorem input_meets (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (h : StepLayout v) (g : BasisFn) :
    ∀ p ∈ state v true (v "x") (v "y") (v "addr") (v "b"),
      basisOf gDefs F c HoareLoop3A2Family.input g p.1 = p.2 := by
  have hcons : Consistent (writerCells gDefs F c HoareLoop3StepWriters.input) := by
    intro p hp q hq he
    exact state_consistent v h _ _ _ _ p
      ((HoareLoop3StepWriters.input_mem F c v hv p).mp hp) q
      ((HoareLoop3StepWriters.input_mem F c v hv q).mp hq) he
  rw [input_shape, spectator_basis]
  intro p hp
  exact basisOf_meets gDefs F c HoareLoop3StepWriters.input rfl hcons _ p
    ((HoareLoop3StepWriters.input_mem F c v hv p).mpr hp)

#verify_clean input_shape
#verify_clean spectator_basis
#verify_clean state_consistent
#verify_clean input_meets

end FormalRV.Audit.Gidney2025.HoareLoop3A2Input
