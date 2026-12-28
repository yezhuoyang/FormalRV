import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.State.HoareLoop3A2Input
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.State.HoareLoop3A2PostFamily

/-!
# Footprint of the A2 parsed output writer

The parsed output writer keeps the two spectator slices, declared data and the persistent record, omitting
exactly the local scratch interval. `source_shape` writes the output as `prepend spectator` applied to the
common step writer, tensored with the record; `scratchEnd` is the end of the scratch interval, and
`writer_mem` characterises the named wires as those below `dim` and outside `[cb, cb + recordCount v)`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2PostWriter

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.SeqBasisWriter
open HoareLoop3LookupContract (StepLayout)
open HoareLoop3State
open HoareLoop3StepWriters (common)
open HoareLoop3StepValue (resultExpr)
open ResourceProof (gDefs)

def scratchEnd : SExpr := .add
  (.sub (.add (.var "cb") (.pow (.lit 2) (.mul (.lit 2) (.var "w3"))))
    (.mul (.lit 2) (.var "w3"))) (.mul (.lit 3) (.var "ell"))

def spectator : Writer :=
  (Writer.ketE (.var "z") (.range .q (.lit 0) (.var "cb"))).tensor
    (.ketE (.shr (.var "z") scratchEnd) (.range .q scratchEnd (.var "dim")))

def prepend (seed : Writer) : Writer → Writer
  | .tensor l r => (prepend seed l).tensor r
  | w => seed.tensor w

theorem source_shape : HoareLoop3A2PostFamily.output =
    (prepend spectator (common resultExpr)).tensor (.ketE (.var "m") (.one .q (.var "rslot"))) :=
  rfl

theorem prepend_basis (F : Nat) (c : Ctx) (seed w : Writer) (g : BasisFn) :
    basisOf gDefs F c (prepend seed w) g =
      basisOf gDefs F c w (basisOf gDefs F c seed g) := by
  induction w with
  | tensor l r ih _ => simp only [prepend, basisOf, ih]
  | ketE _ _ | ketConst _ _ | ketPlus _ | ketMinus _ => rfl

theorem prepend_wires (F : Nat) (c : Ctx) (seed w : Writer) :
    Writer.wires gDefs F c (prepend seed w) =
      Writer.wires gDefs F c seed ++ Writer.wires gDefs F c w := by
  induction w with
  | tensor l r ih _ => simp only [prepend, Writer.wires, ih, List.append_assoc]
  | ketE _ _ | ketConst _ _ | ketPlus _ | ketMinus _ => rfl

theorem end_value (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) :
    SExpr.evalF gDefs F c scratchEnd = ((v "cb" + recordCount v : Nat) : ℂ) := by
  have vv (s : String) := valN_var gDefs F c s (v s) (hv s)
  have va := evalF_mul_nat gDefs F c _ _ 2 (v "w3") (evalF_lit_any _ _ _ _) (vv "w3")
  have hp := Nat.lt_two_pow_self (n := 2 * v "w3")
  have he := evalF_add_nat gDefs F c _ _ _ _
    (valN_sub _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "cb")
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) va)) va (by omega))
    (evalF_mul_nat _ _ _ _ _ 3 _ (evalF_lit_any _ _ _ _) (vv "ell"))
  refine he.trans (congrArg (Nat.cast : Nat → ℂ) ?_)
  unfold recordCount
  omega

theorem state_before (v : String → Nat) (h : StepLayout v) (x y ad b : Nat) :
    ∀ p ∈ state v false x y ad b, p.1 < v "cb" := by
  have hd := h.dlog_residue
  have hr := h.residue_helper
  have hh := h.helper_address
  have ha := h.address_product
  have hp := h.product_records
  have hpc : v "ppBase" ≤ v "cb" := Nat.le_trans (Nat.le_add_right _ _) hp
  simp only [Nat.add_mul, Nat.one_mul] at hd hr
  intro p hm
  simp only [state, data, HoareModAddBackPlacement.output, HoareModAddBackPlacement.data,
    HoareAddNoCarry.dataCellsAt, HoareAddNoCarry.dataCells, HoareAddNoCarry.rail,
    rider, registers, controls, address, products, HoareLoop1CopyCells.wordCells,
    zeroBandCells, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
    List.map_append, List.map_map, Function.comp_def, List.not_mem_nil, or_false,
    Bool.false_eq_true, ite_false, Nat.one_mul] at hm
  rcases hm with (rfl | ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩)) |
    (((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩)
  all_goals simp only [Prod.fst, ModAddBackRow.flagW]
  all_goals omega

theorem common_before (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (h : StepLayout v) (e : SExpr) (q : Nat)
    (hq : q ∈ Writer.wires gDefs F c (common e)) : q < v "cb" := by
  change q ∈ Writer.wires gDefs F c (common (.var "b")) at hq
  rw [← writerCells_map_fst gDefs F c (common (.var "b")) rfl] at hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  exact state_before v h _ _ _ _ p
    ((HoareLoop3StepWriters.common_mem F c v hv (.var "b") (v "b")
      (valN_var _ _ _ _ _ (hv "b")) p).mp hp)

theorem writer_mem (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (h : StepLayout v) (q : Nat) :
    q ∈ Writer.wires gDefs F c HoareLoop3A2PostFamily.output ↔
      q < v "dim" ∧ ¬(v "cb" ≤ q ∧ q < v "cb" + recordCount v) := by
  have vv (s : String) := valN_var gDefs F c s (v s) (hv s)
  have hlo := wires_range_q gDefs F c (.lit 0) (.var "cb") _ _ (evalF_lit_any _ _ _ _) (vv "cb")
  have hhi := wires_range_q gDefs F c scratchEnd (.var "dim") _ _
    (end_value F c v hv) (vv "dim")
  have hslot := wires_one_q gDefs F c (.var "rslot") _ (vv "rslot")
  have hrec := h.arithmetic.scratch_before_slot
  rw [← record_end v] at hrec
  have hfit := h.arithmetic.slot_fit
  have hc := common_before F c v hv h resultExpr q
  rw [source_shape, Writer.wires, prepend_wires]
  change q ∈ ((Writer.wires gDefs F c spectator ++
    Writer.wires gDefs F c (common resultExpr)) ++
      Band.wires gDefs F c (.one .q (.var "rslot"))) ↔ _
  have hsp : Writer.wires gDefs F c spectator =
      strideWires 0 1 (v "cb") ++ strideWires (v "cb" + recordCount v) 1
        (v "dim" - (v "cb" + recordCount v)) := by
    simp only [spectator, Writer.wires, hlo, hhi, Nat.sub_zero]
  rw [hsp, hslot]
  simp only [List.mem_append, List.mem_singleton,
    FormalRV.QParamSpec.BasisRail.mem_stride1] at hc ⊢
  constructor
  · rintro (((hq | hq) | hq) | rfl)
    · omega
    · omega
    · have := hc hq
      omega
    · omega
  · intro hq
    by_cases hlo : q < v "cb"
    · exact Or.inl (Or.inl (Or.inl ⟨by omega, by omega⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨by omega, by omega⟩))

#verify_clean source_shape
#verify_clean prepend_basis
#verify_clean prepend_wires
#verify_clean end_value
#verify_clean state_before
#verify_clean common_before
#verify_clean writer_mem

end FormalRV.Audit.Gidney2025.HoareLoop3A2PostWriter
