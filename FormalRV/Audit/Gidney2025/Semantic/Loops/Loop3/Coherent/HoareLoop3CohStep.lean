import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Coherent.HoareLoop3CohSpec
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Lowering.HoareLoop3A2PhysicalFamily

/-!
# Parsed gLoop3Step row on a pair of basis labels

This module consumes the parsed `gLoop3Step` row on a pair of basis labels. Only the step's parsed row is used
(through `HoareLoop3A2PhysicalFamily.row_on_superposition`, which consumes a `SourceRow`), together with the
step's parsed ensures read at each family index: its output writer and its phase. For a label whose fixed step
cells are clean, the row gives the saved record as a classical bit, and each branch moves the pair to the
closed-form output labels with the closed-form phase, after the step's own record band is forgotten.
`stepCells` are the fixed input cells, `stepWord` and `stepPh` the word and phase, and `stepOut` the output
label at a saved reading; `state_of_cells` and `out_meets` relate the labels to the parsed cells.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3Coherent

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open HoareLoop3LookupContract (StepLayout)
open HoareLoop3A2Family (row Index context)
open HoareLoop3A2PostFamily (target output phase)
open HoareModAddBackDelta (reading reading_values)
open HoareModAddBackChain (wrap result)
open HoareLoop3StepCells (Geo geo band mem_band)
open ReadoutGraphSupport (Meets)
open ResourceProof (gDefs)

/-! ### The step's words and fixed cells, read off a label -/

/-- The exponent window the step reads. -/
def dlogWin (V : String → Nat) (f : Nat → Bool) : Nat :=
  bitWord (fun i ↦ f (V "dlogBase" + 3 * (V "j" * V "w3") + 1 + 3 * i)) (V "w3")

/-- The residue window the step reads. -/
def resWin (V : String → Nat) (f : Nat → Bool) : Nat :=
  bitWord (fun i ↦ f (V "resBase" + 3 * (V "k" * V "w3") + 1 + 3 * i)) (V "w3")

/-- The accumulator word on the helper's rail 1. -/
def accW (V : String → Nat) (f : Nat → Bool) : Nat :=
  bitWord (fun i ↦ f (V "helpBase" + (3 * i + 1))) (V "ell" + 1)

/-- The step's fixed input cells: helper rails 0 and 2, the flag, the address, the products,
the scratch band and the saved slot are clean. -/
def stepCells (V : String → Nat) : List (Nat × Bool) :=
  ((List.range (V "ell" + 1)).map (fun i ↦ (V "helpBase" + (3 * i + 0), false)) ++
    (List.range (V "ell" + 1)).map (fun i ↦ (V "helpBase" + (3 * i + 2), false))) ++
  ((V "helpBase" + ModAddBackRow.flagW (V "ell"), false) ::
    (HoareLoop3State.address V 0 ++ (HoareLoop3State.products V ++ HoareLoop3State.records V)))

/-- The modular word the step's parsed ensures reads. -/
noncomputable def stepWord (V : String → Nat) (aenv : ArrEnv) (f : Nat → Bool) : Nat :=
  HoareAnfMiddleConsume.word (HoareLoop3A2Lowering.values V) 0 aenv
    (HoareLoop3Address.copied V (dlogWin V f) (resWin V f) 0) (accW V f)

noncomputable def stepRes (V : String → Nat) (aenv : ArrEnv) (f : Nat → Bool) : Nat :=
  result (V "ell") (V "modulus") (stepWord V aenv f)

noncomputable def stepPh (V : String → Nat) (aenv : ArrEnv) (m : Nat) (f : Nat → Bool) : ℂ :=
  (-1 : ℂ) ^ (m * wrap (V "ell") (stepWord V aenv f))

def isRail1 (V : String → Nat) (q : Nat) : Prop :=
  V "helpBase" ≤ q ∧ q < V "helpBase" + 3 * (V "ell" + 1) ∧ (q - V "helpBase") % 3 = 1

instance (V : String → Nat) (q : Nat) : Decidable (isRail1 V q) := by
  unfold isRail1; infer_instance

/-- The step's output label at saved reading `m`. -/
noncomputable def stepOut (V : String → Nat) (aenv : ArrEnv) (m : Nat) (f : Nat → Bool) :
    Nat → Bool := fun q ↦
  if q = V "rslot" then m.testBit 0
  else if isRail1 V q then (stepRes V aenv f).testBit ((q - V "helpBase") / 3) else f q

theorem rail1_at (V : String → Nat) (i : Nat) (hi : i < V "ell" + 1) :
    isRail1 V (V "helpBase" + (3 * i + 1)) ∧
      (V "helpBase" + (3 * i + 1) - V "helpBase") / 3 = i := by
  unfold isRail1; omega

theorem not_rail1 (V : String → Nat) (q : Nat)
    (h : q < V "helpBase" ∨ V "helpBase" + 3 * (V "ell" + 1) ≤ q ∨
      (q - V "helpBase") % 3 ≠ 1) : ¬ isRail1 V q := by
  unfold isRail1; omega

/-! ### The parsed input and output cells of a clean label -/

theorem mem_stepCells_of (V : String → Nat) (f : Nat → Bool) (hf : Meets (stepCells V) f)
    (p : Nat × Bool)
    (hp : p ∈ HoareLoop3State.address V 0 ∨ p ∈ HoareLoop3State.products V ∨
      p ∈ HoareLoop3State.records V) : f p.1 = p.2 := by
  apply hf p
  simp only [stepCells, List.mem_append, List.mem_cons]
  rcases hp with hp | hp | hp
  · exact Or.inr (Or.inr (Or.inl hp))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hp)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hp)))

theorem rail_cells (V : String → Nat) (f : Nat → Bool) (hf : Meets (stepCells V) f)
    (i : Nat) (hi : i < V "ell" + 1) :
    f (V "helpBase" + (3 * i + 0)) = false ∧ f (V "helpBase" + (3 * i + 2)) = false := by
  constructor
  · apply hf (V "helpBase" + (3 * i + 0), false)
    simp only [stepCells, List.mem_append, List.mem_cons, List.mem_map, List.mem_range]
    exact Or.inl (Or.inl ⟨i, hi, rfl⟩)
  · apply hf (V "helpBase" + (3 * i + 2), false)
    simp only [stepCells, List.mem_append, List.mem_cons, List.mem_map, List.mem_range]
    exact Or.inl (Or.inr ⟨i, hi, rfl⟩)

theorem flag_cell (V : String → Nat) (f : Nat → Bool) (hf : Meets (stepCells V) f) :
    f (V "helpBase" + ModAddBackRow.flagW (V "ell")) = false := by
  apply hf (V "helpBase" + ModAddBackRow.flagW (V "ell"), false)
  simp [stepCells]

/-- Membership in the step's parsed state cells, case by case. -/
theorem mem_state (V : String → Nat) (fresh : Bool) (x y a b : Nat) (p : Nat × Bool)
    (hp : p ∈ HoareLoop3State.state V fresh x y a b) :
    p = (V "helpBase" + ModAddBackRow.flagW (V "ell"), false) ∨
    (∃ i < V "ell" + 1, p = (V "helpBase" + (3 * i + 0), false)) ∨
    (∃ i < V "ell" + 1, p = (V "helpBase" + (3 * i + 1), b.testBit i)) ∨
    (∃ i < V "ell" + 1, p = (V "helpBase" + (3 * i + 2), false)) ∨
    (∃ i < V "w3", p = (V "dlogBase" + 3 * (V "j" * V "w3") + 1 + 3 * i, x.testBit i)) ∨
    (∃ i < V "w3", p = (V "resBase" + 3 * (V "k" * V "w3") + 1 + 3 * i, y.testBit i)) ∨
    p ∈ HoareLoop3State.address V a ∨ p ∈ HoareLoop3State.products V ∨
    (fresh = true ∧ p ∈ HoareLoop3State.records V) := by
  simp only [HoareLoop3State.state, HoareLoop3State.data, HoareModAddBackPlacement.output,
    HoareModAddBackPlacement.data, HoareAddNoCarry.dataCellsAt, HoareAddNoCarry.dataCells,
    HoareAddNoCarry.rail, HoareLoop3State.rider, HoareLoop3State.registers,
    HoareLoop3State.controls, HoareLoop1CopyCells.wordCells, List.mem_append,
    List.mem_cons, List.mem_map, List.mem_range, List.map_append, List.map_map,
    Function.comp_def] at hp
  rcases hp with (hp | ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩)) | hp
  · exact Or.inl hp
  · exact Or.inr (Or.inl ⟨i, hi, by simp⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, by simp⟩)))
  rcases hp with (((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | hp) | hp) | hp
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))
  · cases fresh
    · simp at hp
    · simp only [if_true] at hp
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hp⟩)))))))

theorem state_of_cells (V : String → Nat) (f : Nat → Bool) (hf : Meets (stepCells V) f) :
    ∀ p ∈ HoareLoop3State.state V true (dlogWin V f) (resWin V f) 0 (accW V f),
      f p.1 = p.2 := by
  intro p hp
  rcases mem_state V true _ _ _ _ p hp with
    rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | hp | hp | hp
  · exact flag_cell V f hf
  · exact (rail_cells V f hf i hi).1
  · exact (testBit_bitWord (fun i ↦ f (V "helpBase" + (3 * i + 1))) _ _ hi).symm
  · exact (rail_cells V f hf i hi).2
  · exact (testBit_bitWord
      (fun i ↦ f (V "dlogBase" + 3 * (V "j" * V "w3") + 1 + 3 * i)) _ _ hi).symm
  · exact (testBit_bitWord
      (fun i ↦ f (V "resBase" + 3 * (V "k" * V "w3") + 1 + 3 * i)) _ _ hi).symm
  · exact mem_stepCells_of V f hf p (Or.inl hp)
  · exact mem_stepCells_of V f hf p (Or.inr (Or.inl hp))
  · exact mem_stepCells_of V f hf p (Or.inr (Or.inr hp.2))

/-- Every named output cell lies below the step's scratch band, so it is not the saved slot. -/
theorem state_below (V : String → Nat) (g : Geo V) (x y a b : Nat) (p : Nat × Bool)
    (hp : p ∈ HoareLoop3State.state V false x y a b) : p.1 < V "cb" := by
  have := g.help_addr; have := g.addr_pp; have := g.pp_cb; have := g.dlog_res
  have := g.res_help
  have : (V "j" + 1) * V "w3" = V "j" * V "w3" + V "w3" := by ring
  have : (V "k" + 1) * V "w3" = V "k" * V "w3" + V "w3" := by ring
  have := g.pow_gt
  rcases mem_state V false _ _ _ _ p hp with
    rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | hp | hp | hp
  · simp only [ModAddBackRow.flagW]; omega
  · dsimp only; omega
  · dsimp only; omega
  · dsimp only; omega
  · dsimp only; omega
  · dsimp only; omega
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    have hi := List.mem_range.mp hi
    dsimp only; omega
  · obtain ⟨i, hi, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
    dsimp only; omega
  · exact absurd hp.1 (by decide)

theorem out_meets (V : String → Nat) (g : Geo V) (aenv : ArrEnv) (m : Nat) (f : Nat → Bool)
    (hf : Meets (stepCells V) f) :
    ∀ p ∈ HoareLoop3State.state V false (dlogWin V f) (resWin V f) 0 (stepRes V aenv f),
      stepOut V aenv m f p.1 = p.2 := by
  intro p hp
  have hb := state_below V g _ _ _ _ p hp
  have := g.back_eq; have := g.slot; have := g.help_addr; have := g.addr_pp
  have := g.dlog_res; have := g.res_help
  have : (V "j" + 1) * V "w3" = V "j" * V "w3" + V "w3" := by ring
  have : (V "k" + 1) * V "w3" = V "k" * V "w3" + V "w3" := by ring
  have := g.pow_gt
  have hne : p.1 ≠ V "rslot" := by omega
  unfold stepOut
  rw [if_neg hne]
  rcases mem_state V false _ _ _ _ p hp with
    rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | hq | hq | hq
  · rw [if_neg (not_rail1 V _ (Or.inr (Or.inl (by simp only [ModAddBackRow.flagW]; omega))))]
    exact flag_cell V f hf
  · rw [if_neg (not_rail1 V _ (Or.inr (Or.inr (by dsimp only; omega))))]
    exact (rail_cells V f hf i hi).1
  · obtain ⟨hr, hd⟩ := rail1_at V i hi
    rw [if_pos hr, hd]
  · rw [if_neg (not_rail1 V _ (Or.inr (Or.inr (by dsimp only; omega))))]
    exact (rail_cells V f hf i hi).2
  · rw [if_neg (not_rail1 V _ (Or.inl (by dsimp only; omega)))]
    exact (testBit_bitWord
      (fun i ↦ f (V "dlogBase" + 3 * (V "j" * V "w3") + 1 + 3 * i)) _ _ hi).symm
  · rw [if_neg (not_rail1 V _ (Or.inl (by dsimp only; omega)))]
    exact (testBit_bitWord
      (fun i ↦ f (V "resBase" + 3 * (V "k" * V "w3") + 1 + 3 * i)) _ _ hi).symm
  · obtain ⟨i, hi, he⟩ := List.mem_map.mp hq
    have hi := List.mem_range.mp hi
    rw [if_neg (not_rail1 V _ (Or.inr (Or.inl (by rw [← he]; dsimp only; omega))))]
    exact mem_stepCells_of V f hf p (Or.inl hq)
  · obtain ⟨i, hi, he⟩ := (mem_zeroBandCells _ _ _).mp hq
    rw [if_neg (not_rail1 V _ (Or.inr (Or.inl (by rw [he]; dsimp only; omega))))]
    exact mem_stepCells_of V f hf p (Or.inr (Or.inl hq))
  · exact absurd hq.1 (by decide)

#verify_clean rail1_at
#verify_clean not_rail1
#verify_clean mem_stepCells_of
#verify_clean rail_cells
#verify_clean flag_cell
#verify_clean mem_state
#verify_clean state_of_cells
#verify_clean state_below
#verify_clean out_meets

end FormalRV.Audit.Gidney2025.HoareLoop3Coherent
