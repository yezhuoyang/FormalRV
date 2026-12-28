import FormalRV.Audit.Gidney2025.Semantic.Lookup.HoareLookupConsume
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Locality.HoareLoop3InitFrame
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Composition.HoareLoop3A2InnerInvariant
import FormalRV.QParamSpec.Hoare.Frame.ResetFrameCells

/-!
# Parsed gLoop3 initialization on coherent families

This module runs the parsed initialization on coherent families, with retained scratch. In
`HoareLoop3InitCoherent`, `copy_family` shows that both copies consume the supplied coherent row at their
actual scalar arguments, and `from_rows` derives the retained output from the callees' ensures, with no raw
channel assumption. `HoareLoop3InitAdmission` proves the input, record and scratch admissions
(`input_products`, `input_records`, `scratch_fit`, `ready_disjoint`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3InitCoherent

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisCascade
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareLoop3InitCalls (lookupValues lookupContext lookup_context_values)
open HoareLoop3StepUse (copyValues)
open HoareLoop3Layout (Layout firstSize)
open ResourceProof (gDefs)

def copied (v : String → Nat) (f : Nat → Bool) : Nat → Bool :=
  cascActS (v "dlogBase" + 1) 3 (v "addrBase") 1 (2 * v "w3") f

noncomputable def looked (v : String → Nat) (tanf : Nat → Nat)
    (f : Nat → Bool) : Nat → Bool :=
  HoareLookupConsume.familyLabel false (lookupValues v) tanf
    (HoareLookupConsume.canonical (lookupValues v) (copied v f))

noncomputable def output (v : String → Nat) (tanf : Nat → Nat)
    (f : Nat → Bool) : Nat → Bool := copied v (looked v tanf f)

def scratch (v : String → Nat) : List Nat :=
  (List.range (firstSize v)).map (fun j ↦ v "cb" + j)

theorem copied_off (v : String → Nat) (f : Nat → Bool) (q : Nat)
    (hq : q < v "addrBase" ∨ v "addrBase" + 2 * v "w3" ≤ q) :
    copied v f q = f q := by
  apply cascActS_off
  intro j hj
  simp only [Nat.one_mul]
  omega

theorem scratch_mem (v : String → Nat) (q : Nat) :
    q ∈ scratch v ↔ v "cb" ≤ q ∧ q < v "cb" + firstSize v := by
  simp only [scratch, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; omega
  · rintro ⟨hl, hh⟩
    exact ⟨q - v "cb", by omega, by omega⟩

theorem copy_avoids_scratch (v : String → Nat) (h : Layout v) :
    ∀ q ∈ scratch v, ComAvoids q (HoareCascadeContract.command (copyValues v)) := by
  intro q hq
  have hs := (scratch_mem v q).mp hq
  have hd := h.dlog_residue
  have hr := h.residue_helper
  have hh := h.helper_address
  have ha := h.address_product
  have hp := h.product_records
  have hpc : v "ppBase" ≤ v "cb" := (Nat.le_add_right _ _).trans hp
  have hn := (Nat.mul_le_mul_right (v "w3") h.outer_count).trans h.dlog_windows
  apply HoareCascadeContract.command_avoids <;> intro j hj <;>
    simp only [copyValues, Nat.one_mul] at hj ⊢ <;> omega

/-- Both copies consume the supplied coherent row at their actual scalar arguments. -/
theorem copy_family (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    {I : Type} (S : Finset I) (a : I → ℂ) (f : I → Nat → Bool)
    (row : Block SemanticProof.gCxCascReq gDefs (F + (2 * v "w3" + 1))
      (HoareCascadeContract.context c (copyValues v)) (v "dim")
      (HoareCascadeContract.command (copyValues v))) :
    c_eval (HoareCascadeContract.command (copyValues v)) (superOf (v "dim") S a f) =
      superOf (v "dim") S a (fun i ↦ copied v (f i)) :=
  HoareCascadeConsume.row_on_superposition F c (copyValues v)
    (HoareLoop3InitCalls.copy_geometry v h) S a f _ row

/-- The retained output follows from callee ensures, with no raw channel assumption. -/
theorem from_rows (F K : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (aenv : ArrEnv) (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    {I : Type} (S : Finset I) (a : I → ℂ) (f : I → Nat → Bool)
    (hpp : ∀ i ∈ S, ∀ j < 2 ^ (2 * v "w3"), f i (v "ppBase" + j) = false)
    (hrec : ∀ i ∈ S, ∀ j < firstSize v, f i (v "cb" + j) = false)
    (copyRow : Block SemanticProof.gCxCascReq gDefs (F + (2 * v "w3" + 1))
      (HoareCascadeContract.context c (copyValues v)) (v "dim")
      (HoareCascadeContract.command (copyValues v)))
    (lookupRow : Block LookupPP.gLookupPPReq gDefs (HoareLookupWriters.fuel K (lookupValues v))
      (lookupContext c v) (v "dim")
      (HoareLookupContract.command (lookupValues v) (arrAt aenv "Tanf"))) :
    forgetRest (v "dim") (scratch v)
        (c_eval (HoareLoop3Init.command v aenv) (superOf (v "dim") S a f)) =
      forgetRest (v "dim") (scratch v)
        (superOf (v "dim") S a (fun i ↦ output v (arrAt aenv "Tanf") (f i))) := by
  have hp := h.product_records
  have ha := h.address_product
  have hpc : v "ppBase" ≤ v "cb" := (Nat.le_add_right _ _).trans hp
  have hpp' : ∀ i ∈ S, ∀ j < 2 ^ (2 * v "w3"),
      copied v (f i) (v "ppBase" + j) = false := by
    intro i hi j hj
    rw [copied_off v (f i) _ (Or.inr (by omega)), hpp i hi j hj]
  have hrec' : ∀ i ∈ S, ∀ j < firstSize v,
      copied v (f i) (v "cb" + j) = false := by
    intro i hi j hj
    rw [copied_off v (f i) _ (Or.inr (by omega)), hrec i hi j hj]
  have middle := HoareLookupConsume.row_on_superposition K (lookupContext c v)
    (lookupValues v) (lookup_context_values c v) (HoareLoop3InitCalls.lookup_layout v h)
    (arrAt aenv "Tanf") ht S a (fun i ↦ copied v (f i)) hpp' hrec' (scratch v)
    (fun q hlo hhi ↦ (scratch_mem v q).mpr ⟨hlo, hhi⟩) _ lookupRow
  change forgetRest (v "dim") (scratch v)
      (c_eval (HoareLookupContract.command (lookupValues v) (arrAt aenv "Tanf"))
        (superOf (v "dim") S a (fun i ↦ copied v (f i)))) =
    forgetRest (v "dim") (scratch v)
      (superOf (v "dim") S a (fun i ↦ looked v (arrAt aenv "Tanf") (f i))) at middle
  change forgetRest (v "dim") (scratch v)
    (c_eval (HoareCascadeContract.command (copyValues v))
      (c_eval (HoareLookupContract.command (lookupValues v) (arrAt aenv "Tanf"))
        (c_eval (HoareCascadeContract.command (copyValues v))
          (superOf (v "dim") S a f)))) = _
  refine (congrArg (fun rho ↦ forgetRest (v "dim") (scratch v)
    (c_eval (HoareCascadeContract.command (copyValues v))
      (c_eval (HoareLookupContract.command (lookupValues v) (arrAt aenv "Tanf")) rho)))
    (copy_family F c v h S a f copyRow)).trans ?_
  have commute (ρ : DensityMat (v "dim")) :
      c_eval (HoareCascadeContract.command (copyValues v))
          (forgetRest (v "dim") (scratch v) ρ) =
        forgetRest (v "dim") (scratch v)
          (c_eval (HoareCascadeContract.command (copyValues v)) ρ) :=
    c_eval_forgetRest_comm (scratch v) (copy_avoids_scratch v h) ρ
  apply Eq.trans (commute _).symm
  apply Eq.trans (congrArg (c_eval (HoareCascadeContract.command (copyValues v))) middle)
  exact (commute _).trans (congrArg (forgetRest (v "dim") (scratch v))
    (copy_family F c v h S a _ copyRow))


#verify_clean copied_off
#verify_clean scratch_mem
#verify_clean copy_avoids_scratch
#verify_clean copy_family
#verify_clean from_rows

end FormalRV.Audit.Gidney2025.HoareLoop3InitCoherent

namespace FormalRV.Audit.Gidney2025.HoareLoop3InitAdmission

open scoped ComplexOrder
open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf_singleton)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareLoop3Layout (Layout firstSize localEnd)
open HoareLoop3InitState (core exponent address residue products records low core_fit)
open HoareLoop3InitFrame (inputCells ready frame zeros padding mem_zeros input_fit)
open HoareLoop3InitCoherent (scratch scratch_mem output)
open HoareLoop1CopyCells (wordCells)
open ResourceProof (gDefs)

theorem input_products (v : String → Nat) (h : Layout v) (x : Nat) (f : Nat → Bool)
    (hf : ∀ p ∈ inputCells v x, f p.1 = p.2) :
    ∀ j < 2 ^ (2 * v "w3"), f (v "ppBase" + j) = false := by
  intro j hj
  apply hf (v "ppBase" + j, false)
  apply HoareLoop3InitFrame.core_input v h x
  simp only [core, List.mem_append]
  right; left; right
  exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, by simp⟩

theorem input_records (v : String → Nat) (x : Nat) (f : Nat → Bool)
    (hf : ∀ p ∈ inputCells v x, f p.1 = p.2) :
    ∀ j < firstSize v, f (v "cb" + j) = false := by
  intro j hj
  apply hf (v "cb" + j, false)
  apply List.mem_append_left
  apply List.mem_append_right
  rw [mem_zeros]
  exact ⟨by dsimp; omega, by dsimp; unfold localEnd; omega, rfl⟩

theorem scratch_fit (v : String → Nat) (h : Layout v) :
    ∀ q ∈ scratch v, q < v "dim" := by
  intro q hq
  have hh := (scratch_mem v q).mp hq
  have hf := h.local_fit.trans h.records_fit
  unfold localEnd at hf
  omega

theorem ready_fit (v : String → Nat) (h : Layout v) (x r : Nat) :
    ∀ p ∈ ready v x r, p.1 < v "dim" := by
  intro p hp
  rcases List.mem_append.mp hp with hc | hf
  · exact core_fit v h false x 0 r p hc
  · exact input_fit v h x p (HoareLoop3InitFrame.frame_input v x p hf)

theorem core_before (v : String → Nat) (h : Layout v) (x r : Nat) :
    ∀ p ∈ core v false x 0 r, p.1 < v "cb" := by
  have hd := h.dlog_residue
  have hr := h.residue_helper
  have hh := h.helper_address
  have ha := h.address_product
  have hp := h.product_records
  have hpc : v "ppBase" ≤ v "cb" := (Nat.le_add_right _ _).trans hp
  intro p hm
  simp only [core, records, Bool.false_eq_true, ite_false, List.append_nil,
    List.mem_append] at hm
  rcases hm with (hm | hm) | (hm | hm)
  all_goals
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
    have hj := List.mem_range.mp hj
    dsimp
    omega

theorem ready_disjoint (v : String → Nat) (h : Layout v) (x r : Nat) :
    ∀ p ∈ ready v x r, ∀ q ∈ scratch v, p.1 ≠ q := by
  have hr := h.residue_helper
  have hh := h.helper_address
  have ha := h.address_product
  have hpc : v "ppBase" ≤ v "cb" := (Nat.le_add_right _ _).trans h.product_records
  have hs := h.local_before_persistent
  intro p hp q hq
  have hq := (scratch_mem v q).mp hq
  rcases List.mem_append.mp hp with hc | hf
  · have hb := core_before v h x r p hc
    omega
  · simp only [frame, List.mem_append] at hf
    rcases hf with ((hf | hf) | hf) | hf
    · have hz := (mem_zeros _ _ p).mp (List.mem_filter.mp hf).1
      omega
    · have hz := (mem_zeros _ _ p).mp hf
      omega
    · have hz := (mem_zeros _ _ p).mp hf
      omega
    · have hz := (mem_zeros _ _ p).mp hf
      unfold localEnd at hs
      omega


#verify_clean input_products
#verify_clean input_records
#verify_clean scratch_fit
#verify_clean ready_fit
#verify_clean core_before
#verify_clean ready_disjoint

end FormalRV.Audit.Gidney2025.HoareLoop3InitAdmission
