import FormalRV.QParamSpec.Hoare.Measure.ExpMeasure
import FormalRV.QParamSpec.Hoare.PairSupport

/-!
# Universal support contracts for the exponent measurement loop

This module proves universal support contracts for the exponent measurement loop. Only its record
band `zeroBandCells` must be clean; the exponent, copy target and surrounding state may be
arbitrary. The main results are `emLoop_support`, `emLoop_zero_source`, `emLoop_frame` and
`emLoop_zero_input`.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.BasisMeasBasis
open FormalRV.Shor.ProgramAdapters.CircPairRail

def zeroBandCells (base n : Nat) : List (Nat × Bool) :=
  (List.range n).map (fun k => (base + k, false))

theorem mem_zeroBandCells (base n : Nat) (p : Nat × Bool) :
    p ∈ zeroBandCells base n ↔ ∃ k < n, p = (base + k, false) := by
  simp only [zeroBandCells, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, he⟩; exact ⟨k, hk, he.symm⟩
  · rintro ⟨k, hk, he⟩; exact ⟨k, hk, he.symm⟩

/-- The earlier basis invariant also clears arbitrary source labels. Its target need
not start at zero, because source reset depends only on the fresh measurement record. -/
theorem emFold_source_zero (EW CB RB N : Nat)
    (hEC : ∀ a b, a < N → b < N → EW + a ≠ CB + b)
    (hRC : ∀ a b, a < N → b < N → RB + a ≠ CB + b)
    (hER : ∀ a b, a < N → b < N → EW + a ≠ RB + b)
    (f : Nat → Bool) (hclean : ∀ k, k < N → f (CB + k) = false) :
    ∀ m ≤ N, ∀ i < m, emFold EW CB RB m f (EW + i) = false := by
  intro m
  induction m with
  | zero => intro _ i hi; omega
  | succ m ih =>
      intro hm i hi
      rw [emFold_succ]
      by_cases him : i = m
      · subst i
        apply emAct_src
        · rw [emFold_off EW CB RB m f (CB + m)
            (fun k hk => ⟨Ne.symm (hEC k m (by omega) (by omega)), by omega,
              Ne.symm (hRC k m (by omega) (by omega))⟩) m le_rfl]
          exact hclean m (by omega)
        · exact hEC m m (by omega) (by omega)
        · exact hER m m (by omega) (by omega)
      · rw [emAct_off _ _ _ _ _ (by omega)
          (hEC i m (by omega) (by omega)) (hER i m (by omega) (by omega))]
        exact ih (by omega) i (by omega)

theorem emLoop_support (dim EW CB RB N : Nat)
    (hE : ∀ k, k < N → EW + k < dim)
    (hC : ∀ k, k < N → CB + k < dim)
    (hR : ∀ k, k < N → RB + k < dim)
    (hEC : ∀ a b, a < N → b < N → EW + a ≠ CB + b)
    (hRC : ∀ a b, a < N → b < N → RB + a ≠ CB + b)
    (hER : ∀ a b, a < N → b < N → EW + a ≠ RB + b)
    (L M : List (Nat × Bool))
    (hL : ∀ p ∈ L, p.1 < dim) (hM : ∀ p ∈ M, p.1 < dim)
    (hclean : ∀ f : Nat → Bool, (∀ p ∈ L, f p.1 = p.2) →
      ∀ k, k < N → f (CB + k) = false)
    (hmeet : ∀ f : Nat → Bool, (∀ p ∈ L, f p.1 = p.2) →
      ∀ p ∈ M, emFold EW CB RB N f p.1 = p.2) :
    Triple (satCells dim L)
      ((List.range N).foldl
        (fun acc k => Com.useq acc (emCellCom dim (EW + k) (CB + k) (RB + k))) Com.cskip)
      (satCells dim M) := by
  apply triple_of_pair_support _ L M hL
  intro f g hf hg
  rw [emLoop_pair dim EW CB RB N hE hC hR hEC hRC hER f g (hclean f hf) (hclean g hg)]
  exact satCells_smul _ (satCells_outerOf M hM _ _ (hmeet f hf) (hmeet g hg))

/-- A real universal cleanup contract, including coherent and entangled inputs. -/
theorem emLoop_zero_source (dim EW CB RB N : Nat)
    (hE : ∀ k, k < N → EW + k < dim)
    (hC : ∀ k, k < N → CB + k < dim)
    (hR : ∀ k, k < N → RB + k < dim)
    (hEC : ∀ a b, a < N → b < N → EW + a ≠ CB + b)
    (hRC : ∀ a b, a < N → b < N → RB + a ≠ CB + b)
    (hER : ∀ a b, a < N → b < N → EW + a ≠ RB + b) :
    Triple (satCells dim (zeroBandCells CB N))
      ((List.range N).foldl
        (fun acc k => Com.useq acc (emCellCom dim (EW + k) (CB + k) (RB + k))) Com.cskip)
      (satCells dim (zeroBandCells EW N)) := by
  have hclean (f : Nat → Bool) (hf : ∀ p ∈ zeroBandCells CB N, f p.1 = p.2)
      (k : Nat) (hk : k < N) : f (CB + k) = false :=
    hf _ ((mem_zeroBandCells CB N _).mpr ⟨k, hk, rfl⟩)
  apply emLoop_support dim EW CB RB N hE hC hR hEC hRC hER
    (zeroBandCells CB N) (zeroBandCells EW N)
  · intro p hp
    obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells CB N p).mp hp
    exact hC k hk
  · intro p hp
    obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells EW N p).mp hp
    exact hE k hk
  · exact hclean
  · intro f hf p hp
    obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells EW N p).mp hp
    exact emFold_source_zero EW CB RB N hEC hRC hER f (hclean f hf) N le_rfl k hk

/-- Scratch assertions outside the three measurement bands survive the loop. -/
theorem emLoop_frame (dim EW CB RB N : Nat)
    (hE : ∀ k, k < N → EW + k < dim)
    (hC : ∀ k, k < N → CB + k < dim)
    (hR : ∀ k, k < N → RB + k < dim)
    (hEC : ∀ a b, a < N → b < N → EW + a ≠ CB + b)
    (hRC : ∀ a b, a < N → b < N → RB + a ≠ CB + b)
    (hER : ∀ a b, a < N → b < N → EW + a ≠ RB + b)
    (L : List (Nat × Bool)) (hL : ∀ p ∈ L, p.1 < dim)
    (hoff : ∀ p ∈ L, ∀ k, k < N → p.1 ≠ EW + k ∧ p.1 ≠ CB + k ∧ p.1 ≠ RB + k) :
    Triple (satCells dim (zeroBandCells CB N ++ L))
      ((List.range N).foldl
        (fun acc k => Com.useq acc (emCellCom dim (EW + k) (CB + k) (RB + k))) Com.cskip)
      (satCells dim L) := by
  refine emLoop_support dim EW CB RB N hE hC hR hEC hRC hER
    (zeroBandCells CB N ++ L) L ?_ hL ?_ ?_
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells CB N p).mp hp
      exact hC k hk
    · exact hL p hp
  · intro f hf k hk
    exact hf _ (List.mem_append_left _ ((mem_zeroBandCells CB N _).mpr ⟨k, hk, rfl⟩))
  · intro f hf p hp
    rw [emFold_off EW CB RB N f p.1 (hoff p hp) N le_rfl]
    exact hf p (List.mem_append_right _ hp)

/-- When both the source and its record slots are zero, the existing basis action is
identity. The copy target and all other cells may be arbitrary. -/
theorem emFold_zero_input (EW CB RB N : Nat) (f : Nat → Bool)
    (hE : ∀ k, k < N → f (EW + k) = false)
    (hC : ∀ k, k < N → f (CB + k) = false) : emFold EW CB RB N f = f := by
  have h : ∀ m, m ≤ N → emFold EW CB RB m f = f := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
        intro hm
        rw [emFold_succ, ih (by omega)]
        simp [emAct, hE m (by omega), hC m (by omega)]
  exact h N le_rfl

/-- Zero exponent input produces zero records, on arbitrary supported density matrices.
The exact identity is stronger than record support and preserves the entire background. -/
theorem emLoop_zero_input (dim EW CB RB N : Nat)
    (hE : ∀ k, k < N → EW + k < dim)
    (hC : ∀ k, k < N → CB + k < dim)
    (hR : ∀ k, k < N → RB + k < dim)
    (hEC : ∀ a b, a < N → b < N → EW + a ≠ CB + b)
    (hRC : ∀ a b, a < N → b < N → RB + a ≠ CB + b)
    (hER : ∀ a b, a < N → b < N → EW + a ≠ RB + b)
    (ρ : DensityMat dim)
    (hρ : satCells dim (zeroBandCells EW N ++ zeroBandCells CB N) ρ) :
    c_eval ((List.range N).foldl
      (fun acc k ↦ Com.useq acc (emCellCom dim (EW + k) (CB + k) (RB + k))) Com.cskip) ρ =
      ρ := by
  apply eval_eq_of_pair_on_cells _ (LinearMap.id)
    (zeroBandCells EW N ++ zeroBandCells CB N) ?_ ?_ ρ hρ
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells EW N p).mp hp
      exact hE k hk
    · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells CB N p).mp hp
      exact hC k hk
  · intro f g hf hg
    have hsrc (v : Nat → Bool)
        (hv : ∀ p ∈ zeroBandCells EW N ++ zeroBandCells CB N, v p.1 = p.2)
        (k : Nat) (hk : k < N) : v (EW + k) = false :=
      hv _ (List.mem_append_left _ ((mem_zeroBandCells EW N _).mpr ⟨k, hk, rfl⟩))
    have hrec (v : Nat → Bool)
        (hv : ∀ p ∈ zeroBandCells EW N ++ zeroBandCells CB N, v p.1 = p.2)
        (k : Nat) (hk : k < N) : v (CB + k) = false :=
      hv _ (List.mem_append_right _ ((mem_zeroBandCells CB N _).mpr ⟨k, hk, rfl⟩))
    rw [emLoop_pair dim EW CB RB N hE hC hR hEC hRC hER f g (hrec f hf) (hrec g hg),
      emFold_zero_input EW CB RB N f (hsrc f hf) (hrec f hf),
      emFold_zero_input EW CB RB N g (hsrc g hg) (hrec g hg),
      ite_eq_left (fun k hk ↦ (hsrc f hf k hk).trans (hsrc g hg k hk).symm), one_smul]
    rfl

#verify_clean emFold_source_zero
#verify_clean emLoop_zero_source
#verify_clean emLoop_frame
#verify_clean emLoop_zero_input

end FormalRV.QParamSpec.Hoare
