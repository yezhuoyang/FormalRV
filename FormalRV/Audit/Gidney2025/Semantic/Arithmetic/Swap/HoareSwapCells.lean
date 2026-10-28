import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Swap.HoareSwapContracts
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Swap.HoareSwapFullRow
import FormalRV.QParamSpec.Hoare.Coherent.CoherentCells

/-!
# Fixed-register cell readings of the coherent swap row

This module reads fixed-register consequences from the shared coherent swap source interface; the source
block, including its three child contracts, remains the proof owner. `requires_of_geometry` discharges
the swap row's `requires` from the cascade geometry, `family_mem` and `basis_vector` place basis states in
the row's family, and `source_cells` specializes either paper's shared coherent source shape to fixed
registers through the coherent-to-cell adapter. `gidney_cells` reads the swap's register cells from the
parsed full-register row `HoareSwapFullRow.block`, consumed through `HoareSwapFullRow.swap_frame`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.HoareSwapCells

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.QParam
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.BasisRail
open HoareSwapContracts
open Gidney2025.HoareCascadeContract (Geometry)
open Gidney2025.HoareCascadeCells (basisCtx state cells cells_fit state_control state_target)
open Gidney2025.HoareCascadeFamily (packed packed_lt packed_values vector)

theorem requires_of_geometry (de : DefEnv) (F : Nat) (c : Ctx) (v : String → Nat)
    (h : Geometry (forward v)) :
    SProp'.holds de F (context c v) gidneySwapRow.requires := by
  unfold gidneySwapRow
  simp only [SProp'.holds, CmpOp.rel, evalF_var_any, evalF_lit_any,
    evalF_add_any, evalF_mul_any, context, Ctx.withVar, Ctx.lookupVar,
    List.cons_append, List.nil_append, List.find?_cons, String.reduceBEq,
    Option.map_some, Option.getD_some, ← Nat.cast_mul, ← Nat.cast_add,
    toI_natCast, toN_natCast]
  refine ⟨by exact_mod_cast h.control_stride, by exact_mod_cast h.target_stride, ?_, ?_⟩
  · intro i hi
    exact ⟨by exact_mod_cast h.control_fit i hi, by exact_mod_cast h.target_fit i hi⟩
  · intro i hi j hj
    exact_mod_cast h.separated i j hi hj

theorem family_mem (de : DefEnv) (F : Nat) (c : Ctx) (v : String → Nat)
    (h : Geometry (forward v)) (left right : SExpr) (q : Nat) :
    q ∈ Ket.wires de F (context c v) (family left right) ↔
      q ∈ strideWires (v "aBase") (v "aStride") (v "bits") ++
        strideWires (v "yBase") (v "yStride") (v "bits") := by
  simp only [family, Ket.wires, List.mem_flatMap]
  constructor
  · rintro ⟨z, _, hz⟩
    simpa only [Writer.wires, (band_values de F c v h z).1,
      (band_values de F c v h z).2] using hz
  · intro hq
    refine ⟨0, ?_, ?_⟩
    · simp only [bound_value, toN_natCast, List.bind_eq_flatMap, List.pure_def,
        List.mem_flatMap, List.mem_range, List.mem_singleton]
      exact ⟨0, Nat.two_pow_pos _, by simp⟩
    · simpa only [Writer.wires, (band_values de F c v h 0).1,
        (band_values de F c v h 0).2] using hq

theorem basis_vector (de : DefEnv) (F : Nat) (c : Ctx) (v : String → Nat)
    (h : Geometry (forward v)) (x y : Nat)
    (hx : x < 2 ^ v "bits") (hy : y < 2 ^ v "bits")
    (left right : SExpr) (a b : Nat → Nat)
    (ha : ∀ z : Nat, SExpr.evalF de F
      ((context (basisCtx c (forward v) x y) v).withVar "z" (z : ℂ)) left = (a z : ℂ))
    (hb : ∀ z : Nat, SExpr.evalF de F
      ((context (basisCtx c (forward v) x y) v).withVar "z" (z : ℂ)) right = (b z : ℂ)) :
    Ket.toVec de F (context (basisCtx c (forward v) x y) v) (v "dim") (family left right) =
      f_to_vec (v "dim") (state (forward v) (a (packed (v "bits") x y))
        (b (packed (v "bits") x y))) := by
  rw [family_vector de F _ v h left right a b ha hb]
  unfold vector
  have hp := packed_lt (v "bits") x y hx hy
  simp only [basisCtx, Ctx.lookupAmp, List.find?_cons, String.reduceBEq,
    Option.map_some, Option.getD_some]
  simpa only [packed, forward] using
    (by simp [hp]; rfl :
      (∑ z ∈ Finset.range (2 ^ (2 * v "bits")),
        (if z = packed (v "bits") x y then (1 : ℂ) else 0) •
          f_to_vec (v "dim") (state (forward v) (a z) (b z))) = _)

/-- Specialize either paper's shared coherent source shape to fixed registers.
All spectator states are handled by the existing coherent-to-cell adapter. -/
theorem source_cells (b : SpecBlock) (de : DefEnv) (F : Nat) (c : Ctx) (v : String → Nat)
    (hb : b.binders = gidneySwapRow.binders) (hr : b.requires = gidneySwapRow.requires)
    (ha : b.assumes = some { ket := family low high })
    (he : b.ensures = some { ket := family high low })
    (h : Geometry (forward v)) (C : BaseCom (v "dim"))
    (row : Block b de F (context c v) (v "dim") C)
    (x y : Nat) (hx : x < 2 ^ v "bits") (hy : y < 2 ^ v "bits") :
    CellStep (v "dim") C (cells (forward v) x y) (cells (forward v) y x) := by
  let ca := basisCtx c (forward v) x y
  have hv := packed_values (v "bits") x y hx
  have pre := basis_vector de F c v h x y hx hy low high
    (fun z ↦ z % 2 ^ v "bits") (fun z ↦ z >>> v "bits")
    (fun z ↦ (operand_values de F ca v z).1) (fun z ↦ (operand_values de F ca v z).2)
  have post := basis_vector de F c v h x y hx hy high low
    (fun z ↦ z >>> v "bits") (fun z ↦ z % 2 ^ v "bits")
    (fun z ↦ (operand_values de F ca v z).2) (fun z ↦ (operand_values de F ca v z).1)
  dsimp only at pre post
  rw [hv.1, hv.2] at pre post
  have step : BlockAt b de F (context ca v) (v "dim") C := by
    unfold Block at row
    rw [hb] at row
    apply row (fun z ↦ if z = x + 2 ^ v "bits" * y then 1 else 0)
    rw [hr]
    exact requires_of_geometry de F ca v h
  refine cellStep_of_coherent_blockAt ha he rfl rfl _ _ pre post
    _ _ (cells_fit _ h x y) (cells_fit _ h y x) ?_ ?_ ?_ step
  · intro q _ hq
    have hm := (family_mem de F ca v h low high q).mp hq
    simp only [List.mem_append, strideWires, List.mem_map, List.mem_range] at hm
    rcases hm with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · have hs := state_control _ h x y i hi
      change state (forward v) x y (v "aBase" + v "aStride" * i) = x.testBit i at hs
      rw [hs]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
    · have hs := state_target _ h x y i hi
      change state (forward v) x y (v "yBase" + v "yStride" * i) = y.testBit i at hs
      rw [hs]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  · intro p hp
    apply (family_mem de F ca v h high low p.1).mpr
    simp only [cells, List.mem_append, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  · intro p hp
    simp only [cells, List.mem_append, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact state_control _ h y x i hi
    · exact state_target _ h y x i hi

/-- The swap's register cells, read from the parsed full-register row
(`HoareSwapFullRow.block`, consumed by `HoareSwapFullRow.swap_frame`). -/
theorem gidney_cells (F : Nat) (c : Ctx) (v : String → Nat) (h : Geometry (forward v))
    (x y : Nat) (hx : x < 2 ^ v "bits") (hy : y < 2 ^ v "bits") :
    CellStep (v "dim") (command v) (cells (forward v) x y) (cells (forward v) y x) := by
  have hf := HoareSwapFullRow.swap_frame F c v h _ (HoareSwapFullRow.block F c v) x y []
    (fun p hp ↦ (List.not_mem_nil hp).elim) (fun p hp ↦ (List.not_mem_nil hp).elim)
  unfold CellStep
  simpa only [List.append_nil] using hf

theorem command_avoids (v : String → Nat) (q : Nat)
    (ha : ∀ i < v "bits", q ≠ v "aBase" + v "aStride" * i)
    (hy : ∀ i < v "bits", q ≠ v "yBase" + v "yStride" * i) :
    ComAvoids q (command v) :=
  .useq (Gidney2025.HoareCascadeContract.command_avoids _ _ ha hy)
    (.useq (Gidney2025.HoareCascadeContract.command_avoids _ _ hy ha)
      (Gidney2025.HoareCascadeContract.command_avoids _ _ ha hy))

#verify_clean gidney_cells

end FormalRV.Audit.HoareSwapCells
