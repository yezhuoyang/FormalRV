import FormalRV.QParamSpec.Hoare.Record.RecordAssertion
import FormalRV.QParamSpec.Hoare.Frame.ResetFrameCells

/-!
# Conditional branches through commands that avoid their records

This module transports an authored conditional branch through a following command that avoids its
records (`channel_band`, `selected_channel`, `classical_channel`, `conditional_sequence`). The third
step's final address uncopies need it. All channel and assertion meanings are the shared ones.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare.RecordChannelFrame

open scoped BigOperators Classical
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.SeqBasisWriter (cellsProj)

theorem band_cells (dim : Nat) (ws : List Nat) (bits : Nat → Bool) :
    bandProj dim ws bits = cellsProj dim (ws.zipIdx.map (fun p ↦ (p.1, bits p.2))) := by
  simp only [bandProj_eq_padBand, padBand_eq_prod, padFactors, cellsProj, List.map_map]
  rfl

theorem channel_band {dim : Nat} (C : BaseCom dim) (ws : List Nat)
    (ha : ∀ w ∈ ws, ComAvoids w C) (bits : Nat → Bool) (rho : DensityMat dim) :
    c_eval C (bandProj dim ws bits * rho * (bandProj dim ws bits)ᴴ) =
      bandProj dim ws bits * c_eval C rho * (bandProj dim ws bits)ᴴ := by
  rw [band_cells]
  apply c_eval_cellsProj_conj_of_avoids
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact ha q.1 (List.fst_mem_of_mem_zipIdx hq)

theorem selected_channel (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (given : Band × SExpr) (C : BaseCom dim)
    (ha : ∀ w ∈ given.1.wires de fuel c, ComAvoids w C) (rho : DensityMat dim) :
    selectedRecord de fuel c dim given (c_eval C rho) =
      c_eval C (selectedRecord de fuel c dim given rho) :=
  (channel_band C _ ha _ rho).symm

theorem classical_channel {dim : Nat} (C : BaseCom dim) (ws : List Nat)
    (ha : ∀ w ∈ ws, ComAvoids w C) (rho : DensityMat dim)
    (hc : ClassicalOnWires dim ws rho) : ClassicalOnWires dim ws (c_eval C rho) := by
  change c_eval C rho = ∑ m : Fin (2 ^ ws.length),
    bandProj dim ws (Nat.testBit m.val) * c_eval C rho *
      (bandProj dim ws (Nat.testBit m.val))ᴴ
  calc
    _ = c_eval C (∑ m : Fin (2 ^ ws.length),
        bandProj dim ws (Nat.testBit m.val) * rho *
          (bandProj dim ws (Nat.testBit m.val))ᴴ) := congrArg (c_eval C) hc
    _ = _ := by
      rw [c_eval_finset_sum]
      exact Finset.sum_congr rfl (fun m _ ↦ channel_band C ws ha _ rho)

theorem conditional_sequence (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (given : Band × SExpr) (pre post : Option Assertion) (P : Predicate dim)
    (A C : BaseCom dim)
    (first : Triple P A (ConditionalPost de fuel c dim given pre))
    (next : Triple (StateAssertionHolds de fuel c dim pre) C
      (StateAssertionHolds de fuel c dim post))
    (hexact : ExactAssertion post)
    (ha : ∀ w ∈ given.1.wires de fuel c, ComAvoids w C) :
    Triple P (.useq A C) (ConditionalPost de fuel c dim given post) := by
  intro rho hp
  obtain ⟨_, hc, hs⟩ := first rho hp
  refine ⟨hexact, classical_channel C _ ha _ hc, ?_⟩
  rw [c_eval_useq, selected_channel de fuel c dim given C ha]
  exact next _ hs

#verify_clean band_cells
#verify_clean channel_band
#verify_clean selected_channel
#verify_clean classical_channel
#verify_clean conditional_sequence

end FormalRV.QParamSpec.Hoare.RecordChannelFrame
