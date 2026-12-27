import FormalRV.Examples.MeasAdder.Proof
import FormalRV.QParamSpec.Hoare.Basis.BasisSupport
import FormalRV.QParamSpec.GateLocality
import FormalRV.QParamSpec.Hoare.Measure.ExpMeasureSupport

/-!
# Measured-adder mixture support for local reverse-cell contracts

This module reuses the measured-adder mixture action for local contracts with an explicit clean record.
`mixture_support` shows that a mixture of fresh records preserves every fixed data cell below the record
band, `mixture_band_cells` lifts the mixture action to a universal support triple with an explicit record
band, and `mixture_cells` supplies support for arbitrary caller matrices. `first_local`, `interior_local`
and `last_local` give the window locality of the reverse cells. Only support is lifted: this interface
makes no claim about relative phases between input words.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace FormalRV.Audit.Gidney2025.HoareReverseCells

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.BasisMeasChain
open FormalRV.Examples.MeasAdder FormalRV.Examples.MeasAdder.Spec
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open FormalRV.Shor.Program.GateLang
open Matrix

def cells (W x : Nat) : List (Nat × Bool) :=
  (List.range W).map (fun k ↦ (k, x.testBit k))

theorem cells_fit (dim W x : Nat) (h : W ≤ dim) : ∀ p ∈ cells W x, p.1 < dim := by
  intro p hp
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
  exact lt_of_lt_of_le (List.mem_range.mp hk) h

/-- A mixture of fresh records preserves every fixed data cell below the record band. -/
theorem mixture_support (dim cb : Nat) (L : List (Nat × Bool))
    (hfit : ∀ p ∈ L, p.1 < dim) (hbelow : ∀ p ∈ L, p.1 < cb) :
    ∀ R f, (∀ p ∈ L, f p.1 = p.2) → satCells dim L (bandMix dim cb R f) := by
  intro R
  induction R with
  | zero => intro f hf; exact satCells_outerOf L hfit f f hf hf
  | succ R ih =>
    intro f hf
    have h0 := ih f hf
    have h1 := ih (update f (cb+R) true) (by
      intro p hp
      rw [update_neq _ _ _ _ (by have := hbelow p hp; omega)]
      exact hf p hp)
    change satCells dim L ((1/2 : ℂ) • (bandMix dim cb R f +
      bandMix dim cb R (update f (cb+R) true)))
    apply satCells_smul
    unfold satCells at h0 h1 ⊢
    rw [Matrix.mul_add, Matrix.add_mul, h0, h1]

/-- The maintained mixture action lifts to a universal support triple with an explicit record band. -/
theorem mixture_band_cells (dim W cb R : Nat) (C : BaseCom dim)
    (π : (Nat → Bool) → Nat → Bool) (ν : Nat → Nat)
    (hW : W ≤ cb) (hcb : cb+R ≤ dim)
    (hloc : WindowLocal (fun q ↦ q < W) π)
    (hword : ∀ x, π (writeBits (List.range W) x (fun _ ↦ false)) =
      writeBits (List.range W) (ν x) (fun _ ↦ false))
    (hC : ∀ f, (∀ k < R, f (cb+k) = false) →
      c_eval C (pureOf dim f) = bandMix dim cb R (π f))
    (x : Nat) : CellStep dim C (cells W x ++ zeroBandCells cb R) (cells W (ν x)) := by
  have hfit := fun y ↦ cells_fit dim W y (by omega)
  refine triple_of_basis_support C _ _ ?_ ?_
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hfit x p hp
    · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells cb R p).mp hp
      omega
  intro f hf
  have hfc : ∀ k < R, f (cb+k) = false := fun k hk ↦
    hf (cb+k, false) (List.mem_append_right _ ((mem_zeroBandCells cb R _).mpr ⟨k, hk, rfl⟩))
  have hfw : ∀ q < W, f q =
      writeBits (List.range W) x (fun _ ↦ false) q := by
    intro q hq
    rw [writeBits_range x W _ q, ite_eq_left hq]
    exact hf _ (List.mem_append_left _ (List.mem_map.mpr
      ⟨q, List.mem_range.mpr hq, rfl⟩))
  have hout : ∀ p ∈ cells W (ν x), π f p.1 = p.2 := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have hq' := List.mem_range.mp hq
    rw [hloc.1 f _ hfw q hq', hword x, writeBits_range (ν x) W _ q, ite_eq_left hq']
  change satCells dim _ (c_eval C (pureOf dim f))
  rw [hC f hfc]
  exact mixture_support dim cb _ (hfit _) (cells_fit cb W (ν x) hW) R _ hout

/-- The existing mixture theorem plus locality supplies support for arbitrary caller matrices. -/
theorem mixture_cells (dim W cb : Nat) (C : BaseCom dim)
    (π : (Nat → Bool) → Nat → Bool) (ν : Nat → Nat)
    (hW : W ≤ cb) (hcb : cb < dim)
    (hloc : WindowLocal (fun q ↦ q < W) π)
    (hword : ∀ x, π (writeBits (List.range W) x (fun _ ↦ false)) =
      writeBits (List.range W) (ν x) (fun _ ↦ false))
    (hC : ∀ f, f cb = false → c_eval C (pureOf dim f) = bandMix dim cb 1 (π f))
    (x : Nat) : CellStep dim C (cells W x ++ [(cb, false)]) (cells W (ν x)) := by
  simpa [zeroBandCells] using! mixture_band_cells dim W cb 1 C π ν hW (by omega)
    hloc hword (fun f hf ↦ hC f (by simpa using! hf 0 (by omega))) x

theorem cx_local (W a b : Nat) (ha : a < W) (hb : b < W) :
    WindowLocal (fun q ↦ q < W) (cxA a b) :=
  WindowLocal.ofGIn _ (.CX a b) ⟨ha, hb⟩

/-- Locality of the existing classical reset map only. This does not lower a self-CNOT;
the physical command remains the measured release from the maintained mixture theorem. -/
theorem release_local (W q : Nat) (hq : q < W) :
    WindowLocal (fun k ↦ k < W) (relA q) := by
  rw [relA_eq_cxAct]
  exact WindowLocal.ofGIn _ (.CX q q) ⟨hq, hq⟩

theorem first_local : WindowLocal (fun q ↦ q < 5) vMFirst := by
  have h := WindowLocal.comp (cx_local 5 2 4 (by omega) (by omega))
    (cx_local 5 2 3 (by omega) (by omega))
  have h' := WindowLocal.comp h (release_local 5 2 (by omega))
  exact h'

theorem last_local (i : Nat) : WindowLocal (fun q ↦ q < 3*i+3) (vMLast i) := by
  have h := WindowLocal.comp
    (cx_local (3*i+3) (3*(i-1)+2) (3*i+2) (by omega) (by omega))
    (release_local (3*i+3) (3*i+2) (by omega))
  exact h

theorem interior_local (i : Nat) : WindowLocal (fun q ↦ q < 3*i+5) (vMInt i) := by
  have h₁ := WindowLocal.comp
    (cx_local (3*i+5) (3*i+2) (3*(i+1)+1) (by omega) (by omega))
    (cx_local (3*i+5) (3*i+2) (3*(i+1)) (by omega) (by omega))
  have h₂ := WindowLocal.comp h₁
    (cx_local (3*i+5) (3*(i-1)+2) (3*i+2) (by omega) (by omega))
  have h₃ := WindowLocal.comp h₂ (release_local (3*i+5) (3*i+2) (by omega))
  exact h₃

#verify_clean mixture_cells

end FormalRV.Audit.Gidney2025.HoareReverseCells
