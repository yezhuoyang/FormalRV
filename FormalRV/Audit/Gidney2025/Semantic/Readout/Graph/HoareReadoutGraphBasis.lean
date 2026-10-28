import FormalRV.Audit.Gidney2025.Semantic.Readout.Graph.HoareReadoutGraphCaller

/-!
# Constant measured words recover the basis-input channel

This module shows that constant measured words recover the basis-input channel while retaining spectators:
with a constant word the readout sign is a constant phase (`sign_unit`, `constant_phase`), and
`row_on_basis_family` reads the parsed readout row on a basis family with clean records.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025

namespace ReadoutGraphBasis

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open HoareReadoutContracts (Geometry)
open HoareXReadoutInstrument (branch phase)
open HoareXReadoutBranches (familyState)
open ReadoutGraphValues (defs)
open ReadoutGraphSourceCheck (row)
open ReadoutGraphAssertions (Values)
open ReadoutGraphCaller (canonical)

theorem sign_unit (W m x : Nat) :
    ReadoutGraphFamily.sign W m x * star (ReadoutGraphFamily.sign W m x) = 1 := by
  simp only [ReadoutGraphFamily.sign, star_pow, star_neg, star_one, ← mul_pow]
  norm_num

theorem constant_phase {ι : Type} (dim : Nat) (S : Finset ι) (a : ι → ℂ)
    (f : ι → Nat → Bool) (z : ℂ) (hz : z * star z = 1) :
    superOf dim S (fun i ↦ a i * z) f = superOf dim S a f := by
  unfold superOf
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  dsimp only
  rw [StarMul.star_mul]
  congr 1
  calc
    _ = (a i * star (a j)) * (z * star z) := by ring
    _ = a i * star (a j) := by rw [hz, mul_one]

theorem family_basis (v : String → Nat) {ι : Type} (S : Finset ι) (a : ι → ℂ)
    (f : ι → Nat → Bool) (x : Nat)
    (hx : ∀ i ∈ S, ∀ k < v "W", f i (v "base" + v "stride" * k) = x.testBit k)
    (m : Fin (2 ^ v "W")) :
    familyState (v "dim") (v "base") (v "stride") (v "cb") (v "W") S a f m =
      superOf (v "dim") S a
        (fun i ↦ branch (v "base") (v "stride") (v "cb") (v "W") m.val (f i)) := by
  have hp (i : ι) (hi : i ∈ S) : phase (v "base") (v "stride") (v "W") m.val (f i) =
      ReadoutGraphFamily.sign (v "W") m.val x := ReadoutGraphPhase.phase_word _ _ _ _ _ _
        (hx i hi)
  unfold familyState
  calc
    _ = superOf (v "dim") S
        (fun i ↦ a i * ReadoutGraphFamily.sign (v "W") m.val x)
        (fun i ↦ branch (v "base") (v "stride") (v "cb") (v "W") m.val (f i)) := by
      unfold superOf
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      dsimp only
      rw [hp i hi, hp j hj]
    _ = _ := constant_phase _ _ _ _ _ (sign_unit _ _ _)

theorem row_on_basis_family (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v)
    (hr : c.recBase = v "top") (hg : Geometry v) (ht : v "top" ≤ v "cb")
    (C : BaseCom (v "dim")) (rows : SourceRow row defs (F + 2) c (v "dim") C)
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (f : ι → Nat → Bool) (x : Nat)
    (hf : ∀ i ∈ S, ∀ k < v "W", f i (v "cb" + k) = false)
    (hx : ∀ i ∈ S, ∀ k < v "W", f i (v "base" + v "stride" * k) = x.testBit k) :
    c_eval C (superOf (v "dim") S a f) = ∑ m : Fin (2 ^ v "W"),
      (1 / 2 : ℂ) ^ v "W" • superOf (v "dim") S a
        (fun i ↦ branch (v "base") (v "stride") (v "cb") (v "W") m.val (f i)) := by
  rw [ReadoutGraphCaller.row_on_graph F c v hc hr hg ht C rows S a f (fun _ ↦ x) hf hx]
  apply Finset.sum_congr rfl
  intro m _
  rw [family_basis v S a f x hx m]

#verify_clean sign_unit
#verify_clean constant_phase
#verify_clean family_basis
#verify_clean row_on_basis_family

end ReadoutGraphBasis

end FormalRV.Audit.Gidney2025
