import FormalRV.Compile.Passes.Ccz.CczPair

/-!
# `fuse-ccz` (docs §8.12): list facts of the seven-injection pattern

The list and distinctness facts the simulation of ppmc's seven-injection pattern uses
(`exists_seven`, `exists_three`, `sdistinctAll_pairwise`, `units_apart`); `CczSoundM.simK_ccz` is
the simulation.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Layout

open Matrix Classical
open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Symbolic (ScalarEnv)
open FormalRV.Shor.Program.GateLang (GPred VarEnv ArrEnv)
open FormalRV.Compile.Passes.Select
  (TUnit Quart cczPorts cczRecords VProg VLeaf Operand VContext vWord vWords vLeaf vFrame
  FusedGate Trio vevalBody VCallAlgebra rvDatabase Visible vbinders vcalls visible_bind vbelow)
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.QEC.Semantics.CanonicalSurgery
open FormalRV.Compile.CanonicalSourceExecution (Word product)
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.EncodingIsometry (encodeDensity conjugation_transport measurement_transport)
open FormalRV.PauliRotation (projHalf rotOf)
open FormalRV.Compile.Passes.WireView (Wiring prepW bits wireOp OffWire reset0)
open FormalRV.Compile.PreparationExecution (arity ket)
open scoped Kronecker

theorem exists_seven {α : Type*} {l : List α} (h : l.length = 7) :
    ∃ a₁ a₂ a₃ a₄ a₅ a₆ a₇, l = [a₁, a₂, a₃, a₄, a₅, a₆, a₇] := by
  match l, h with
  | [a₁, a₂, a₃, a₄, a₅, a₆, a₇], _ => exact ⟨_, _, _, _, _, _, _, rfl⟩

theorem exists_three {α : Type*} {l : List α} (h : l.length = 3) :
    ∃ a₁ a₂ a₃, l = [a₁, a₂, a₃] := by
  match l, h with
  | [a₁, a₂, a₃], _ => exact ⟨_, _, _, rfl⟩

theorem sdistinctAll_pairwise :
    ∀ {L : List CSite}, sdistinctAll L = true → L.Pairwise (fun x y ↦ sdistinct x y = true)
  | [], _ => .nil
  | r :: rest, h => by
      simp only [sdistinctAll, Bool.and_eq_true, List.all_eq_true] at h
      exact .cons h.1 (sdistinctAll_pairwise h.2)

/-- A unit's two records, and its guarded quarter's, and a trailing quarter's, are apart. -/
theorem units_apart {R : CSite → CSite → Prop} {us : List TUnit} {ns : List Quart}
    (h : (cczRecords us ns).Pairwise R) :
    (∀ u ∈ us, R u.r₀ u.r₁ ∧ R u.q₀ u.q₁) ∧ (∀ n ∈ ns, R n.r₀ n.r₁) := by
  simp only [cczRecords, List.pairwise_append, List.pairwise_flatMap] at h
  obtain ⟨⟨hu, -⟩, ⟨hn, -⟩, -⟩ := h
  refine ⟨fun u hu' ↦ ?_, fun n hn' ↦ ?_⟩
  · have h' := hu u hu'
    simp only [TUnit.records] at h'
    obtain _ | ⟨h1, h2⟩ := h'
    obtain _ | ⟨-, h4⟩ := h2
    obtain _ | ⟨h5, -⟩ := h4
    exact ⟨h1 _ (by simp), h5 _ (by simp)⟩
  · have h' := hn n hn'
    simp only [Quart.records] at h'
    obtain _ | ⟨h1, -⟩ := h'
    exact h1 _ (by simp)

variable {width : Nat} {M : Model (Fin (2 ^ width))} {fam : String} {dc lw k : Nat}
  {π : Protocol} {nchecks : Nat}

variable (E : Encoding M fam dc lw k) (vcall : VCallAlgebra (Density lw))
  (qcall : CallAlgebra (Fin (2 ^ width)))
  (callOK : VContext → String → List IdxExpr → IdxExpr → Prop)
  (qcallOK : Env → String → List IdxExpr → Prop)

end FormalRV.Compile.Passes.Layout
