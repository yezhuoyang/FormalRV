import FormalRV.Compile.System.Protocol.MergedDeclarationRank
import FormalRV.Compile.System.Protocol.MergedDeclarationSemantics

/-!
# Merged-declaration rank and branch signs from one interpretation

This module uses a single addressed interpretation to supply both the merged-declaration rank and the
branch signs. It defines the parent code `parents`, the merged `target` and the ideal `branch`, and the
`Evidence` structure with its logical counts (`Evidence.logical_count`,
`Evidence.placed_logical_count`) obtained from a quantum check (`of_quantumCheck`). The public program
theorem `checked_program` binds this evidence to the recognized emitted protocol and its declaration,
and retains the existing complete source/target instrument equality.
-/

namespace FormalRV.Compile.CheckedMergedDeclaration

open FormalRV.Framework.PauliSem FormalRV.QParamQEC.Syntax
open AddressedPauliMatrix SignedPauliMatrix CanonicalStabilizer TranslationValidation
open MergedDeclarationSemantics
open FormalRV.QEC.Semantics.CanonicalSurgery
open scoped Classical

def parents (width : Nat) (d : Interpretation) : FormalRV.QEC.StabilizerCode :=
  ⟨width, d.parents⟩

def target (width : Nat) (d : Interpretation) : PauliString :=
  d.factors.foldl PauliString.mul (PauliString.identity width)

private theorem word_length (ps : List PauliString) (initial : PauliString)
    (hps : ∀ p ∈ ps, p.ops.length = width) (hi : initial.ops.length = width) :
    (ps.foldl PauliString.mul initial).ops.length = width := by
  induction ps generalizing initial with
  | nil => exact hi
  | cons p ps ih =>
      exact ih (initial.mul p)
        (fun q hq ↦ hps q (List.mem_cons_of_mem p hq))
        (FormalRV.Framework.PPMUpdate.mul_length_eq _ _ width hi (hps p List.mem_cons_self))

noncomputable def branch (width : Nat) (d : Interpretation) (ρ : Density width)
    (connection bare : Bool) := flatten width (mergeBranch (observable width d) ρ connection bare)

structure Evidence (width : Nat) (d : Interpretation) (ρ : Density width) : Prop where
  rank : ∀ connection bare,
    Module.finrank (ZMod 2)
      (MergedDeclarationRank.span (mergedOutcome (parents width d) (target width d)
        connection bare)) =
      Module.finrank (ZMod 2) (MergedDeclarationRank.span (parents width d)) +
        if CodeRankPlaced.pauliVector width (target width d) ∈
          MergedDeclarationRank.span (parents width d) then 1 else 2
  fixed : ∀ connection bare S,
    S ∈ (mergedOutcome (parents width d) (target width d) connection bare).checks →
      signedMatrix (width + 1) S * branch width d ρ connection bare =
        branch width d ρ connection bare
  impossible : ∀ connection bare (selected : List PauliString),
    (∀ S ∈ selected,
      S ∈ (mergedOutcome (parents width d) (target width d) connection bare).checks) →
    ∀ phase : ℂ, phase ≠ 1 →
      (selected.map (signedMatrix (width + 1))).prod = phase • 1 →
        branch width d ρ connection bare = 0

/-- The descriptor's logical count follows using the used parent qubits, excluding spectators.
The parent rank/count equality can come from the distinct-block placement certificate. -/
theorem Evidence.logical_count (h : Evidence width d ρ) (physical logical : Nat)
    (hc : Module.finrank (ZMod 2) (MergedDeclarationRank.span (parents width d)) +
      logical = physical) (connection bare : Bool) :
    physical + 1 - Module.finrank (ZMod 2)
      (MergedDeclarationRank.span (mergedOutcome (parents width d) (target width d)
        connection bare)) =
      logical - if CodeRankPlaced.pauliVector width (target width d) ∈
        MergedDeclarationRank.span (parents width d) then 0 else 1 := by
  rw [h.rank connection bare]
  split_ifs <;> omega

private theorem parent_span (code : CodeBlock) (width : Nat) (place : Placement)
    (fs : List GroundFactor) (d : Interpretation) (hd : interpret code width place fs = some d) :
    MergedDeclarationRank.span (parents width d) =
      Submodule.span (ZMod 2) (Set.range (CodeRankPlaced.parentRows code width place fs)) := by
  unfold MergedDeclarationRank.span
  congr 1
  rw [CodeRankPlaced.parentRows_range]
  rw [← interpreted_parents code width place fs d hd]
  ext v
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨d.parents[i.val], List.getElem_mem i.isLt, rfl⟩
  · rintro ⟨S, hS, rfl⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hS
    exact ⟨i, congrArg (CodeRankPlaced.pauliVector width) hi⟩

/-- The printed sum(k) formula uses distinct operand blocks and the actual parent rank receipt.
Unused ambient spectator wires are excluded from sum(n), and dependent targets preserve sum(k). -/
theorem Evidence.placed_logical_count (h : Evidence width d ρ)
    (code : CodeBlock) (place : Placement) (fs : List GroundFactor)
    (hd : interpret code width place fs = some d)
    (rank : CodeRankCertificate.Certificate code)
    (layout : CodeRankPlaced.PlacementCertificate code width place fs)
    (connection bare : Bool) :
    (addresses fs).length * code.n + 1 - Module.finrank (ZMod 2)
      (MergedDeclarationRank.span (mergedOutcome (parents width d) (target width d)
        connection bare)) =
      (addresses fs).length * code.k - if CodeRankPlaced.pauliVector width (target width d) ∈
        MergedDeclarationRank.span (parents width d) then 0 else 1 := by
  apply h.logical_count
  have hs := congrArg (fun W : Submodule (ZMod 2) (CodeRankCertificate.BinaryVector width) ↦
    Module.finrank (ZMod 2) W) (parent_span code width place fs d hd)
  have hr := hs.trans (layout.rank rank.witness rank.valid)
  apply (congrArg (· + (addresses fs).length * code.k) hr).trans
  have hc := rank.rank_correct
  rw [rank.witness.finrank rank.valid] at hc
  simpa only [Nat.mul_add] using! congrArg ((addresses fs).length * ·) hc

theorem of_quantumCheck (width : Nat) (d : Interpretation) (ρ : Density width)
    (hq : quantumCheck width d = true)
    (hstate : ∀ g ∈ d.parents, signedMatrix width g * ρ = ρ ∧
      ρ * signedMatrix width g = ρ) : Evidence width d ρ := by
  have hv := quantumCheck_plan_valid width d 1 0 ρ hq hstate
  have hh := hq
  simp only [quantumCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hh
  have hf : ∀ p ∈ d.factors, p.ops.length = width := fun p hp ↦ (hh.1.1 p hp).1
  have hp : (target width d).ops.length = width :=
    word_length d.factors _ hf (by simp [PauliString.identity])
  have hc : ∀ S ∈ d.parents, S.ops.length = width := fun S hS ↦ (hh.2 S hS).1.1
  have ht : signedMatrix width (target width d) = observable width d :=
    PauliWordMatrix.signedMatrix_product width d.factors hf
  have hinv : signedMatrix width (target width d) * signedMatrix width (target width d) = 1 := by
    rw [ht]
    exact hv.2.1
  have hs : ∀ S ∈ d.parents,
      signedMatrix width S * ρ = ρ ∧ ρ * signedMatrix width S = ρ ∧
        signedMatrix width S * signedMatrix width (target width d) =
          signedMatrix width (target width d) * signedMatrix width S := by
    intro S hS
    rw [ht]
    exact (hv.2.2 _ (List.mem_map.mpr ⟨S, hS, rfl⟩)).2
  refine ⟨fun b a ↦ MergedDeclarationRank.declared_rank _ _ hc hp b a, ?_, ?_⟩
  · intro b a S hS
    simpa only [parents, branch, ht] using!
      declared_checks_fixed (parents width d) (target width d) hc hp ρ hinv hs b a S hS
  · intro b a selected hselected phase hne hphase
    simpa only [parents, branch, ht] using!
      declared_bad_dependency_zero (parents width d) (target width d) hc hp ρ hinv hs
        b a selected hselected phase hne hphase

/-- Rank, outcome signs and complete source/target behavior refer to the same accepted program,
its actual descriptor membership, its addressed factors and its quantum input. -/
theorem checked_program (code : CodeBlock) (width : Nat) (place : Placement)
    (decls : List (String × String × Nat)) (e : Environment)
    (fs : List FormalRV.QParamPPM.PFactorS) (program : Prog) (ρ : Density width)
    (h : checkConcreteMeasurement code width place decls e fs program = true)
    (hstate : ∀ factors, sourceTarget code e fs = some factors →
      ∀ g ∈ parentPaulis code width place factors,
        signedMatrix width g * ρ = ρ ∧ ρ * signedMatrix width g = ρ) :
    (∀ b, targetInstrument code width place e program ρ b =
      sourceInstrument code width place e fs ρ b) ∧
    ∃ p d, read program = some p ∧
      (p.merged.mty, code.name, p.target.length) ∈ decls ∧
      interpret code width place (groundTarget e p.target) = some d ∧ Evidence width d ρ := by
  refine ⟨fun b ↦ checked_measurement_correct code width place decls e fs program ρ b h hstate, ?_⟩
  simp only [checkConcreteMeasurement, Bool.and_eq_true] at h
  obtain ⟨p, hp, hvalid, hsource⟩ := checkMeasurement_sound code decls e fs program h.1
  have haddr : checkAddressed code width place (groundTarget e p.target) = true := by
    simpa [hp] using! h.2
  obtain ⟨_, _, _, d, hd, hq⟩ := checkAddressed_sound code width place _ haddr
  refine ⟨p, d, hp, hvalid.2.2.2.1, hd, of_quantumCheck width d ρ hq ?_⟩
  rw [interpreted_parents code width place _ d hd]
  exact hstate _ hsource

#verify_clean of_quantumCheck
#verify_clean checked_program
#verify_clean Evidence.logical_count
#verify_clean Evidence.placed_logical_count

end FormalRV.Compile.CheckedMergedDeclaration
