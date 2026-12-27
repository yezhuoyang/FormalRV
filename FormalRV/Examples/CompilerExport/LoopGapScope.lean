import FormalRV.Examples.CompilerExport.LoopGapUniform
import FormalRV.Compile.Lowering.Resources.ReservationTraversal
import FormalRV.Compile.FileCertificate.PhysicalActionRequirements

/-! Allocation and physical-layout obligations for every trip count of the real loop fixture. -/
namespace FormalRV.CompilerExportTests.LoopGapUniform

open FormalRV.Compile FormalRV.QParamPPM LoopGapFixture LoopGap
open TranslationValidation AddressedPauliMatrix
open ReservationTraversal (Window)
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def band (i : Nat) : TargetExecution.Pair :=
  (i * 2 + offset i, i * 2 + offset i + PreparationExecution.arity (species i))
def preparation (i : Nat) : TargetExecution.Action :=
  .preparation (species i) "LogicalAncilla" (band i)
def measurement (n : Nat) : TargetExecution.Action :=
  .measurement (environment n) ((ctx n).frame.protocol (ctx n).logicalFamily protocol)

theorem iteration_atoms (i : Nat) : GuardedTargetExecution.atoms (iteration i) =
    [preparation i] := by
  cases i with
  | zero => rfl
  | succ i =>
      have h : 1 - (i + 1) = 0 := by omega
      simp [iteration, h, negative, preparation, band, species, offset,
        PreparationExecution.arity, GuardedTargetExecution.sequence, GuardedTargetExecution.atoms]

theorem loop_atoms (xs : List Nat) : GuardedTargetExecution.atoms
    (GuardedTargetExecution.sequence (xs.map iteration)) = xs.map preparation := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
      simp only [List.map_cons, GuardedTargetExecution.sequence, GuardedTargetExecution.atoms,
        iteration_atoms, ih, List.singleton_append]

theorem atoms_shape (n : Nat) : GuardedTargetExecution.atoms (tree n) =
    (List.range n).map preparation ++
      [.preparation .tState "LogicalAncilla" (n * 2, n * 2 + 1), measurement n] := by
  simp [tree, tail, GuardedTargetExecution.atoms, loop_atoms, measurement]

theorem band_window (i : Nat) : Window (i * 2) ((i + 1) * 2) [band i] := by
  by_cases h : i = 0 <;>
    simp [Window, band, offset, species, h, PreparationExecution.arity] <;> omega

theorem loop_window (n : Nat) : Window 0 (n * 2) ((List.range n).map band) := by
  induction n with
  | zero => exact Window.empty _ _
  | succ n ih =>
      simpa only [List.range_succ, List.map_append, List.map_cons, List.map_nil] using!
        ih.append (band_window n) (Nat.zero_le _) (by omega)

theorem logical_bands (n : Nat) : DynamicFileScope.checkBands (width n)
    ((List.range n).map band ++ [(n * 2, n * 2 + 1)]) = true := by
  have last : Window (n * 2) (n * 2 + 1) [(n * 2, n * 2 + 1)] := by
    simp [Window]
  exact ((loop_window n).append last (Nat.zero_le _) (by omega)).checked (Nat.le_refl _)

theorem collected (n : Nat) : DynamicFileScope.collect (GuardedTargetExecution.atoms (tree n)) =
    { physical := [(0, 1), (1, 3), (3, 3)], records := [(0, 2)], syndrome := [(0, 0)],
      logical := (List.range n).map band ++ [(n * 2, n * 2 + 1)] } := by
  rw [atoms_shape]
  have collect (xs : List Nat) (rest : List TargetExecution.Action) :
      DynamicFileScope.collect (xs.map preparation ++ rest) =
        { DynamicFileScope.collect rest with
          logical := xs.map band ++ (DynamicFileScope.collect rest).logical } := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
        simp [preparation, DynamicFileScope.collect, ih]
  rw [collect]
  rfl

theorem header (n : Nat) : ValidationTraversal.validateHeader source target (environment n) =
    .ok ⟨code, source.progBody.getD .nop, 0, width n⟩ := by cbv

theorem loop_source_checks (n : Nat) (xs : List Nat) :
    CanonicalPreparation.check 0 2 (SourceExecution.sequence (xs.map (fun i ↦
      .leaf (sourceCtx n i) (.prepMagic (species i) (.lit 0))))) = true ∧
    DynamicFileScope.sourceBounds 0 (SourceExecution.sequence (xs.map (fun i ↦
      .leaf (sourceCtx n i) (.prepMagic (species i) (.lit 0))))) = true := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons i xs ih =>
      have leaf : CanonicalPreparation.check 0 2
          (.leaf (sourceCtx n i) (.prepMagic (species i) (.lit 0))) = true := by
        change (CanonicalPreparation.carrier 0 2 (species i) 0).isSome = true
        apply (CanonicalPreparation.carrier_available _ _ _ _).mpr
        by_cases h : i = 0 <;>
          simp [species, h, PreparationExecution.arity]
      simp only [List.map_cons, SourceExecution.sequence, CanonicalPreparation.check,
        DynamicFileScope.sourceBounds, Bool.true_and] at ih leaf ⊢
      exact ⟨by rw [leaf, ih.1]; rfl, ih.2⟩

theorem source_checks (n : Nat) : CanonicalPreparation.check 0 2 (expanded n) = true ∧
    DynamicFileScope.sourceBounds 0 (expanded n) = true := by
  rw [source_shape]
  have loop := loop_source_checks n (List.range n)
  simp only [SparsePreparationLoop.source, List.range'_eq_map_range, List.map_map,
    Nat.zero_add, Function.comp_def]
  constructor
  · change (_ && true) = true
    simpa only [Bool.and_true] using! loop.1
  · change (_ && true) = true
    simpa only [Bool.and_true] using! loop.2

theorem scope (n : Nat) :
    DynamicFileScope.check source target (environment n) (expanded n) (tree n) = true := by
  simp only [DynamicFileScope.check, header, collected]
  change (DynamicFileScope.sourceBounds 0 (expanded n) && true && true && true &&
    DynamicFileScope.checkBands (width n)
      ((List.range n).map band ++ [(n * 2, n * 2 + 1)])) = true
  rw [(source_checks n).2, logical_bands]
  rfl

theorem preparation_requirements (n i : Nat) (bound : i < n) :
    PhysicalActionRequirements.Leaf code (inventory n) (preparation i) := by
  have fits := (band_window i).1 (band i) (by simp)
  refine ⟨by change 0 < 1; decide, by change 0 < 1; decide, rfl, ?_⟩
  intro block hb
  apply (FlatAncillaLayout.member "LogicalAncilla" (width n) _).mpr
  exact ⟨rfl, by dsimp [width, band]; dsimp [band] at fits; omega⟩

theorem measurement_target (n : Nat) :
    groundTarget (environment n)
      (((ctx n).frame.protocol (ctx n).logicalFamily protocol).target) =
    [("LogicalAncilla", n * 2, 0, .z)] := by
  simp [groundTarget, groundFactor, protocol, target, ctx, CheckedExecution.targetContext,
    ValidationTraversal.CallFrame.protocol, ValidationTraversal.CallFrame.target,
    ValidationTraversal.CallFrame.factor, Environment.eval, environment,
    nexpr_eval, readPrefix, FormalRV.QParamQEC.Syntax.Prog.spine]

theorem tail_requirements (n : Nat) :
    PhysicalActionRequirements.Leaf code (inventory n)
      (.preparation .tState "LogicalAncilla" (n * 2, n * 2 + 1)) ∧
    PhysicalActionRequirements.Leaf code (inventory n) (measurement n) := by
  constructor
  · refine ⟨by change 0 < 1; decide, by change 0 < 1; decide, rfl, ?_⟩
    intro block hb
    apply (FlatAncillaLayout.member "LogicalAncilla" (width n) _).mpr
    change block < 1 at hb
    exact ⟨rfl, by dsimp [width]; omega⟩
  · simp only [measurement, PhysicalActionRequirements.Leaf, measurement_target]
    constructor
    · intro f hf
      simp only [List.mem_singleton] at hf
      subst f
      change 0 < 1; decide
    · intro a ha
      have eq : a = ("LogicalAncilla", n * 2) := by
        simpa only [addresses, List.mem_eraseDups, List.map_cons, List.map_nil, address,
          List.mem_singleton] using! ha
      subst a
      exact (FlatAncillaLayout.member _ _ _).mpr ⟨rfl, Nat.lt_succ_self _⟩
    · simp

theorem actions (n : Nat) : (GuardedTargetExecution.atoms (tree n)).all
    (DynamicFileStructure.checkAction code (width n) place (inventory n)) = true := by
  apply List.all_eq_true.mpr
  intro action member
  apply PhysicalActionRequirements.leaf_checked code (by decide +kernel)
    (FlatAncillaLayout.inventory_valid "LogicalAncilla" (width n))
  rw [atoms_shape] at member
  rcases List.mem_append.mp member with loop | last
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp loop
    exact preparation_requirements n i (List.mem_range.mp hi)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at last
    rcases last with rfl | rfl
    · exact (tail_requirements n).1
    · exact (tail_requirements n).2

#verify_clean iteration_atoms
#verify_clean loop_atoms
#verify_clean atoms_shape
#verify_clean band_window
#verify_clean loop_window
#verify_clean logical_bands
#verify_clean collected
#verify_clean header
#verify_clean loop_source_checks
#verify_clean source_checks
#verify_clean scope
#verify_clean preparation_requirements
#verify_clean measurement_target
#verify_clean tail_requirements
#verify_clean actions

end FormalRV.CompilerExportTests.LoopGapUniform
