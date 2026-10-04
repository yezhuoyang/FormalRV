import FormalRV.Examples.CompilerExport.InjectionJointArena
import FormalRV.Compile.System.Protocol.SystemTensorEmbedding
import FormalRV.Compile.System.Physical.SystemPrimitiveIndependence

/-!
Each actual joint check's local sixteen-wire primitive matrices embed into the same fifty-seven
named-key arena. The first fifteen wires retain their order; this check's high wire moves to
its own declared ancilla coordinate. Identity spectators and the same permutation transport
the exact complex matrices and chronological primitive product.

This is a per-check operator identity. The flat product is used before wordMatrix's separate
carrier/check tensor reindexing. Interleaved reset/readout, state preparation, releases and
whole-program scheduling equivalence remain separate. Fifty-seven is a static semantic width.
-/

namespace FormalRV.Examples.CompilerExport.InjectionJointArenaMatrix

open Matrix FormalRV.Compile FormalRV.Compile.SystemSurgery
open SystemCheckPhase SystemTensorPermutation SystemTensorEmbedding SystemControlled

set_option maxRecDepth 200000
set_option maxHeartbeats 16000000

abbrev layout := InjectionJointArena.layout
abbrev checks := InjectionJointArena.checks

theorem all_check_members : ∀ check ∈ checks, check.ancilla ∈ layout.checks := by
  intro check member
  exact (SystemCheckAddressing.normalize_check_exact InjectionJointReadback.checkedLayout check
    (InjectionJointCertificate.normalizedCheck check)
    (InjectionJointCertificate.all_primitive_reads check member).1).1

#verify_clean all_check_members

private theorem local_resolved_valid (n : Nat) (localLayout : SystemSurgery.Layout)
    (withSurgery : Bool) (check : Check) (raw : Atom) (actual : Resolved)
    (accepted : SystemCheckPhase.resolveAtom n localLayout withSurgery check raw = some actual) :
    SystemPrimitiveIndependence.Valid ((n + if withSurgery then 1 else 0) + 1) actual := by
  cases raw with
  | controlled gate control target =>
      obtain ⟨kind, _, accepted⟩ := Option.bind_eq_some_iff.mp accepted
      obtain ⟨c, _, accepted⟩ := Option.bind_eq_some_iff.mp accepted
      obtain ⟨t, _, accepted⟩ := Option.bind_eq_some_iff.mp accepted
      generalize widthEq : (n + if withSurgery then 1 else 0) + 1 = width at accepted ⊢
      split at accepted
      next bounds =>
        cases Option.some.inj accepted
        exact bounds
      next => contradiction
  | phase control =>
      obtain ⟨c, _, accepted⟩ := Option.bind_eq_some_iff.mp accepted
      generalize widthEq : (n + if withSurgery then 1 else 0) + 1 = width at accepted ⊢
      split at accepted
      next bound =>
        cases Option.some.inj accepted
        exact bound
      next => contradiction

theorem all_local_valid : ∀ check ∈ checks, ∀ atom ∈ InjectionJointCertificate.atoms check,
    SystemPrimitiveIndependence.Valid 16 atom := by
  intro check member atom inWord
  have accepted := InjectionJointCertificate.all_fixed_width_reads check member
  unfold SystemCheckPhase.resolveWord at accepted
  split at accepted
  next =>
    have lineage := SystemCheckAddressing.mapM_exact _ _ _ accepted
    obtain ⟨index, rfl⟩ := List.mem_iff_get.mp inWord
    have bound : index.val < (InjectionJointCertificate.normalizedCheck check).atoms.length := by
      simpa only [lineage.length_eq] using index.isLt
    exact local_resolved_valid 14 InjectionJointCertificate.layout true
      (InjectionJointCertificate.normalizedCheck check)
      ((InjectionJointCertificate.normalizedCheck check).atoms.get ⟨index.val, bound⟩)
      _ (lineage.get bound index.isLt)
  next => contradiction

#verify_clean all_local_valid

def checkPosition (check : Check) (member : check ∈ checks) : Fin 57 :=
  ⟨15 + layout.checks.idxOf check.ancilla, by
    have bound := List.idxOf_lt_length_of_mem (all_check_members check member)
    have length := InjectionJointArena.arena_dimensions.2.1
    change layout.checks.idxOf check.ancilla < layout.checks.length at bound
    change layout.checks.length = 42 at length
    omega⟩

def checkPermutation (check : Check) (member : check ∈ checks) : Equiv.Perm (Fin 57) :=
  Equiv.swap 15 (checkPosition check member)

/-- The swap realizes precisely the existing physical-key placement on every local wire. -/
theorem exact_local_coordinates (check : Check) (member : check ∈ checks) (i : Fin 16) :
    (checkPermutation check member (i.castAdd 41)).val =
      SystemPhysicalArena.localPlace layout check.ancilla i.val := by
  unfold SystemPhysicalArena.localPlace
  rw [InjectionJointArena.arena_dimensions.1]
  change (Equiv.swap (15 : Fin 57) (checkPosition check member) (i.castAdd 41)).val =
    if i.val < 15 then i.val else 15 + layout.checks.idxOf check.ancilla
  by_cases low : i.val < 15
  · have notHigh : i.castAdd 41 ≠ (15 : Fin 57) := by
      intro same
      have value := congrArg (fun x : Fin 57 ↦ x.val) same
      change i.val = 15 at value
      omega
    have notCheck : i.castAdd 41 ≠ checkPosition check member := by
      intro same
      have value := congrArg (fun x : Fin 57 ↦ x.val) same
      change i.val = 15 + layout.checks.idxOf check.ancilla at value
      omega
    rw [Equiv.swap_apply_of_ne_of_ne notHigh notCheck, if_pos low]
    rfl
  · have high : i.castAdd 41 = (15 : Fin 57) := Fin.ext (by change i.val = 15; omega)
    rw [high, Equiv.swap_apply_left, if_neg low]
    rfl

#verify_clean exact_local_coordinates

/-- Ordinary operator padding and basis reindexing, using this check's actual private slot. -/
noncomputable def arenaEmbed (check : Check) (member : check ∈ checks)
    (A : Matrix (Fin (2 ^ 16)) (Fin (2 ^ 16)) ℂ) :
    Matrix (Fin (2 ^ 57)) (Fin (2 ^ 57)) ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ (basisPerm (checkPermutation check member)) (embed 16 41 A)

/-- Both operand coordinates and every normalized primitive phase are preserved exactly. -/
theorem local_matrix_eq (check : Check) (member : check ∈ checks) (atom : Resolved)
    (valid : SystemPrimitiveIndependence.Valid 16 atom) :
    arenaEmbed check member (atom.matrix 16) =
      (SystemArenaPrimitive.relocate
        (SystemPhysicalArena.localPlace layout check.ancilla) atom).matrix 57 := by
  cases atom with
  | controlled c t kind =>
      obtain ⟨different, hc, ht⟩ := valid
      change Matrix.reindex (basisPerm (checkPermutation check member))
          (basisPerm (checkPermutation check member))
          (embed 16 41 (SystemPhasePrimitive.controlledMatrix 16 c t kind)) =
        SystemPhasePrimitive.controlledMatrix 57
          (SystemPhysicalArena.localPlace layout check.ancilla c)
          (SystemPhysicalArena.localPlace layout check.ancilla t) kind
      have same := controlledMatrix_embed_reindex 16 41 (checkPermutation check member)
        ⟨c, hc⟩ ⟨t, ht⟩ kind (fun h ↦ different (congrArg Fin.val h))
      rw [exact_local_coordinates check member ⟨c, hc⟩,
        exact_local_coordinates check member ⟨t, ht⟩] at same
      exact same
  | phase c =>
      change Matrix.reindex (basisPerm (checkPermutation check member))
          (basisPerm (checkPermutation check member))
          (embed 16 41 (SystemPhasePrimitive.phaseMatrix 16 c)) =
        SystemPhasePrimitive.phaseMatrix 57 (SystemPhysicalArena.localPlace layout check.ancilla c)
      have same := phaseMatrix_embed_reindex 16 41 (checkPermutation check member) ⟨c, valid⟩
      rw [exact_local_coordinates check member ⟨c, valid⟩] at same
      exact same

#verify_clean local_matrix_eq

/-- The right-hand list is independently read from all actual original physical operands. -/
theorem actual_matrix_list (check : Check) (member : check ∈ checks) :
    (InjectionJointCertificate.atoms check).map
        (fun atom ↦ arenaEmbed check member (atom.matrix 16)) =
      (InjectionJointArena.atoms check).map (Resolved.matrix 57) := by
  rw [InjectionJointArena.all_local_reads_agree check member]
  simp only [List.map_map]
  apply List.map_congr_left
  intro atom inWord
  exact local_matrix_eq check member atom (all_local_valid check member atom inWord)

#verify_clean actual_matrix_list

private theorem arenaEmbed_mul (check : Check) (member : check ∈ checks)
    (A B : Matrix (Fin (2 ^ 16)) (Fin (2 ^ 16)) ℂ) :
    arenaEmbed check member (A * B) = arenaEmbed check member A * arenaEmbed check member B := by
  simp only [arenaEmbed, embed_mul, map_mul]

private theorem arenaEmbed_one (check : Check) (member : check ∈ checks) :
    arenaEmbed check member 1 = 1 := by simp only [arenaEmbed, embed_one, map_one]

private theorem arenaEmbed_foldl (check : Check) (member : check ∈ checks)
    (operators : List (Matrix (Fin (2 ^ 16)) (Fin (2 ^ 16)) ℂ))
    (initial : Matrix (Fin (2 ^ 16)) (Fin (2 ^ 16)) ℂ) :
    arenaEmbed check member (operators.foldl (fun accumulated next ↦ next * accumulated) initial) =
      (operators.map (arenaEmbed check member)).foldl (fun accumulated next ↦ next * accumulated)
        (arenaEmbed check member initial) := by
  induction operators generalizing initial with
  | nil => rfl
  | cons operator operators ih =>
      simp only [List.foldl_cons, List.map_cons, ih, arenaEmbed_mul]

/-- Every original primitive acts in the same order after embedding into the common arena. -/
theorem actual_chronological_product (check : Check) (member : check ∈ checks) :
    arenaEmbed check member (chronologicalProduct
        ((InjectionJointCertificate.atoms check).map (Resolved.matrix 16))) =
      chronologicalProduct ((InjectionJointArena.atoms check).map (Resolved.matrix 57)) := by
  unfold chronologicalProduct
  rw [arenaEmbed_foldl, arenaEmbed_one]
  rw [List.map_map]
  have same := actual_matrix_list check member
  simpa only [Function.comp_def] using congrArg
    (fun operators ↦ operators.foldl (fun accumulated next ↦ next * accumulated) 1) same

#verify_clean actual_chronological_product

end FormalRV.Examples.CompilerExport.InjectionJointArenaMatrix
