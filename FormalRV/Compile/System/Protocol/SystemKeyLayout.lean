import FormalRV.Compile.System.Protocol.SystemSurgery

/-!
A finite, partial normalization of physical keys into compile-address roles.

Targets list the full addressed blocks, in source-factor and physical-qubit order. This module
does not infer that list from supports or certify its source binding. Targets become canonical
data indices; the disjoint carrier and check ancillas retain their exact original keys. Every
other key is refused, including an unknown data key whose index resembles a normalized target.
This is neither a resource transition nor a claim that physical ancillas have become data inputs.
-/

namespace FormalRV.Compile.SystemKeyLayout

open FormalRV.System.SysProg

abbrev Key := SystemSurgery.Key

structure Layout where
  targets : List Key
  carrier : Key
  checks : List Key
  deriving DecidableEq, Repr

/-- Ancilla roles are disjoint from every declared target, including unused block qubits. -/
structure Valid (layout : Layout) : Prop where
  targetsNodup : layout.targets.Nodup
  carrierAncilla : layout.carrier.1 = .anc
  checksAncilla : ∀ key ∈ layout.checks, key.1 = .anc
  checksNodup : layout.checks.Nodup
  carrierNotTarget : layout.carrier ∉ layout.targets
  carrierNotCheck : layout.carrier ∉ layout.checks
  checksOutsideTargets : ∀ key ∈ layout.checks, key ∉ layout.targets

instance (layout : Layout) : Decidable (Valid layout) :=
  decidable_of_iff
    (layout.targets.Nodup ∧ layout.carrier.1 = .anc ∧
      (∀ key ∈ layout.checks, key.1 = .anc) ∧ layout.checks.Nodup ∧
      layout.carrier ∉ layout.targets ∧ layout.carrier ∉ layout.checks ∧
      (∀ key ∈ layout.checks, key ∉ layout.targets))
    ⟨fun ⟨a, b, c, d, e, f, g⟩ ↦ ⟨a, b, c, d, e, f, g⟩,
      fun h ↦ ⟨h.targetsNodup, h.carrierAncilla, h.checksAncilla, h.checksNodup,
        h.carrierNotTarget, h.carrierNotCheck, h.checksOutsideTargets⟩⟩

/-- Target membership is exact; the fallback accepts only the two named ancilla roles. -/
def rename (layout : Layout) (key : Key) : Option Key :=
  if key ∈ layout.targets then some (.data, layout.targets.idxOf key)
  else if key = layout.carrier ∨ key ∈ layout.checks then some key
  else none

def read (layout : Layout) : Option {checked : Layout // Valid checked} :=
  if valid : Valid layout then some ⟨layout, valid⟩ else none

theorem read_layout {layout : Layout} {checked : {candidate : Layout // Valid candidate}}
    (accepted : read layout = some checked) : checked.val = layout := by
  unfold read at accepted
  split at accepted
  next valid =>
    cases Option.some.inj accepted
    rfl
  next => contradiction

theorem read_complete (layout : Layout) (valid : Valid layout) :
    read layout = some ⟨layout, valid⟩ := by
  simp [read, valid]

theorem rename_target (layout : Layout) {key : Key} (member : key ∈ layout.targets) :
    rename layout key = some (.data, layout.targets.idxOf key) := by
  simp [rename, member]

theorem rename_target_get {layout : Layout} (valid : Valid layout)
    (index : Fin layout.targets.length) :
    rename layout (layout.targets.get index) = some (.data, index.val) := by
  rw [rename_target layout (List.get_mem _ _)]
  congr 2
  exact valid.targetsNodup.idxOf_getElem index.val index.isLt

theorem rename_carrier {layout : Layout} (valid : Valid layout) :
    rename layout layout.carrier = some layout.carrier := by
  simp [rename, valid.carrierNotTarget]

theorem rename_check {layout : Layout} (valid : Valid layout) {key : Key}
    (member : key ∈ layout.checks) : rename layout key = some key := by
  simp [rename, valid.checksOutsideTargets key member, member]

theorem rename_unknown (layout : Layout) {key : Key} (notTarget : key ∉ layout.targets)
    (notCarrier : key ≠ layout.carrier) (notCheck : key ∉ layout.checks) :
    rename layout key = none := by
  simp [rename, notTarget, notCarrier, notCheck]

/-- Successful results are exactly a target index or an unchanged named ancilla role. -/
theorem rename_cases {layout : Layout} (valid : Valid layout) {key result : Key}
    (accepted : rename layout key = some result) :
    (key ∈ layout.targets ∧ result = (.data, layout.targets.idxOf key)) ∨
      (result = key ∧ key.1 = .anc ∧ (key = layout.carrier ∨ key ∈ layout.checks)) := by
  unfold rename at accepted
  split at accepted
  next target => exact Or.inl ⟨target, (Option.some.inj accepted).symm⟩
  next notTarget =>
    split at accepted
    next role =>
      refine Or.inr ⟨(Option.some.inj accepted).symm, ?_, role⟩
      rcases role with carrier | check
      · simpa only [carrier] using valid.carrierAncilla
      · exact valid.checksAncilla key check
    next => contradiction

/-- A normalized data result identifies a bounded, exact original target. -/
theorem rename_target_bounds {layout : Layout} (valid : Valid layout) {key : Key} {index : Nat}
    (accepted : rename layout key = some (.data, index)) :
    index < layout.targets.length ∧ layout.targets[index]? = some key := by
  rcases rename_cases valid accepted with ⟨member, target⟩ | ⟨same, ancilla, _⟩
  · have equal : index = layout.targets.idxOf key := congrArg Prod.snd target
    subst index
    exact ⟨List.idxOf_lt_length_of_mem member, List.getElem?_idxOf member⟩
  · have impossible := (congrArg Prod.fst same).trans ancilla
    cases impossible

theorem rename_role_preserved {layout : Layout} (valid : Valid layout) {key result : Key}
    (accepted : rename layout key = some result) (ancilla : result.1 = .anc) :
    result = key ∧ (key = layout.carrier ∨ key ∈ layout.checks) := by
  rcases rename_cases valid accepted with ⟨_, target⟩ | ⟨same, _, role⟩
  · have impossible := (congrArg Prod.fst target).symm.trans ancilla
    cases impossible
  · exact ⟨same, role⟩

/-- Unknown physical data is never mistaken for a canonical index already in the result space. -/
theorem rename_unknown_data {layout : Layout} (valid : Valid layout) (index : Nat)
    (notTarget : (.data, index) ∉ layout.targets) : rename layout (.data, index) = none := by
  apply rename_unknown layout notTarget
  · intro same
    have impossible := (congrArg Prod.fst same).trans valid.carrierAncilla
    cases impossible
  · intro member
    have impossible := valid.checksAncilla (.data, index) member
    cases impossible

/-- Distinct accepted physical keys cannot collapse to the same compile-address key. -/
theorem rename_injective {layout : Layout} (valid : Valid layout) {left right result : Key}
    (leftAccepted : rename layout left = some result)
    (rightAccepted : rename layout right = some result) : left = right := by
  rcases rename_cases valid leftAccepted with ⟨leftMember, leftTarget⟩ | ⟨leftSame, leftAnc, _⟩
  · rcases rename_cases valid rightAccepted with ⟨_, rightTarget⟩ | ⟨rightSame, rightAnc, _⟩
    · apply (List.idxOf_inj leftMember).mp
      exact congrArg Prod.snd (leftTarget.symm.trans rightTarget)
    · have impossible :=
        (congrArg Prod.fst (leftTarget.symm.trans rightSame)).trans rightAnc
      cases impossible
  · rcases rename_cases valid rightAccepted with ⟨_, rightTarget⟩ | ⟨rightSame, _, _⟩
    · have impossible :=
        (congrArg Prod.fst (rightTarget.symm.trans leftSame)).trans leftAnc
      cases impossible
    · exact leftSame.symm.trans rightSame

namespace Controls

private def mixed : Layout :=
  ⟨[(.data, 5), (.anc, 0), (.anc, 1)], (.anc, 21), [(.anc, 22), (.anc, 23)]⟩

theorem accepts_disjoint_roles : (read mixed).isSome = true := by decide +kernel

theorem mixed_targets_and_roles :
    [(.data, 5), (.anc, 0), (.anc, 1), (.anc, 21), (.anc, 23)].map (rename mixed) =
      [some (.data, 0), some (.data, 1), some (.data, 2), some (.anc, 21), some (.anc, 23)] := by
  decide +kernel

theorem refuses_unknown_data_and_ancilla :
    rename mixed (.data, 0) = none ∧ rename mixed (.anc, 2) = none := by decide +kernel

/-- Overlap with any declared target is forbidden, whether or not a check uses that target. -/
theorem refuses_roles_inside_target_block :
    (read { mixed with carrier := (.anc, 1) }).isNone = true ∧
    (read { mixed with checks := [(.anc, 1)] }).isNone = true := by decide +kernel

theorem refuses_duplicate_targets_or_checks :
    (read { mixed with targets := [(.anc, 0), (.anc, 0)] }).isNone = true ∧
    (read { mixed with checks := [(.anc, 22), (.anc, 22)] }).isNone = true := by decide +kernel

theorem refuses_shared_or_nonancilla_roles :
    (read { mixed with checks := [mixed.carrier] }).isNone = true ∧
    (read { mixed with carrier := (.data, 21) }).isNone = true ∧
    (read { mixed with checks := [(.data, 22)] }).isNone = true := by decide +kernel

end Controls

#verify_clean read_layout
#verify_clean read_complete
#verify_clean rename_target
#verify_clean rename_target_get
#verify_clean rename_carrier
#verify_clean rename_check
#verify_clean rename_unknown
#verify_clean rename_cases
#verify_clean rename_target_bounds
#verify_clean rename_role_preserved
#verify_clean rename_unknown_data
#verify_clean rename_injective
#verify_clean Controls.accepts_disjoint_roles
#verify_clean Controls.mixed_targets_and_roles
#verify_clean Controls.refuses_unknown_data_and_ancilla
#verify_clean Controls.refuses_roles_inside_target_block
#verify_clean Controls.refuses_duplicate_targets_or_checks
#verify_clean Controls.refuses_shared_or_nonancilla_roles

end FormalRV.Compile.SystemKeyLayout
