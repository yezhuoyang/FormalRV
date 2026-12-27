import FormalRV.Compile.Lowering.Scoped.Sparse.ScopedSparseReplay

/-!
# Sparse replay transport between decoded target bodies

This module transports canonical sparse replay between independently decoded target bodies: `Relates` and
`AtomCompatible` relate two decoded actions, with the executable `check` and `check_sound`, and `replay`
carries the replay across. Protocol syntax may differ after framing, but its validation result, measured
operands and public outcome pair must agree; other primitives retain their exact payload, including
preparation species and allocation bands. This is replay compatibility, not equality of physical circuits.
-/

namespace FormalRV.Compile.TargetReplayTransport

open FormalRV.QParamQEC.Syntax (CodeBlock)
open TranslationValidation (groundTarget)
open ExecutionMatch (finalPair)
open GuardedTargetExecution (Action)
open DynamicPreparationMatch (spine)

/-- Preserve the allocated physical, syndrome and record windows as well as atom semantics. -/
def footprint (env : TranslationValidation.Environment) (p : TranslationValidation.Protocol) :
    List (Nat × Nat) :=
  [p.allocatedData.at env, p.allocatedChecks.at env, p.extraction.edst.at env,
    p.parentDecodeBand.at env, p.outcomeDecodeBand.at env, p.merged.mout.at env] ++
      p.extraction.eanc.toList.map (fun band ↦ band.at env)

/-- The finite observations used by the unchanged exact atom matcher. -/
def AtomCompatible (code : CodeBlock) (decls : List (String × String × Nat)) :
    TargetExecution.Action → TargetExecution.Action → Prop
  | .measurement env p, .measurement other q =>
      p.check code decls env = q.check code decls other ∧
      groundTarget env p.target = groundTarget other q.target ∧
      finalPair env p = finalPair other q ∧ footprint env p = footprint other q
  | .rotation a, .rotation b => a = b
  | .frame a, .frame b => a = b
  | .conditional a fs, .conditional b gs => a = b ∧ fs = gs
  | .preparation s f band, .preparation t g other => s = t ∧ f = g ∧ band = other
  | _, _ => False

instance (code : CodeBlock) (decls : List (String × String × Nat))
    (a b : TargetExecution.Action) : Decidable (AtomCompatible code decls a b) := by
  cases a <;> cases b <;> unfold AtomCompatible <;> infer_instance

variable {code : CodeBlock}

theorem ordinary (same : AtomCompatible code decls target other)
    (matched : ExecutionMatch.Atom code decls addressing before source target after) :
    ExecutionMatch.Atom code decls addressing before source other after := by
  cases matched with
  | meas checked grounded fresh =>
      cases other <;> simp only [AtomCompatible] at same
      obtain ⟨checkedSame, factorsSame, pairSame, _⟩ := same
      rw [pairSame]
      exact .meas (checkedSame ▸ checked) (factorsSame ▸ grounded) (pairSame ▸ fresh)
  | measP checked grounded fresh =>
      cases other <;> simp only [AtomCompatible] at same
      obtain ⟨checkedSame, factorsSame, pairSame, _⟩ := same
      rw [pairSame]
      exact .measP (checkedSame ▸ checked) (factorsSame ▸ grounded) (pairSame ▸ fresh)
  | rotation grounded metadata =>
      cases other <;> simp only [AtomCompatible] at same
      subst_vars
      exact .rotation grounded metadata
  | frame grounded =>
      cases other <;> simp only [AtomCompatible] at same
      subst_vars
      exact .frame grounded
  | conditional selected grounded =>
      cases other <;> simp only [AtomCompatible] at same
      obtain ⟨rfl, rfl⟩ := same
      exact .conditional selected grounded

theorem preparation (same : AtomCompatible code decls target other)
    (matched : PreparationMatch.Atom code decls before source target after) :
    PreparationMatch.Atom code decls before source other after := by
  cases matched with
  | ordinary matched => exact .ordinary (ordinary same matched)
  | preparation positive =>
      cases other <;> simp only [AtomCompatible] at same
      obtain ⟨rfl, rfl, rfl⟩ := same
      exact .preparation positive

theorem gap (same : AtomCompatible code decls target other) :
    SparseReplay.gap target = SparseReplay.gap other := by
  funext cursor
  cases target <;> cases other <;> simp_all [AtomCompatible, SparseReplay.gap]

theorem AtomCompatible.allocations (same : AtomCompatible code decls target other) :
    DynamicFileScope.collect [target] = DynamicFileScope.collect [other] := by
  cases target <;> cases other <;> simp only [AtomCompatible] at same
  · obtain ⟨_, _, _, footprint⟩ := same
    simp only [TargetReplayTransport.footprint, List.cons_append, List.nil_append,
      List.cons.injEq] at footprint
    simp only [DynamicFileScope.collect]
    rcases footprint with ⟨data, checks, syndrome, _, _, outcome, parent⟩
    simp only [data, checks, syndrome, outcome, parent]
  all_goals simp_all [DynamicFileScope.collect]

/-- Guard transport also preserves the reservation on its untaken outcome. -/
inductive Relates (code : CodeBlock) (decls : List (String × String × Nat)) :
    Action → Action → Prop where
  | atom (same : AtomCompatible code decls a b) : Relates code decls (.atom a) (.atom b)
  | guard (inside : List.Forall₂ (Relates code decls) (spine a) (spine b))
      (reserved : SparseReplay.ceiling a = SparseReplay.ceiling b) :
      Relates code decls (.guard pairs a) (.guard pairs b)

/-- Bounded reflection checks finite decoded spines, never source cursor histories. -/
def check (code : CodeBlock) (decls : List (String × String × Nat)) :
    Nat → List Action → List Action → Bool
  | 0, _, _ => false
  | _ + 1, [], [] => true
  | fuel + 1, .atom a :: left, .atom b :: right =>
      decide (AtomCompatible code decls a b) && check code decls fuel left right
  | fuel + 1, .guard pairs a :: left, .guard other b :: right =>
      decide (pairs = other) && decide (SparseReplay.ceiling a = SparseReplay.ceiling b) &&
        check code decls fuel (spine a) (spine b) && check code decls fuel left right
  | _ + 1, _, _ => false

theorem check_sound (accepted : check code decls fuel left right = true) :
    List.Forall₂ (Relates code decls) left right := by
  induction fuel generalizing left right with
  | zero => simp [check] at accepted
  | succ fuel ih =>
      cases left with
      | nil => cases right <;> simp_all [check]
      | cons a left =>
          cases right with
          | nil => simp [check] at accepted
          | cons b right =>
              cases a <;> cases b <;> simp only [check, Bool.and_eq_true, decide_eq_true_eq]
                at accepted
              all_goals try contradiction
              · exact .cons (.atom accepted.1) (ih accepted.2)
              · obtain ⟨⟨⟨rfl, reserved⟩, body⟩, tail⟩ := accepted
                exact .cons (.guard (ih body) reserved) (ih tail)

private theorem split {α β : Type*} {relation : α → β → Prop} {a b : List α} {other : List β}
    (same : List.Forall₂ relation (a ++ b) other) :
    ∃ left right, other = left ++ right ∧ List.Forall₂ relation a left ∧
      List.Forall₂ relation b right := by
  induction a generalizing other with
  | nil => exact ⟨[], other, rfl, .nil, same⟩
  | cons head tail ih =>
      cases same with
      | cons first rest =>
          obtain ⟨left, right, rfl, a, b⟩ := ih rest
          exact ⟨_ :: left, right, rfl, .cons first a, b⟩

/-- Changing target representation leaves every actual returned cursor and history intact. -/
theorem replay (matched : SparseReplay.Derivation code decls before source target after)
    (same : List.Forall₂ (Relates code decls) target other) :
    SparseReplay.Derivation code decls before source other after := by
  induction matched generalizing other with
  | skip before => cases same; exact .skip before
  | leaf matched =>
      cases same with
      | cons head tail =>
          cases tail
          cases head with
          | atom compatible =>
              apply SparseReplay.Derivation.leaf
              rw [← gap compatible]
              exact matched.imp (fun _ _ proof ↦ preparation compatible proof)
  | seq first second ia ib =>
      obtain ⟨left, right, rfl, a, b⟩ := split same
      exact .seq (ia a) (ib b)
  | guard inside selector ih =>
      cases same with
      | cons head tail =>
          cases tail
          cases head with
          | guard body reserved =>
              rw [reserved]
              exact .guard (ih body) selector

#verify_clean check_sound
#verify_clean ordinary
#verify_clean preparation
#verify_clean gap
#verify_clean AtomCompatible.allocations
#verify_clean replay

end FormalRV.Compile.TargetReplayTransport
