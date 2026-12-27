import FormalRV.Compile.Execution.Guarded.GuardedExecutionSimulation

/-!
# Preparation and record matching for every branch cursor of a retained guard

This module generates preparation/record matching evidence for every branch cursor of a retained guard
(`checkAtoms`, `certify`, `certifyAll`, `Derivation`). The join retains both taken and skipped active
bindings but reserves the same physical band (`reserve`, `atom_reserved`, `atoms_reserved`,
`Derivation.reserved`), and `certifyAll_sound` states soundness. This is executable structural
certification; quantum observation laws remain separate.
-/

namespace FormalRV.Compile.DynamicPreparationMatch

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (CodeBlock)
open GuardedPreparationCursor (Cursor)
open GuardedTargetExecution (Action)

def Cursor.ofMatching (c : PreparationMatch.Cursor) : Cursor :=
  ⟨c.ports.next, c.ports.family, c.ports.addressing, c.records⟩

def reserve (c : Cursor) (count : Nat) : Cursor :=
  { c with reserved := c.reserved + count }

/-- Flatten only sequencing: each runtime guard and its entry predicate remain intact. -/
def spine : Action → List Action
  | .skip => []
  | .seq first second => spine first ++ spine second
  | action => [action]

def cost (input : List Action) : Nat :=
  (input.map GuardedExecutionSimulation.reservations).sum

abbrev Matched (code : CodeBlock) (decls : List (String × String × Nat))
    (source : SourceExecution.Action) (target : TargetExecution.Action) (before after : Cursor) :=
  PreparationMatch.Atom code decls before.matching source target after.matching

def checkAtoms (code : CodeBlock) (decls : List (String × String × Nat))
    (source : SourceExecution.Action) (target : TargetExecution.Action) :
    (before : List Cursor) → Option { after : List Cursor //
      List.Forall₂ (Matched code decls source target) before after }
  | [] => some ⟨[], .nil⟩
  | before :: rest => do
      let head ← PreparationMatch.checkAtom code decls before.matching source target
      let tail ← checkAtoms code decls source target rest
      return ⟨Cursor.ofMatching head.val :: tail.val, .cons head.property tail.property⟩

inductive Derivation (code : CodeBlock) (decls : List (String × String × Nat)) :
    List Cursor → SourceExecution.Action → List Action → List Cursor → Prop where
  | skip (before) : Derivation code decls before .skip [] before
  | leaf {before after source target}
      (matched : List.Forall₂ (Matched code decls source target) before after) :
      Derivation code decls before source [.atom target] after
  | seq {before middle after first second left right}
      (a : Derivation code decls before first left middle)
      (b : Derivation code decls middle second right after) :
      Derivation code decls before (.seq first second) (left ++ right) after
  | guard {before taken ctx site body target pair}
      (inside : Derivation code decls before body (spine target) taken)
      (selector : ∀ c ∈ before, c.records.lookup site.reg (ctx.index site.idx) = some pair) :
      Derivation code decls before (.guard ctx site body) [.guard [pair] target]
        (taken ++ before.map (fun c ↦ reserve c (GuardedExecutionSimulation.reservations target)))

structure Prefix (code : CodeBlock) (decls : List (String × String × Nat))
    (before : List Cursor) (source : SourceExecution.Action) (input : List Action) where
  after : List Cursor
  consumed : List Action
  rest : List Action
  coverage : input = consumed ++ rest
  derivation : Derivation code decls before source consumed after

private def atomPrefix (code : CodeBlock) (decls : List (String × String × Nat))
    (before : List Cursor) (source : SourceExecution.Action) (input : List Action) :
    Option (Prefix code decls before source input) :=
  match input with
  | .atom target :: rest => do
      let checked ← checkAtoms code decls source target before
      return ⟨checked.val, [.atom target], rest, rfl, .leaf checked.property⟩
  | _ => none

/-- Source destinations and latest record writers come from the existing independent matcher.
A continuation is checked against every possible incoming cursor, including skipped guards. -/
def certify (code : CodeBlock) (decls : List (String × String × Nat))
    (before : List Cursor) (source : SourceExecution.Action) (input : List Action) :
    Option (Prefix code decls before source input) :=
  match source with
  | .skip => some ⟨before, [], input, rfl, .skip before⟩
  | .seq first second => do
      let left ← certify code decls before first input
      let right ← certify code decls left.after second left.rest
      return ⟨right.after, left.consumed ++ right.consumed, right.rest,
        left.coverage.trans ((congrArg (List.append left.consumed) right.coverage).trans
          (List.append_assoc _ _ _).symm), .seq left.derivation right.derivation⟩
  | .guard ctx site body =>
      match input with
      | .guard [pair] target :: rest => do
          if hs : ∀ c ∈ before, c.records.lookup site.reg (ctx.index site.idx) = some pair then
            let inside ← certify code decls before body (spine target)
            if he : inside.rest = [] then
              have hc : spine target = inside.consumed := by
                simpa only [he, List.append_nil] using! inside.coverage
              return ⟨inside.after ++ before.map
                (fun c ↦ reserve c (GuardedExecutionSimulation.reservations target)),
                [.guard [pair] target], rest, rfl,
                .guard (by simpa only [hc] using! inside.derivation) hs⟩
            else none
          else none
      | input => atomPrefix code decls before (.guard ctx site body) input
  | source => atomPrefix code decls before source input

def certifyAll (code : CodeBlock) (decls : List (String × String × Nat))
    (before : List Cursor) (source : SourceExecution.Action) (target : Action) :
    Option { after : List Cursor // Derivation code decls before source (spine target) after } := do
  let checked ← certify code decls before source (spine target)
  if he : checked.rest = [] then
    have hc : spine target = checked.consumed := by
      simpa only [he, List.append_nil] using! checked.coverage
    return ⟨checked.after, by simpa only [hc] using! checked.derivation⟩
  else none

theorem cost_spine (target : Action) :
    cost (spine target) = GuardedExecutionSimulation.reservations target := by
  induction target with
  | skip => rfl
  | atom action => simp [spine, cost]
  | seq first second ih₁ ih₂ =>
      simpa [spine, cost, List.map_append, List.sum_append,
        GuardedExecutionSimulation.reservations] using! congrArg₂ Nat.add ih₁ ih₂
  | guard pairs body ih => simp [spine, cost]

variable {code : CodeBlock}

private theorem atom_reserved {before after : PreparationMatch.Cursor}
    (matched : PreparationMatch.Atom code decls before source target after) :
    after.ports.next =
      before.ports.next + GuardedExecutionSimulation.reservations (.atom target) := by
  cases matched with
  | ordinary h => cases h <;> rfl
  | preparation h => rfl

private theorem atoms_reserved
    (matched : List.Forall₂ (Matched code decls source target) before after)
    (start : Nat) (hb : ∀ c ∈ before, c.reserved = start) :
    ∀ c ∈ after, c.reserved = start + GuardedExecutionSimulation.reservations (.atom target) := by
  induction matched with
  | nil => simp
  | @cons b a bs as h ht ih =>
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact (atom_reserved h).trans (congrArg (· + _) (hb b List.mem_cons_self))
      · exact ih (fun x hx ↦ hb x (List.mem_cons_of_mem b hx)) c hc

/-- Every generated branch cursor has the same exact final static reservation boundary. -/
theorem Derivation.reserved
    (checked : Derivation code decls before source input after)
    (start : Nat) (hb : ∀ c ∈ before, c.reserved = start) :
    ∀ c ∈ after, c.reserved = start + cost input := by
  induction checked generalizing start with
  | skip before => simpa [cost] using! hb
  | leaf matched => simpa [cost] using! atoms_reserved matched start hb
  | seq left right ih₁ ih₂ =>
      simpa [cost, List.map_append, List.sum_append, Nat.add_assoc] using!
        ih₂ _ (ih₁ start hb)
  | @guard before taken ctx site body target pair inside selector ih =>
      intro c hc
      rcases List.mem_append.mp hc with ht | hf
      · have hi := ih start hb c ht
        rw [cost_spine] at hi
        simpa [cost, GuardedExecutionSimulation.reservations] using! hi
      · obtain ⟨old, ho, rfl⟩ := List.mem_map.mp hf
        simp [reserve, hb old ho, cost, GuardedExecutionSimulation.reservations]

theorem certifyAll_sound (code : CodeBlock) (decls : List (String × String × Nat))
    (before : Cursor) (source : SourceExecution.Action) (target : Action)
    (h : (certifyAll code decls [before] source target).isSome = true) :
    ∃ after, Derivation code decls [before] source (spine target) after ∧
      ∀ c ∈ after,
        c.reserved = before.reserved + GuardedExecutionSimulation.reservations target := by
  let checked := (certifyAll code decls [before] source target).get h
  refine ⟨checked.val, checked.property, ?_⟩
  simpa [cost_spine] using! checked.property.reserved before.reserved (by simp)

#verify_clean checkAtoms
#verify_clean certify
#verify_clean certifyAll
#verify_clean cost_spine
#verify_clean Derivation.reserved
#verify_clean certifyAll_sound

end FormalRV.Compile.DynamicPreparationMatch
