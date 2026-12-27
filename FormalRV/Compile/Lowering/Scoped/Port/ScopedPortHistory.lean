import FormalRV.Compile.Lowering.Scoped.Control.ScopedControlContext

/-!
# Exact active-port histories for scoped lowering

This module defines exact active-port extensions for scoped lowering: a `History` pairs each export with its
port writes, `Valid` and `Delta` relate an incoming active map to its extension, and `Relates` and `Branches`
lift this to cursors. Reservations remain independent of these histories: a skipped delivery writes no ports
(`skipped`), while a taken multi-port delivery records every placed patch (`taken`, `preparation`). The
incoming active map and all producer origins are fixed. `leaf`, `sequence` and `control` construct the
histories from accepted leaf, sequence and control lowering.
-/

namespace FormalRV.Compile.ScopedPortHistory

open TranslationValidation (Environment)
open FormalRV.QEC.Parametric (IdxExpr)
open ScopedPortRelocation (Export move)
open GuardedPreparationCursor (Cursor)
open ScopedSequenceRecords (State)

abbrev History := List (Export × List PortHistory.Write)

def writes (actual : History) : List PortHistory.Write := actual.flatMap Prod.snd

def Valid (env : Environment) (offset : IdxExpr) (above : Nat) (family : String)
    (actual : History) : Prop :=
  ∀ item ∈ actual, SymbolicPorts.Represents env family (move offset above item.1).entry item.2

def Delta (env : Environment) (offset : IdxExpr) (above : Nat) (family : String)
    (before after : List Export) (input output : PortHistory.Map) : Prop :=
  ∃ actual : History, after = actual.map Prod.fst ++ before ∧
    Valid env offset above family actual ∧ output = PortHistory.apply (writes actual) input

theorem refl (env : Environment) (offset : IdxExpr) (above : Nat) (family : String)
    (entries : List Export) (ports : PortHistory.Map) :
    Delta env offset above family entries entries ports ports :=
  ⟨[], rfl, by simp [Valid], rfl⟩

theorem trans (left : Delta env offset above family before middle input intermediate)
    (right : Delta env offset above family middle after intermediate output) :
    Delta env offset above family before after input output := by
  obtain ⟨a, ha, va, ra⟩ := left
  obtain ⟨b, hb, vb, rb⟩ := right
  refine ⟨b ++ a, by simp only [List.map_append, List.append_assoc, hb, ha], ?_, ?_⟩
  · intro item member
    rcases List.mem_append.mp member with member | member
    · exact vb item member
    · exact va item member
  · simp only [writes, List.flatMap_append, PortHistory.apply_append, rb, ra]

theorem taken (inside : Delta env offset above family before.position.bindings.ports
    after.position.bindings.ports input output) :
    Delta env offset above family before.position.bindings.ports
      (ScopedGuardReturn.close before after).position.bindings.ports input output := by
  obtain ⟨actual, shape, valid, ledger⟩ := inside
  refine ⟨actual.map (fun item ↦ (ScopedGuardReturn.port item.1, item.2)), ?_, ?_, ?_⟩
  · change (ScopedGuardReturn.ports before after).map _ ++ _ = _
    rw [ScopedGuardReturn.ports_prefix shape]
    simp only [List.map_map, Function.comp_def]
  · intro item member
    obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp member
    rw [ScopedGuardReturn.port_move]
    exact GuardExports.port_represents (valid original originalMember)
  · simpa only [writes, List.flatMap_map, Function.comp_def] using! ledger

theorem skipped (env : Environment) (offset : IdxExpr) (above : Nat) (family : String)
    (before after : State) (input : PortHistory.Map) :
    Delta env offset above family before.position.bindings.ports
      (ScopedGuardReturn.close before after).position.bindings.ports input input := by
  refine ⟨(ScopedGuardReturn.ports before after).map
    (fun item ↦ (ScopedGuardReturn.port item, [])), ?_, ?_, ?_⟩
  · simp only [ScopedGuardReturn.close, List.map_map, Function.comp_def]
  · intro item member
    obtain ⟨original, _, rfl⟩ := List.mem_map.mp member
    rw [ScopedGuardReturn.port_move]
    exact GuardExports.port_empty (move offset above original).entry
  · unfold writes
    rw [List.flatMap_map, List.flatMap_eq_nil_iff.mpr (by intro item member; rfl)]
    rfl

def preparation (env : Environment) (offset : IdxExpr) (depth : Nat) (family : String)
    (source patch : IdxExpr) : Nat → History
  | 0 => []
  | count + 1 =>
      (⟨.prepared source patch, depth⟩,
        [⟨env.eval source, family, env.eval offset + env.eval patch, 0⟩]) ::
      preparation env offset depth family (.add source (.lit 1)) (.add patch (.lit 1)) count

theorem preparation_shape (env : Environment) (offset : IdxExpr) (depth : Nat) (family : String)
    (source patch : IdxExpr) (count : Nat) :
    (preparation env offset depth family source patch count).map Prod.fst =
      ScopedPortRelocation.prepare depth true source patch count := by
  induction count generalizing source patch with
  | zero => rfl
  | succ count ih =>
      simp only [preparation, ScopedPortRelocation.prepare, PortPreparation.exports,
        List.map_cons, ↓reduceIte] at ih ⊢
      rw [ih]

theorem preparation_valid (env : Environment) (offset : IdxExpr) (above depth : Nat)
    (family : String) (source patch : IdxExpr) (count : Nat) (fresh : above < depth) :
    Valid env offset above family (preparation env offset depth family source patch count) := by
  induction count generalizing source patch with
  | zero => simp [Valid, preparation]
  | succ count ih =>
      intro item member
      rcases List.mem_cons.mp member with rfl | member
      · simp [move, ScopedPortRelocation.movePair, fresh, SymbolicPorts.Represents,
          Environment.eval, nexpr_eval]
      · exact ih _ _ item member

theorem preparation_writes (env : Environment) (offset : IdxExpr) (depth : Nat)
    (family : String) (source patch : IdxExpr) (count : Nat) :
    writes (preparation env offset depth family source patch count) =
      PortHistory.span family (env.eval source) (env.eval offset + env.eval patch) count := by
  induction count generalizing source patch with
  | zero => rfl
  | succ count ih =>
      simp only [preparation, writes, List.flatMap_cons, List.singleton_append]
      change _ :: writes (preparation env offset depth family _ _ count) = _
      rw [ih]
      simp [PortHistory.span, Environment.eval, nexpr_eval, Nat.add_assoc]

def Relates (env : Environment) (offset : IdxExpr) (above : Nat)
    (before after : List Export) (input output : Cursor) : Prop :=
  output.family = input.family ∧ Delta env offset above input.family before after
    input.addressing.ancilla output.addressing.ancilla

theorem leaf (result : ScopedLeafEmission.Result cfg caller position source)
    (offset : ProgramRelocation.Offsets) (above depth : Nat) (env : Environment) (cursor : Cursor)
    (fresh : above < depth)
    (reserved : env.eval offset.logical + env.eval caller.next = cursor.reserved) :
    Relates env offset.logical above caller.ports (result.bindings depth).ports cursor
      (ScopedCursorContext.update result offset above env cursor) := by
  refine ⟨?_, ?_⟩
  · cases shape : result.op <;> simp [ScopedCursorContext.update, shape, Cursor.prepare,
    Cursor.write]
  · rw [ScopedCursorContext.result_ports]
    cases shape : result.op with
    | prepare species source =>
        refine ⟨preparation env offset.logical depth cursor.family source caller.next
          (PreparationExecution.arity species), ?_, preparation_valid _ _ _ _ _ _ _ _ fresh, ?_⟩
        · rw [preparation_shape]
          rfl
        · rw [preparation_writes, reserved]
          simpa only [ScopedCursorContext.update, shape] using!
            PortHistory.prepare cursor true species (env.eval source)
    | measure target reg index | frame target | rotation spec | conditional band target =>
        simpa only [ScopedCursorContext.newPorts, List.map_nil, List.nil_append,
          ScopedCursorContext.update, shape] using!
          refl env offset.logical above cursor.family caller.ports cursor.addressing.ancilla

theorem Relates.trans (left : Relates env offset above before middle input intermediate)
    (right : Relates env offset above middle after intermediate output) :
    Relates env offset above before after input output :=
  ⟨right.1.trans left.1, ScopedPortHistory.trans left.2 (left.1 ▸ right.2)⟩

theorem sequence (d : ScopedSequenceRecords.Lowered cfg depth before source output)
    (valid : ScopedCursorContext.Invariant cfg offset above env ctx before cursor)
    (fresh : above < depth) (rounds : 0 < cfg.code.d) :
    Relates env offset.logical above before.position.bindings.ports
      output.after.position.bindings.ports cursor (d.execute offset above env cursor) := by
  induction d generalizing cursor with
  | nop | conditional | familyConditional => exact ⟨rfl, refl _ _ _ _ _ _⟩
  | leaf result plain => exact leaf result offset above depth env cursor fresh valid.reserved
  | seq a b ia ib => exact (ia valid).trans (ib (a.context valid fresh rounds))

def Branches (env : Environment) (offset : IdxExpr) (above : Nat)
    (before after : List Export) (inputs outputs : List Cursor) : Prop :=
  ∀ output ∈ outputs, ∃ input ∈ inputs, Relates env offset above before after input output

theorem control (d : ScopedControlLowering.Lowered cfg depth before source output)
    (cursors : List Cursor)
    (valid : ∀ c ∈ cursors, ScopedCursorContext.Invariant cfg offset above env ctx before c)
    (fresh : above < depth) (rounds : 0 < cfg.code.d) :
    Branches env offset.logical above before.position.bindings.ports
      output.after.position.bindings.ports cursors (d.execute offset above env cursors) := by
  induction d generalizing cursors ctx with
  | sequence body =>
      intro c member
      obtain ⟨initial, initialMember, rfl⟩ := List.mem_map.mp member
      exact ⟨initial, initialMember, sequence body (valid initial initialMember) fresh rounds⟩
  | embed indexed body ih =>
      exact ih cursors (fun c member ↦ ScopedEmbeddingContext.enter (valid c member) indexed)
        fresh rounds
  | seq a b ia ib =>
      intro c member
      obtain ⟨middle, middleMember, right⟩ := ib _ (a.contexts cursors valid fresh rounds)
        fresh rounds c member
      obtain ⟨initial, initialMember, left⟩ := ia cursors valid fresh rounds middle middleMember
      exact ⟨initial, initialMember, left.trans right⟩
  | guard indexed selected body ih =>
      intro c member
      rcases List.mem_append.mp member with member | member
      · obtain ⟨initial, initialMember, inside⟩ := ih cursors valid fresh rounds c member
        exact ⟨initial, initialMember, inside.1, taken inside.2⟩
      · obtain ⟨initial, initialMember, rfl⟩ := List.mem_map.mp member
        exact ⟨initial, initialMember, rfl, skipped env offset.logical above initial.family _ _ _⟩

#verify_clean refl
#verify_clean trans
#verify_clean taken
#verify_clean skipped
#verify_clean preparation_shape
#verify_clean preparation_valid
#verify_clean preparation_writes
#verify_clean leaf
#verify_clean Relates.trans
#verify_clean sequence
#verify_clean control

end FormalRV.Compile.ScopedPortHistory
