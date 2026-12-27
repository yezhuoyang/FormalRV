import FormalRV.Compile.Lowering.Walk.SparseSourceEffects
import FormalRV.Compile.Lowering.Scoped.Port.ScopedPortHistory

/-!
# Port history of the native recursive preparation barrier

The native recursive preparation barrier has an actual finite write history on each execution branch.
`Transition` relates two preparation cursors under an effect mask; `atom`, `atoms` and `replay` build it from
replay, and `densePlan` and `plan` from the plan. Sparse reservations do not create ports, and CCZ delivery
writes all three. The existing scoped call-return interface receives this history directly from replay
(`Transition.scoped`, `inferred`, `certified`).
-/

namespace FormalRV.Compile.RecursivePortReturnHistory

open FormalRV.QParamPPM
open SourceEffects (Flags action body)
open GuardedPreparationCursor (Cursor)

def Transition (effects : Flags) (before after : PreparationMatch.Cursor) : Prop :=
  after.ports.family = before.ports.family ∧ ∃ writes : List PortHistory.Write,
    after.ports.addressing.ancilla = PortHistory.apply writes before.ports.addressing.ancilla ∧
      (effects.ports = false → writes = [])

theorem unchanged (effects : Flags) (before after : PreparationMatch.Cursor)
    (family : after.ports.family = before.ports.family)
    (ports : after.ports.addressing.ancilla = before.ports.addressing.ancilla) :
    Transition effects before after := ⟨family, [], ports, fun _ ↦ rfl⟩

theorem Transition.weaken (bounded : EffectInference.covers large small = true)
    (h : Transition small before after) : Transition large before after := by
  obtain ⟨family, writes, same, absent⟩ := h
  exact ⟨family, writes, same, fun h ↦ absent ((EffectInference.covers_fields bounded).1 h)⟩

theorem Transition.trans (first : Transition effects before middle)
    (second : Transition effects middle after) : Transition effects before after := by
  obtain ⟨fa, a, sa, ea⟩ := first
  obtain ⟨fb, b, sb, eb⟩ := second
  refine ⟨fb.trans fa, b ++ a, ?_, ?_⟩
  · rw [PortHistory.apply_append, ← sa]
    exact sb
  · intro absent
    rw [ea absent, eb absent]
    rfl

variable {code : FormalRV.QParamQEC.Syntax.CodeBlock}

theorem atom (handlers : String → Flags)
    (matched : PreparationMatch.Atom code decls before source target after) :
    Transition (action handlers source) before after := by
  cases matched with
  | ordinary matched => exact unchanged _ _ _ rfl rfl
  | @preparation ctx species destination positive =>
      refine ⟨rfl, PortHistory.span before.ports.family (ctx.index destination)
        before.ports.next (PreparationExecution.arity species), ?_, ?_⟩
      · funext i
        rw [PortHistory.apply_span]
        rfl
      · simp [action, body]

theorem atoms (handlers : String → Flags)
    (matched : List.Forall₂ (DynamicPreparationMatch.Matched code decls source target)
      before after) :
    ∀ output ∈ after, ∃ input ∈ before,
      Transition (action handlers source) input.matching output.matching := by
  induction matched with
  | nil => intro output present; simp at present
  | cons matched rest ih =>
      intro output present
      rcases List.mem_cons.mp present with rfl | present
      · exact ⟨_, List.mem_cons_self, atom handlers matched⟩
      · obtain ⟨input, member, transition⟩ := ih output present
        exact ⟨input, List.mem_cons_of_mem _ member, transition⟩

theorem replay (handlers : String → Flags)
    (d : SparseReplay.Derivation code decls before source target after) :
    ∀ output ∈ after, ∃ input ∈ before,
      Transition (action handlers source) input.matching output.matching := by
  induction d with
  | skip => intro output present; exact ⟨output, present, unchanged _ _ _ rfl rfl⟩
  | leaf matched =>
      intro output present
      obtain ⟨reserved, member, transition⟩ := atoms handlers matched output present
      obtain ⟨input, inputMember, rfl⟩ := List.mem_map.mp member
      exact ⟨input, inputMember, transition⟩
  | seq first second ia ib =>
      intro output present
      obtain ⟨middle, member, b⟩ := ib output present
      obtain ⟨input, inputMember, a⟩ := ia middle member
      exact ⟨input, inputMember,
        (a.weaken (SparseSourceEffects.covers_left _ _)).trans
          (b.weaken (SparseSourceEffects.covers_right _ _))⟩
  | guard inside selector ih =>
      intro output present
      rcases List.mem_append.mp present with present | present
      · exact ih output present
      · obtain ⟨input, inputMember, rfl⟩ := List.mem_map.mp present
        exact ⟨input, inputMember, unchanged _ _ _ rfl rfl⟩

def returned (effects : Flags) (depth : Nat) (older : List ScopedPortRelocation.Export) :=
  if effects.ports then ⟨.barrier none, depth⟩ :: older else older

theorem densePlan (handlers : String → Flags)
    (d : DynamicReplay.Plan code decls before source target after) :
    ∀ output ∈ after, ∃ input ∈ before,
      Transition (action handlers source) input.matching output.matching := by
  induction d with
  | skip => intro output present; exact ⟨output, present, unchanged _ _ _ rfl rfl⟩
  | leaf matched => exact atoms handlers matched
  | seq first second ia ib =>
      intro output present
      obtain ⟨middle, member, b⟩ := ib output present
      obtain ⟨input, inputMember, a⟩ := ia middle member
      exact ⟨input, inputMember,
        (a.weaken (SparseSourceEffects.covers_left _ _)).trans
          (b.weaken (SparseSourceEffects.covers_right _ _))⟩
  | guard inside selector ih =>
      intro output present
      rcases List.mem_append.mp present with present | present
      · exact ih output present
      · obtain ⟨input, inputMember, rfl⟩ := List.mem_map.mp present
        exact ⟨input, inputMember, unchanged _ _ _ rfl rfl⟩

theorem plan (handlers : String → Flags)
    (d : SparseReplay.Plan code decls before source target after) :
    ∀ output ∈ after, ∃ input ∈ before,
      Transition (action handlers source) input.matching output.matching := by
  induction d with
  | checked d => exact densePlan handlers d
  | reserve amount inside ih =>
      intro output present
      obtain ⟨reserved, member, transition⟩ := ih output present
      obtain ⟨input, inputMember, rfl⟩ := List.mem_map.mp member
      exact ⟨input, inputMember, transition⟩
  | seq first second ia ib =>
      intro output present
      obtain ⟨middle, member, b⟩ := ib output present
      obtain ⟨input, inputMember, a⟩ := ia middle member
      exact ⟨input, inputMember,
        (a.weaken (SparseSourceEffects.covers_left _ _)).trans
          (b.weaken (SparseSourceEffects.covers_right _ _))⟩
  | guard amount inside selector ih =>
      intro output present
      rcases List.mem_append.mp present with present | present
      · exact ih output present
      · obtain ⟨input, inputMember, rfl⟩ := List.mem_map.mp present
        exact ⟨input, inputMember, unchanged _ _ _ rfl rfl⟩

theorem Transition.scoped (h : Transition effects input.matching output.matching)
    (env : TranslationValidation.Environment) (offset : FormalRV.QEC.Parametric.IdxExpr)
    (above depth : Nat) (older : List ScopedPortRelocation.Export) :
    ScopedPortHistory.Relates env offset above older
      (returned effects depth older) input output := by
  obtain ⟨family, writes, same, absent⟩ := h
  refine ⟨family, ?_⟩
  cases active : effects.ports with
  | false =>
      have unchanged := absent active
      simp only [unchanged] at same
      change output.addressing.ancilla = input.addressing.ancilla at same
      simp only [returned, active, Bool.false_eq_true, ↓reduceIte, same]
      exact ScopedPortHistory.refl env offset above input.family older input.addressing.ancilla
  | true =>
      simp only [returned, active, ↓reduceIte]
      refine ⟨[(⟨.barrier none, depth⟩, writes)], rfl, ?_, ?_⟩
      · intro item member
        obtain rfl := List.mem_singleton.mp member
        simp [ScopedPortRelocation.move, SymbolicPorts.Represents]
      · simpa only [ScopedPortHistory.writes, List.flatMap_cons, List.flatMap_nil,
          List.append_nil] using! same

/-- Accepted replay supplies the native stub's preparation return, with no supplied port
history and with the same reserved-versus-active distinction as ordinary scoped calls. -/
theorem inferred (env : TranslationValidation.Environment)
    (offset : FormalRV.QEC.Parametric.IdxExpr) (above depth : Nat)
    (older : List ScopedPortRelocation.Export)
    (d : SparseReplay.Derivation code decls before
      (SourceExecution.expand gadgets fuel ctx program) target after) :
    ScopedPortHistory.Branches env offset above older
      (returned (body (EffectInference.lookup (EffectInference.infer gadgets)) program) depth older)
      before after := by
  intro output present
  obtain ⟨input, inputMember, transition⟩ := replay _ d output present
  exact ⟨input, inputMember, (transition.weaken
    (SparseSourceEffects.expanded _
      (EffectInference.infer_checked gadgets) fuel ctx program)).scoped
    env offset above depth older⟩

/-- Apply the return theorem directly to a receipt emitted by the executable sparse checker. -/
theorem certified (env : TranslationValidation.Environment)
    (offset : FormalRV.QEC.Parametric.IdxExpr) (above depth : Nat)
    (older : List ScopedPortRelocation.Export)
    (c : SparseReplay.Certificate code decls before
      (SourceExecution.expand gadgets fuel ctx program) target) :
    ScopedPortHistory.Branches env offset above older
      (returned (body (EffectInference.lookup (EffectInference.infer gadgets)) program) depth older)
      before c.after := by
  intro output present
  obtain ⟨input, inputMember, transition⟩ := plan _ c.plan output present
  exact ⟨input, inputMember, (transition.weaken
    (SparseSourceEffects.expanded _
      (EffectInference.infer_checked gadgets) fuel ctx program)).scoped
    env offset above depth older⟩

#verify_clean unchanged
#verify_clean Transition.weaken
#verify_clean Transition.trans
#verify_clean atom
#verify_clean atoms
#verify_clean replay
#verify_clean densePlan
#verify_clean plan
#verify_clean Transition.scoped
#verify_clean inferred
#verify_clean certified

end FormalRV.Compile.RecursivePortReturnHistory
