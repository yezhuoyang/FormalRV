import FormalRV.Examples.GE2021Readout.ReadoutAssembly
import FormalRV.Examples.GE2021Readout.ReadoutCallNames
import FormalRV.Examples.GE2021Readout.ExtractionMemory
import FormalRV.QParamSpecSys.SourceAssembly.SourceFamilyAssembly
import FormalRV.QParamSpecSys.SourceAssembly.SourceActionCounts

/-! The complete mixed readout body reuses the extraction family at every call site.
All caller scopes and loop instances are assembled by the generic source rule. This retains
opaque calls in the canonical registry; whole-body memory and service admission are separate. -/
namespace FormalRV.Examples.GE2021Readout.ReadoutSourceLayout
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Materialize
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option Elab.async false

theorem call_context {globals locals : Bindings} {active : List String} {offset : Nat}
    {args : List IdxExpr} {time : Time}
    (source : SourceFamilyAssembly.HasSource Input.program.gadgets globals locals active offset
      (.call "surfaceRound" args time)) :
    active.contains "surfaceRound" = false ∧ args.length = 3 ∧
      (args.all (exprClosed (locals ++ globals)) &&
        exprClosed (locals ++ globals) time.value) = true := by
  obtain ⟨_, source⟩ := source
  cases source with
  | call fresh found header body =>
      rename_i gadget
      have same : gadget = Input.extraction := by
        have saved : Input.program.gadgets.find? (fun g ↦ g.name == "surfaceRound") =
            some Input.extraction := by rfl
        exact Option.some.inj (found.symm.trans saved)
      subst gadget
      obtain ⟨⟨arity, argsClosed⟩, timeClosed⟩ :=
        Bool.and_eq_true_iff.mp header |>.imp_left Bool.and_eq_true_iff.mp
      exact ⟨fresh, of_decide_eq_true arity, Bool.and_eq_true_iff.mpr ⟨argsClosed, timeClosed⟩⟩

noncomputable def family (globals : Bindings) : SourceFamilyAssembly.Family Input.timing
    Input.program.gadgets globals (ExtractionContract.fields globals)
    (VerifiedResources.factoryDemand []) (fun name ↦ name == "surfaceRound") := by
  intro locals active offset name args time allowed source
  have same : name = "surfaceRound" := of_decide_eq_true allowed
  subst name
  obtain ⟨fresh, arity, closed⟩ := call_context source
  rcases args with _ | ⟨data, _ | ⟨ancilla, _ | ⟨syndrome, rest⟩⟩⟩
  all_goals try simp at arity
  have tail : rest = [] := by simpa using arity
  subst rest
  exact ExtractionMemory.callBlock globals locals active offset data ancilla syndrome time fresh closed

/-- Parametric construction: no loop count or concrete caller coordinate is evaluated. -/
noncomputable def body (globals locals : Bindings) (epoch : Nat) (active : List String)
    (fresh : active.contains "surfaceRound" = false)
    (supplied : ParameterScope.Supplies ReadoutAssembly.scope (locals ++ globals)) :=
  SourceFamilyAssembly.assemble (family globals) Input.readout.body locals active epoch
    ReadoutCallNames.allowed
    ⟨_, ReadoutAssembly.source globals locals epoch active fresh supplied⟩

theorem exact_ops (globals locals : Bindings) (epoch : Nat) (active : List String)
    (fresh : active.contains "surfaceRound" = false)
    (supplied : ParameterScope.Supplies ReadoutAssembly.scope (locals ++ globals)) :
    (body globals locals epoch active fresh supplied).groups.flatMap
      GadgetServices.CertifiedGroup.ops = ReadoutAssembly.operations globals locals epoch :=
  SourceFamilyAssembly.exact_ops (family globals) ReadoutCallNames.allowed
    (ReadoutAssembly.source globals locals epoch active fresh supplied)

noncomputable def root := body Input.program.witness ReadoutAssembly.locals 0 ["readout"]
  (by rfl) ReadoutAssembly.root_scope

theorem root_exact : root.groups.flatMap GadgetServices.CertifiedGroup.ops =
    ReadoutAssembly.rootOps := exact_ops _ _ _ _ (by rfl) ReadoutAssembly.root_scope

theorem source_counts :
    SourceActionCounts.count false Input.program.witness ReadoutAssembly.locals Input.readout.body =
      3093 ∧
    SourceActionCounts.count true Input.program.witness ReadoutAssembly.locals Input.readout.body =
      243 := by decide +kernel

theorem caller_obligations : root.actions.length = 3336 := by
  rw [SourceActionCounts.size root.layout, source_counts.1, source_counts.2]

theorem opaque_calls : (root.actions.map (SourceActionCounts.weight true)).sum = 243 :=
  (SourceActionCounts.exact root.layout true).trans source_counts.2

#verify_clean call_context
#verify_clean family
#verify_clean body
#verify_clean exact_ops
#verify_clean root
#verify_clean root_exact
#verify_clean source_counts
#verify_clean caller_obligations
#verify_clean opaque_calls
end FormalRV.Examples.GE2021Readout.ReadoutSourceLayout
