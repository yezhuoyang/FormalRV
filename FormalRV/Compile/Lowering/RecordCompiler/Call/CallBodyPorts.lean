import FormalRV.Compile.Lowering.RecordCompiler.Call.CallBodyReturn

/-!
# Active ports returned by a constructed callee body

This module returns the active ports produced by a constructed callee body (`entry`, `exports`): the moved
origin tags determine which addresses are already placed. `returned` and `scope` show that simultaneous
substitution changes the caller-visible indices while the actual writes and imported caller ports stay in
their own resource frame.
-/

namespace FormalRV.Compile.CallBodyPorts

open FormalRV.QParamPPM
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open CallBodyConstruction (Result)
open CallBodyReturn (bindings)

def entry (r : Result cfg offset above depth serial env before gadgets decls name args)
    (port : ScopedPortRelocation.Export) : SymbolicPorts.Export :=
  CallReturn.port (bindings r) (.lit 0)
    (ScopedPortRelocation.move
      (CallEntryState.frozen env (CallEntryState.bases cfg offset before)).logical above port).entry

def exports (r : Result cfg offset above depth serial env before gadgets decls name args) :
    List SymbolicPorts.Export := r.output.after.core.position.bindings.ports.map (entry r)

private theorem zero_write (w : PortHistory.Write) : CallReturn.portWrite 0 w = w := by
  cases w
  simp [CallReturn.portWrite]

theorem returned (r : Result cfg offset above depth serial env before gadgets decls name args)
    (family : String) (older : List SymbolicPorts.Export) (input output : PortHistory.Map)
    (tracked : SymbolicPorts.Tracks env family older input)
    (history : ScopedPortHistory.Delta r.environment
      (CallEntryState.frozen env (CallEntryState.bases cfg offset before)).logical above family []
      r.output.after.core.position.bindings.ports input output) :
    SymbolicPorts.Tracks env family (exports r ++ older) output := by
  obtain ⟨actual, shape, valid, same⟩ := history
  let chunks := actual.map fun item ↦
    ((ScopedPortRelocation.move
      (CallEntryState.frozen env (CallEntryState.bases cfg offset before)).logical
      above item.1).entry, item.2)
  have represented : ∀ item ∈ chunks,
      SymbolicPorts.Represents (CallSubstitution.bind env (bindings r)) family item.1 item.2 := by
    intro item member
    obtain ⟨original, present, rfl⟩ := List.mem_map.mp member
    rw [CallBodyReturn.bound]
    exact valid original present
  have result := CallReturn.ports env (bindings r) (.lit 0) family older input tracked chunks
    represented
  have zero : CallReturn.portWrite 0 = id := funext zero_write
  rw [same]
  simpa only [exports, shape, List.append_nil, List.map_map, Function.comp_def, entry,
    chunks, SymbolicPorts.history, List.flatMap_map, TranslationValidation.Environment.eval,
    nexpr_eval, zero, List.map_id,
    ScopedPortHistory.writes] using! result

theorem scope (r : Result cfg offset above depth serial env before gadgets decls name args)
    (ctx : Instrument.Context) (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above env ctx before c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset before c)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (names : ChoiceSpine.Fresh env) (fuel : Nat) :
    ∃ after, SparseReplay.Derivation cfg.code decls inputs
      (SourceExecution.expand gadgets (fuel + 1) ctx
        (.call name args (.gen (.var FormalRV.Shor.Program.GateLang.idxVar))))
      (DynamicPreparationMatch.spine (r.body.tree r.environment)) after ∧
      ∀ c ∈ after, FactorCompilation.Scope env ctx c cfg.base
        (exports r ++ ScopedPortRelocation.erase
          (before.position.bindings.ports.map
            (ScopedPortRelocation.move offset.logical above))) := by
  obtain ⟨after, replay, _, _, _, histories⟩ := r.histories ctx inputs nonempty valid floors
    fresh data positive rounds names fuel
  refine ⟨after, replay, ?_⟩
  intro final member
  obtain ⟨initial, present, sameFamily, history⟩ := histories final member
  have initialScope := (valid initial present).exact.scope
  refine ⟨initialScope.scalars, initialScope.arrays, initialScope.placement, ?_⟩
  rw [sameFamily]
  exact returned r initial.family _ _ _ initialScope.ports history

#verify_clean returned
#verify_clean scope

end FormalRV.Compile.CallBodyPorts
