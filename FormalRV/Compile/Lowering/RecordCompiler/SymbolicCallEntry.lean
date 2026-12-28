import FormalRV.Compile.Lowering.RecordCompiler.Call.CallEntryAdmission

/-!
# Symbolic resource bases of a callee

This module gives a callee the published administrative scalar names for its four resource bases
(`offsets`); these symbolic offsets are independent of the parameter environment, and their values
are captured in the caller before simultaneous argument binding (`hidden_value`, `values`).
`windows`, `invariant` and `floors` establish the callee's entry invariants.
-/

namespace FormalRV.Compile.SymbolicCallEntry

open FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open CallEntryState (config bases empty state)
open CallConvention (environment)
open ValidationTraversal (hiddenScalarFormals)

def offsets : ProgramRelocation.Offsets :=
  ⟨.var "rv_ancillabase", .var "rv_logicalancillabase", .var "rv_synbase", .var "rv_recbase"⟩

theorem hidden_value (env : Environment) (params : List String) (args : List IdxExpr)
    (b : CallConvention.Bases) (name : String) (value : Nat) (fresh : name ∉ params)
    (present : (hiddenScalarFormals.zip (b.indices.map env.eval)).lookup name = some value) :
    (environment env params args b).eval (.var name) = value := by
  have absent : (params.zip (args.map env.eval)).lookup name = none := by
    apply List.lookup_eq_none_iff.mpr
    intro pair member
    have named := (List.of_mem_zip member).1
    simp only [bne_iff_ne]
    exact fun equal ↦ fresh (equal ▸ named)
  simp [environment, Environment.eval, nexpr_eval, List.lookup_append, absent, present]

theorem values (env : Environment) (params : List String) (args : List IdxExpr)
    (b : CallConvention.Bases) (fresh : ∀ name ∈ hiddenScalarFormals, name ∉ params) :
    (environment env params args b).eval offsets.physical = env.eval b.physical ∧
    (environment env params args b).eval offsets.logical = env.eval b.logical ∧
    (environment env params args b).eval offsets.syndrome = env.eval b.syndrome ∧
    (environment env params args b).eval offsets.record = env.eval b.record := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hidden_value env params args b _ _ (fresh _ (by decide)) rfl
  · exact hidden_value env params args b _ _ (fresh _ (by decide)) rfl
  · exact hidden_value env params args b _ _ (fresh _ (by decide)) rfl
  · exact hidden_value env params args b _ _ (fresh _ (by decide)) rfl

theorem windows (cfg : LocalLowering.Config) (offset : ProgramRelocation.Offsets)
    (before : ScopedSequenceRecords.State) (env : Environment) (params : List String)
    (args : List IdxExpr) (fresh : ∀ name ∈ hiddenScalarFormals, name ∉ params) :
    ScopedResourceWindows.bases (environment env params args (bases cfg offset before)) offsets
      (ScopedResourceWindows.position empty) =
    ScopedResourceWindows.bases env offset (ScopedResourceWindows.position before) := by
  obtain ⟨physical, logical, syndrome, record⟩ :=
    values env params args (bases cfg offset before) fresh
  simp only [ScopedResourceWindows.bases, ScopedResourceWindows.position,
    ScopedRecursiveContext.entry, empty]
  change (ReservationTraversal.Bases.mk
    ((environment env params args _).eval offsets.physical + 0)
    ((environment env params args _).eval offsets.record + 0)
    ((environment env params args _).eval offsets.syndrome + 0)
    ((environment env params args _).eval offsets.logical + 0)) = _
  rw [physical, logical, syndrome, record]
  simp [bases, ScopedResourceWindows.position, ScopedRecursiveContext.entry,
    Environment.eval, nexpr_eval]

theorem invariant (r : CallEntryAdmission.Result gadgets name args)
    (cfg : LocalLowering.Config) (offset : ProgramRelocation.Offsets) (above : Nat)
    (env : Environment) (ctx : Instrument.Context) (before : ScopedSequenceRecords.State)
    (cursor : GuardedPreparationCursor.Cursor)
    (valid : ScopedSparseReplay.Invariant cfg offset above env ctx before cursor) :
    ScopedSparseReplay.Invariant (config cfg) offsets above
      (environment env r.gadget.params r.actuals.target (bases cfg offset before))
      (CallEntryContext.inside ctx env (bases cfg offset before) r.gadget args) empty cursor := by
  refine ⟨?_, ⟨⟨?_, valid.exact.scope.arrays, ?_, SymbolicPorts.Tracks.empty _ _ _⟩,
    RecordFamilies.Tracks.empty _ _, rfl, valid.exact.family, valid.exact.data⟩⟩
  · change cursor.reserved ≤
      (environment env r.gadget.params r.actuals.target _).eval offsets.logical + 0
    rw [(values env r.gadget.params r.actuals.target _ r.fresh.1).2.1]
    simpa [bases, ScopedResourceWindows.position, ScopedRecursiveContext.entry,
      Environment.eval, nexpr_eval] using! valid.bound
  · exact CallEntryContext.scalars env ctx _ r.gadget args r.actuals.target
      valid.exact.scope.scalars valid.exact.scope.arrays r.actuals.lowered
      (r.arguments_free env _)
  · change AffinePlacement.AtBase _
      ((environment env r.gadget.params r.actuals.target _).eval (.var "rv_database"))
    rw [CallConvention.data_base env r.gadget.params r.actuals.target _ r.base_free]
    exact CallEntryContext.placement env ctx _ r.gadget args valid.exact.scope.placement

theorem floors (r : CallEntryAdmission.Result gadgets name args)
    (cfg : LocalLowering.Config) (offset : ProgramRelocation.Offsets) (env : Environment)
    (before : ScopedSequenceRecords.State) (cursor : GuardedPreparationCursor.Cursor)
    (valid : ScopedResourceContext.Invariant cfg env offset before cursor) :
    ScopedResourceContext.Invariant (config cfg)
      (environment env r.gadget.params r.actuals.target (bases cfg offset before))
      offsets empty cursor := by
  have same := windows cfg offset before env r.gadget.params r.actuals.target r.fresh.1
  exact ⟨fun pair member ↦ same.symm ▸ valid.recordCeiling pair member,
    fun pair member ↦ same.symm ▸ valid.physicalFloor pair member,
    fun pair member ↦ same.symm ▸ valid.recordFloor pair member,
    fun pair member ↦ same.symm ▸ valid.syndromeFloor pair member, valid.names⟩

#verify_clean hidden_value
#verify_clean values
#verify_clean windows
#verify_clean invariant
#verify_clean floors

end FormalRV.Compile.SymbolicCallEntry
