import FormalRV.QParamSpecSys.CallContracts.SourceEnvironmentLayout

/-! Scope controls distinguish preserved lookups from coincident default evaluations. -/
namespace FormalRV.Examples.CompactRouting.ScopeControls
open QParamSpecSys FormalRV.System.SysProg Materialize BindingExtension
set_option autoImplicit false

theorem changed_lookup_rejected : ¬ Extends [("base", 3)] [("base", 7), ("base", 3)] := by
  intro same
  have impossible := same "base" ("base", 3) rfl
  cases impossible

theorem formals_shadow_globals (base extra : Nat) :
    Extends [("base", base)] [("base", base), ("base", extra)] :=
  cons (empty [("base", extra)]) ("base", base)

def unresolvedSpan : SysGadget :=
  ⟨"empty", [], ⟨.var "duration", .ns⟩, .skip, none⟩

def spanFields : List (String × Nat) :=
  [("empty_peak_qubits_max", 0), ("empty_runtime_ns_max", 0)]

theorem unbound_span_rejected (timing : SysParams) :
    SourceCompletion.check timing [unresolvedSpan] [] spanFields 2 [] [] 0
      (.call "empty" [] ⟨.lit 0, .ns⟩) 0 = false := rfl

theorem explicit_zero_span_accepted (timing : SysParams) :
    SourceCompletion.check timing [unresolvedSpan] [("duration", 0)] spanFields 2 [] [] 0
      (.call "empty" [] ⟨.lit 0, .ns⟩) 0 = true := rfl

theorem same_default_value_is_insufficient :
    envOf [] "duration" = envOf [("duration", 0)] "duration" ∧
      exprClosed [] (.var "duration") = false ∧
      exprClosed [("duration", 0)] (.var "duration") = true := ⟨rfl, rfl, rfl⟩

#verify_clean changed_lookup_rejected
#verify_clean formals_shadow_globals
#verify_clean unbound_span_rejected
#verify_clean explicit_zero_span_accepted
#verify_clean same_default_value_is_insufficient

end FormalRV.Examples.CompactRouting.ScopeControls
