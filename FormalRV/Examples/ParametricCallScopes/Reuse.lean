import FormalRV.Examples.ParametricCallScopes.Certificate
import FormalRV.QParamSpecSys.Parametric.ParametricCallRegistry

/-! A complete nested call is stored once and reused without opening its loops or children.
Changing actual parameters or the active caller stack does not match the saved key.
-/
namespace FormalRV.Examples.ParametricCallScopes
open FormalRV.System.SysProg FormalRV.QParamSpecSys ParametricCallAssembly
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def outerCall : SysProg := .call "outer" [.lit 1, .lit 3] ⟨.lit 0, .ns⟩
def outerBlock (slow : Bool) := (build slow 16 [] [] 0 outerCall).get (by
  cases slow <;> decide +kernel)
def saved (slow : Bool) := Entry.ofBlock (outerBlock slow)

theorem nested_reuse (slow : Bool) :
    assemble (saved slow).regions (fun _ _ _ _ _ _ _ _ ↦ none) 1 [] [] 0 outerCall =
      some (outerBlock slow) := (saved slow).reused _ 0

theorem changed_arguments_refused (slow : Bool) :
    ((saved slow).regions [] [] 0 (.call "outer" [.lit 1, .lit 2] ⟨.lit 0, .ns⟩)).isNone = true ∧
    ((saved slow).regions [] ["caller"] 0 outerCall).isNone = true := by
  cases slow <;> decide +kernel

theorem lexical_scope (slow : Bool) :
    ParameterScope.checkFile (file slow).params (file slow).gadgets (file slow).body totals = true :=
  by cases slow <;> decide +kernel

#verify_clean outerBlock
#verify_clean nested_reuse
#verify_clean changed_arguments_refused
#verify_clean lexical_scope
end FormalRV.Examples.ParametricCallScopes
