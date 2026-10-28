import FormalRV.QParamSpec.QParam.QParamBinding
import FormalRV.Verifier.ProofGate

/-!
# The context a `requires` witness is read in

A witness point is a list of named parameter values and the arrays its tables decode.
`witnessCtx` reads the parameters as the context's variables; `paramOf` is the value a name
gets, `0` when the list does not name it, as `Ctx.lookupVar` reads it (`witnessCtx_var`).
-/

set_option autoImplicit false

namespace FormalRV.Shor.Witness

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Binding (natEnv)

/-- The value the parameter list gives a name, `0` when it does not name it. -/
def paramOf (params : List (String × Nat)) (s : String) : Nat :=
  ((params.find? (fun p ↦ p.1 == s)).map (·.2)).getD 0

/-- The context a witness is read in: its parameters, and its arrays. -/
noncomputable def witnessCtx (params : List (String × Nat)) (arrs : List (String × (Nat → ℂ))) :
    Ctx :=
  { vars := natEnv params, arrs := arrs }

/-- A variable of the witness's context is the parameter's value. -/
theorem witnessCtx_var (params : List (String × Nat)) (arrs : List (String × (Nat → ℂ)))
    (s : String) : (witnessCtx params arrs).lookupVar s = (paramOf params s : ℂ) := by
  simp only [witnessCtx, Ctx.lookupVar, natEnv, paramOf, List.find?_map, Option.map_map]
  cases h : params.find? (fun p ↦ p.1 == s) <;> simp [h, Function.comp_def]

/-- ★ **Room above the data region gives the compilation's layout**: with `2·K` wires between the
end of the data region and `dim`, a pool of `K` sites and then `K` record slots fit (the layout
premises `data ≤ D ≤ ab`, `ab + Bmax ≤ mb`, `mb + Rmax ≤ ma < dim` of the compilation
theorems). -/
theorem layout_of_room (data dim K : Nat) (h : data + 2 * K < dim) :
    ∃ D Bmax Rmax ab mb ma : Nat, data ≤ D ∧ D ≤ ab ∧ ab + Bmax ≤ mb ∧ mb + Rmax ≤ ma ∧
      ma < dim ∧ Bmax = K ∧ Rmax = K :=
  ⟨data, K, K, data, data + K, data + K + K, le_rfl, le_rfl, le_rfl, le_rfl, by omega, rfl, rfl⟩

#verify_clean witnessCtx_var
#verify_clean layout_of_room

end FormalRV.Shor.Witness
