import FormalRV.Compile.Lowering.Walk.Effect.EffectInference
import FormalRV.Compile.Lowering.Records.SymbolicPorts

/-!
# Prepared-port imports at an R1 recursive stub

R1 recursive stubs invalidate prepared-port imports only when inferred source effects permit a preparation
(`returned`). A successful return lookup is preserved on every execution branch (`lookup_origin`,
`inferred_lookup`); the caller supplies no recursive port history or semantic effect certificate.
-/

namespace FormalRV.Compile.EffectPortReturn

open FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open SourceEffects

def returned (effects : Flags) (older : List SymbolicPorts.Export) : List SymbolicPorts.Export :=
  if effects.ports then .barrier none :: older else older

theorem lookup_origin (effects : Flags) (older : List SymbolicPorts.Export)
    (accepted : SymbolicPorts.resolve index (returned effects older) = .ok patch) :
    effects.ports = false ∧ SymbolicPorts.resolve index older = .ok patch := by
  cases h : effects.ports with
  | true => simp [returned, h, SymbolicPorts.resolve] at accepted
  | false => exact ⟨rfl, by simpa [returned, h] using! accepted⟩

variable {code : FormalRV.QParamQEC.Syntax.CodeBlock}

theorem inferred_lookup
    (d : SourceComposition.Derivation code decls gadgets fuel ctx program before target after)
    (env : Environment) (family : String) (older : List SymbolicPorts.Export)
    (tracked : ∀ c ∈ before, SymbolicPorts.Tracks env family older c.addressing.ancilla)
    (index patch : IdxExpr)
    (accepted : SymbolicPorts.resolve index
      (returned (body (EffectInference.lookup (EffectInference.infer gadgets)) program) older) =
        .ok patch) :
    ∀ c ∈ after, c.addressing.ancilla (env.eval index) = some (family, env.eval patch, 0) := by
  obtain ⟨absent, original⟩ := lookup_origin _ older accepted
  intro output ho
  obtain ⟨input, hi, keeps⟩ := EffectInference.inferred_sound d output ho
  have unchanged : output.addressing.ancilla = input.addressing.ancilla := keeps.ports absent
  rw [unchanged]
  exact SymbolicPorts.Tracks.lookup env family older input.addressing.ancilla
    (tracked input hi) index patch original

#verify_clean lookup_origin
#verify_clean inferred_lookup

end FormalRV.Compile.EffectPortReturn
