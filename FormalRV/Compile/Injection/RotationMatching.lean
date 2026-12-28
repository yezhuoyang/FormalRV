import FormalRV.Compile.Execution.ExecutionMatch

/-!
# Exact rotation contract for the execution matcher

This module checks the exact rotation contract independently of the compiler's commutation flag.
`accepted_iff` characterizes when `checkAtom` accepts a `ppmRot` leaf against a rotation request,
`metadata` and `resource_manifest` extract the sign, evaluated exponent and cost, reserved bands,
declared code rounds and complete addressed axis, `flag_independent` shows the commutation flag does
not matter, and `noncommuting_refused` rejects non-commuting factors. No particular parameter
valuation or logical index is privileged.
-/

namespace FormalRV.Compile.RotationMatching

open FormalRV.QParamPPM FormalRV.QParamQEC.Syntax TranslationValidation ExecutionMatch

variable (code : CodeBlock) (decls : List (String × String × Nat)) (addressing : Addressing)
  (before : ExecutionSimulation.Records) (ctx : Instrument.Context)
  (negative : Bool) (factors : List PFactorS)
  (exponent magic ancLo ancHi bitLo bitHi : FormalRV.Shor.Program.GateLang.GExpr)
  (request : TargetExecution.Rotation)

theorem accepted_iff :
    (checkAtom code decls addressing before
      (.leaf ctx (.ppmRot negative factors exponent magic ancLo ancHi bitLo bitHi))
      (.rotation request)).isSome = true ↔
    groundSource code addressing ctx factors = some request.factors ∧
      RotationValid code ctx negative exponent magic ancLo ancHi bitLo bitHi request := by
  by_cases hf : groundSource code addressing ctx factors = some request.factors
  · by_cases hm : RotationValid code ctx negative exponent magic ancLo ancHi bitLo bitHi request
    · simp [checkAtom, hf, hm]
    · simp [checkAtom, hf, hm]
  · simp [checkAtom, hf]

theorem metadata (after : ExecutionSimulation.Records)
    (matched : Atom code decls addressing before
      (.leaf ctx (.ppmRot negative factors exponent magic ancLo ancHi bitLo bitHi))
      (.rotation request) after) :
    groundSource code addressing ctx factors = some request.factors ∧
      RotationValid code ctx negative exponent magic ancLo ancHi bitLo bitHi request ∧
      after = before := by
  cases matched with
  | rotation hf hm => exact ⟨hf, hm, rfl⟩

theorem flag_independent (flag : Bool) :
    RotationValid code ctx negative exponent magic ancLo ancHi bitLo bitHi
      { request with commuting := flag } ↔
    RotationValid code ctx negative exponent magic ancLo ancHi bitLo bitHi request := Iff.rfl

theorem noncommuting_refused
    (bad : ¬ request.factors.Pairwise factorsCommute) :
    (checkAtom code decls addressing before
      (.leaf ctx (.ppmRot negative factors exponent magic ancLo ancHi bitLo bitHi))
      (.rotation request)).isSome = false := by
  cases he : (checkAtom code decls addressing before
      (.leaf ctx (.ppmRot negative factors exponent magic ancLo ancHi bitLo bitHi))
      (.rotation request)).isSome with
  | false => rfl
  | true =>
    have hm := ((accepted_iff code decls addressing before ctx negative factors exponent magic
      ancLo ancHi bitLo bitHi request).mp he).2
    exact False.elim (bad hm.2.2.2.2.2.2.2.2.2.2)

#verify_clean accepted_iff
#verify_clean metadata
#verify_clean flag_independent
#verify_clean noncommuting_refused

/-- Accepted source/target matching fixes the rotation service's internal syndrome demand.
This is a resource manifest, not a physical implementation of the opaque service. -/
theorem resource_manifest
    (accepted : (checkAtom code decls addressing before
      (.leaf ctx (.ppmRot negative factors exponent magic ancLo ancHi bitLo bitHi))
      (.rotation request)).isSome = true) :
    request.rounds = code.d ∧
      request.ancilla.1 ≤ request.ancilla.2 ∧ request.records.1 ≤ request.records.2 ∧
      request.magic * (request.rounds * code.stabs.length) =
        ctx.index magic * (code.d * code.stabs.length) := by
  have valid := ((accepted_iff code decls addressing before ctx negative factors exponent magic
    ancLo ancHi bitLo bitHi request).mp accepted).2
  rcases valid with ⟨_, _, hm, _, _, hr, _, ha, hb, _, _⟩
  exact ⟨hr, ha, hb, by rw [hm, hr]⟩

#verify_clean resource_manifest

end FormalRV.Compile.RotationMatching
