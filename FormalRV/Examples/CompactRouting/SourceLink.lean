import FormalRV.Examples.CompactRouting.AllCounts

/-! Bind the compact all-count trace and its resource formulas to the actual parsed compiler
outputs. The declared default witness remains a separate finite check; this source relation
instantiates the written parameter at every natural count.
-/
namespace FormalRV.Examples.CompactRouting.SourceLink
open QParamSpecSys FormalRV.System.SysProg Materialize AllCounts
open FormalRV.QParamSys.Parser

set_option maxRecDepth 10000
set_option maxHeartbeats 200000

def output (limited : Bool) : SysFile := if limited then slow.program else fast.program
def body (limited : Bool) : SysProg := match (output limited).body with
  | .forRange _ _ _ _ inner => inner
  | _ => .skip
def expressions (limited : Bool) := if limited then slow.spec_expressions else fast.spec_expressions
def fields (limited : Bool) (n : Nat) :=
  ParametricResourceSpec.evaluate (envOf [("n", n)]) (expressions limited)

theorem source_shape (limited : Bool) : (output limited).body =
    .forRange "i" (.lit 0) (.var "n") ⟨.lit (period limited), .ns⟩ (body limited) := by
  cases limited <;> rfl

theorem local_source (limited : Bool) (n i epoch : Nat) :
    Expands (output limited).gadgets [("n", n)] [("i", i)] [] epoch (body limited)
      ((bodyOps limited).map (ClockTranslation.operation env epoch)) := by
  apply expand_sound (fuel := 8)
  have commute (ops : List SysOp) :
      some (ops.map (fun op ↦ { op with
        startAt := ⟨.lit (epoch + op.startAt.toNs env), .ns⟩ })) =
      some (ops.map (ClockTranslation.operation env epoch)) := by
    congr 1
    apply List.map_congr_left
    intro op _
    simp only [ClockTranslation.operation, Nat.add_comm]
  cases limited
  · change some ((bodyOps false).map (fun op ↦ { op with
      startAt := ⟨.lit (epoch + op.startAt.toNs env), .ns⟩ })) = _
    exact commute (bodyOps false)
  · change some ((bodyOps true).map (fun op ↦ { op with
      startAt := ⟨.lit (epoch + op.startAt.toNs env), .ns⟩ })) = _
    exact commute (bodyOps true)

theorem trips (limited : Bool) (n : Nat) (indices : List Nat) :
    Trips (output limited).gadgets [("n", n)] [] [] 0 "i" 0 (period limited) (body limited)
      indices (indices.flatMap
        (fun i ↦ (bodyOps limited).map (ClockTranslation.operation env (i * period limited)))) := by
  induction indices with
  | nil => exact .nil
  | cons i indices ih =>
      exact .cons (by simpa only [Nat.zero_add] using
        (local_source limited n i (i * period limited))) ih

theorem source_expands (limited : Bool) (n : Nat) :
    Expands (output limited).gadgets [("n", n)] [] [] 0 (output limited).body
      (trace limited n) := by
  rw [source_shape]
  apply Expands.loop
  · rfl
  · simpa [Time.toNs, nexpr_eval, envOf, trace] using
      trips limited n (List.range n)

theorem written_bounds (limited : Bool) (n : Nat) :
    AuthoredResourceSpec.readBudget (fields limited n) = some ⟨4, n * period limited⟩ ∧
      DeclaredLowerBounds.readLower (fields limited n) = some ⟨4, n * floor limited⟩ := by
  cases limited <;>
    simp [fields, expressions, fast.spec_expressions, slow.spec_expressions,
      ParametricResourceSpec.evaluate, envOf, nexpr_eval,
      AuthoredResourceSpec.readBudget, AuthoredResourceSpec.required,
      DeclaredLowerBounds.readLower, period, floor, Nat.mul_comm]

theorem written_machine (limited : Bool) :
    AuthoredResourceSpec.machineBinds (if limited then slow.machineFields else fast.machineFields)
      (output limited) timing (supply limited) = true := by
  cases limited <;> decide +kernel

/-- The actual printed bounds hold for the source-linked physical trace family. Full opaque
source admission is supplied separately at the printed witness by `Finite.lean`. -/
theorem source_resource_bounds (limited : Bool) (n : Nat) :
    ∃ upper lowerBound : AuthoredResourceSpec.Budget,
      AuthoredResourceSpec.readBudget (fields limited n) = some upper ∧
      DeclaredLowerBounds.readLower (fields limited n) = some lowerBound ∧
      Expands (output limited).gadgets [("n", n)] [] [] 0 (output limited).body
        (trace limited n) ∧
      WholeTraceSSA.check env (trace limited n) = true ∧
      (∃ result : VerifiedResources.Certificate timing env (supply limited) [] 4
          (Materialize.asProgram (trace limited n)), result.ops = trace limited n ∧
        upper.check result = true) ∧
      (∀ {candidateBody : SysProg}
        (candidate : VerifiedResources.Certificate timing env (supply limited) [] 4 candidateBody),
        ProgramResourceBounds.SameInstructions (trace limited n) candidate.ops →
        lowerBound.qubits ≤ candidate.ledger.peak ∧
        lowerBound.runtimeNs ≤ TextResourceAudit.completionNs timing env candidate.ops) := by
  exact ⟨⟨4, n * period limited⟩, ⟨4, n * floor limited⟩,
    (written_bounds limited n).1, (written_bounds limited n).2,
    source_expands limited n, ssa limited n, physical_upper limited n, lower limited n⟩

#verify_clean source_shape
#verify_clean local_source
#verify_clean trips
#verify_clean source_expands
#verify_clean written_bounds
#verify_clean written_machine
#verify_clean source_resource_bounds

end FormalRV.Examples.CompactRouting.SourceLink
