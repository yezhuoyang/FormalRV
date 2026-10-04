import FormalRV.Examples.CompilerExport.PortOverwriteFixture
import FormalRV.Compile.Lowering.Walk.FactorCompilation

/-! Actual parsed CCZ delivery, partial overwrite and a disjoint guarded delivery. The factor
proof quantifies over the source index and both guard outcomes; no initial ancilla map is assumed. -/
namespace FormalRV.CompilerExportTests.PortOverwriteCorrect

open FormalRV.Compile FormalRV.QParamPPM FormalRV.QParamQEC.Syntax
open TranslationValidation GuardedPreparationCursor
open FormalRV.QEC.Parametric (IdxExpr)
open PortOverwriteFixture
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

def code : CodeBlock := target.codes[0]
def first : Protocol := ((readPrefix (target.body.spine.drop 4)).get (by decide)).1
def second : Protocol := ((readPrefix (target.body.spine.drop 13)).get (by decide)).1
def operands : List PFactorS := match source.progBody with
  | some (.app _ (.app _ (.app (.measP fs _) _))) => fs
  | _ => []
def env (i : Nat) : Environment := { vars := [("i", i)] }
def context (i : Nat) : Instrument.Context := { env := [("i", i)] }
def prepared (i : Nat) : Cursor :=
  (({} : Cursor).prepare true .cczState i).prepare true .yState (i + 1)
def guarded (i : Nat) (taken : Bool) : Cursor :=
  (prepared i).prepare taken .tState (i + 3)

theorem ports (i offset : Nat) (taken : Bool) (inside : offset < 3) :
    (guarded i taken).addressing.ancilla (i + offset) =
      some ("LogicalAncilla", if offset = 1 then 3 else offset, 0) := by
  have outside : ¬(i + 3 ≤ i + offset ∧ i + offset < i + 3 +
      PreparationExecution.arity .tState) := by simp [PreparationExecution.arity]; omega
  rw [guarded, other_port _ _ _ _ _ outside]
  simp [prepared, Cursor.prepare, Cursor.ports, PreparationExecution.Ports.bind,
    PreparationExecution.arity]
  split <;> rename_i h
  · have equal : offset = 1 := by omega
    subst offset
    simp
  · have unequal : offset ≠ 1 := by omega
    simp [unequal]

theorem reservation (i : Nat) (taken : Bool) : (guarded i taken).reserved = 5 := rfl

theorem guarded_port (i : Nat) (taken : Bool) :
    (guarded i taken).addressing.ancilla (i + 3) =
      if taken then some ("LogicalAncilla", 4, 0) else none := by
  cases taken <;>
    simp [guarded, prepared, Cursor.prepare, Cursor.ports, PreparationExecution.Ports.bind,
      PreparationExecution.arity]

theorem declared_reservation :
    target.progFormals[1]? = some (.fam "Surface" (.lit 5) "LogicalAncilla") := rfl

theorem guarded_overwrite_refused : SymbolicPorts.resolve (.var "i")
    [.barrier (some (.var "i")), .prepared (.var "i") (.lit 0)] = .error () := rfl

theorem factors (i : Nat) (taken : Bool) :
    ExecutionMatch.groundSource code (guarded i taken).addressing (context i) operands =
      some (groundTarget (env i) second.target) := by
  have p0 := ports i 0 taken (by decide)
  have p1 := ports i 1 taken (by decide)
  have p2 := ports i 2 taken (by decide)
  simp only [Nat.add_zero] at p0
  simp [ExecutionMatch.groundSource, operands, source, ExecutionMatch.groundSourceFactor,
    code, context, Instrument.Context.site, Instrument.Context.index,
    nexpr_eval, Except.toOption, Option.bind,
    p0, p1, p2, second, target, Prog.spine, readPrefix, groundTarget, groundFactor,
    env, Environment.eval]

theorem checked (i : Nat) : first.check code target.mergedDecls (env i) = true ∧
    second.check code target.mergedDecls (env i) = true := by
  simp [first, second, target, code, Prog.spine, readPrefix,
    Protocol.check, Protocol.Valid, groundTarget, groundFactor, env, Environment.eval,
    nexpr_eval, parents, factorsCommute, Band.at, disjoint, List.eraseDups,
    List.eraseDupsBy, List.eraseDupsBy.loop]

/-- Both branch-dependent cursor states ground the second actual source measurement to the
same emitted target. This is a local execution match, not a whole-file quantum certificate. -/
theorem matched (i : Nat) (taken : Bool) :
    ExecutionMatch.Atom code target.mergedDecls (guarded i taken).addressing {}
      (.leaf (context i) (.measP operands ⟨.lit 1, .c⟩))
      (.measurement (env i) second)
      (({} : ExecutionSimulation.Records).bind .c 1
        (ExecutionMatch.finalPair (env i) second)) := by
  apply ExecutionMatch.Atom.measP (checked i).2 (factors i taken)
  simp

#verify_clean ports
#verify_clean reservation
#verify_clean guarded_port
#verify_clean declared_reservation
#verify_clean guarded_overwrite_refused
#verify_clean factors
#verify_clean checked
#verify_clean matched

end FormalRV.CompilerExportTests.PortOverwriteCorrect
