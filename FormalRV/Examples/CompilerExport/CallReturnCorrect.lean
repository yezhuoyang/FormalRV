import FormalRV.Examples.CompilerExport.CallReturnFixture
import FormalRV.Compile.Lowering.Calls.CallReturnContext

/-! The actual two-level OCaml call returns a partial CCZ-port overwrite and a record. These
checks retain every source parameter and distinguish old caller bindings from new exports. -/
namespace FormalRV.CompilerExportTests.CallReturnCorrect

open FormalRV.Compile FormalRV.QParamPPM FormalRV.QParamQEC.Syntax
open TranslationValidation GuardedPreparationCursor
open FormalRV.QEC.Parametric (IdxExpr)
open CallReturnFixture
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

def code : CodeBlock := target.codes[0]
def last : Protocol := ((readPrefix (target.body.spine.drop 13)).get (by decide)).1
def operands : List PFactorS := match source.progBody with
  | some (.app _ (.app _ (.app _ (.app _ (.app _ (.measP fs _)))))) => fs
  | _ => []
def env (i : Nat) : Environment := { vars := [("i", i)] }
def context (i : Nat) : Instrument.Context := { env := [("i", i)] }
def args : List (String × IdxExpr) := [("a", .add (.var "i") (.lit 1)), ("r", .lit 1)]
def before (i : Nat) : Cursor :=
  (({} : Cursor).prepare true .cczState i).write true .c 0 (0, 2)
def after (i : Nat) : Cursor :=
  ((before i).prepare true .yState (i + 1)).write true .c 1 (2, 4)
def oldPorts : List SymbolicPorts.Export :=
  PortPreparation.exports true (.var "i") (.lit 0) 3
def localPort : SymbolicPorts.Export := .prepared (.var "a") (.lit 0)
def actualPort (i : Nat) : List (SymbolicPorts.Export × List PortHistory.Write) :=
  [(localPort, [⟨i + 1, "LogicalAncilla", 0, 0⟩])]
def oldRecord : SymbolicRecordLookup.Entry := ⟨.c, .lit 0, ⟨.lit 0, .lit 2⟩, true⟩
def localRecord : SymbolicRecordLookup.Entry := ⟨.c, .var "r", ⟨.lit 0, .lit 2⟩, true⟩

theorem returned_ports (i : Nat) :
    SymbolicPorts.Tracks (env i) "LogicalAncilla"
      ([CallReturn.port args (.lit 3) localPort] ++ oldPorts) (after i).addressing.ancilla := by
  have initial := PortPreparation.prepare (env i) ({} : Cursor) []
    (SymbolicPorts.Tracks.empty _ _ _) true true (.var "i") (.lit 0) .cczState
    (by simp) rfl
  have previous : SymbolicPorts.Tracks (env i) "LogicalAncilla" oldPorts
      (before i).addressing.ancilla := by
    simpa [oldPorts, before, Cursor.write, PreparationExecution.arity,
      env, Environment.eval, nexpr_eval] using! initial
  have returned := CallReturn.ports (env i) args (.lit 3) "LogicalAncilla" oldPorts
    (before i).addressing.ancilla previous (actualPort i) (by
      intro item hi
      simp only [actualPort, List.mem_singleton] at hi
      subst item
      rfl)
  have same : PortHistory.apply
      ((SymbolicPorts.history (actualPort i)).map (CallReturn.portWrite 3))
        (before i).addressing.ancilla = (after i).addressing.ancilla := by
    funext j
    change (if j = i + 1 then some ("LogicalAncilla", 3, 0)
      else (before i).addressing.ancilla j) =
      (if i + 1 ≤ j ∧ j < i + 1 + 1 then
        some ("LogicalAncilla", 3 + (j - (i + 1)), 0)
      else (before i).addressing.ancilla j)
    by_cases equal : j = i + 1
    · simp [equal]
    · have outside : ¬(i + 1 ≤ j ∧ j < i + 1 + 1) := by omega
      simp only [ite_eq_right equal, ite_eq_right outside]
  rw [← same]
  exact returned

theorem returned_records (i : Nat) :
    RecordComposition.Tracks (env i)
      [CallReturn.record args (.lit 2) localRecord, oldRecord] (after i) := by
  have previous := RecordComposition.Tracks.write (env i) []
    (({} : Cursor).prepare true .cczState i) (RecordComposition.Tracks.empty _ _)
    oldRecord true (by simp)
  have returned := CallReturn.records (env i) args (.lit 2) [oldRecord] (before i)
    previous [(localRecord, true)] (by simp)
  exact returned

theorem ports (i offset : Nat) (inside : offset < 3) :
    (after i).addressing.ancilla (i + offset) =
      some ("LogicalAncilla", if offset = 1 then 3 else offset, 0) := by
  simp [after, before, Cursor.write, Cursor.prepare, Cursor.ports,
    PreparationExecution.Ports.bind, PreparationExecution.arity]
  split <;> rename_i h
  · have equal : offset = 1 := by omega
    subst offset
    simp
  · have unequal : offset ≠ 1 := by omega
    simp [unequal]

theorem selectors (i : Nat) :
    (after i).records.lookup .c 0 = some (0, 2) ∧
      (after i).records.lookup .c 1 = some (2, 4) := by
  simp [after, before, Cursor.write, Cursor.prepare, ExecutionSimulation.Records.bind]

theorem emitted_selectors :
    target.body.spine[11]? = some (.stmt (.condFrame [.bits .cRec ⟨.lit 0, .lit 2⟩ 0]
      [⟨"LogicData", .lit 0, .lit 0, .x, 0⟩])) ∧
    target.body.spine[12]? = some (.stmt (.condFrame [.bits .cRec ⟨.lit 2, .lit 4⟩ 0]
      [⟨"LogicData", .lit 0, .lit 0, .z, 0⟩])) := by decide

theorem factors (i : Nat) :
    ExecutionMatch.groundSource code (after i).addressing (context i) operands =
      some (groundTarget (env i) last.target) := by
  have p0 := ports i 0 (by decide)
  have p1 := ports i 1 (by decide)
  have p2 := ports i 2 (by decide)
  simp only [Nat.add_zero] at p0
  simp [ExecutionMatch.groundSource, operands, source, ExecutionMatch.groundSourceFactor,
    code, context, Instrument.Context.site, Instrument.Context.index,
    nexpr_eval, Except.toOption, Option.bind,
    p0, p1, p2, last, target, Prog.spine, readPrefix, groundTarget, groundFactor,
    env, Environment.eval]

theorem checked (i : Nat) : last.check code target.mergedDecls (env i) = true := by
  simp [last, target, code, Prog.spine, readPrefix,
    Protocol.check, Protocol.Valid, groundTarget, groundFactor, env, Environment.eval,
    nexpr_eval, parents, factorsCommute, Band.at, disjoint, List.eraseDups,
    List.eraseDupsBy, List.eraseDupsBy.loop]

#verify_clean returned_ports
#verify_clean returned_records
#verify_clean ports
#verify_clean selectors
#verify_clean emitted_selectors
#verify_clean factors
#verify_clean checked

end FormalRV.CompilerExportTests.CallReturnCorrect
