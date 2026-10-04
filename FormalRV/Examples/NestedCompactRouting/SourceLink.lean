import FormalRV.Examples.CompactRouting.FullAdmission
import FormalRV.QParamSpecSys.SourceAssembly.RectangularIterations
import FormalRV.QParamSpecSys.Commands.SharedSource

/-! Link both nested compiler outputs to their exact rectangular trace for every pair of
natural counts. The printed machine and symbolic upper/lower specifications are read here.
-/
namespace FormalRV.Examples.NestedCompactRouting.SourceLink
open QParamSpecSys FormalRV.System.SysProg Materialize CompactRouting.AllCounts
open FormalRV.QParamSys.Parser
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 3200000

namespace fast
sys_def_shared program from "FormalRV/Examples/NestedCompactRouting/fast.sysprog"
sys_resource_expressions expressions from "FormalRV/Examples/NestedCompactRouting/fast.sysprog"
sys_contract_fields machineFields "machine" from
  "FormalRV/Examples/NestedCompactRouting/fast.sysprog"
end fast

namespace slow
sys_def_shared program from "FormalRV/Examples/NestedCompactRouting/slow.sysprog"
sys_resource_expressions expressions from "FormalRV/Examples/NestedCompactRouting/slow.sysprog"
sys_contract_fields machineFields "machine" from
  "FormalRV/Examples/NestedCompactRouting/slow.sysprog"
end slow

def output (limited : Bool) : SysFile := if limited then slow.program else fast.program
def globals (n m : Nat) : Bindings := [("n", n), ("m", m)]
def file (limited : Bool) (n m : Nat) : SysFile :=
  {output limited with witness := globals n m}
def machine (limited : Bool) := if limited then slow.machineFields else fast.machineFields
def expressions (limited : Bool) := if limited then slow.expressions else fast.expressions
def fields (limited : Bool) (n m : Nat) :=
  ParametricResourceSpec.evaluate (envOf (globals n m)) (expressions limited)
abbrev body := CompactRouting.SourceLink.body

theorem source_shape (limited : Bool) : (output limited).body =
    .forRange "i" (.lit 0) (.var "n") ⟨.mul (.var "m") (.lit (period limited)), .ns⟩
      (.forRange "j" (.lit 0) (.var "m") ⟨.lit (period limited), .ns⟩ (body limited)) := by
  cases limited <;> rfl

theorem gadgets_same (limited : Bool) :
    (output limited).gadgets = (CompactRouting.SourceLink.output limited).gadgets := by
  cases limited <;> rfl

theorem fields_same (limited : Bool) (n m : Nat) :
    fields limited n m = CompactRouting.SourceLink.fields limited (n * m) := by
  cases limited <;>
    dsimp [fields, expressions, fast.expressions, slow.expressions,
      CompactRouting.SourceLink.fields, CompactRouting.SourceLink.expressions,
      CompactRouting.fast.spec_expressions, CompactRouting.slow.spec_expressions,
      ParametricResourceSpec.evaluate, globals, envOf, nexpr_eval] <;>
    simp [List.find?, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem written_bounds (limited : Bool) (n m : Nat) :
    AuthoredResourceSpec.readBudget (fields limited n m) = some ⟨4, n * m * period limited⟩ ∧
      DeclaredLowerBounds.readLower (fields limited n m) = some ⟨4, n * m * floor limited⟩ := by
  rw [fields_same]
  exact CompactRouting.SourceLink.written_bounds limited (n * m)

theorem written_machine (limited : Bool) :
    AuthoredResourceSpec.machineBinds (machine limited) (output limited) timing
      (supply limited) = true := by
  cases limited <;> decide +kernel

theorem local_source (limited : Bool) (n m i j epoch : Nat) :
    Expands (output limited).gadgets (globals n m) [("j", j), ("i", i)] [] epoch (body limited)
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

theorem inner_trips (limited : Bool) (n m i epoch : Nat) (indices : List Nat) :
    Trips (output limited).gadgets (globals n m) [("i", i)] [] epoch "j" 0 (period limited)
      (body limited) indices (indices.flatMap (fun j ↦
        (bodyOps limited).map (ClockTranslation.operation env (epoch + j * period limited)))) := by
  induction indices with
  | nil => exact .nil
  | cons j rest ih =>
      exact .cons (by simpa only [Nat.zero_add] using
        (local_source limited n m i j (epoch + j * period limited))) ih

theorem inner_source (limited : Bool) (n m i epoch : Nat) :
    Expands (output limited).gadgets (globals n m) [("i", i)] [] epoch
      (.forRange "j" (.lit 0) (.var "m") ⟨.lit (period limited), .ns⟩ (body limited))
      ((List.range m).flatMap (fun j ↦ (bodyOps limited).map
        (ClockTranslation.operation env (epoch + j * period limited)))) := by
  apply Expands.loop rfl
  exact inner_trips limited n m i epoch (List.range m)

theorem outer_trips (limited : Bool) (n m : Nat) (indices : List Nat) :
    Trips (output limited).gadgets (globals n m) [] [] 0 "i" 0 (m * period limited)
      (.forRange "j" (.lit 0) (.var "m") ⟨.lit (period limited), .ns⟩ (body limited))
      indices (indices.flatMap (fun i ↦ (List.range m).flatMap (fun j ↦
        (bodyOps limited).map (ClockTranslation.operation env
          (i * (m * period limited) + j * period limited))))) := by
  induction indices with
  | nil => exact .nil
  | cons i rest ih =>
      exact .cons (by simpa only [Nat.zero_add] using
        (inner_source limited n m i (i * (m * period limited)))) ih

theorem source_expands (limited : Bool) (n m : Nat) :
    Expands (file limited n m).gadgets (file limited n m).witness [] [] 0
      (file limited n m).body (trace limited (n * m)) := by
  change Expands (output limited).gadgets (globals n m) [] [] 0 (output limited).body _
  rw [source_shape]
  apply Expands.loop rfl
  have result := outer_trips limited n m (List.range n)
  rw [RectangularIterations.flatMap_clock n m (period limited)
    (fun epoch ↦ (bodyOps limited).map (ClockTranslation.operation env epoch))] at result
  exact result

#verify_clean source_shape
#verify_clean gadgets_same
#verify_clean fields_same
#verify_clean written_bounds
#verify_clean written_machine
#verify_clean local_source
#verify_clean inner_trips
#verify_clean inner_source
#verify_clean outer_trips
#verify_clean source_expands
end FormalRV.Examples.NestedCompactRouting.SourceLink
