import FormalRV.QParamSpecSys.Materialize.Materialize

/-!
Kernel-checked controls for finite materialization. These inspect evaluated operation fields and
absolute timestamps, not a second expander. They test scoping and refusal; scheduling, ownership,
opcode semantics and machine capacities are obligations of the subsequent resource certificate.
-/

namespace FormalRV.QParamSpecSys.Materialize.Tests

open FormalRV.System.SysProg FormalRV.QEC.Parametric

private def zero : String → Nat := fun _ ↦ 0

private def gate (indices : List IdxExpr) (startAt : Time := ⟨.lit 0, .ns⟩) : SysOp :=
  { kind := .gate1q 0, qubits := indices.map Site.ancAt, startAt }

private def gadget (name : String) (formals : List String) (body : SysProg) : SysGadget :=
  { name, formals, body, span := ⟨.lit 100, .ns⟩ }

private def observed (ops : Option (List SysOp)) : Option (List (Nat × List Nat)) :=
  ops.map (fun operations ↦ operations.map (fun op ↦
    (Time.toNs zero op.startAt, op.qubits.map (fun site ↦ site.idx.eval zero))))

private def refused (globals : Bindings) (gadgets : List SysGadget) (body : SysProg)
    (fuel : Nat := 16) : Bool :=
  (materialize fuel globals gadgets body).isNone

/-- Site indices start at the source lower bound; relative timestamps start at trip zero. -/
theorem nonzero_lower_bound_and_relative_time :
    observed (materialize 8 [] []
      (.forRange "i" (.lit 2) (.lit 5) ⟨.lit 10, .ns⟩
        (.op (gate [.var "i"] ⟨.lit 3, .ns⟩)))) =
      some [(3, [2]), (13, [3]), (23, [4])] := by decide

/-- Inner bounds and period see the outer binder, then its body shadows that binder locally. -/
theorem nested_binders_restore_the_outer_scope :
    observed (materialize 12 [("i", 99)] []
      (.forRange "i" (.lit 2) (.lit 4) ⟨.lit 100, .ns⟩
        (.seq
          (.forRange "i" (.add (.var "i") (.lit 3)) (.add (.var "i") (.lit 5))
            ⟨.var "i", .ns⟩ (.op (gate [.var "i"] ⟨.lit 2, .ns⟩)))
          (.op (gate [.var "i"] ⟨.lit 20, .ns⟩))))) =
      some [(2, [5]), (4, [6]), (20, [2]), (102, [6]), (105, [7]), (120, [3])] := by
  decide

/-- Swapping actual arguments snapshots both old values before either formal is rebound. -/
theorem call_actuals_are_simultaneous :
    observed (materialize 8 [("x", 4), ("y", 9)]
      [gadget "swap" ["x", "y"] (.op (gate [.var "x", .var "y"]))]
      (.call "swap" [.var "y", .var "x"] ⟨.lit 0, .ns⟩)) = some [(0, [9, 4])] := by
  decide

/-- A caller loop cannot shadow a callee global, or supply an otherwise missing callee variable. -/
theorem callees_have_lexical_globals :
    observed (materialize 8 [("x", 7)] [gadget "global" [] (.op (gate [.var "x"]))]
      (.forRange "x" (.lit 2) (.lit 3) ⟨.lit 10, .ns⟩
        (.call "global" [] ⟨.lit 0, .ns⟩))) = some [(0, [7])] ∧
    refused [] [gadget "global" [] (.op (gate [.var "x"]))]
      (.forRange "x" (.lit 2) (.lit 3) ⟨.lit 10, .ns⟩
        (.call "global" [] ⟨.lit 0, .ns⟩)) = true := by decide

/-- Millisecond call offsets, microsecond periods and nanosecond operations add after conversion. -/
theorem mixed_time_units_are_exact :
    observed (materialize 8 [] [gadget "timed" [] (.op (gate [.lit 0] ⟨.lit 5, .ns⟩))]
      (.forRange "i" (.lit 2) (.lit 4) ⟨.lit 3, .us⟩
        (.call "timed" [] ⟨.lit 1, .ms⟩))) = some [(1000005, [0]), (1003005, [0])] ∧
    (materialize 8 [] [gadget "timed" [] (.op (gate [.lit 0] ⟨.lit 5, .ns⟩))]
      (.forRange "i" (.lit 2) (.lit 4) ⟨.lit 3, .us⟩
        (.call "timed" [] ⟨.lit 1, .ms⟩))).map
          (fun ops ↦ ops.all (fun op ↦ op.startAt.unit == .ns)) = some true := by decide

/-- Malformed declarations fail even when unused; calls must resolve and match the exact arity. -/
theorem malformed_declarations_and_calls_are_refused :
    refused [("x", 1), ("x", 2)] [] .skip = true ∧
    refused [] [gadget "g" [] .skip, gadget "g" [] .skip] .skip = true ∧
    refused [] [gadget "g" ["x", "x"] .skip] .skip = true ∧
    refused [] [] (.call "missing" [] ⟨.lit 0, .ns⟩) = true ∧
    refused [] [gadget "g" ["x"] .skip] (.call "g" [] ⟨.lit 0, .ns⟩) = true ∧
    refused [] [gadget "g" [] .skip] (.call "g" [.lit 1] ⟨.lit 0, .ns⟩) = true := by
  decide

/-- Upper endpoints, workspace, consumption, records, opcode payload and time are all checked. -/
theorem missing_index_in_any_payload_is_refused :
    ([{ (gate [.lit 0]) with work := [Site.ancAt (.var "missing")] },
      { (gate [.lit 0]) with qubits := [⟨.anc, .lit 0, some (.var "missing"), none⟩] },
      { (gate [.lit 0]) with consumes := [Site.ancAt (.var "missing")] },
      { (gate [.lit 0]) with reads := [⟨.lit 0, .var "missing", .syndrome⟩] },
      { (gate [.lit 0]) with writes := [⟨.var "missing", .lit 1, .c⟩] },
      { (gate [.lit 0]) with kind := .requestAncilla (.var "missing") },
      { (gate [.lit 0]) with startAt := ⟨.var "missing", .ns⟩ }] : List SysOp).all
      (fun op ↦ refused [] [] (.op op)) = true := by decide

/-- A scalar witness whose spelling resembles an array entry does not authorize array evaluation. -/
theorem array_reads_are_refused :
    refused [("table[0]", 7)] [] (.op (gate [.arr "table" (.lit 0)])) = true := by decide

/-- Guards, active recursion and exhausted fuel cannot silently become empty successful traces. -/
theorem unsupported_control_and_exhaustion_are_refused :
    refused [] [] (.guard [] .skip) = true ∧
    refused [] [gadget "self" [] (.call "self" [] ⟨.lit 0, .ns⟩)]
      (.call "self" [] ⟨.lit 0, .ns⟩) = true ∧
    refused [] [] (.seq .skip .skip) 1 = true ∧
    refused [] [] .skip 0 = true ∧
    observed (materialize 2 [] [] (.seq .skip .skip)) = some [] := by decide

/-- The finite execution policy checks executed bodies, while still checking declaration names. -/
theorem zero_trip_and_uncalled_bodies_do_not_execute :
    observed (materialize 4 [] [gadget "unused" [] (.op (gate [.var "missing"]))]
      (.forRange "i" (.lit 5) (.lit 2) ⟨.lit 1, .ns⟩
        (.call "missing" [] ⟨.lit 0, .ns⟩))) = some [] := by decide

#verify_clean nonzero_lower_bound_and_relative_time
#verify_clean nested_binders_restore_the_outer_scope
#verify_clean call_actuals_are_simultaneous
#verify_clean callees_have_lexical_globals
#verify_clean mixed_time_units_are_exact
#verify_clean malformed_declarations_and_calls_are_refused
#verify_clean missing_index_in_any_payload_is_refused
#verify_clean array_reads_are_refused
#verify_clean unsupported_control_and_exhaustion_are_refused
#verify_clean zero_trip_and_uncalled_bodies_do_not_execute

end FormalRV.QParamSpecSys.Materialize.Tests
