import FormalRV.Examples.SelectorTransport.Source
import FormalRV.Examples.SelectorTransport.Artifact
import FormalRV.Compile.System.Protocol.SystemSelectors
import FormalRV.QParamSpecSys.Certificate.VerifiedResources

/-! The actual OCaml QEC guard and parsed SysProg guard agree for every parameter environment,
including zero lengths. Exported source data is tied to the compiler invocation by the exporter;
this does not prove that exporter or the complete QEC compiler. -/

namespace FormalRV.Examples.SelectorTransport

open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.Compile.SystemSelectors

def accepted (env : String → Nat) : Bool :=
  match source, emitted.body with
  | .guard selectors _, .guard actual _ => check env none selectors actual
  | _, _ => false

theorem all_parameter_selectors (env : String → Nat) : accepted env = true := by
  have first := encode_keys env .c (.lit 0) (.var "n")
  have second := encode_keys env .c (.var "base") (.var "count")
  simp only [encode, Protocol.bandKeys, RecordBand.lenOf,
    nexpr_eval, Nat.zero_add] at first second
  simp only [accepted, source, emitted, check, expectedGroups, sourceKeys,
    register, Option.map, List.map_cons, List.map_nil, Protocol.bandKeys,
    RecordBand.lenOf, nexpr_eval, Nat.sub_zero,
    Nat.add_sub_cancel_left, first, second]
  exact beq_self_eq_true _

def actualBands : List RecordBand := match emitted.body with
  | .guard bands _ => bands
  | _ => []

def sourcePredicate (env : String → Nat) (records : RecordChannelSchedule.Records) : Bool :=
  observed records [rangeKeys .c 0 (env "n"), rangeKeys .c (env "base") (env "count")]

theorem actual_predicate (env : String → Nat) (records : RecordChannelSchedule.Records) :
    SystemInstrument.selected env actualBands records = sourcePredicate env records := by
  have accepted := all_parameter_selectors env
  change check env none
    [.bits .cRec ⟨.lit 0, .var "n"⟩ 0,
      .bits .cRec ⟨.var "base", .add (.var "base") (.var "count")⟩ 0] actualBands = true
    at accepted
  apply checked_predicate env none _ actualBands _ accepted
  simp [expectedGroups, sourceKeys, register, nexpr_eval]

def actualBody : SysProg := match emitted.body with
  | .guard _ body => body
  | _ => .skip

/-- Actual target execution is controlled by the source predicate, for every incoming state. -/
theorem actual_guard_execution (leaf : SystemInstrument.Leaf α) (calls : SystemInstrument.Calls α)
    (env : String → Nat) (offset : Nat) (state : FormalRV.QParamPPM.Instrument.State α) :
    SystemInstrument.run leaf calls env offset emitted.body state =
      if sourcePredicate env state.records then
        SystemInstrument.run leaf calls env offset actualBody state else .ok [state] := by
  change (if SystemInstrument.selected env actualBands state.records then
    SystemInstrument.run leaf calls env offset actualBody state else .ok [state]) = _
  rw [actual_predicate]

/-- The pre-fix inclusive encoding invented c[0] at n=0. Its parity differs on true input. -/
theorem old_empty_encoding_changes_control :
    SystemInstrument.selected (fun _ ↦ 0) [⟨.lit 0, .sub (.lit 0) (.lit 1), .c⟩]
      (fun _ _ ↦ true) = true ∧
    SystemInstrument.selected (fun _ ↦ 0) [encode .c (.lit 0) (.lit 0)]
      (fun _ _ ↦ true) = false := by decide +kernel

theorem actual_zero_length_skips (records : RecordChannelSchedule.Records) :
    SystemInstrument.selected (fun _ ↦ 0) actualBands records = false := by
  simp [actualBands, emitted, SystemInstrument.selected, SystemInstrument.parity,
    Protocol.bandKeys, RecordBand.lenOf, nexpr_eval]

/-- Namespace changes and splitting one XOR into two singleton conditions are detectable. -/
theorem checker_rejects_register_and_group_mutations :
    let selectors : List Selector := [.bits .cRec ⟨.lit 0, .lit 2⟩ 0]
    check (fun _ ↦ 0) none selectors [⟨.lit 0, .lit 1, .syndrome⟩] = false ∧
    check (fun _ ↦ 0) none selectors [⟨.lit 0, .lit 0, .c⟩, ⟨.lit 1, .lit 1, .c⟩] = false :=
  by decide +kernel

theorem missing_seam_refused :
    lower none [.seam] = none ∧ check (fun _ ↦ 0) none [.seam] [] = false := by decide +kernel

#verify_clean all_parameter_selectors
#verify_clean actual_predicate
#verify_clean actual_guard_execution
#verify_clean old_empty_encoding_changes_control
#verify_clean actual_zero_length_skips
#verify_clean checker_rejects_register_and_group_mutations
#verify_clean missing_seam_refused

end FormalRV.Examples.SelectorTransport
