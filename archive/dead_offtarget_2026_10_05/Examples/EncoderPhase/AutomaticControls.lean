import FormalRV.Examples.EncoderPhase.Automatic
import FormalRV.Examples.EncoderPhase.Strict

namespace FormalRV.Examples.EncoderPhase.AutomaticControls
open FormalRV.Compile FormalRV.System.SysProg FormalRV.QParamSpecSys
open Automatic

def accepted (ops : List SysOp) : Bool :=
  (PreparationRegion.discover code 1 true Baseline.timing env ops).isSome

def mutate (f : SysOp → SysOp) := Baseline.ops.map f

def missingDecoder := Baseline.ops.filter fun op ↦ match op.kind with
  | .decodeSyndrome _ => false | _ => true

def badCases : List (List SysOp) := [
  [],
  Baseline.ops.drop 1,
  missingDecoder,
  Baseline.ops.filter (fun op ↦ match op.kind with | .gate1q 1 => false | _ => true),
  Baseline.ops.filter (fun op ↦ match op.kind with | .measure _ => false | _ => true),
  Baseline.ops.filter (fun op ↦ match op.kind with | .releaseAncilla _ => false | _ => true),
  Baseline.ops.filter (fun op ↦ match op.kind with
    | .releaseAncilla n => n.eval env != 1 | _ => true),
  mutate (fun op ↦ match op.kind with
    | .gate1q 1 => {op with kind := .gate1q 4} | _ => op),
  mutate (fun op ↦ match op.kind with
    | .decodeSyndrome _ => {op with kind := .decodeSyndrome (.lit 2)} | _ => op),
  mutate (fun op ↦ match op.kind with
    | .decodeSyndrome _ => {op with reads := []} | _ => op),
  mutate (fun op ↦ match op.kind with
    | .decodeSyndrome _ => {op with reads := [⟨.lit 1, .lit 1, .syndrome⟩]} | _ => op),
  mutate (fun op ↦ match op.kind with
    | .decodeSyndrome _ => {op with reads := op.reads ++ op.reads} | _ => op),
  mutate (fun op ↦ match op.kind with
    | .decodeSyndrome _ => {op with startAt := ⟨.lit 0, .ns⟩} | _ => op),
  mutate (fun op ↦ match op.kind with
    | .measure _ => {op with startAt := ⟨.lit 0, .ns⟩} | _ => op),
  mutate (fun op ↦ match op.kind with
    | .gate1q 0 => {op with startAt := ⟨.lit 0, .ns⟩} | _ => op),
  mutate (fun op ↦ match op.kind with
    | .releaseAncilla (.lit 2) => {op with startAt := ⟨.lit 1900, .ns⟩} | _ => op),
  mutate (fun op ↦ match op.kind with
    | .measure _ => {op with writes := op.writes ++ [⟨.lit 9, .lit 8, .syndrome⟩]} | _ => op),
  Baseline.ops ++ [Strict.h],
  Baseline.ops ++ [{Strict.h with kind := .gate1q 99}],
  Baseline.ops ++ [{Strict.h with kind := .route, qubits := [], startAt := ⟨.lit 1900, .ns⟩}],
  Baseline.ops ++ [{ Strict.h with
    kind := .route
    qubits := [⟨.anc, .lit 2, none, none⟩, ⟨.anc, .lit 2, none, none⟩]
    startAt := ⟨.lit 1900, .ns⟩ }],
  Baseline.ops ++ [Baseline.ops.get ⟨0, by decide⟩],
  Baseline.ops ++ [Baseline.ops.get ⟨12, by decide⟩]]

theorem bad_cases_rejected : badCases.length = 23 ∧ badCases.all (fun ops ↦ !accepted ops) := by
  decide +kernel

theorem timing_sensitive :
    (PreparationRegion.discover code 1 true {Baseline.timing with resetNs := 1001}
      env Baseline.ops).isNone ∧
    (PreparationRegion.discover code 1 true {Baseline.timing with gate2qNs := 201}
      env Baseline.ops).isNone ∧
    (PreparationRegion.discover code 1 true {Baseline.timing with measureNs := 101}
      env Baseline.ops).isNone := by
  decide +kernel

theorem all_profiles_discovered :
    (PreparationRegion.discover code 1 true Baseline.timing env Baseline.ops).isSome ∧
    (PreparationRegion.discover code 1 true SlowRoute.timing env SlowRoute.ops).isSome ∧
    (PreparationRegion.discover code 1 true SlowDecode.timing env SlowDecode.ops).isSome ∧
    (PreparationRegion.discover code 1 true SlowPrepare.timing env SlowPrepare.ops).isSome := by
  decide +kernel

theorem scoped_roles :
    PreparationRegion.roleKey (SystemEncoder.Block.mk .anc 37 : SystemEncoder.Block 0)
      (.anc, 38) = some (.data, 1) ∧
    PreparationRegion.roleKey (SystemEncoder.Block.mk .anc 37 : SystemEncoder.Block 0)
      (.anc, 39) = some (.anc, 39) ∧
    PreparationRegion.roleKey (SystemEncoder.Block.mk .anc 37 : SystemEncoder.Block 0)
      (.data, 1) = none := by decide +kernel

#verify_clean bad_cases_rejected
#verify_clean timing_sensitive
#verify_clean all_profiles_discovered
#verify_clean scoped_roles

end FormalRV.Examples.EncoderPhase.AutomaticControls
