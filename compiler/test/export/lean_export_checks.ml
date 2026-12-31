(* The Lean checks written beside an exported program. *)

let local_helpers =
  {|
open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false
|}

let validation name =
  let local expected =
    Printf.sprintf "theorem local_check : checkBodyLocal = %s := by decide\n#verify_clean local_check\n"
      expected
  in
  match name with
  | "JointZZ" ->
      local "true"
      ^ "theorem selector_check : checkOutcomeSelector = true := by decide\n#verify_clean selector_check\n"
  | "OrdinaryMeas" | "MixedXYZ" | "DuplicateIdentity" | "SourceRegisters" | "ParsedMemory"
  | "ParsedMeasurement" | "LP2SameBlock" | "TwoAdaptiveUnits" | "WrongSecondSelector" | "ReusedAdaptiveBands"
  | "SteaneTwoBlockY" | "LP2ThreeLogicalProduct" ->
      local "true"
  | "TwoSurgeries" ->
      local "true"
      ^ "theorem freshness_check : checkSecondWithHistory = true := by decide\n\
         #verify_clean freshness_check\n"
  | "MissingPlus" | "WrongPlusBand" | "WrongMergeAxis" | "WrongSplitName" | "WrongSplitYield"
  | "OverlappingCheckAncilla" | "OverlappingParentAncilla" ->
      local "false"
  | "WrongAddressedBlock" | "WrongAddressLogical" ->
      local "false"
      ^ "theorem local_address_shape_still_valid :\n\
        \  (match target.codes, readPrefix target.body.spine with\n\
        \   | code :: _, some (p, _) => p.check code target.mergedDecls {}\n\
        \   | _, _ => false) = true := by decide\n\
         #verify_clean local_address_shape_still_valid\n"
  | "WrongAddressFamily" -> local "false"
  | "InternallyConsistentWrongTarget" ->
      local "false"
      ^ "theorem local_shape_still_valid :\n\
        \  (match target.codes, readPrefix target.body.spine with\n\
        \   | code :: _, some (p, _) => p.check code target.mergedDecls {}\n\
        \   | _, _ => false) = true := by decide\n\
         #verify_clean local_shape_still_valid\n"
  | "WrongLastPair" ->
      local "true"
      ^ "theorem selector_rejected : checkOutcomeSelector = false := by decide\n\
         #verify_clean selector_rejected\n"
  | "WrongConditionalFrame" ->
      local "true"
      ^ "theorem selector_still_valid : checkOutcomeSelector = true := by decide\n\
         #verify_clean selector_still_valid\n"
  | "ReusedSecondSurgeryBands" ->
      "theorem reused_bands_rejected : checkSecondWithHistory = false := by decide\n\
       #verify_clean reused_bands_rejected\n"
  | "TInjection" | "TdgInjection" ->
      "theorem first_injection_measurement : checkBodyLocal 2\n\
      \  { ancilla := fun i ↦ if i = 0 then some (\"LogicalAncilla\", 0, 0) else none } = true := by decide\n\
       #verify_clean first_injection_measurement\n"
  | "EncodedY" | "MagicPort" | "WrongMagicDestination" ->
      "theorem first_prepared_port_measurement : checkBodyLocal 2\n\
      \  { ancilla := fun i ↦ if i = 7 then some (\"LogicalAncilla\", 0, 0) else none } = true := by decide\n\
       #verify_clean first_prepared_port_measurement\n"
  | "ParametricLoopCall" | "LostCall" ->
      "theorem local_gadget_measurement :\n\
      \  (match source.gadgets, target.gadgets with\n\
      \   | sg :: _, tg :: _ => checkLocal sg.body tg.gbody {}\n\
      \   | _, _ => false) = true := by decide\n\
       #verify_clean local_gadget_measurement\n"
  | _ ->
      "-- Serialization coverage only: the current local measurement checker does not certify this change.\n"

let whole_validation name =
  let module_ = "FormalRV.Compile.ValidationTraversal" in
  let check ?(env = "{}") expected =
    Printf.sprintf
      "theorem complete_traversal_check :\n\
      \  %s.checkFile source target %s = %s := by decide\n\
       #verify_clean complete_traversal_check\n"
      module_ env expected
  in
  match name with
  | "JointZZ" | "OrdinaryMeas" | "MixedXYZ" | "DuplicateIdentity" | "TwoSurgeries" | "EncodedY" | "MagicPort"
  | "ParsedMeasurement" | "LP2SameBlock" | "CCZPort" | "TwoAdaptiveUnits" | "TwoCalls" | "SourceRegisters"
  | "MaterializedReverseCall" ->
      check "true"
  | "SteaneTwoBlockY" | "LP2ThreeLogicalProduct" -> check "true"
  | "ParsedMemory" -> check ~env:"{ vars := [(\"n\", 0)] }" "true"
  | "MissingPlus" | "WrongPlusBand" | "WrongLastPair" | "WrongMergeAxis" | "WrongConditionalFrame"
  | "InternallyConsistentWrongTarget" | "WrongSplitName" | "WrongSplitYield" | "OverlappingCheckAncilla"
  | "OverlappingParentAncilla" | "ReusedSecondSurgeryBands" | "WrongMagicDestination" | "MissingEncodedY"
  | "WrongSecondSelector" | "ReusedAdaptiveBands" | "ReusedCallBases" ->
      check "false"
  | "WrongAddressedBlock" | "WrongAddressFamily" | "WrongAddressLogical" -> check "false"
  | "DirectLoop" | "ParsedLoop" | "DescendingLoop" ->
      let n = if name = "ParsedLoop" then 3 else 2 in
      let env = Printf.sprintf "{ vars := [(\"n\", %d)] }" n in
      check ~env "true"
      ^ Printf.sprintf
          "theorem missing_loop_parameter_rejected :\n\
          \  %s.checkFile source target {} = false := by decide\n\
           #verify_clean missing_loop_parameter_rejected\n\
           theorem insufficient_loop_budget_rejected :\n\
          \  %s.checkFile source target %s 0 = false := by decide\n\
           #verify_clean insufficient_loop_budget_rejected\n"
          module_ module_ env
  | "ParameterBranch" | "ConstantTrueBranch" | "ConstantFalseBranch" ->
      check ~env:"{ vars := [(\"n\", 2)] }" "true"
      ^ Printf.sprintf
          "theorem zero_parameter_traversal_check :\n\
          \  %s.checkFile source target { vars := [(\"n\", 0)] } = true := by decide\n\
           #verify_clean zero_parameter_traversal_check\n"
          module_
  | "DoubledParameterGuard" | "BothParameterArms" | "WrongParameterArm" ->
      check ~env:"{ vars := [(\"n\", 2)] }" "false"
      ^ Printf.sprintf
          "theorem zero_parameter_mutation_refused :\n\
          \  %s.checkFile source target { vars := [(\"n\", 0)] } = false := by decide\n\
           #verify_clean zero_parameter_mutation_refused\n"
          module_
  | "LostLoop" | "ReusedLoopBands" -> check ~env:"{ vars := [(\"n\", 2)] }" "false"
  | "AscendingDescendingLoop" | "DoubledDescendingLoop" -> check ~env:"{ vars := [(\"n\", 2)] }" "false"
  | "ParametricLoopCall" ->
      let env = "{ vars := [(\"n\", 2)] }" in
      check ~env "true"
      ^ Printf.sprintf
          "theorem insufficient_call_fuel_rejected :\n\
          \  %s.checkFile source target %s 1000 0 = false := by decide\n\
           #verify_clean insufficient_call_fuel_rejected\n"
          module_ env
  | "NestedLoopCall" ->
      let env = "{ vars := [(\"n\", 2), (\"m\", 2)] }" in
      check ~env "true"
      ^ Printf.sprintf
          "theorem missing_inner_loop_parameter_rejected :\n\
          \  %s.checkFile source target { vars := [(\"n\", 2)] } = false := by decide\n\
           #verify_clean missing_inner_loop_parameter_rejected\n"
          module_
  | "LostNestedLoop" | "ReusedNestedCallBases" -> check ~env:"{ vars := [(\"n\", 2), (\"m\", 2)] }" "false"
  | "LostCall" | "WrongCallActual" | "WrongCallDataBase" | "WrongCallFamily" | "WrongCallArity"
  | "MissingCallee" ->
      check ~env:"{ vars := [(\"n\", 2)] }" "false"
  | _ -> "-- Compound adaptive injections and symbolic synthesis are not accepted by this traversal.\n"

let adaptive_validation name =
  let accepted = List.mem name [ "JointZZ"; "OrdinaryMeas"; "ParsedMeasurement" ] in
  let rejected =
    List.mem name [ "WrongLastPair"; "InternallyConsistentWrongTarget"; "WrongConditionalFrame" ]
  in
  if not (accepted || rejected) then ""
  else
    let declarations =
      {|
private def adaptiveCode : CodeBlock := target.codes.get ⟨0, by decide⟩
private def adaptiveSource : QParamPPMAST := source.progBody.getD .nop
open FormalRV.Compile.ValidatedAdaptive
|}
    in
    let check =
      Printf.sprintf
        "theorem adaptive_check :\n\
        \  checkAdaptive adaptiveCode target.mergedDecls {} adaptiveSource target.body = %s := by decide\n\
         #verify_clean adaptive_check\n"
        (if accepted then "true" else "false")
    in
    declarations ^ check
    ^
    if not accepted then ""
    else
      {|
theorem adaptive_quantum_correct {d : Type*} [Fintype d] [DecidableEq d]
    (model : OperatorModel d)
    (s : FormalRV.QParamPPM.Instrument.State (Matrix d d ℂ)) (b : Bool)
    (hvalid : ∀ tgt, readTarget target.body = some tgt →
      (tgt.protocol.plan model adaptiveCode {}).ValidFor s.quantum) :
    denoteTarget model adaptiveCode {} adaptiveSource target.body s b =
      denoteSource model adaptiveCode {} adaptiveSource s b := by
  exact checked_adaptive_correct model adaptiveCode target.mergedDecls {} adaptiveSource
    target.body s b adaptive_check hvalid

theorem adaptive_record_preserved {d : Type*} [Fintype d] [DecidableEq d]
    (model : OperatorModel d)
    (s out : FormalRV.QParamPPM.Instrument.State (Matrix d d ℂ)) (b : Bool)
    (src : SourceUnit) (hs : readSource adaptiveSource = some src)
    (hout : denoteTarget model adaptiveCode {} adaptiveSource target.body s b = some out) :
    out.records src.destination.reg (recordIndex {} src.destination) = b := by
  exact checked_adaptive_record model adaptiveCode target.mergedDecls {} adaptiveSource
    target.body s out b src hs adaptive_check hout

#verify_clean adaptive_quantum_correct
#verify_clean adaptive_record_preserved
|}

let sequence_validation name =
  let accepted = name = "TwoAdaptiveUnits" in
  if not (accepted || List.mem name [ "WrongSecondSelector"; "ReusedAdaptiveBands" ]) then ""
  else
    let declarations =
      {|
open FormalRV.Compile.ValidatedSequence

private def sequenceCode : CodeBlock := target.codes.get ⟨0, by decide⟩
private def sequenceSource : QParamPPMAST := source.progBody.getD .nop
private def sequenceSegments : List Segment := [0, 1].map fun i ↦ {
  source := (FormalRV.Compile.ValidatedAdaptive.sourceSpine sequenceSource).drop (i * 2)
    |>.take 2 |>.foldr QParamPPMAST.app .nop
  target := target.body.spine.drop (i * 9) |>.take 9 |>.foldr Prog.seq .skip }
|}
    in
    let check =
      Printf.sprintf
        "theorem sequence_check :\n\
        \  check sequenceCode target.mergedDecls {} sequenceSource target.body sequenceSegments = %s := by \
         decide\n\
         #verify_clean sequence_check\n"
        (if accepted then "true" else "false")
    in
    declarations ^ check
    ^
    if not accepted then ""
    else
      {|
theorem missing_segment_rejected :
    check sequenceCode target.mergedDecls {} sequenceSource target.body
      (sequenceSegments.take 1) = false := by decide

theorem duplicated_segment_rejected :
    check sequenceCode target.mergedDecls {} sequenceSource target.body
      (sequenceSegments ++ sequenceSegments) = false := by decide

theorem sequence_quantum_and_records_correct {d : Type*} [Fintype d] [DecidableEq d]
    (model : OperatorModel d)
    (s : FormalRV.QParamPPM.Instrument.State (Matrix d d ℂ)) (outcomes : List Bool)
    (hready : Ready model sequenceCode {} sequenceSegments s) :
    denoteTarget model sequenceCode {} target.body sequenceSegments s outcomes =
      denoteSource model sequenceCode {} sequenceSource
        (sequenceSegments.map Segment.source) s outcomes := by
  exact checked_sequence_correct model sequenceCode target.mergedDecls {} sequenceSource
    target.body sequenceSegments s outcomes sequence_check hready

theorem sequence_correct_from_initial_codespace {d : Type*} [Fintype d] [DecidableEq d]
    (model : OperatorModel d) (checks : List (Matrix d d ℂ))
    (s : FormalRV.QParamPPM.Instrument.State (Matrix d d ℂ)) (outcomes : List Bool)
    (hlaws : ∀ part ∈ sequenceSegments, OperatorLaws model sequenceCode {} checks part)
    (hs : FormalRV.QParamPPM.Instrument.CodeSpace checks s) :
    denoteTarget model sequenceCode {} target.body sequenceSegments s outcomes =
      denoteSource model sequenceCode {} sequenceSource
        (sequenceSegments.map Segment.source) s outcomes := by
  exact checked_sequence_correct_of_codespace model sequenceCode target.mergedDecls {}
    sequenceSource target.body sequenceSegments checks s outcomes sequence_check hlaws hs

#verify_clean missing_segment_rejected
#verify_clean duplicated_segment_rejected
#verify_clean sequence_quantum_and_records_correct
#verify_clean sequence_correct_from_initial_codespace
|}
