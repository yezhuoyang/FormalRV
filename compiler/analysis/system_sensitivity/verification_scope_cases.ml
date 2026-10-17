open Verification_scope
open Formalrv_compile

let set key value = function
  | `Assoc fields -> `Assoc ((key,value)::List.remove_assoc key fields)
  | _ -> assert false
let rejects label f = match f () with
  | _ -> failwith (label ^ ": invalid evidence accepted")
  | exception Invalid_argument _ -> ()
let hash = String.make 32 'a'
let time n = Gap_attribution.quantity (Q.of_int n)
let scalar = `Assoc ["status",text "CONDITIONAL_CONTRACT_EVALUATED";
  "runtime",time 17;"producing_executable_md5",text hash;
  "profile_name",text "fixture";"primitive_prices_ns",`Assoc ["joint",text "17"]]

let () =
  validate_scalar scalar;
  rejects "scalar status promotion" (fun () -> validate_scalar
    (set "status" (text "OCAML_CHECKED_CONDITIONAL_LOGICAL_SCHEDULE") scalar));
  rejects "scalar evidence promotion" (fun () -> validate_scalar
    (set "evidence_type" (text "checked_conditional_source_service_schedule") scalar));
  rejects "missing producer" (fun () -> validate_scalar
    (set "producing_executable_md5" `Null scalar));
  let legacy = scalar |> set "producing_executable_md5" `Null
    |> set "producing_identity_status" (text "LEGACY_PRODUCING_EXECUTABLE_UNRECORDED") in
  validate_scalar legacy;
  let stage=`Assoc ["status",text "PINNED_RESOURCE_VALIDATED_SCHEDULE";
    "runtime",time 17;"listing_md5",text hash] in
  let provenance=`Assoc ["listing_md5",text hash;"inputs_md5",text hash;
    "machine_md5",text hash;"bounds_only",`Bool false;"loc_count_only",`Bool false;
    "require_specs",`Bool false;"vm_source_sha1",text "retained-source";
    "vm_symsum_sha1",text "retained-symsum"] in
  let vm=`Assoc ["status",text "RESOURCE_VALIDATED";
    "mode",text "resource-only-upper-bound";"full_resource_validation",`Bool true;
    "scope",text resource_scope;"runtime_upper_bound_ns",`Int 17;
    "machine_input",`Assoc ["md5",text hash];"provenance",provenance] in
  let check = validate_resource_receipt ~stage ~listing_md5:hash ~inputs_md5:hash ~machine_md5:hash in
  check vm;
  rejects "System protocol promotion" (fun () -> check (set "protocol_verified" (`Bool true) vm));
  rejects "System scope promotion" (fun () -> check (set "scope" (text "Quantum and fault-tolerant protocol verified") vm));
  rejects "System stale runtime" (fun () -> check (set "runtime_upper_bound_ns" (`Int 18) vm));
  rejects "System stale input" (fun () -> check
    (set "provenance" (set "inputs_md5" (text (String.make 32 'b')) provenance) vm));
  (* Temporary ordinary files test the shared-reader identity boundary. They are
     not audit programs, and are removed even when a mutation assertion fails. *)
  let source=Filename.temp_file "formalrv-scope-source-" ".prog" in
  let input=Filename.temp_file "formalrv-scope-input-" ".inputs" in
  let write path value = let c=open_out_bin path in output_string c value;close_out c in
  Fun.protect ~finally:(fun () -> Sys.remove source;Sys.remove input) (fun () ->
    write source "program fixture\n";write input "n = 3\n";
    let root=Filename.dirname source and source_path=Filename.basename source
    and input_path=Filename.basename input in
    let artifact path = `Assoc ["path",text (Filename.basename path);
      "joined_bytes_md5",text (digest (Artifact_io.read_file path))] in
    let artifacts=`List [artifact source;artifact input] in
    let expanded=digest (Progc.load_prog source) in
    let hierarchy_paper=`Assoc ["artifacts",artifacts;"expanded_program_md5",text expanded] in
    let checked=`Assoc ["status",text "OCAML_CHECKED_CONDITIONAL_LOGICAL_SCHEDULE";
      "scope",text checked_scope;"retained_assumptions",strings ["fixture service"];
      "verified_checks",strings ["fixture check"];
      "macro_certificates",`List [`Assoc []];
      "checked_macro_specializations",`Int 1;"checked_inventory_transitions",`Int 1;
      "schedule",`Assoc ["runtime",time 17;"factory_runtime",time 10;
        "toffoli_service_runtime",time 7;"idle_runtime",time 0]] in
    let logical=`Assoc ["schema",text "checked-logical-schedule-v1";
      "artifacts",artifacts;"expanded_program_md5",text expanded;
      "producing_executable_md5",text hash;"cainxu",checked] in
    let check = validate_checked_identity ~root ~source_path ~input_path ~hierarchy_paper in
    assert (check logical = "MATCHED");
    let wrong=`List [artifact source; set "joined_bytes_md5" (text (String.make 32 'b')) (artifact input)] in
    rejects "checked input mismatch" (fun () -> check (set "artifacts" wrong logical));
    rejects "checked runtime nonclosure" (fun () -> check
      (set "cainxu" (set "schedule" (set "runtime" (time 18) (field "schedule" checked)) checked) logical));
    let timed=`Assoc ["status",text "OCAML_CHECKED_CONDITIONAL_TIMED_LOGICAL_SCHEDULE";
      "scope",text timed_scope;"artifacts",artifacts;"expanded_program_md5",text expanded;
      "inputs_overrides",`Assoc ["w",`Int 3];
      "retained_assumptions",strings ["fixture service"];"verified_checks",strings ["fixture check"];
      "macro_certificates",`List [`Assoc []];"services",`List [`Assoc []];
      "checked_macro_specializations",`Int 1;"checked_entry_transitions",`Int 1;
      "schedule",`Assoc ["runtime",time 17;"runtime_by_macro",`Assoc [
        "add",`Assoc ["runtime",time 10];"lookup",`Assoc ["runtime",time 7]]]] in
    let timed_paper=set "inputs_overrides" (`Assoc ["w",`Int 3]) hierarchy_paper in
    let check_timed = validate_timed ~root ~source_path ~input_path ~hierarchy_paper:timed_paper in
    assert (Q.equal (check_timed timed) (Q.of_int 17));
    rejects "timed runtime nonclosure" (fun () -> check_timed
      (set "schedule" (set "runtime" (time 18) (field "schedule" timed)) timed));
    rejects "timed specialization mismatch" (fun () -> validate_timed ~root ~source_path ~input_path
      ~hierarchy_paper timed);
    rejects "timed status promotion" (fun () -> check_timed
      (set "status" (text "OCAML_CHECKED_CONDITIONAL_LOGICAL_SCHEDULE") timed));
    rejects "timed input mismatch" (fun () -> check_timed (set "artifacts" wrong timed));
    write source "program changed\n";
    rejects "stale artifact" (fun () -> check logical);
    rejects "stale timed artifact" (fun () -> check_timed timed));
  if Array.length Sys.argv>=4 && Array.length Sys.argv<=8 then begin
    let hierarchy=Yojson.Safe.from_file Sys.argv.(2) and logical=Yojson.Safe.from_file Sys.argv.(3) in
    let timed=if Array.length Sys.argv>=5 then Some (Yojson.Safe.from_file Sys.argv.(4)) else None in
    let ppm_refinement=if Array.length Sys.argv>=6 then Some (Yojson.Safe.from_file Sys.argv.(5)) else None in
    let surface_ppm=if Array.length Sys.argv>=7 then Some (Yojson.Safe.from_file Sys.argv.(6)) else None in
    let qec_chain=if Array.length Sys.argv=8 then Some (Yojson.Safe.from_file Sys.argv.(7)) else None in
    let result=build ?timed ?ppm_refinement ?surface_ppm ?qec_chain ~root:Sys.argv.(1) ~hierarchy ~logical () in
    (* Only a matched checked service refinement may be gap-eligible. *)
    List.iter (fun paper ->
      let transitions=field "transitions" (field paper result) |> Yojson.Safe.Util.to_list in
      List.iter (fun t ->
        if field "comparison_kind" t=text "matched_checked_service_refinement" then
          expect "checked_gap_eligible" (`Bool true) t
        else expect "checked_gap_eligible" (`Bool false) t) transitions)
      ["ge2021";"gidney2025";"cainxu"];
    let matched=field "matched_checked_lower_layer_gaps" result |> Yojson.Safe.Util.to_list in
    let surface_papers=match surface_ppm with
      | Some (`Assoc xs) -> List.length (List.filter (fun (k,_) -> k="ge2021" || k="gidney2025") xs)
      | _ -> 0 in
    let qec_papers=match qec_chain with
      | Some (`Assoc xs) -> List.length (List.filter (fun (k,_) -> k="ge2021" || k="gidney2025") xs)
      | _ -> 0 in
    if List.length matched<>(if ppm_refinement=None then 0 else 1)+surface_papers+4*qec_papers then
      failwith "unexpected matched checked gaps";
    (match qec_chain with
    | Some (`Assoc xs as qc) ->
        let paper=fst (List.find (fun (k,_) -> k="ge2021" || k="gidney2025") xs) in
        let chain=field paper qc in
        let step=field "qec_protocol" (field "steps" chain) in
        let tampered=set paper (set "steps" (set "qec_protocol"
          (set "increment" (time 1) step) (field "steps" chain)) chain) qc in
        rejects "QEC chain with an inconsistent step increment" (fun () ->
          build ?timed ?ppm_refinement ?surface_ppm ~qec_chain:tampered ~root:Sys.argv.(1) ~hierarchy ~logical ())
    | _ -> ());
    (match surface_ppm,timed with
    | Some sp,Some t ->
        let paper=if surface_papers>0 && field "gidney2025" sp<>`Null then "gidney2025" else "ge2021" in
        let shifted=set paper (set "schedule" (set "runtime" (time 1) (field "schedule" (field paper t))) (field paper t)) t in
        rejects "surface PPM over a different published logical schedule" (fun () ->
          build ~timed:shifted ?ppm_refinement ~surface_ppm:sp ~root:Sys.argv.(1) ~hierarchy ~logical ())
    | _ -> ());
    if ppm_refinement<>None then
      rejects "refinement over a different logical trace" (fun () ->
        let other=set "cainxu" (set "schedule" (set "toffolis" (text "1") (field "schedule" (field "cainxu" logical)))
          (field "cainxu" logical)) logical in
        build ?timed ?ppm_refinement ~root:Sys.argv.(1) ~hierarchy ~logical:other ())
  end;
  print_endline "verification scope cases passed"
