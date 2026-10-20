open Formalrv_compile
open Layer_walk

let text s = `String s
let strings xs = `List (List.map text xs)
let quantity = Gap_attribution.quantity
(* Capture at process start, before a concurrent rebuild can replace the path
   while a long-running stage is still using this executable image. *)
let executable_digest = Digest.to_hex (Digest.file Sys.executable_name)
let producing_executable_md5 () = executable_digest
let independent_ppm_scope =
  "Full source PPM through production preprocessing, family/stream selection, fusion and readout selection, stopped before code-round expansion. Logical joint requests pay d cycles, each logical outcome pays one readiness period, state supply and lower services are ideal. The QEC-only pipeline-carry, family-extents, merge-phase and placed-requires passes are absent at this cutoff. This independent result is a separate construction from the retrospective QEC projection. Its primary-chain difference is descriptive accounting across representations, not an isolated omitted-cost or service-price effect."

(* This is an analysis projection of the established execution-input syntax:
   native exact cells are retained, large scalars and universally bounded
   tables remain unavailable. They are never replaced by small witnesses. *)
(* An inputs file: its scalars ([overrides] replacing its own values), its
   tables and the names it leaves unavailable. *)
let inputs ?(overrides=[]) path =
  let point=ref [] and tables=Hashtbl.create 16 and omitted=ref []
  and names=Hashtbl.create 64 in
  let small s =
    let z=Z.of_string (String.trim s) in
    if Z.sign z < 0 then failwith "negative execution input";
    if Z.fits_int z then Some (Z.to_int z) else None in
  List.iter (fun line ->
    let line=String.trim (List.hd (String.split_on_char '#' line)) in
    if line<>"" then begin
      let k=match String.index_opt line '=' with Some k -> k | None -> failwith "invalid execution input" in
      let name=String.trim (String.sub line 0 k) in
      let value=String.trim (String.sub line (k+1) (String.length line-k-1)) in
      if Hashtbl.mem names name then failwith ("duplicate input: "^name);
      Hashtbl.add names name ();
      if String.starts_with ~prefix:"bound[" value then omitted:=name::!omitted
      else if String.starts_with ~prefix:"[" value then begin
        if not (String.ends_with ~suffix:"]" value) then failwith "unclosed input array";
        let cells=String.sub value 1 (String.length value-2) in
        let cells=if String.trim cells="" then [] else String.split_on_char ',' cells in
        Hashtbl.add tables name (Array.of_list (List.map small cells))
      end else match small value with
      | Some n -> point:=(name,n)::!point
      | None -> omitted:=name::!omitted
    end) (String.split_on_char '\n' (Artifact_io.read_file path));
  let arrays name i = match Hashtbl.find_opt tables name with
    | Some a when i>=0 && i<Array.length a -> a.(i)
    | _ -> None in
  overrides@List.filter (fun (k,_) -> not (List.mem_assoc k overrides)) !point,arrays,List.rev !omitted

let result_json r =
  let s=r.stats in
  `Assoc ["status",text "CONDITIONAL_CONTRACT_EVALUATED";
    "producing_executable_md5",text(producing_executable_md5());
    "runtime",quantity r.totals.span_ns;
    "work",`Assoc (List.map (fun (k,v)->k,text (Z.to_string v)) r.totals.work);
    "statistics",`Assoc ["calls_computed",`Int s.calls_computed;"cache_hits",`Int s.cache_hits;
      "loops_collapsed",`Int s.loops_collapsed;"trips_visited",`Int s.trips_visited;
      "charges_computed",`Int s.charges_computed;"charge_cache_hits",`Int s.charge_cache_hits;
      "parallel_loops",`Int s.parallel_loops;"unknown_branches",`Int s.unknown_branches];
    "diagnostics",strings r.diagnostics]

let fingerprint root path =
  let content=Artifact_io.read_file (Filename.concat root path) in
  `Assoc ["path",text path;"joined_bytes_md5",text (Digest.to_hex (Digest.string content))]

let price_json profile = `Assoc (List.map (fun (k,v)->k,quantity v) profile.prices)

let observe label f =
  Printf.eprintf "Evaluating %s...\n%!" label;
  try let r=f () in
    Printf.eprintf "%s: %.9g hours, %d calls, %d loop visits\n%!" label
      (Gap_attribution.hours r.totals.span_ns) r.stats.calls_computed r.stats.trips_visited;
    result_json r
  with Refused why | Gexpr.Refused why | Failure why ->
    Printf.eprintf "%s REFUSED: %s\n%!" label why;
    `Assoc ["status",text "REFUSED";"reason",text why]
  | exn ->
    let why=Printexc.to_string exn in
    Printf.eprintf "%s ERROR: %s\n%!" label why;
    `Assoc ["status",text "ERROR";"reason",text why]

let scalar_ns j = match Yojson.Safe.Util.member "runtime" j with
  | `Assoc xs -> (match List.assoc_opt "exact_ns" xs with Some (`String s)->Some (Q.of_string s) | _->None)
  | _ -> None

let comparisons ?(ratio_label="ratio_to_author") baseline rows =
  let previous=ref baseline in
  List.map (fun (id,j) ->
    let changes=match scalar_ns j with None -> [] | Some now ->
      let before= !previous in previous:=now;
      ["increment",quantity (Q.sub now before);
       "percent_change_from_preceding",`Float (Q.to_float (Q.mul (Q.of_int 100) (Q.sub (Q.div now before) Q.one)));
       ratio_label,`Float (Q.to_float (Q.div now baseline))] in
    id,(match j with `Assoc xs ->
      `Assoc (List.filter (fun (k,_) -> not(List.mem_assoc k changes)) xs@changes)
      | _ -> assert false)) rows

let save path data =
  let channel=open_out_bin path in
  Fun.protect ~finally:(fun()->close_out_noerr channel)
    (fun()->Yojson.Safe.pretty_to_channel channel data;output_char channel '\n')

(* The inputs a file of `--specialize name=value` options fixes. *)
let specialize_options path =
  let tokens=Artifact_io.read_file path |> String.split_on_char ' ' |> List.map String.trim
    |> List.filter ((<>) "") in
  let rec loop = function
    | [] -> []
    | "--specialize"::binding::tail ->
        (match String.split_on_char '=' binding with
        | [name;value] -> (name,int_of_string value)::loop tail
        | _ -> failwith "invalid source specialization")
    | _ -> failwith "unexpected specialization option" in
  loop tokens

let specialization root =
  specialize_options (Filename.concat root "FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1055k_local/spec.args")

let surface_paper ?(previous=`Null) root paper =
  let open Layer_profiles in
  let contract=match paper with GE2021->ge2021 | Gidney2025->gidney2025 in
  let directory,stem,input,qec,baseline,parallel_loops,overrides = match paper with
    | GE2021 -> "GidneyEkera2021","GE2021",
        "Resource/Inputs/RuntimeGap/execution.inputs","GE2021.qec",
        Q.of_string "36332413672754749220781/2000000000",["gRunwayAdd","p"],[]
    | Gidney2025 -> "Gidney2025","Gidney2025",
        "Resource/Inputs/Instance/rsa2048.inputs",
        "Resource/Inputs/Counterfactual_q1054k_guard_windows/Gidney2025.qec",
        Q.of_string "43452000000000",[],specialization root in
  let prefix="FormalRV/Audit/"^directory^"/" in
  let rel p=prefix^p and abs p=Filename.concat root (prefix^p) in
  let point,arrays,omitted=inputs ~overrides (abs input) in
  let program=observe (contract.id^" Program") (fun () ->
    Layer_program.path ~trip_limit:200000000 ~point ~arrays ~unknown_tables:omitted ~profile:contract.profile ~parallel_loops
      ~macro:(match paper with GE2021->ge_macro | Gidney2025->g25_macro)
      ~node:(program_node paper) (abs (stem^".prog"))) in
  let projection=logical_projection contract in
  let instant=reprice ~id:(projection.id^"-instant-feedback")
    ~changes:["feedback",Q.zero] projection in
  let artifacts=`List (List.map (fingerprint root)
    ([rel input;rel(stem^".prog");rel(stem^".qppm");rel qec] @
      (match paper with GE2021->[] | Gidney2025 -> [rel "Resource/Inputs/Counterfactual_q1055k_local/spec.args";
        rel "Resource/Inputs/Counterfactual_q1051k_ws/yoked_ws.qec";
        rel "Resource/Inputs/Counterfactual_q1051k_ws/gidney2025.layout"]))) in
  let input_overrides=`Assoc(List.map(fun(k,v)->k,`Int v)overrides) in
  let stage_prices=["ppm_instant_feedback",price_json instant.profile;
    "ppm",price_json projection.profile;"qec",price_json contract.profile;
    "ppm_independent",price_json contract.profile] in
  let previous_field name = function
    | `Assoc fields -> Option.value ~default:`Null(List.assoc_opt name fields)
    | _ -> `Null in
  let previous_stage name = previous_field name
    (previous_field "stages" previous) in
  let program_only=Sys.getenv_opt "FORMALRV_HIERARCHY_PROGRAM_ONLY"=Some "1" in
  let independent_only=Sys.getenv_opt "FORMALRV_HIERARCHY_INDEPENDENT_ONLY"=Some "1" in
  if program_only || independent_only then begin
    let get=previous_field in
    let require_equal field expected =
      if get field previous<>expected then
        refuse("surface checkpoint missing or changed "^field^"; run all stages again") in
    require_equal "artifacts" artifacts;
    require_equal "inputs_overrides" input_overrides;
    let reused=["ppm_instant_feedback";"ppm";"qec"] @
      (if program_only then ["ppm_independent"] else []) in
    List.iter(fun name->
      if get "status" (previous_stage name)<>text "CONDITIONAL_CONTRACT_EVALUATED"
          || scalar_ns(previous_stage name)=None then
        refuse("surface checkpoint has no successful "^name^" stage; run all stages again");
      if get "producing_executable_md5" (previous_stage name)<>
          text(producing_executable_md5()) then
        refuse("surface checkpoint missing or changed "^name^
          " producing executable identity; run all stages again");
      if get name (get "stage_prices" previous)<>List.assoc name stage_prices then
        refuse("surface checkpoint missing or changed "^name^" prices; run all stages again"))reused
  end;
  let independent_options=match paper with
    | GE2021 -> ["synth-rotations";"grid-layers";"fuse-cx";"fuse-cz";"fuse-fanout";
        "fuse-ccz";"fuse-toffoli";"dead-port-read";"fuse-cx-pair";"reset-read";
        "fuse-hcxh";"autoccz"]
    | Gidney2025 -> ["synth-rotations";"fuse-toffoli";"fuse-ccz";"fuse-hcxh";
        "fuse-cx-pair";"fuse-cx";"fuse-cz";"dead-port-read";"stream-z";
        "fuse-fanout";"gadget-read";"reset-read"] in
  let independent=if program_only then previous_stage "ppm_independent" else
    observe (contract.id^" independent pre-code logical protocol cutoff") (fun()->
      let source_text=Artifact_io.read_file(abs(stem^".qppm")) in
      let source=Qppm_parse.parse_file source_text in
      let source,layout,streams=match paper with
        | GE2021 -> source,None,[]
        | Gidney2025 ->
            let ws="Resource/Inputs/Counterfactual_q1051k_ws/" in
            let catalog=Qec_text_input.parse(Artifact_io.read_file(abs(ws^"yoked_ws.qec"))) in
            let declared=List.fold_left(fun codes (code:Code.block)->
              match List.find_opt(fun (old:Code.block)->old.name=code.name)codes with
              | None -> code::codes
              | Some old when old=code -> codes
              | Some _ -> refuse("conflicting independent-cut code: "^code.name))
              source.codes_decl catalog.codes in
            let layout_text=Artifact_io.read_file(abs(ws^"gidney2025.layout")) in
            {source with codes_decl=declared},Some(Code_layout.parse ~declared layout_text),
              Code_layout.streams layout_text in
      Layer_lower.run_lower ~trip_limit:200000000 ~unknown_tables:omitted ~parallel_loops
        ~bindings:overrides ?layout ~streams ~source_text ~options:independent_options
        ~code:(Code.resolve ~declared:source.codes_decl "surface" (distance paper)) ~point ~arrays
        ~profile:contract.profile source) in
  let ppm_instant=if program_only || independent_only then previous_stage "ppm_instant_feedback" else
    observe (contract.id^" optimized logical projection with zero feedback") (fun () ->
      Layer_walk.qec_path ~trip_limit:200000000 ~point ~arrays ~unknown_tables:omitted
        ~profile:instant.profile ~parallel_loops (abs qec)) in
  let ppm=if program_only || independent_only then previous_stage "ppm" else observe (contract.id^" optimized logical protocol projection") (fun () ->
    Layer_walk.qec_path ~trip_limit:200000000 ~point ~arrays ~unknown_tables:omitted ~profile:projection.profile ~parallel_loops (abs qec)) in
  let qec_result=if program_only || independent_only then previous_stage "qec" else observe (contract.id^" QEC") (fun () ->
    Layer_walk.qec_path ~trip_limit:200000000 ~point ~arrays ~unknown_tables:omitted ~profile:contract.profile ~parallel_loops (abs qec)) in
  let with_magic_floor stage=match stage,scalar_ns stage with
    | `Assoc fields,Some span ->
        let work=Yojson.Safe.Util.member "work" stage in
        let get tag=match Yojson.Safe.Util.member tag work with
          | `String s -> Z.of_string s | `Null -> Z.zero
          | _ -> refuse("invalid magic demand count: "^tag) in
        let demand=Z.add(get "ccz")(get "autoccz") in
        let supply=Q.mul(Q.of_bigint demand)contract.ccz_interval_ns in
        let fields=List.remove_assoc "aggregate_ccz_factory_floor" fields in
        `Assoc(fields@["aggregate_ccz_factory_floor",`Assoc[
          "ccz_or_autoccz_demand",text(Z.to_string demand);
          "aggregate_interval_per_state",quantity contract.ccz_interval_ns;
          "supply_time_lower_bound",quantity supply;
          "maximum_with_contract_span",quantity(Q.max span supply);
          "scope",text "Aggregate throughput lower bound for recorded CCZ/AutoCCZ demand. It is not added to the reported contract runtime and is not an exact reservoir schedule, burst guarantee or factory admission. T-state supply remains ideal; Program macro prices already include their selected author cadence."]])
    | _ -> stage in
  `Assoc ["contract_id",text contract.id;"author_baseline",quantity baseline;
    "prices",price_json contract.profile;
    "stage_prices",`Assoc stage_prices;
    "independent_ppm_options",strings independent_options;
    "independent_ppm_scope",text independent_ppm_scope;
    "notes",strings (projection.notes @ [
      "ppm_instant_feedback is a diagnostic zero-feedback completion of the same optimized logical projection, not an attributed author contract. Only the feedback price changes from zero to 10us at ppm; all operation counts, loops, guard envelopes and other prices are identical. Both spans are evaluated independently so their critical paths may differ."]);
    "paper_sources",strings contract.source_refs;
    "unavailable_large_scalars_or_bounded_tables",strings omitted;
    "parallel_contracts",`List (List.map (fun (g,v)->text(g^"/"^v)) parallel_loops);
    "inputs_overrides",input_overrides;
    "expanded_program_md5",text(Digest.to_hex(Digest.string(Progc.load_prog(abs(stem^".prog")))));
    "artifacts",artifacts;
    "stages",`Assoc ((comparisons baseline ["program",program;
      "ppm_instant_feedback",with_magic_floor ppm_instant;
      "ppm",with_magic_floor ppm;"qec",with_magic_floor qec_result]) @
      ["ppm_independent",with_magic_floor independent])]

let cainxu root =
  let prefix="FormalRV/Audit/CainXu2026/" in
  let input=prefix^"Resource/System/Full/CainXu2026.paper_point.inputs" in
  let point,arrays,omitted=inputs (Filename.concat root input) in
  let ppm_path=prefix^"CainXu2026.qppm" and qec_path=prefix^"CainXu2026.qec" in
  let file=Qppm_parse.parse_file (Artifact_io.read_file (Filename.concat root ppm_path)) in
  let program_path=prefix^"CainXu2026.prog" in
  let source=Prog.parse_file(Progc.load_prog(Filename.concat root program_path)) in
  Cx_layer_profile.certify_uma ~source ~ppm:file;
  let source_profile,macro_inputs,records=Cx_layer_profile.source_contract source in
  let get key = function `Assoc xs->Option.value ~default:`Null(List.assoc_opt key xs) | _->`Null in
  let artifacts=`List(List.map(fingerprint root)[input;program_path;ppm_path;qec_path]) in
  let previous=if Sys.getenv_opt "FORMALRV_CX_RESUME"=Some "1" && Sys.file_exists Sys.argv.(2) then
      Yojson.Safe.Util.member "cainxu" (Yojson.Safe.from_file Sys.argv.(2)) else `Null in
  if previous<>`Null && Yojson.Safe.Util.member "artifacts" previous<>artifacts then
    refuse "CainXu resume artifact/input fingerprints changed";
  let profile_prices (profile:Layer_walk.profile) =
    `Assoc(List.map(fun(tag,price)->tag,text(Q.to_string price))profile.prices) in
  let requested_stages=match Sys.getenv_opt "FORMALRV_CX_STAGES" with
    | None -> ["program";"ppm";"qec";"qec_logical_projection";"ppm_logical_contract";"qec_distance_projection"]
    | Some requested ->
        let names=String.split_on_char ',' requested |> List.map String.trim
          |> List.filter((<>)"") |> List.sort_uniq String.compare in
        List.iter(fun name->if not(List.mem name
          ["program";"ppm";"qec";"qec_logical_projection";"ppm_logical_contract";"qec_distance_projection"]) then
          refuse("unknown selected CainXu stage: "^name))names;
        "program"::List.filter((<>)"program")names in
  let stage id ~profile compute =
    if not(List.mem id requested_stages) then
      `Assoc["status",text "NOT_REQUESTED"] else
    let old=get id (get "stages" previous) in
    match get "status" old,get "primitive_prices_ns" old with
    | `String "CONDITIONAL_CONTRACT_EVALUATED",prices
      when prices=profile_prices profile &&
           get "producing_executable_md5" old=text(producing_executable_md5()) ->
        Printf.eprintf "Reusing matching CainXu checkpoint: %s\n%!" id;old
    | `String "CONDITIONAL_CONTRACT_EVALUATED",_ ->
        Printf.eprintf "Recomputing CainXu checkpoint with absent or changed producer/price receipt: %s\n%!" id;
        compute ()
    | _ -> compute () in
  let describe_profile (profile:Layer_walk.profile) = function
    | `Assoc fields -> `Assoc(("profile_name",text profile.name)::
        ("primitive_prices_ns",profile_prices profile)::
        List.remove_assoc "primitive_prices_ns" (List.remove_assoc "profile_name" fields))
    | other -> other in
  let stages=ref [] in
  let snapshot () =
    `Assoc ["notes",strings (Cx_layer_profile.provenance @ [
      "Program macros include a reserved factory budget with empty stock at each macro entry and fixup flush at exit. The identical total factory budget is added to both deeper stages without overlapping consumption; no optimal shared-reservoir schedule is claimed.";
      "The explicit PPM and concrete QEC rows retain actual artifact ordering. Their consumption-only runtime is reported separately from reserved factory service. Logical Toffoli demand is preserved as CCZ requests plus certified seven-T UMA instances; raw magic-state species are retained separately.";
      "The logical-contract PPM diagnostic uses the same full PPM artifact, support admission, guards and fixed factory reservation as explicit PPM, with 40ms per logical Toffoli (one CCZ or one certified seven-T UMA instance) and free measurements, Clifford operations and rotations. Source DAG to logical-contract PPM also changes the admitted scheduling completion; it is not a pure omitted-operation-cost increment.";
      "The complete installed cuccaroUMA body matches Passes.to_ppm of the actual source under the CainXu production selector, after shared expression normalization and modulo sequence association. It has seven T requests and no CCZ; the source has one Toffoli and two Cliffords. Actual helper calls are counted, and CCZ plus these instances must equal source Toffolis. The original reserved CCZ-factory budget is retained without reducing it for this protocol substitution.";
      "The auxiliary same-QEC distance projection uses 16ms joint measurements (two-thirds of distance 24 at 1ms per cycle), while readout stays 40/3ms and all other contracts stay fixed. It separates nominal distance 20 to 24 from the subsequent change to 24 full extraction rounds.";
      "Logical-only zero-price leaf loops skip support probing: serial and parallel span are both zero and summed work is identical. Charged CCZ loops retain the original support policy; parallel-loop statistics for zero-duration loops may differ."]);
      "unavailable_large_scalars_or_bounded_tables",strings omitted;
      "requested_stages",strings requested_stages;
      "artifacts",artifacts;
      "source_dag_macros",(if records()=[] && previous<>`Null then
        Yojson.Safe.Util.member "source_dag_macros" previous else `List(List.map(fun (r:Cx_layer_profile.source_macro)->
        `Assoc["macro",text r.macro_name;"arguments",`List(List.map(fun n->`Int n)r.source_arguments);
          "toffolis",`Int r.source_profile.toffolis;"cliffords",`Int r.source_profile.cliffords;
          "dependency_layers",`Int(List.length r.source_profile.widths);
          "layer_widths",`List(List.map(fun n->`Int n)r.source_profile.widths);
          "factory_batches",`Int(Cx_layer_profile.replay_source_dag r.source_profile).factory_batches;
          "ppm_layers",`Int(Cx_layer_profile.replay_source_dag r.source_profile).ppm_layers;
          "runtime",quantity(Cx_layer_profile.source_dag_time_ns r.source_profile)])(records())));
      "stages",`Assoc !stages] in
  let checkpoint id result =
    stages:= !stages @ [id,result];
    let path=Sys.argv.(2) in
    let previous=if Sys.file_exists path then
      (match Yojson.Safe.from_file path with `Assoc xs->xs | _->[]) else [] in
    save path (`Assoc (("cainxu",snapshot())::List.remove_assoc "cainxu" previous));
    Printf.eprintf "Saved CainXu checkpoint: %s\n%!" id in
  let program=stage "program" ~profile:source_profile (fun()->observe "cainxu full Program source DAG author contracts" (fun()->
    let r=Layer_program.run ~trip_limit:200000000 ~point ~arrays ~unknown_tables:omitted
      ~profile:source_profile ~macro:(fun ~controls:_ _ _->None)
      ~macro_node:(fun ~controls name args ->
        Option.map(fun(inputs,callback)->Computed(inputs,callback))(macro_inputs ~controls name args))
      ~node:(fun _->None) ~leaf:Cx_layer_profile.source_leaf source in
    let uncovered=Option.value ~default:Z.zero(List.assoc_opt "uncovered_source_toffolis" r.totals.work) in
    if not(Z.equal uncovered Z.zero) then refuse("uncovered source Toffolis: "^Z.to_string uncovered);
    r)) |> describe_profile source_profile in
  checkpoint "program" program;
  let work_count name = match Yojson.Safe.Util.(program |> member "work" |> member name) with
    | `String s -> Z.of_string s
    | _ -> refuse ("Program did not supply a complete factory/count contract: "^name) in
  let factory_batches=work_count "factory_batches" in
  let source_toffolis=work_count "source_toffolis" in
  let source_uma=work_count "source_uma_toffolis" in
  let factory_ns=Q.mul (Q.of_bigint factory_batches) Cx_layer_profile.factory_batch_ns in
  let with_factory ccz_tag r =
    let demand=Option.value ~default:Z.zero(List.assoc_opt ccz_tag r.totals.work) in
    let uma=Option.value ~default:Z.zero(List.assoc_opt "seven_t_toffolis" r.totals.work) in
    if ccz_tag="ccz_requests" && not(Z.equal uma source_uma) then
      refuse "actual PPM UMA-call count differs from the complete source DAG";
    if not(Z.equal(Z.add demand uma)source_toffolis) then
      refuse(Printf.sprintf "logical Toffoli correspondence changed across source and %s: %s versus CCZ%s plus certified UMA%s"
        ccz_tag (Z.to_string source_toffolis) (Z.to_string demand) (Z.to_string uma));
    {r with totals={span_ns=Q.add r.totals.span_ns factory_ns;
      work=("reserved_author_factory_batches",factory_batches)::r.totals.work};
      diagnostics="Adds the same reserved source-macro factory budget; consumption is sequential with this fixed service reservation, not an optimized physical schedule."::r.diagnostics} in
  let split_service result = match result,scalar_ns result with
    | `Assoc fields,Some total -> `Assoc(fields @ [
        "consumption_only_runtime",quantity(Q.sub total factory_ns);
        "reserved_author_factory_runtime",quantity factory_ns])
    | _ -> result in
  let eval env e =
    let lookup k=match List.assoc_opt k env with Some n->n | None->raise Not_found in
    try Some (Gexpr.idx_eval lookup (Gexpr.of_gexpr e)) with
    | Gexpr.Refused _ | Not_found | Failure _ -> None in
  let parallel_rule=Cx_layer_profile.parallel_rule ~unknown_tables:omitted ~eval in
  let ppm=stage "ppm" ~profile:Cx_layer_profile.explicit_ppm_profile (fun()->observe "cainxu explicit PPM" (fun () ->
    Layer_walk.run_ppm ~trip_limit:200000000 ~point ~arrays ~unknown_tables:omitted ~parallel_rule
      ~gadget_charges:Cx_layer_profile.uma_gadget_charges
      ~profile:Cx_layer_profile.explicit_ppm_profile file |> with_factory "ccz_requests") |> split_service)
    |> describe_profile Cx_layer_profile.explicit_ppm_profile in
  checkpoint "ppm" ppm;
  let qec=stage "qec" ~profile:Cx_layer_profile.concrete_qec_profile (fun()->observe "cainxu concrete QEC" (fun () ->
    Layer_walk.qec_path ~trip_limit:200000000 ~point ~arrays ~unknown_tables:omitted
      ~profile:Cx_layer_profile.concrete_qec_profile (Filename.concat root qec_path)
      |> with_factory "ccz") |> split_service) |> describe_profile Cx_layer_profile.concrete_qec_profile in
  checkpoint "qec" qec;
  let projected=(Layer_profiles.logical_projection {Layer_profiles.ge2021 with
    id="cainxu-same-qec-logical-measurement-contract";
    profile=Cx_layer_profile.concrete_qec_profile;notes=[]}).profile in
  let projection=stage "qec_logical_projection" ~profile:projected (fun()->observe "cainxu same-QEC logical projection" (fun()->
    Layer_walk.qec_path ~trip_limit:200000000 ~point ~arrays ~unknown_tables:omitted
      ~profile:projected (Filename.concat root qec_path) |> with_factory "ccz") |> split_service)
    |> describe_profile projected in
  checkpoint "qec_logical_projection" projection;
  let logical=stage "ppm_logical_contract" ~profile:Cx_layer_profile.logical_profile (fun()->observe "cainxu same-PPM logical consumption contract" (fun()->
    let logical_parallel_rule=Cx_layer_profile.logical_parallel_rule ~unknown_tables:omitted ~eval in
    Layer_walk.run_ppm ~trip_limit:200000000 ~point ~arrays ~unknown_tables:omitted ~parallel_rule:logical_parallel_rule
      ~gadget_charges:Cx_layer_profile.uma_gadget_charges
      ~profile:Cx_layer_profile.logical_profile file |> with_factory "ccz_requests") |> split_service)
    |> describe_profile Cx_layer_profile.logical_profile in
  checkpoint "ppm_logical_contract" logical;
  let distance_profile={projected with
    name="CainXu same-QEC d24 projection at two-thirds-distance joint measurement";
    prices=List.map(fun(tag,p)->tag,(if tag="joint_ppm" then Q.of_int 16_000_000 else p))projected.prices} in
  let distance=stage "qec_distance_projection" ~profile:distance_profile (fun()->observe "cainxu same-QEC distance projection" (fun()->
    Layer_walk.qec_path ~trip_limit:200000000 ~point ~arrays ~unknown_tables:omitted
      ~profile:distance_profile (Filename.concat root qec_path) |> with_factory "ccz") |> split_service)
    |> describe_profile distance_profile in
  checkpoint "qec_distance_projection" distance;
  snapshot ()

(* The VM-validated System verdict of each paper: runtime bound (ns), its
   source and the listing's md5. *)
let pinned_system = function
  | "ge2021" -> "1229886185045626",
      "FormalRV/Audit/GidneyEkera2021/Resource/Reports/PaperPoint/vm.json",
      "48ca8503b63dc447817578aaaab9d8df"
  | "gidney2025" -> "574585943241604",
      "FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1054k_guard_windows/vm_local_q1054k_c814a79d_memory_tails.json",
      "435ce8a55ae9537720dda18fdfa7cb87"
  | "cainxu" -> "99992048350300762000",
      "FormalRV/Audit/CainXu2026/Resource/System/README.md#the-verdict-under-the-raised-limits-2026-10-13",
      "d6405bac9492a6eca4f8d088fbaf2928"
  | _ -> invalid_arg "unknown paper"

(* A pinned System observation is deliberately not a further execution of the
   synchronous contract interpreter. Keep its schedule/guard boundary visible. *)
let finish_report id report =
  let open Yojson.Safe.Util in
  let fields=to_assoc report in
  let stages=to_assoc(member "stages" report) |> List.map(fun(key,j)->
    let status=match member "producing_executable_md5" j with
      | `String _ -> "RECORDED_BY_PRODUCING_RUN"
      | _ -> "LEGACY_PRODUCING_EXECUTABLE_UNRECORDED" in
    key,`Assoc(("producing_identity_status",text status)::
      List.remove_assoc "producing_identity_status" (to_assoc j))) in
  let system_ns,system_source,system_md5 = pinned_system id in
  let system=`Assoc ["status",text "PINNED_RESOURCE_VALIDATED_SCHEDULE";
    "runtime",quantity(Q.of_string system_ns);"source",text system_source;
    "listing_md5",text system_md5;
    "comparison_scope",text(if id="cainxu" then
      "Unmatched serial LP24 construction with one factory active; not refinement overhead of the paper parallel architecture."
      else "Separately scheduled finite machine; scheduling and guard envelopes differ from the synchronous intermediate interpreter, so its difference is not an isolated finite-service penalty.")] in
  let sequence=if id="cainxu" then
    ["program";"ppm_logical_contract";"ppm";"qec_logical_projection";"qec"]
    else ["program";"ppm_independent";"ppm";"qec"] in
  let mandatory=sequence @ (if id="cainxu" then [] else ["ppm_instant_feedback"]) in
  List.iter(fun key ->
    let stage=match List.assoc_opt key stages with Some j->j
      | None->refuse(id^" report is missing mandatory stage "^key) in
    if member "status" stage<>text "CONDITIONAL_CONTRACT_EVALUATED" then
      refuse(id^" report has unsuccessful mandatory stage "^key);
    match scalar_ns stage with Some n when Q.gt n Q.zero -> ()
      | _ -> refuse(id^" report has no positive exact runtime for "^key))mandatory;
  let ordered=List.map(fun key->key,List.assoc key stages)sequence in
  let baseline=if id="cainxu" then scalar_ns(List.assoc "program" stages)
    else match member "author_baseline" report with
      | `Assoc xs -> Some(Q.of_string(to_string(List.assoc "exact_ns" xs))) | _->None in
  let rows=match baseline with None -> ordered | Some b ->
    comparisons ~ratio_label:(if id="cainxu" then "ratio_to_program" else "ratio_to_author") b ordered in
  let independent=List.filter(fun(k,_)->k<>"system" && not(List.mem_assoc k rows)) stages
    |> List.map(fun(k,j)->k,(match j with `Assoc xs -> `Assoc(List.filter(fun(key,_)->
      not(List.mem key ["increment";"percent_change_from_preceding";"ratio_to_author";"ratio_to_program"])) xs)
      | _ -> j)) in
  let transitions=let rec loop = function
    | (before_id,before)::((after_id,after)::_ as tail) ->
      let row=match scalar_ns before,scalar_ns after with
      | Some b,Some a -> [after_id,`Assoc[
          "from",text before_id;"to",text after_id;"increment",quantity(Q.sub a b);
          "percent_change",`Float(Q.to_float(Q.mul(Q.of_int 100)(Q.sub(Q.div a b)Q.one)))]]
      | _ -> [] in row@loop tail
    | _ -> [] in loop (ordered@["system",system]) in
  let exact_runtime key=match scalar_ns(List.assoc key stages) with
    | Some q->q | None->assert false in
  let conditional_gap=Q.sub(exact_runtime "qec")(exact_runtime "program") in
  let telescoping_sum=List.fold_left(fun total (key,j)->
    if key="system" then total else
    let delta=member "increment" j |> member "exact_ns" |> to_string |> Q.of_string in
    Q.add total delta)Q.zero transitions in
  if not(Q.equal telescoping_sum conditional_gap) then
    refuse(id^" primary-chain increments do not close to QEC minus Program");
  let conditional_shares=match List.assoc_opt "program" stages,List.assoc_opt "qec" stages with
    | Some p,Some q -> (match scalar_ns p,scalar_ns q with
      | Some p,Some q when Q.gt q p ->
          let gap=Q.sub q p in
          `Assoc["denominator",quantity gap;
            "scope",text ((if id="cainxu" then
              "Concrete QEC conditional time minus full Program contract time. The primary chain goes from source-DAG contracts to the actual PPM under logical-consumption and explicit-measurement contracts, then to the selected QEC protocol under logical prices and printed extraction. "
              else "Concrete QEC conditional time minus full Program contract time. The primary chain includes independent PPM compilation, then selected QEC protocol under abstract measurement prices, then printed extraction. ")^
              "Representation changes can change protocol or scheduling completion; only paired price substitutions isolate one service. Excludes the separately scheduled System observation and the separate instant-feedback diagnostic. Shares do not establish author omissions.");
            "shares",`Assoc(List.filter_map(fun(key,j)->
              if key="system" then None else
              match member "increment" j with
              | `Assoc xs -> let delta=Q.of_string(to_string(List.assoc "exact_ns" xs)) in
                Some(key,`Float(Gap_attribution.percent ~denominator:gap delta))
              | _ -> None) transitions)]
      | _ -> `Null)
    | _ -> `Null in
  let readiness=match List.assoc_opt "ppm_instant_feedback" stages,List.assoc_opt "ppm" stages with
    | Some a,Some b -> (match scalar_ns a,scalar_ns b with
      | Some a,Some b -> `Assoc["from_runtime",quantity a;"to_runtime",quantity b;
          "increment",quantity(Q.sub b a);
          "percent_change",`Float(Q.to_float(Q.mul(Q.of_int 100)(Q.sub(Q.div b a)Q.one)));
          "scope",text "Separate same-protocol price intervention: zero versus 10us per explicit decode. Not an additional component of the primary compilation-chain shares."]
      | _ -> `Null)
    | _ -> `Null in
  let distance_diagnostic=match id,List.assoc_opt "qec_distance_projection" stages with
    | "cainxu",Some diagnostic when member "status" diagnostic=text "CONDITIONAL_CONTRACT_EVALUATED" ->
      let projected=exact_runtime "qec_logical_projection"
      and concrete=exact_runtime "qec" in
      let distance=match scalar_ns diagnostic with
        | Some q when Q.gt q Q.zero -> q
        | _ -> refuse "CainXu distance diagnostic has no positive exact runtime" in
      let denominator=Q.sub concrete projected in
      let first=Q.sub distance projected and second=Q.sub concrete distance in
      let sum=Q.add first second in
      if not(Q.equal sum denominator) then
        refuse "CainXu distance diagnostic increments do not close to the fixed-QEC duration increment";
      let transition before_id after_id before after =
        let delta=Q.sub after before in
        let percent=Q.mul(Q.of_int 100)(Q.div delta before) in
        let share=if Q.equal denominator Q.zero then None else
          Some(Q.mul(Q.of_int 100)(Q.div delta denominator)) in
        after_id,`Assoc[
          "from",text before_id;"to",text after_id;
          "increment",quantity delta;
          "percent_change_from_preceding",`Float(Q.to_float percent);
          "exact_percent_change_from_preceding",text(Q.to_string percent);
          "share_of_fixed_qec_increment_percent",(match share with Some q->`Float(Q.to_float q)|None->`Null);
          "exact_share_of_fixed_qec_increment_percent",(match share with Some q->text(Q.to_string q)|None->`Null)] in
      ["qec_distance_diagnostic",`Assoc[
        "sequence",strings["qec_logical_projection";"qec_distance_projection";"qec"];
        "from_runtime",quantity projected;"to_runtime",quantity concrete;
        "denominator",quantity denominator;
        "transitions",`Assoc[
          transition "qec_logical_projection" "qec_distance_projection" projected distance;
          transition "qec_distance_projection" "qec" distance concrete];
        "closure",`Assoc["exact",`Bool true;"sum_of_increments",quantity sum;
          "qec_minus_logical_projection",quantity denominator];
        "scope",text "Auxiliary signed partition of the existing fixed-QEC duration increment. The first substitution changes only logical joint-measurement duration to the declared distance-24 rule (16ms); the second replaces those abstract durations with printed QEC durations. Both retain the same artifact and reserved factory budget. These shares are not added to the primary hierarchy shares; a zero total increment has undefined shares."]]
    | _ -> [] in
  `Assoc (List.filter(fun(k,_)->not(List.mem k ["stages";"transitions";"conditional_gap_shares";"readiness_diagnostic";
      "qec_distance_diagnostic";"reporting_executable_md5";"producing_identity_scope";"primary_chain_closure";"independent_ppm_scope"])) fields@
    (if id="cainxu" then [] else ["independent_ppm_scope",text independent_ppm_scope]) @
    ["reporting_executable_md5",text(producing_executable_md5());
     "producing_identity_scope",text "A stage's producing_executable_md5 identifies the executable that actually evaluated it. Missing identities in retained historical receipts remain missing; the reporting executable is not attributed as their producer. Cache reuse requires a matching producing identity in addition to artifacts, inputs and prices.";
     "primary_chain_closure",`Assoc["exact",`Bool true;
       "sum_of_increments",quantity telescoping_sum;"qec_minus_program",quantity conditional_gap]] @
    ["stages",`Assoc(rows@independent@["system",system]);"transitions",`Assoc transitions;
     "conditional_gap_shares",conditional_shares;"readiness_diagnostic",readiness] @ distance_diagnostic)

(* Complementary runs may evaluate different stages of the same artifacts.
   Merge evidence, never replace one paper wholesale with the last file. *)
let rec canonical_json (j:Yojson.Safe.t) : Yojson.Safe.t = match j with
  | `Assoc fields ->
      let fields=List.sort(fun(a,_)(b,_)->String.compare a b)fields in
      let rec unique = function
        | (a,_)::((b,_)::_ as rest) ->
            if a=b then refuse("duplicate JSON field in merge receipt: "^a);unique rest
        | _ -> () in
      unique fields;
      `Assoc(List.map(fun(k,v)->k,canonical_json v)fields)
  | `List xs -> `List(List.map canonical_json xs)
  | other -> other

let merge_paper_reports id left right =
  let open Yojson.Safe.Util in
  let equal a b=canonical_json a=canonical_json b in
  let conflict detail=refuse(id^" receipt merge conflict: "^detail) in
  let same field =
    let a=member field left and b=member field right in
    if a=`Null || b=`Null || not(equal a b) then conflict field in
  same "artifacts";
  (* Both absent means the paper has no such interface parameter. One absent
     is not permission to infer another run's contract or specialization. *)
  List.iter(fun field ->
    if not(equal(member field left)(member field right)) then conflict field)
    ["inputs_overrides";"unavailable_large_scalars_or_bounded_tables";
     "parallel_contracts";"expanded_program_md5";"contract_id";
     "author_baseline";"independent_ppm_options";"source_dag_macros"];
  let successful j=member "status" j=text "CONDITIONAL_CONTRACT_EVALUATED" in
  let stage_prices report key stage =
    match member "primitive_prices_ns" stage with
    | `Null ->
        let stage_map=member "stage_prices" report in
        let selected=match stage_map with `Assoc fs->List.assoc_opt key fs | _->None in
        (match selected with Some p->p | None->member "prices" report)
    | p -> p in
  let work stage = match member "work" stage with
    | `Assoc xs -> List.map(fun(k,v)->k,(match v with
        | `String n -> Z.of_string n
        | _ -> conflict("noninteger work counter "^k)))xs
        |> List.sort(fun(a,_)(b,_)->String.compare a b)
    | _ -> conflict "successful stage has no work receipt" in
  let run_receipts stage =
    let fields=to_assoc stage in
    match List.assoc_opt "agreeing_run_receipts" fields with
    | Some(`List xs) -> xs
    | _ -> [`Assoc(List.remove_assoc "agreeing_run_receipts" fields)] in
  let append_unique xs ys=List.fold_left(fun acc y->
    if List.exists(fun x->equal x y)acc then acc else acc@[y])xs ys in
  let merge_stage key a b =
    let pa=stage_prices left key a and pb=stage_prices right key b in
    if pa=`Null || pb=`Null || not(equal pa pb) then conflict(key^" prices");
    match successful a,successful b with
    | true,true ->
        (match scalar_ns a,scalar_ns b with
        | Some a,Some b when Q.equal a b -> ()
        | _ -> conflict(key^" exact runtime"));
        if work a<>work b then conflict(key^" work");
        `Assoc(("agreeing_run_receipts",`List(append_unique(run_receipts a)(run_receipts b)))::
          List.remove_assoc "agreeing_run_receipts" (to_assoc a))
    | true,false -> a
    | false,true -> b
    | false,false ->
        if equal a b then a else
        `Assoc(("incomplete_run_receipts",`List[a;b])::
          List.remove_assoc "incomplete_run_receipts" (to_assoc a)) in
  let merge_fields merge xs ys=List.fold_left(fun acc (key,value)->
    match List.assoc_opt key acc with
    | None -> acc@[key,value]
    | Some old -> List.map(fun(k,v)->k,if k=key then merge key old value else v)acc)xs ys in
  let stages=merge_fields merge_stage
    (to_assoc(member "stages" left))(to_assoc(member "stages" right)) in
  let derived=["stages";"transitions";"conditional_gap_shares";"readiness_diagnostic";"qec_distance_diagnostic";
    "reporting_executable_md5";"producing_identity_scope";"primary_chain_closure";
    "independent_ppm_scope"] in
  let keep fields=List.filter(fun(k,_)->not(List.mem k derived))fields in
  let metadata=merge_fields(fun key a b ->
    if equal a b then a else match key,a,b with
    | ("notes"|"paper_sources"|"requested_stages"|"merged_source_receipts"),`List a,`List b ->
        `List(append_unique a b)
    | _ -> conflict("metadata "^key))
    (keep(to_assoc left))(keep(to_assoc right)) in
  Printf.eprintf "Merged %s receipts: %d successful stages, conflicts checked.\n%!" id
    (List.length(List.filter(fun(_,j)->successful j)stages));
  `Assoc(metadata@["stages",`Assoc stages])

(* The QEC program each surface-code continuation checks: the program the
   VM-validated System listing compiles, its .qppm and inputs, the listing
   (round gadgets) and the VM receipt (machine, location counts). *)
type qec_paper = {
  source_path : string; qppm_path : string; qec_path : string; input_path : string;
  vm_path : string; listing_path : string;
  check_qec : [ `Report of string | `Readme of string * string ];
  rounds : string * string;
  contract : point:(string * int) list -> Logical_schedule.timed_paper;
  overrides : (string * int) list; extra : string list }

let qec_program_paper root = function
  | "ge2021" -> {source_path="FormalRV/Audit/GidneyEkera2021/GE2021.prog";
      qppm_path="FormalRV/Audit/GidneyEkera2021/GE2021.qppm";
      qec_path="FormalRV/Audit/GidneyEkera2021/GE2021.qec";
      input_path="FormalRV/Audit/GidneyEkera2021/Resource/Inputs/RuntimeGap/execution.inputs";
      vm_path="FormalRV/Audit/GidneyEkera2021/Resource/Reports/PaperPoint/vm.json";
      listing_path="FormalRV/Audit/GidneyEkera2021/GE2021.sysprog";
      check_qec=`Report "FormalRV/Audit/GidneyEkera2021/Resource/Reports/PaperPoint/compile.report.json";
      rounds=("surfaceRoundLogicalAncilla","surfaceRound");contract=Logical_schedule.ge2021_timed;
      overrides=[];extra=[]}
  | "gidney2025" -> {source_path="FormalRV/Audit/Gidney2025/Gidney2025.prog";
      qppm_path="FormalRV/Audit/Gidney2025/Gidney2025.qppm";
      qec_path="FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1054k_guard_windows/Gidney2025.qec";
      input_path="FormalRV/Audit/Gidney2025/Resource/Inputs/Instance/rsa2048.inputs";
      vm_path="FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1054k_guard_windows/vm_local_q1054k_c814a79d_memory_tails.json";
      listing_path="FormalRV/Audit/Gidney2025/Gidney2025.sysprog";
      check_qec=`Readme ("FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1054k_guard_windows/README.md","c537e62f");
      rounds=("surfaceRoundLogicalAncilla__Surface","surfaceRound__Surface");contract=Logical_schedule.gidney2025_timed;
      overrides=specialization root;extra=["FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1055k_local/spec.args"]}
  | paper -> refuse ("no QEC program continuation for paper: "^paper)

(* ------------------------------------------------------------------------ *)
(* Hierarchical runtime: a written runtime specification of one program stage
   (Resource/Runtime/<stage>.runtime), checked against its services by a
   start-time certificate of the whole stage. `--hrs generate` proposes the
   certificate and writes it; `--hrs check` reads it, re-extracts every unit
   from the stage and checks every schedule, and judges the written bound.
   The rules checked are those of the Lean module FormalRV.Resource.Runtime. *)

(* The paths under [paths] that differ from the revision a report names: the
   build compiles the working tree, so these are part of what produced it. *)
let uncommitted_sources root paths =
  let out=Filename.temp_file "formalrv-uncommitted" ".txt" in
  let code=Sys.command (Printf.sprintf "git -C %s diff --name-only HEAD -- %s > %s 2> %s" (Filename.quote root)
    (String.concat " " (List.map Filename.quote paths)) (Filename.quote out) Filename.null) in
  let names=if code<>0 then ["unknown: git diff failed"] else
    List.filter (fun l -> l<>"") (List.map String.trim
      (String.split_on_char '\n' (Artifact_io.read_file out))) in
  (try Sys.remove out with _ -> ());
  names

let git_head root =
  let read p = try Some (String.trim (Artifact_io.read_file (Filename.concat root p))) with _ -> None in
  match read ".git/HEAD" with
  | Some h when String.starts_with ~prefix:"ref: " h ->
      let r=String.sub h 5 (String.length h-5) in
      (match read (".git/"^r) with Some c -> c | None -> "unresolved "^r)
  | Some c -> c
  | None -> "unknown"

(* A stage's paper: its spec's `paper`, else the Audit folder of its program. *)
let paper_of (spec : Runtime_spec.spec) = match spec.paper with
  | Some p -> p
  | None ->
      let rec after = function "Audit"::p::_ -> p | _::rest -> after rest | [] -> refuse ("no paper for program "^spec.program) in
      after (String.split_on_char '/' spec.program)

(* Everything about the paper comes from its written files: the spec names the
   stage, its inputs and services, and how the stage is cut into units (timed
   macros, reserved tables, specialized inputs); no paper is known here. *)
let hrs mode spec_path root report_path cert_path =
  let spec_text=Artifact_io.read_file spec_path in
  let spec=Runtime_spec.parse_spec spec_text in
  let services_file=Filename.concat (Filename.dirname spec_path) spec.services_path in
  let services_text=Artifact_io.read_file services_file in
  let services=Runtime_spec.parse_services services_text in
  let paper=paper_of spec in
  let overrides=List.concat_map (fun f -> specialize_options (Filename.concat root f)) spec.specialize
  and extra=spec.specialize in
  let point,arrays,unknown_tables=inputs ~overrides (Filename.concat root spec.inputs) in
  (* A reserved table's entries take both alternatives of everything they
     decide, so the bound holds for every value of the table. *)
  let unknown_tables=unknown_tables@List.filter (fun t -> not (List.mem t unknown_tables)) spec.reserve in
  let lp=match mode with
    | "generate" | "both" -> Longest_path.create `Generate
    | "check" -> let lp=Longest_path.create `Check in Longest_path.load lp cert_path; lp
    | m -> refuse ("unknown --hrs mode "^m) in
  let started=Sys.time () in
  let program_text,program_md5=match spec.layer with
    | Runtime_spec.Prog -> let t=Progc.load_prog (Filename.concat root spec.program) in t,Digest.to_hex (Digest.string t)
    | _ -> let t=Artifact_io.read_file (Filename.concat root spec.program) in t,Digest.to_hex (Digest.string t) in
  let timed=List.map fst spec.timed in
  let source_path () = match spec.source with
    | Some s -> s
    | None -> refuse "a prog or qec stage names its source program (`source <path>`) for the Toffoli census" in
  (* An independent census of the source's Toffolis by the source interpreter. *)
  let source_toffolis () =
    let profile : Layer_walk.profile = {name="Toffoli census";
      prices=List.map (fun t -> t,Q.zero) ["uncovered_source_toffolis";"relaxed_source_rotations"];
      ppm_leaf=(fun _ -> []);qec_leaf=(fun _ _ _ -> [])} in
    let r=Layer_program.run ~trip_limit:200000000 ~point ~arrays ~unknown_tables ~profile
      ~macro:(fun ~controls:_ _ _ -> None) ~node:(fun _ -> None)
      ~leaf:(fun ~controls p -> Cx_layer_profile.source_leaf ~controls p)
      (Prog.parse_file (Progc.load_prog (Filename.concat root (source_path ())))) in
    Option.value ~default:Z.zero (List.assoc_opt "uncovered_source_toffolis" r.totals.work) in
  let file_md5 p = Digest.to_hex (Digest.string (Artifact_io.read_file p)) in
  let layer_name=match spec.layer with Runtime_spec.Prog -> "prog" | Qppm -> "qppm" | Qec -> "qec" in
  let theorems=`List (List.map text [
    "FormalRV.Resource.Runtime.longestPath_le_makespan";
    "FormalRV.Resource.Runtime.longestPath_attained";
    "FormalRV.Resource.Runtime.asap_le_start";
    "FormalRV.Resource.Runtime.depsOK_append_frontier";
    "FormalRV.Resource.Runtime.depsOK_shift";
    "FormalRV.Resource.Runtime.valid_of_rename";
    "FormalRV.Resource.Runtime.iter_skip";
    "FormalRV.Resource.Runtime.satisfies_runtime"]) in
  let common status =
    ["schema",text "formalrv-hierarchical-runtime-v1";
     "status",text status;
     "evidence_class",text "OCAML_CHECKED_CERTIFICATE_LEAN_PROVED_RULES";
     "evidence_scope",text "The longest path of the exact stage at the selected input is computed unit by unit with per-wire frontiers (no barriers) by the OCaml checker of record, which checks every certified start against its dependencies (entry frontier, the unit's own order, and per record the write mark for a read and the access mark for a write of a record no earlier event of the unit wrote; records are named by the layer: the program's, the Pauli frame of a program wire, a record of a walked gadget's call frame fresh at each call, or bits of a QEC outcome band) and compares the source Toffoli census. The longest-path characterization and the certificate, frontier-composition, translation and renaming rules are proved in Lean (FormalRV.Resource.Runtime.LongestPath, Schedule, Compose); the OCaml run is not a Lean kernel proof of this instance.";
     "paper",text paper;"layer",text layer_name;"label",text spec.rlabel;
     "mode",text mode;
     "source_revision",text (git_head root);
     "uncommitted_sources",strings (uncommitted_sources root ["compiler";"FormalRV/Resource/Runtime";
       spec_path;services_file]);
     "producing_executable_md5",text (producing_executable_md5 ());
     "artifacts",`List (List.map (fingerprint root) ([spec.program;spec.inputs]@extra) @
       [`Assoc["path",text spec_path;"joined_bytes_md5",text (Digest.to_hex (Digest.string spec_text))];
        `Assoc["path",text services_file;"joined_bytes_md5",text (Digest.to_hex (Digest.string services_text))]]);
     "program_md5",text program_md5;
     "options",text "none: the stage is read as installed; no compiler option applies at this layer";
     "inputs",`Assoc["scalars",`Assoc (List.map (fun (k,v) -> k,`Int v) point);
       "overrides",`Assoc (List.map (fun (k,v) -> k,`Int v) overrides);
       "unavailable_large_scalars_or_bounded_tables",strings unknown_tables];
     "written_specification",`Assoc["bound",Gap_attribution.quantity spec.bound_ns;
       "meaning",text "The longest path of the stage's dependency graph at the inputs, every primitive priced by the written services, times the tick, is at most the bound (Lean: FormalRV.Resource.Runtime.longestPath; the earliest-start certificate attains it, longestPath_attained). Finite limits (caps, factories, batches) are System assumptions."];
     "services",`Assoc["label",text services.label;"tick",Gap_attribution.quantity services.tick_ns;
       "services",`List (List.map (fun (x:Runtime_spec.service) -> `Assoc["name",text x.sname;
         "duration",Gap_attribution.quantity x.duration_ns]) services.services);
       "finite_limits",text "none at this layer: concurrency caps, factories and batches are System assumptions";
       "assumptions",`List (List.map (fun (a:Runtime_spec.assumption) ->
         `Assoc["name",text a.aname;"source",text a.source;"text",text a.text]) services.assumptions)];
     "theorems",theorems] in
  (* The plan cache beside the certificate, keyed by everything planning reads. *)
  let cache=(cert_path^".plan",Digest.to_hex (Digest.string (String.concat "\n"
    [producing_executable_md5 ();layer_name;program_md5;Digest.to_hex (Digest.string services_text);
     Digest.to_hex (Digest.string (Artifact_io.read_file (Filename.concat root spec.inputs)));
     String.concat "," (List.map (fun (k,v) -> k^"="^string_of_int v) point);
     String.concat "," unknown_tables]))) in
  let compute () = match spec.layer with
    | Runtime_spec.Prog ->
        let macros=List.map (fun (m,service) -> match service with
          | Some s -> m,s
          | None -> refuse ("the prog stage prices the Toffolis of each timed macro: `timed "^m^" <service>`")) spec.timed in
        let r=Layer_runtime.prog ~cache ~lp ~services ~macros ~point ~arrays ~unknown_tables (Prog.parse_file program_text) in
        let scheduled=List.fold_left (fun a (_,v) -> Z.add a v) Z.zero
          (List.filter (fun (k,_) -> List.mem k (List.map snd macros)) r.counts) in
        let census=source_toffolis () in
        if not (Z.equal scheduled census) then
          refuse (Printf.sprintf "Toffoli coverage: scheduled %s, source census %s" (Z.to_string scheduled) (Z.to_string census));
        r,`Assoc["toffolis_scheduled",`String (Z.to_string scheduled);"toffolis_in_source_census",`String (Z.to_string census)]
    | Runtime_spec.Qppm ->
        let r=Layer_runtime.qppm ~cache ~lp ~services ~timed ~point ~arrays ~unknown_tables (Qppm_parse.parse_file program_text) in
        r,`Assoc (List.map (fun (k,v) -> k,`String (Z.to_string v)) r.counts)
    | Runtime_spec.Qec ->
        let r=Layer_runtime.qec ~cache ~lp ~services ~timed ~point ~arrays ~unknown_tables
          (Qec_text_input.parse program_text) in
        let requests=Option.value ~default:Z.zero (List.assoc_opt "magic_requests_ccz" r.counts) in
        let census=source_toffolis () in
        if not (Z.equal requests census) then
          refuse (Printf.sprintf "CCZ request coverage: scheduled %s, source Toffoli census %s" (Z.to_string requests) (Z.to_string census));
        r,`Assoc (("toffolis_in_source_census",`String (Z.to_string census))
          :: List.map (fun (k,v) -> k,`String (Z.to_string v)) r.counts) in
  let r,coverage=try compute () with
    | (Layer_walk.Refused m | Invalid_argument m | Failure m) ->
        save report_path (`Assoc (common "NOT_ESTABLISHED" @ ["failures",`List [text m];
          "cpu_seconds",`Float (Sys.time ()-.started)]));
        Printf.eprintf "%s %s %s: NOT_ESTABLISHED: %s\n%!" mode paper layer_name m;
        exit 2 in
  (* One report: [mode] is generate or check; [lp] the walk's state. *)
  let report ?(extra=[]) ~mode ~path ~ticks ~(lp:Longest_path.t) ~engine ~seconds () =
    let runtime_ns=Q.mul services.tick_ns (Q.of_int ticks) in
    let detail=`Assoc["longest_path_ticks",`Int ticks;"coverage",coverage;"engine",engine] in
    let within=Q.leq runtime_ns spec.bound_ns in
    let status=match mode,within with
      | "generate",_ -> "CANDIDATE_GENERATED_NOT_CHECKED"
      | _,true -> "ESTABLISHED"
      | _,false -> "NOT_ESTABLISHED" in
    save path (`Assoc (List.remove_assoc "mode" (common status) @ [
      "mode",text mode;
      "certificate",`Assoc["file",text cert_path;"md5",text (if Sys.file_exists cert_path then file_md5 cert_path else "");
        "unit_schedules",`Int (Hashtbl.length lp.certificates);"checked",`Int lp.checked];
      "result",`Assoc["runtime",Gap_attribution.quantity runtime_ns;"within_written_bound",`Bool within;
        "slack",Gap_attribution.quantity (Q.sub spec.bound_ns runtime_ns)];
      "failures",`List (if within || mode="generate" then [] else
        [text "the longest path exceeds the written bound"]);
      "cpu_seconds",`Float seconds;
      "detail",detail] @ extra));
    Printf.eprintf "%s %s %s: %s ns (%.6f h) against %s ns: %s\n%!" mode paper layer_name (Q.to_string runtime_ns)
      (Q.to_float runtime_ns /. 3.6e12) (Q.to_string spec.bound_ns) status in
  let seconds=Sys.time ()-.started in
  match mode with
  | "both" ->
      (* Plan once: generate, store the certificate, then check the stored
         certificate over the same plan with a fresh checker. *)
      Longest_path.save lp cert_path;
      let generated_runtime=Q.mul services.tick_ns (Q.of_int r.ticks) in
      Printf.eprintf "generate %s %s: %s ns (%.6f h)\n%!" paper layer_name (Q.to_string generated_runtime)
        (Q.to_float generated_runtime /. 3.6e12);
      let checker=Longest_path.checker_of lp in
      Longest_path.load checker cert_path;
      let t0=Sys.time () in
      let ticks,_=Longest_path.run checker r.plan in
      if ticks<>r.ticks then refuse (Printf.sprintf "the checked certificate takes %d ticks, the generated %d" ticks r.ticks);
      report ~mode:"check" ~path:report_path ~ticks ~lp:checker
        ~engine:(Layer_runtime.summary checker ["walk_cpu_seconds",`Float (Sys.time ()-.t0)]) ~seconds:(Sys.time ()-.started)
        ~extra:["generation",`Assoc["cpu_seconds",`Float seconds;"certificate_md5",text (file_md5 cert_path);
          "runtime",Gap_attribution.quantity generated_runtime;"engine",r.json]] ()
  | _ ->
      if mode="generate" then Longest_path.save lp cert_path;
      report ~mode ~path:report_path ~ticks:r.ticks ~lp ~engine:r.json ~seconds ()

(* A check report against a bound written after the check: the walk is not
   repeated. The program, inputs, services and certificate must be the ones
   the check read; the bound is compared with the checked runtime. *)
let hrs_settle spec_path root report_path cert_path =
  let open Yojson.Safe.Util in
  let checked=Yojson.Safe.from_string (Artifact_io.read_file report_path) in
  if checked |> member "mode" |> to_string <> "check" then refuse "settle needs a check report";
  let spec_text=Artifact_io.read_file spec_path in
  let spec=Runtime_spec.parse_spec spec_text in
  let file_md5 p = Digest.to_hex (Digest.string (Artifact_io.read_file p)) in
  List.iter (fun a ->
    let path=a |> member "path" |> to_string in
    if path<>spec_path then begin
      let recorded=a |> member "joined_bytes_md5" |> to_string in
      let now=Digest.to_hex (Digest.string (Artifact_io.read_file (Filename.concat root path))) in
      if recorded<>now then refuse ("settle: "^path^" changed since the check")
    end) (checked |> member "artifacts" |> to_list);
  let cert=checked |> member "certificate" |> member "md5" |> to_string in
  if file_md5 cert_path<>cert then refuse "settle: the certificate changed since the check";
  let runtime=Q.of_string (checked |> member "result" |> member "runtime" |> member "exact_ns" |> to_string) in
  let within=Q.leq runtime spec.bound_ns in
  let replace k v fields = (k,v)::List.remove_assoc k fields in
  let fields=to_assoc checked
    |> replace "status" (`String (if within then "ESTABLISHED" else "NOT_ESTABLISHED"))
    |> replace "result" (`Assoc["runtime",Gap_attribution.quantity runtime;"within_written_bound",`Bool within;
         "slack",Gap_attribution.quantity (Q.sub spec.bound_ns runtime)])
    |> replace "written_specification" (`Assoc (replace "bound" (Gap_attribution.quantity spec.bound_ns)
         (to_assoc (checked |> member "written_specification"))))
    |> replace "failures" (`List (if within then [] else [`String "the longest path exceeds the written bound"]))
    |> replace "settled" (`Assoc["check_report_md5",`String (Digest.to_hex (Digest.string (Artifact_io.read_file report_path)));
         "spec_md5",`String (Digest.to_hex (Digest.string spec_text));"source_revision",`String (git_head root);
         "meaning",`String "the written bound was compared with the checked runtime after the check; the program, inputs, services and certificate are the ones the check read"]) in
  save report_path (`Assoc (List.rev fields));
  Printf.eprintf "settle %s: %s ns against %s ns: %s\n%!" spec.rlabel (Q.to_string runtime) (Q.to_string spec.bound_ns)
    (if within then "ESTABLISHED" else "NOT_ESTABLISHED")

(* Write a check report's runtime as the stage's bound, then settle the report
   against it: the tightest bound the check supports. *)
let hrs_pin spec_path root report_path cert_path =
  let open Yojson.Safe.Util in
  let checked=Yojson.Safe.from_string (Artifact_io.read_file report_path) in
  if checked |> member "mode" |> to_string <> "check" then refuse "pin needs a check report";
  let runtime=checked |> member "result" |> member "runtime" |> member "exact_ns" |> to_string in
  if not (String.for_all (fun c -> c >= '0' && c <= '9') runtime) then refuse ("pin: a runtime that is not whole ns: "^runtime);
  let lines=String.split_on_char '\n' (String.concat "" (String.split_on_char '\r' (Artifact_io.read_file spec_path))) in
  let bound=List.filter (fun l -> match String.split_on_char ' ' (String.trim l) with "bound"::_ -> true | _ -> false) lines in
  if List.length bound<>1 then refuse "pin: the spec needs exactly one bound line";
  let text=String.concat "\n" (List.map (fun l -> if List.memq l bound then "bound "^runtime^" ns" else l) lines) in
  let ch=open_out_bin spec_path in
  output_string ch text; close_out ch;
  hrs_settle spec_path root report_path cert_path

let () =
  if Array.length Sys.argv=4 && Sys.argv.(1)="--hrs" && Sys.argv.(2)="busy" then begin
    (* Each program wire's busy time in a cached plan: the durations of the
       events on it, through every loop and call, in ticks. A wire's events run
       one after another, so the busiest wire bounds the longest path from
       below; when the two are close, that wire is what the stage waits for. *)
    let ch=open_in_bin Sys.argv.(3) in
    let (_ : string)=Marshal.from_channel ch in
    let (s : Longest_path.snapshot)=Marshal.from_channel ch in
    let (p : Layer_runtime.planned)=Marshal.from_channel ch in
    close_in ch;
    (* per form: busy ticks of each of its globals *)
    let form_busy=Hashtbl.create 64 in
    let busy_of id = match Hashtbl.find_opt form_busy id with
      | Some b -> b
      | None ->
          let f=Hashtbl.find s.s_forms id in
          let index=Hashtbl.create 64 in
          Array.iteri (fun k c -> Hashtbl.replace index c k) f.globals;
          let b=Array.make (Array.length f.globals) 0 in
          Array.iteri (fun i (e:Source_events.event) -> Array.iter (fun q ->
            match Hashtbl.find_opt index q with Some k -> b.(k)<-b.(k)+f.dur.(i) | None -> ()) e.quantum) f.events;
          Hashtbl.add form_busy id b; b in
    let add acc k v = Hashtbl.replace acc k (Z.add v (Option.value ~default:Z.zero (Hashtbl.find_opt acc k))) in
    (* How many times each unit and each shared call runs: from the root, then
       through the shared calls with every caller before its callees. *)
    let runs=Hashtbl.create 4096 and calls=Hashtbl.create 1024 and bodies=Hashtbl.create 1024 in
    let rec visit times (n : Layer_walk.execution_plan) = match n with
      | Plan_empty -> ()
      | Plan_charges cs -> List.iter (fun (tag,v) -> if tag=Logical_schedule.id_tag then add runs (Z.to_int v) times) cs
      | Plan_seq (a,b) | Plan_envelope (a,b) | Plan_parallel (a,b) -> visit times a; visit times b
      | Plan_repeat (k,b) | Plan_parallel_repeat (k,b) -> visit (Z.mul times k) b
      | Plan_shared (id,b) -> add calls id times; if not (Hashtbl.mem bodies id) then Hashtbl.add bodies id b in
    visit Z.one p.p_plan;
    (* callers before callees: reverse post-order of the call graph *)
    let order=ref [] and seen=Hashtbl.create 1024 in
    let rec callees acc (n : Layer_walk.execution_plan) = match n with
      | Plan_empty | Plan_charges _ -> acc
      | Plan_seq (a,b) | Plan_envelope (a,b) | Plan_parallel (a,b) -> callees (callees acc a) b
      | Plan_repeat (_,b) | Plan_parallel_repeat (_,b) -> callees acc b
      | Plan_shared (id,b) -> if not (Hashtbl.mem bodies id) then Hashtbl.add bodies id b; id::acc in
    let rec dfs id =
      if not (Hashtbl.mem seen id) then begin
        Hashtbl.add seen id ();
        List.iter dfs (callees [] (Hashtbl.find bodies id));
        order:=id :: !order
      end in
    List.iter dfs (Hashtbl.fold (fun id _ l -> id::l) calls []);
    List.iter (fun id -> match Hashtbl.find_opt calls id with
      | Some times -> visit times (Hashtbl.find bodies id)
      | None -> ()) !order;
    let total=Hashtbl.create 1024 in
    Hashtbl.iter (fun iid times ->
      let i=Hashtbl.find s.s_instances iid in
      let b=busy_of i.form in
      Array.iteri (fun k w -> if b.(k)>0 then add total w (Z.mul times (Z.of_int b.(k)))) i.wires) runs;
    let top=List.sort (fun (_,a) (_,b) -> Z.compare b a) (Hashtbl.fold (fun w v l -> (w,v)::l) total []) in
    Printf.printf "%d program wires, %s busy ticks in all; the busiest (ticks):\n" (List.length top)
      (Z.to_string (List.fold_left (fun a (_,v) -> Z.add a v) Z.zero top));
    List.iteri (fun i (w,v) -> if i < 12 then Printf.printf "  wire %d: %s\n" w (Z.to_string v)) top;
    exit 0
  end;
  if Array.length Sys.argv=4 && Sys.argv.(1)="--hrs" && Sys.argv.(2)="count" then begin
    (* Unit applications a cached plan will walk (loops multiplied out). *)
    let ch=open_in_bin Sys.argv.(3) in
    let (_ : string)=Marshal.from_channel ch in
    let (s : Longest_path.snapshot)=Marshal.from_channel ch in
    let (p : Layer_runtime.planned)=Marshal.from_channel ch in
    close_in ch;
    let label iid = match Hashtbl.find_opt s.s_instances iid with
      | Some (i : Longest_path.instance) ->
          let f=Hashtbl.find s.s_forms i.form in Printf.sprintf "%s (%d program wires)" f.label (Array.length i.wires)
      | None -> "unknown instance" in
    let rec first (n : Layer_walk.execution_plan) = match n with
      | Plan_charges ((_,v)::_) -> Some (label (Z.to_int v))
      | Plan_seq (a,b) | Plan_envelope (a,b) | Plan_parallel (a,b) -> (match first a with None -> first b | x -> x)
      | Plan_repeat (_,b) | Plan_parallel_repeat (_,b) | Plan_shared (_,b) -> first b
      | _ -> None in
    let seen=Hashtbl.create 1024 and loops=ref [] in
    let rec count (n : Layer_walk.execution_plan) : Z.t =
      match n with
      | Plan_empty -> Z.zero
      | Plan_charges cs -> Z.of_int (List.length (List.filter (fun (t,_) -> t=Logical_schedule.id_tag) cs))
      | Plan_seq (a,b) | Plan_envelope (a,b) | Plan_parallel (a,b) -> Z.add (count a) (count b)
      | Plan_repeat (k,b) | Plan_parallel_repeat (k,b) ->
          let c=count b in
          loops:=(Z.mul k c,k,first b) :: !loops;
          if List.length !loops > 4096 then loops:=List.filteri (fun i _ -> i < 64)
            (List.sort (fun (a,_,_) (b,_,_) -> Z.compare b a) !loops);
          Z.mul k c
      | Plan_shared (id,b) -> (match Hashtbl.find_opt seen id with
          | Some c -> c | None -> let c=count b in Hashtbl.add seen id c; c) in
    Printf.printf "unit applications: %s\n" (Z.to_string (count p.p_plan));
    (* the repeated bodies with the most applications (once per plan node; a node inside a
       shared call is counted for one visit) *)
    List.sort (fun (a,_,_) (b,_,_) -> Z.compare b a) !loops
    |> List.iteri (fun i (v,k,l) -> if i < 20 then Printf.printf "  repeat %s x body = %s, first unit %s\n"
         (Z.to_string k) (Z.to_string v) (Option.value ~default:"none" l));
    exit 0
  end;
  if Array.length Sys.argv=7 && Sys.argv.(1)="--hrs" then begin
    if Sys.argv.(2)="settle" then hrs_settle Sys.argv.(3) Sys.argv.(4) Sys.argv.(5) Sys.argv.(6)
    else if Sys.argv.(2)="pin" then hrs_pin Sys.argv.(3) Sys.argv.(4) Sys.argv.(5) Sys.argv.(6)
    else hrs Sys.argv.(2) Sys.argv.(3) Sys.argv.(4) Sys.argv.(5) Sys.argv.(6);
    exit 0
  end;
  if (Array.length Sys.argv>=6 && Array.length Sys.argv<=10) && Sys.argv.(1)="--verification-scopes" then begin
    let root=Sys.argv.(2) in
    let receipt path =
      let bytes=Artifact_io.read_file path in
      Yojson.Safe.from_string bytes,
      `Assoc["path",text path;"file_md5",text(Digest.to_hex(Digest.string bytes))] in
    let hierarchy,hierarchy_receipt=receipt Sys.argv.(3)
    and logical,logical_receipt=receipt Sys.argv.(4) in
    let timed=if Array.length Sys.argv>=7 then Some (receipt Sys.argv.(6)) else None in
    let refinement=if Array.length Sys.argv>=8 then Some (receipt Sys.argv.(7)) else None in
    let surface=if Array.length Sys.argv>=9 then Some (receipt Sys.argv.(8)) else None in
    let qec_chain=if Array.length Sys.argv=10 then Some (receipt Sys.argv.(9)) else None in
    let scopes=Verification_scope.build ?timed:(Option.map fst timed)
      ?ppm_refinement:(Option.map fst refinement) ?surface_ppm:(Option.map fst surface)
      ?qec_chain:(Option.map fst qec_chain) ~root ~hierarchy ~logical () in
    let fields=List.remove_assoc "scope" (Yojson.Safe.Util.to_assoc scopes) in
    save Sys.argv.(5) (`Assoc(fields@[
      "reporting_executable_md5",text(producing_executable_md5());
      "source_receipts",`Assoc(["hierarchy",hierarchy_receipt;"logical",logical_receipt]@
        (match timed with Some (_,r) -> ["timed_logical",r] | None -> [])@
        (match refinement with Some (_,r) -> ["ppm_refinement",r] | None -> [])@
        (match surface with Some (_,r) -> ["surface_ppm_refinement",r] | None -> [])@
        (match qec_chain with Some (_,r) -> ["qec_continuation",r] | None -> []));
      "scope",text "Evidence classification and provenance checks on retained receipts. This run does not regenerate the workload schedules or discharge their outstanding circuit, timing, protocol or physical obligations. Original producing identities are preserved."]));
    Printf.eprintf "All-paper verification scopes saved to %s\n%!" Sys.argv.(5);
    exit 0
  end;
  if Array.length Sys.argv=4 && Sys.argv.(1)="--checked-cainxu" then begin
    let root=Sys.argv.(2) and output=Sys.argv.(3) in
    let prefix="FormalRV/Audit/CainXu2026/" in
    let source_path=prefix^"CainXu2026.prog" in
    let input_path=prefix^"Resource/System/Full/CainXu2026.paper_point.inputs" in
    let source_text=Progc.load_prog(Filename.concat root source_path) in
    let point,arrays,unknown_tables=inputs(Filename.concat root input_path) in
    let result=Logical_schedule.verify ~point ~arrays ~unknown_tables (Prog.parse_file source_text) in
    save output (`Assoc["schema",text "checked-logical-schedule-v1";
      "producing_executable_md5",text(producing_executable_md5());
      "expanded_program_md5",text(Digest.to_hex(Digest.string source_text));
      "artifacts",`List(List.map(fingerprint root)[source_path;input_path]);
      "unavailable_large_scalars_or_bounded_tables",strings unknown_tables;
      "cainxu",result]);
    Printf.eprintf "Checked full CainXu logical schedule saved to %s\n%!" output;
    exit 0
  end;
  if Array.length Sys.argv=4 && Sys.argv.(1)="--checked-cainxu-ppm" then begin
    let root=Sys.argv.(2) and output=Sys.argv.(3) in
    let prefix="FormalRV/Audit/CainXu2026/" in
    let source_path=prefix^"CainXu2026.prog" and ppm_path=prefix^"CainXu2026.qppm" in
    let input_path=prefix^"Resource/System/Full/CainXu2026.paper_point.inputs" in
    let source_text=Progc.load_prog(Filename.concat root source_path) in
    let point,arrays,unknown_tables=inputs(Filename.concat root input_path) in
    let ppm=Qppm_parse.parse_file (Artifact_io.read_file (Filename.concat root ppm_path)) in
    let qec_path=prefix^"CainXu2026.qec" in
    let qec=Qec_text_input.parse (Artifact_io.read_file (Filename.concat root qec_path)) in
    let result=Logical_schedule.verify_cainxu_ppm ~root ~point ~arrays ~unknown_tables
      ~source:(Prog.parse_file source_text) ~ppm ~qec in
    save output (`Assoc["schema",text "checked-ppm-refinement-v1";
      "producing_executable_md5",text(producing_executable_md5());
      "expanded_program_md5",text(Digest.to_hex(Digest.string source_text));
      "artifacts",`List(List.map(fingerprint root)[source_path;ppm_path;qec_path;input_path]);
      "unavailable_large_scalars_or_bounded_tables",strings unknown_tables;
      "cainxu",result]);
    Printf.eprintf "Checked Cain-Xu PPM refinement saved to %s\n%!" output;
    exit 0
  end;
  if Array.length Sys.argv=5 && Sys.argv.(1)="--checked-surface-ppm" then begin
    let papers=String.split_on_char ',' Sys.argv.(2) and root=Sys.argv.(3) and output=Sys.argv.(4) in
    let run paper =
      let source_path,ppm_path,input_path,contract,overrides,extra=match paper with
        | "ge2021" -> "FormalRV/Audit/GidneyEkera2021/GE2021.prog","FormalRV/Audit/GidneyEkera2021/GE2021.qppm",
            "FormalRV/Audit/GidneyEkera2021/Resource/Inputs/RuntimeGap/execution.inputs",
            Logical_schedule.ge2021_timed,[],[]
        | "gidney2025" -> "FormalRV/Audit/Gidney2025/Gidney2025.prog","FormalRV/Audit/Gidney2025/Gidney2025.qppm",
            "FormalRV/Audit/Gidney2025/Resource/Inputs/Instance/rsa2048.inputs",
            Logical_schedule.gidney2025_timed,specialization root,
            ["FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1055k_local/spec.args"]
        | _ -> refuse ("no surface PPM contract for paper: "^paper) in
      let source_text=Progc.load_prog(Filename.concat root source_path) in
      let point,arrays,unknown_tables=inputs ~overrides (Filename.concat root input_path) in
      let ppm=Qppm_parse.parse_file (Artifact_io.read_file (Filename.concat root ppm_path)) in
      let result=Logical_schedule.verify_surface_ppm ~root ~point ~arrays ~unknown_tables
        (contract ~point) (Prog.parse_file source_text) ppm in
      paper,`Assoc(["expanded_program_md5",text(Digest.to_hex(Digest.string source_text));
        "artifacts",`List(List.map(fingerprint root)(source_path::ppm_path::input_path::extra));
        "inputs_overrides",`Assoc(List.map(fun(k,v)->k,`Int v)overrides);
        "unavailable_large_scalars_or_bounded_tables",strings unknown_tables]@
        Yojson.Safe.Util.to_assoc result) in
    let results=List.map run papers in
    save output (`Assoc(["schema",text "checked-surface-ppm-refinement-v1";
      "producing_executable_md5",text(producing_executable_md5())]@results));
    Printf.eprintf "Checked surface PPM refinements (%s) saved to %s\n%!" Sys.argv.(2) output;
    exit 0
  end;
  if Array.length Sys.argv>=5 && Sys.argv.(1)="--listing-attempts" then begin
    (* Expected attempts of VM-validated listings of a paper's program of
       record, one VM receipt per argument, as the System row of
       --expected-attempts evaluates them. *)
    let paper=Sys.argv.(2) and root=Sys.argv.(3) in
    let p=qec_program_paper root paper and r=Shot_count.of_paper paper in
    let point,arrays,unknown_tables=inputs ~overrides:p.overrides (Filename.concat root p.input_path) in
    let t=Shot_count.listing_t_states ~point ~arrays ~unknown_tables
      (Qec_text_input.parse (Artifact_io.read_file (Filename.concat root p.qec_path))) in
    let rows=List.map (fun path ->
      let vm=Yojson.Safe.from_file path in
      let ns=Q.of_string (Yojson.Safe.to_string (Yojson.Safe.Util.member "runtime_upper_bound_ns" vm)) in
      `Assoc ["vm",text path;
        "attempts",Shot_count.listing_json r ~arrays ~t ~attempt_ns:ns (Yojson.Safe.Util.member "location" vm)])
      (Array.to_list (Array.sub Sys.argv 4 (Array.length Sys.argv-4))) in
    print_endline (Yojson.Safe.to_string (`List rows));
    exit 0
  end;
  if Array.length Sys.argv=4 && Sys.argv.(1)="--state-counts" then begin
    (* The states one artifact asks for at a point: a .qppm's printed counts
       N_L/N_T (and their CCZ-type part), or the states a .qec requests and
       the |T> states a listing compiled from it walks. *)
    let path=Sys.argv.(2) in
    let point,arrays,unknown_tables=inputs Sys.argv.(3) in
    let body=Artifact_io.read_file path in
    let counts,_=if Filename.check_suffix path ".qppm" then
        Shot_count.printed_counts ~point ~arrays ~unknown_tables (Qppm_parse.parse_file body)
      else if Filename.check_suffix path ".qec" then
        let file=Qec_text_input.parse body in
        (match Shot_count.qec_counts ~point ~arrays ~unknown_tables file with
         | `Assoc xs,c -> `Assoc (xs @ [
             "T_listing",`String (Z.to_string (Shot_count.listing_t_states ~point ~arrays ~unknown_tables file));
             "declared_tsynth_is_words",`Bool (Shot_count.tsynth_is_words ~arrays)]),c
         | j -> j)
      else refuse "state counts read a .qppm or a .qec" in
    print_endline (Yojson.Safe.to_string (`Assoc ["artifact",text path;
      "md5",text (Digest.to_hex (Digest.string body));"counts",counts]));
    exit 0
  end;
  if Array.length Sys.argv=7 && Sys.argv.(1)="--expected-attempts" then begin
    (* The printed shots line of each paper's .qppm, evaluated at the exposure
       of every row of the checked chain and of the VM-validated System
       listing (Shot_count). *)
    let root=Sys.argv.(2) and output=Sys.argv.(6) in
    let timed=Yojson.Safe.from_file Sys.argv.(3) and qecprog=Yojson.Safe.from_file Sys.argv.(4)
    and cxppm=Yojson.Safe.from_file Sys.argv.(5) in
    let open Yojson.Safe.Util in
    let ns j=j |> member "exact_ns" |> to_string |> Q.of_string in
    let runtime s=s |> member "runtime" |> ns in
    let read path=Artifact_io.read_file (Filename.concat root path) in
    let row r ~register ~ancilla_code ~round name ~attempt ~ancilla ~counts:(m,ccz,t) =
      name,Shot_count.json r ~attempt_ns:attempt
        (Shot_count.of_schedule ~register ~round ~attempt_ns:attempt ~ancilla_ns:ancilla ~ancilla_code
           ~measurements:m ~ccz ~t) in
    let counts_json label (j,_) = label,j in
    let surface paper =
      let p=qec_program_paper root paper in
      let r=Shot_count.of_paper paper in
      let point,arrays,unknown_tables=inputs ~overrides:p.overrides (Filename.concat root p.input_path) in
      let printed=Shot_count.printed_counts ~point ~arrays ~unknown_tables (Qppm_parse.parse_file (read p.qppm_path)) in
      let qec_text=read p.qec_path in
      let receipt=member paper qecprog in
      if receipt |> member "qec_md5" |> to_string <> Digest.to_hex (Digest.string qec_text) then
        refuse (paper^": the QEC program receipt names a different QEC program");
      let qec=Qec_text_input.parse qec_text in
      let requested=Shot_count.qec_counts ~point ~arrays ~unknown_tables qec in
      let register=Shot_count.register ~point qec and ancilla_code=Shot_count.ancilla_code qec in
      let merge_round,data_round=p.rounds in
      let rounds=Logical_schedule.qec_rounds_of_listing ~listing:(read p.listing_path)
        ~surface_merge:merge_round ~surface_data:data_round in
      (* A yoked block is maintained by its inner rounds. *)
      let machine code=rounds.data_round code (if code="Surface" then None else Some "inner") in
      let abstract _=Q.of_int 1000 in
      let row=row r ~register ~ancilla_code in
      let schedule k=match k with
        | "logical_on_qec_program" -> receipt |> member k |> member "schedule"
        | k -> receipt |> member "steps" |> member k |> member "schedule" in
      let qec_row name ~round k=let s=schedule k in
        row ~round name ~attempt:(runtime s) ~ancilla:(s |> member "ancilla_block_time" |> ns)
          ~counts:(snd requested) in
      let vm=Yojson.Safe.from_file (Filename.concat root p.vm_path) in
      let vm_ns=Q.of_string (Yojson.Safe.to_string (member "runtime_upper_bound_ns" vm)) in
      paper,`Assoc [
        "rates",`String r.source;"event",`String r.event;
        "register",`Assoc (List.map (fun (c,n) -> c,`Int n) register);
        "counts",`Assoc [counts_json "printed_qppm" printed;counts_json "requested_by_qec" requested;
          "executed_by_system",(let e=Shot_count.of_location r (member "location" vm) in `Assoc [
            "CCZ_type",`String (Z.to_string e.ccz_states);"T",`String (Z.to_string e.t_states);
            "Y_plus",`String (Z.to_string e.measurements)])];
        "rows",`Assoc [
          (* Locations are counted as the machine executes them (a seven-T body
             fused to one CCZ state is one location; measurements are inside
             block-rounds), as Lean's budgets count them. *)
          row ~round:abstract "logical_checked" ~attempt:(runtime (member "schedule" (member paper timed)))
            ~ancilla:Q.zero ~counts:(snd requested);
          (* The .qppm's own printed counts at the same runtime: its seven-T
             bodies at the |T> rate and every logical measurement charged pL. *)
          row ~round:abstract "printed_counts_at_logical_runtime"
            ~attempt:(runtime (member "schedule" (member paper timed))) ~ancilla:Q.zero ~counts:(snd printed);
          qec_row "same_services_compiled_dependencies" ~round:abstract "logical_on_qec_program";
          qec_row "ppm_toffoli_requests" ~round:abstract "ppm_toffoli_requests";
          qec_row "qec_protocol" ~round:abstract "qec_protocol";
          qec_row "qec_machine_rounds" ~round:machine "qec_machine_rounds";
          qec_row "qec_machine_magic_on_demand" ~round:machine "qec_machine_magic_on_demand";
          (* The VM bounds a word walk's |T> requests by its length (its case
             arms maximised per trip); the listing walks the certified words,
             so its |T> states are their pi/8 items. Its |Y+> count stays the
             VM's bound. *)
          "system",Shot_count.listing_json r ~arrays
            ~t:(Shot_count.listing_t_states ~point ~arrays ~unknown_tables qec)
            ~attempt_ns:vm_ns (member "location" vm)]] in
    let cainxu =
      let prefix="FormalRV/Audit/CainXu2026/" in
      let r=Shot_count.cainxu in
      let point,arrays,unknown_tables=inputs(Filename.concat root (prefix^"Resource/System/Full/CainXu2026.paper_point.inputs")) in
      let printed=Shot_count.printed_counts ~point ~arrays ~unknown_tables
        (Qppm_parse.parse_file (read (prefix^"CainXu2026.qppm"))) in
      let qec=Qec_text_input.parse (read (prefix^"CainXu2026.qec")) in
      let requested=Shot_count.qec_counts ~point ~arrays ~unknown_tables qec in
      let register=Shot_count.register ~point qec and ancilla_code=Shot_count.ancilla_code qec in
      let c=member "cainxu" cxppm in
      (* The paper's 1-ms cycle. No ancilla lifetimes are recorded here, so the
         template ancillas' peak is charged for the whole attempt. *)
      let cycle _=Q.of_int 1000000 in
      let logical_ns=c |> member "logical_schedule" |> runtime in
      let ppm_ns=c |> member "ppm_refined_schedule" |> runtime in
      let per_block=1480 in
      let ancillas=c |> member "logical_qubits" |> member "peak_template_ancillas" |> to_int in
      let ancilla_blocks=(ancillas+per_block-1)/per_block in
      let row=row r ~register ~ancilla_code ~round:cycle in
      (* The verdict of record compiles the one-zone QEC program, which differs
         from the installed one in eight zone expressions; its listing walks the
         words of the same rotations. *)
      let system_ns,_,system_md5=pinned_system "cainxu" in
      let e=Shot_count.cainxu_recorded_system in
      "cainxu",`Assoc [
        "rates",`String r.source;"event",`String r.event;
        "register",`Assoc (List.map (fun (c,n) -> c,`Int n) register);
        "counts",`Assoc [counts_json "printed_qppm" printed;counts_json "requested_by_qec" requested;
          "executed_by_system",`Assoc [
            "CCZ_type",`String (Z.to_string e.ccz_states);"T",`String (Z.to_string e.t_states);
            "Y_plus",`String (Z.to_string e.measurements)]];
        "rows",`Assoc [
          row "logical_checked" ~attempt:logical_ns ~ancilla:Q.zero ~counts:(snd requested);
          row "printed_counts_at_logical_runtime" ~attempt:logical_ns ~ancilla:Q.zero ~counts:(snd printed);
          row "ppm_toffoli_requests" ~attempt:ppm_ns
            ~ancilla:(Q.mul (Q.of_int ancilla_blocks) ppm_ns) ~counts:(snd requested);
          "system",(match Shot_count.executed_json r ~arrays
              ~t:(Shot_count.listing_t_states ~point ~arrays ~unknown_tables qec)
              ~attempt_ns:(Q.of_string system_ns) e with
            | `Assoc xs -> `Assoc (xs @ ["listing_md5",text system_md5;
                "location_source",text "the stated inputs of cx_budget (CainXu2026/Semantic/Compilation/StochasticSuccess.lean), which transcribe the VM report of the 2026-10-13 verdict; the report itself is not retained";
                "comparison_scope",text "Unmatched serial LP24 construction with one factory active, compiled from the one-zone QEC program (not installed); not refinement overhead of the paper parallel architecture."])
            | j -> j)]] in
    save output (`Assoc (["schema",text "expected-attempts-v1";
      "producing_executable_md5",text (producing_executable_md5 ());
      "scope",text "The printed shots line E[N] <= 1/(exp(-Λ)·b) of each paper's .qppm, with Λ evaluated at the paper's published rates on the exposure of each row: the register for the attempt at the row's round, the row's live logical ancillas and the states the machine executes (the QEC program's requests, a fused seven-T body being one CCZ state; the VM location block for the System listing, whose |T> states are those of the certified words it walks). The row printed_counts_at_logical_runtime evaluates the .qppm's own printed counts N_L and N_T instead. Surgery regions and factory workspace are charged only at the System layer. Conditional on the rates and on the listing realising the artifact."]
      @ [surface "ge2021";surface "gidney2025";cainxu]));
    Printf.eprintf "Expected attempts saved to %s\n%!" output;
    exit 0
  end;
  if Array.length Sys.argv=5 && Sys.argv.(1)="--checked-qec-program" then begin
    let papers=String.split_on_char ',' Sys.argv.(2) and root=Sys.argv.(3) and output=Sys.argv.(4) in
    let run paper =
      (* The QEC program the VM-validated System listing compiles, its listing
         (round gadgets) and the VM receipt (machine latencies, factories). *)
      let {source_path;qec_path;input_path;vm_path;listing_path;check_qec;rounds;contract;overrides;extra;_}=
        qec_program_paper root paper in
      let source_text=Progc.load_prog(Filename.concat root source_path) in
      let point,arrays,unknown_tables=inputs ~overrides (Filename.concat root input_path) in
      let qec_text=Artifact_io.read_file (Filename.concat root qec_path) in
      let qec_md5=Digest.to_hex (Digest.string qec_text) in
      let listing=Artifact_io.read_file (Filename.concat root listing_path) in
      let listing_md5=Digest.to_hex (Digest.string listing) in
      let vm=Yojson.Safe.from_file (Filename.concat root vm_path) in
      let vm_listing=Yojson.Safe.Util.(match member "listing_md5" vm with
        | `String m -> m | _ -> vm |> member "provenance" |> member "listing_md5" |> to_string) in
      if vm_listing<>listing_md5 then refuse "the VM receipt names a different listing";
      (* The listing's own record of its input: the compile report's md5, or
         the md5 prefix its point README states. *)
      let identity,identity_artifacts=match check_qec with
        | `Report report ->
            let json=Yojson.Safe.from_file (Filename.concat root report) in
            if Yojson.Safe.Util.(json |> member "qec_md5" |> to_string)<>qec_md5 then
              refuse "the compile report names a different QEC program";
            "compile report qec_md5",[report]
        | `Readme (readme,prefix) ->
            if not (String.starts_with ~prefix qec_md5) then refuse "the cold QEC program differs from its point";
            let text=Artifact_io.read_file (Filename.concat root readme) in
            let needle="md5 `"^prefix^"`" in
            let rec has i = i+String.length needle<=String.length text &&
              (String.sub text i (String.length needle)=needle || has (i+1)) in
            if not (has 0) then refuse "the point README does not name this QEC program";
            "point README joined md5 prefix",[readme] in
      let source=Prog.parse_file source_text in
      let logical=contract ~point in
      let uncapped={logical with Logical_schedule.contract={logical.Logical_schedule.contract with
        services=Array.map (fun (s:Source_events.service) -> {s with capacity=None}) logical.contract.services}} in
      let baseline=Logical_schedule.verify_timed ~point ~arrays ~unknown_tables uncapped source in
      let toffolis=Yojson.Safe.Util.(baseline |> member "schedule" |> member "toffolis" |> to_string |> Z.of_string) in
      let merge_round,data_round=rounds in
      let machine=Logical_schedule.qec_machine_of ~vm ~listing ~merge_round ~data_round in
      (* Per-prime constants whose bits select the Clifford work of a constant
         addition: every alternative is reserved, so the schedule holds for every
         prime and the check grows with the distinct units, not the primes. *)
      let envelope=if paper="gidney2025" then ["Pmod";"Pm1"] else [] in
      let result=Logical_schedule.verify_qec_program ~point ~arrays ~unknown_tables:(unknown_tables@envelope) ~machine
        ~rounds:(Logical_schedule.qec_rounds_of_listing ~listing ~surface_merge:merge_round ~surface_data:data_round)
        ~expected_toffolis:toffolis ~width:(Logical_schedule.program_qubits ~point ~arrays source)
        logical (Qec_text_input.parse qec_text) in
      paper,`Assoc(["expanded_program_md5",text(Digest.to_hex(Digest.string source_text));
        "artifacts",`List(List.map(fingerprint root)([source_path;qec_path;input_path;vm_path;listing_path]@identity_artifacts@extra));
        "inputs_overrides",`Assoc(List.map(fun(k,v)->k,`Int v)overrides);
        "qec_md5",text qec_md5;"system_listing_md5",text listing_md5;
        "system_listing_compiles_this_qec",`Bool true;"system_listing_input_evidence",text identity;
        "logical_without_caps",`Assoc["schedule",Yojson.Safe.Util.member "schedule" baseline];
        "unavailable_large_scalars_or_bounded_tables",strings unknown_tables;
        "qec_tables_taken_both_ways",`Assoc["tables",strings envelope;
          "reason",text "Per-prime constants of the constant additions; each bit's Clifford work is reserved as taken, so the schedule holds for every prime. Source Toffolis are unchanged (checked)."]]@
        Yojson.Safe.Util.to_assoc result) in
    let results=List.fold_left (fun done_ paper ->
      let results=done_@[run paper] in
      save output (`Assoc(["schema",text "checked-qec-program-continuation-v1";
        "producing_executable_md5",text(producing_executable_md5())]@results));
      results) [] papers in
    ignore results;
    Printf.eprintf "Checked QEC program continuations (%s) saved to %s\n%!" Sys.argv.(2) output;
    exit 0
  end;
  if Array.length Sys.argv=5 && Sys.argv.(1)="--checked-timed" then begin
    let papers=String.split_on_char ',' Sys.argv.(2) and root=Sys.argv.(3) and output=Sys.argv.(4) in
    let run paper =
      let source_path,input_path,contract,overrides,extra=match paper with
        | "ge2021" -> "FormalRV/Audit/GidneyEkera2021/GE2021.prog",
            "FormalRV/Audit/GidneyEkera2021/Resource/Inputs/RuntimeGap/execution.inputs",
            Logical_schedule.ge2021_timed,[],[]
        | "gidney2025" -> "FormalRV/Audit/Gidney2025/Gidney2025.prog",
            "FormalRV/Audit/Gidney2025/Resource/Inputs/Instance/rsa2048.inputs",
            Logical_schedule.gidney2025_timed,specialization root,
            ["FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1055k_local/spec.args"]
        | _ -> refuse ("no timed logical contract for paper: "^paper) in
      let source_text=Progc.load_prog(Filename.concat root source_path) in
      let point,arrays,unknown_tables=inputs ~overrides (Filename.concat root input_path) in
      let result=Logical_schedule.verify_timed ~point ~arrays ~unknown_tables
        (contract ~point) (Prog.parse_file source_text) in
      paper,`Assoc(["expanded_program_md5",text(Digest.to_hex(Digest.string source_text));
        "artifacts",`List(List.map(fingerprint root)(source_path::input_path::extra));
        "inputs_overrides",`Assoc(List.map(fun(k,v)->k,`Int v)overrides);
        "unavailable_large_scalars_or_bounded_tables",strings unknown_tables]@
        Yojson.Safe.Util.to_assoc result) in
    let results=List.map run papers in
    save output (`Assoc(["schema",text "checked-timed-logical-schedule-v1";
      "producing_executable_md5",text(producing_executable_md5())]@results));
    Printf.eprintf "Checked timed logical schedules (%s) saved to %s\n%!" Sys.argv.(2) output;
    exit 0
  end;
  if Array.length Sys.argv>=5 && Sys.argv.(1)="--combine" then begin
    let reports=Hashtbl.create 3 in
    let input_receipts=ref [] in
    for i=3 to Array.length Sys.argv-1 do
      let path=Sys.argv.(i) in
      let bytes=Artifact_io.read_file path in
      let document=Yojson.Safe.from_string bytes |> Yojson.Safe.Util.to_assoc in
      let receipt=`Assoc["path",text path;"file_md5",text(Digest.to_hex(Digest.string bytes));
        "non_paper_metadata",`Assoc(List.filter(fun(k,_)->
          not(List.mem k ["ge2021";"gidney2025";"cainxu"]))document)] in
      input_receipts:= !input_receipts@[receipt];
      List.iter(fun(k,v)->if List.mem k ["ge2021";"gidney2025";"cainxu"] then begin
        let fields=Yojson.Safe.Util.to_assoc v in
        let provenance=match List.assoc_opt "merged_source_receipts" fields with
          | Some(`List xs)->xs | _->[] in
        let paper_receipt=`Assoc["input",receipt;"requested_stages",
          Option.value ~default:`Null(List.assoc_opt "requested_stages" fields)] in
        let v=`Assoc(("merged_source_receipts",`List(provenance@[paper_receipt]))::
          List.remove_assoc "merged_source_receipts" fields) in
        let combined=match Hashtbl.find_opt reports k with
          | None->v | Some previous->merge_paper_reports k previous v in
        Hashtbl.replace reports k combined
      end)document
    done;
    let papers=List.map(fun id->id,finish_report id (Hashtbl.find reports id))
      ["ge2021";"gidney2025";"cainxu"] in
    save Sys.argv.(2)(`Assoc(["schema",text "hierarchical-contract-experiments-v1";
      "combined_input_receipts",`List !input_receipts;
      "qualification",text "Conditional full-artifact contract interpretations; intermediate results are not resource-VM admissions. System observations have a separate scheduling boundary. No monotonicity is imposed."]@papers));
    exit 0
  end;
  if Array.length Sys.argv<3 || Array.length Sys.argv>4 then
    (prerr_endline "usage: export_hierarchy FORMALRV_ROOT OUTPUT.json [ge2021|gidney2025|cainxu]\n       export_hierarchy --verification-scopes FORMALRV_ROOT HIERARCHY.json LOGICAL.json OUTPUT.json";exit 2);
  let root=Sys.argv.(1) and output=Sys.argv.(2) in
  let selected=if Array.length Sys.argv=4 then Some Sys.argv.(3) else None in
  let data=ref (if selected<>None && Sys.file_exists output then
    (match Yojson.Safe.from_file output with `Assoc xs->xs | _->[]) else []) in
  let install k v = data:=(k,v)::List.remove_assoc k !data in
  install "schema" (text "hierarchical-contract-experiments-v1");
  install "qualification" (text "Conditional full-artifact contract interpretations. These are not resource-VM admissions or exact author schedules; each retained interface completion is recorded.");
  let previous id=Option.value ~default:`Null(List.assoc_opt id !data) in
  List.iter (fun (id,f) -> if selected=None || selected=Some id then begin
    install id (f ());save output (`Assoc !data)
  end) ["ge2021",(fun()->surface_paper ~previous:(previous "ge2021") root Layer_profiles.GE2021);
    "gidney2025",(fun()->surface_paper ~previous:(previous "gidney2025") root Layer_profiles.Gidney2025);
    "cainxu",(fun()->cainxu root)]
