open Formalrv_compile

let () =
  try
    let args = Array.to_list Sys.argv in
    let outline_preparations = List.mem "--outline-preparations" args in
    let resource_audit = List.mem "--resource-audit" args in
    let compact_expressions = List.mem "--compact-expressions" args in
    Rules2.colored_rounds := List.mem "--colored-rounds" args;
    Gexpr.tight_division := List.mem "--tight-division" args;
    Rules2.local_checks := List.mem "--local-checks" args;
    Canon_emit.enable ();
    let arguments = List.filter (fun s -> not(List.mem s
      ["--outline-preparations";"--resource-audit";"--compact-expressions";"--colored-rounds";"--tight-division";"--local-checks";"--canon"])) args in
    let source,machine,spec,target = match arguments with
      | [_;s;"--machine";m;"--system-spec";p;"-o";t] -> s,m,p,t
      | _ -> failwith "usage: qec_sys input.qec --machine file.machine --system-spec file.sysspec -o output.sysprog [--outline-preparations] [--resource-audit] [--compact-expressions] [--colored-rounds] [--tight-division] [--local-checks]" in
    if not (Filename.check_suffix source ".qec") ||
       not (Filename.check_suffix target ".sysprog") then
      failwith "input must be .qec and output must be .sysprog";
    let source_before=Artifact_io.read_file source in
    let target_before=Artifact_io.read_optional target in
    let machine_before=Artifact_io.read_file machine in
    let spec_before=Artifact_io.read_file spec in
    let input=Qec_text_input.parse source_before in
    let code=match input.Qec_ast.codes with code::_ -> code
      | [] -> failwith "QEC input has no declared code" in
    let mkvs=Machine_decl.required_of_text machine_before in
    let m=Rules2.machine_of_kvs mkvs in
    let factory=Factory_decl.of_text machine_before in
    Rules2.factory_ccz := Factory_decl.of_text_named "factory_ccz" machine_before;
    Rules2.factory_autoccz := Factory_decl.of_text_named "factory_autoccz" machine_before;
    let declarations=System_contracts.parse spec_before in
    let require_contract name =
      if not (List.exists (fun d -> d.System_contracts.name=name) declarations) then
        failwith ("missing system resource contract for " ^ name) in
    require_contract "program";
    if outline_preparations then require_contract Preparation_outline.name;
    let program_contract=List.find (fun d -> d.System_contracts.name="program") declarations in
    List.iter (fun key -> if not (List.mem_assoc key program_contract.System_contracts.expressions) then
      failwith ("program specification must explicitly declare " ^ key)) ["qubits_min";"runtime_min"];
    (* Large papers must fail on missing authored contracts before expanding any
       physical circuit. Generated helper contracts are still checked afterward. *)
    let missing=List.filter_map (fun g ->
      if List.exists (fun d -> d.System_contracts.name=g.Qec_ast.gname) declarations
      then None else Some g.Qec_ast.gname) input.Qec_ast.gadgets in
    if missing<>[] then failwith (Printf.sprintf
      "missing system resource contracts for %d source gadgets: %s"
      (List.length missing) (String.concat ", " missing));
    (* Missing service inputs should fail before large physical encoders are
       expanded. This only detects a contract R2 already requires; it supplies
       no default workspace, latency, output width or factory implementation. *)
    let rec needs_factory = function
      | Qec_ast.Stmt (Magic(_,count,_)) -> Gexpr.fold count <> Gexpr.Lit 0
      | Seq(a,b) -> needs_factory a || needs_factory b
      | Guard(_,body) -> needs_factory body
      | ForRange(_,lo,hi,body) ->
          Gexpr.fold (Gexpr.Sub(hi,lo)) <> Gexpr.Lit 0 && needs_factory body
      | _ -> false in
    if factory=None && (needs_factory input.Qec_ast.body ||
      List.exists (fun g -> needs_factory g.Qec_ast.gbody) input.Qec_ast.gadgets) then
      failwith "request_magic requires an explicit spec factory workspace contract (input preflight)";
    if Rules2.file_needs_extraction input then begin
      let helpers=if not(Qec_families.is_multi input) then
          [Rules2.extraction_gadget_name;Rules2.lanc_extraction_gadget_name]
        else
          let data=List.filter_map(function
            | Qec_ast.FFam(ty,_,name) when name<>"LogicalAncilla"->Some ty
            | _->None)input.prog_formals |> List.sort_uniq String.compare in
          let ancilla=List.find_map(function
            | Qec_ast.FFam(ty,_,"LogicalAncilla")->Some ty | _->None)input.prog_formals
              |> Option.value ~default:code.Code.name in
          List.map(fun ty->Rules2.extraction_gadget_name ^ "__" ^ ty)data @
            [Rules2.lanc_extraction_gadget_name ^ "__" ^ ancilla] in
      List.iter require_contract helpers
    end;
    let contracts=System_contracts.of_text spec_before in
    let deferred_extents = ref [] in
    let on_unproved_family_extent = if resource_audit then Some (fun message ->
      deferred_extents := message :: !deferred_extents; Ok ()) else None in
    (* Carry-teleport pipelining (FORMALRV_PIPELINE_CARRY=1, off by default): a
       general `.qec` rewrite of loops whose trips pass one carried block. *)
    let input=Spacelike_pass.apply input in
    (* Opt-in (scratch): FORMALRV_EXTRACTION_CONTRACT="round_ns,ancillas_per_round" charges every
       extraction round and idle maintenance of the declared code by an authored contract
       (one IdleExtract per block per round) instead of synthesizing its check circuits. *)
    let extraction_contract = match Sys.getenv_opt "FORMALRV_EXTRACTION_CONTRACT" with
      | None | Some "" -> None
      | Some text ->
          let round_ns,ancillas = match String.split_on_char ',' text with
            | [a;b] -> int_of_string (String.trim a), int_of_string (String.trim b)
            | _ -> failwith "FORMALRV_EXTRACTION_CONTRACT must be round_ns,ancillas_per_round" in
          let checks=Code.check_count code in
          Some { Extraction_contract.name = "authored-" ^ code.Code.name; code;
                 minimum_rounds = 1; ancillas_per_round = max ancillas checks;
                 records_per_round = checks; minimum_round_ns = round_ns;
                 services = { gates=1; factories=0; decoders=1; classical=1; routing=1;
                              ancilla=1 } } in
    (match extraction_contract with
     | Some p -> Printf.eprintf "Extraction contract %s: %d checks, %d ancillas/round, %d ns/round\n"
         p.Extraction_contract.name (Code.check_count code) p.ancillas_per_round p.minimum_round_ns
     | None -> ());
    let output=Rules2.compile ~m ?factory ~mkvs ~contracts ~outline_preparations
      ?maintenance_contract:extraction_contract ?extraction_contract
      ?on_unproved_family_extent code input in
    List.iter (fun g -> require_contract g.Sys_ast.gname) output.Sys_ast.gadgets;
    let relative_gadgets = if outline_preparations then
      [Preparation_outline.name,("prep_abase","prep_sbase")] else [] in
    let output=if compact_expressions then
      Compile_profile.stage "SysProg expression sharing" (fun ()->
        Gexpr.with_physical_fold_cache (fun () ->
          Sys_expression_sharing.compact ~exclude:(List.map fst relative_gadgets) output))
      else output in
    let contents=Compile_profile.stage "QEC SysProg rendering" (fun () ->
      Gexpr.with_physical_fold_cache (fun () -> Sys_ast.render ~relative_gadgets output)) in
    if resource_audit then begin
      Printf.eprintf "Resource-audit mode: universal source-family containment is deferred; physical operand bounds and allocation lifetimes require VM admission.\n";
      List.iter (fun message -> Printf.eprintf "Deferred source-family obligation: %s\n" message)
        (List.sort_uniq compare !deferred_extents)
    end;
    if Artifact_io.read_file machine <> machine_before ||
       Artifact_io.read_file spec <> spec_before then
      failwith "machine or system specification changed during compilation";
    Artifact_io.replace_if_unchanged ~source_path:source ~source_before
      ~target_path:target ~target_before ~contents ();
    Printf.printf "Compiled %s -> %s using %d supplied code declarations. VM admission and Lean certification are separate checks.\n"
      source target (List.length input.Qec_ast.codes)
  with error ->
    Printf.eprintf "QEC compilation refused: %s\n" (Printexc.to_string error);exit 1
