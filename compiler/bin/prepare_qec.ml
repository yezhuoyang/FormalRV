(* Prepare a distance-dependent QEC input without invoking the system compiler.
   This reuses R1 exactly; it never changes distances in already laid-out QEC text.
   Output is a compilation input, not a compiler-correctness or resource certificate. *)
open Formalrv_compile

let () = try
  let usage () = failwith
    "usage: prepare_qec input.qppm --code NAME --distance D [--layout FILE] [--codes-from FILE.qec] [--zero-on-skip OWNER:PRODUCER] [--inline-gadget NAME] [--specialize NAME=NAT] [--select-record-writers] -o output.qec" in
  let source,arguments=match Array.to_list Sys.argv with
    | _::source::arguments -> source,arguments | _ -> usage () in
  let code_name=ref None and distance=ref None and target=ref None and layout_path=ref None in
  let code_paths=ref [] in
  let zero_on_skip=ref [] in
  let inline_gadgets=ref [] in
  let select_record_writers=ref false in
  let bindings=ref [] in
  let set name cell value = if Option.is_some !cell then failwith("duplicate option " ^ name)
    else cell:=Some value in
  let rec options = function
    | [] -> ()
    | "--code"::value::rest -> set "--code" code_name value;options rest
    | "--distance"::value::rest -> set "--distance" distance value;options rest
    | "-o"::value::rest -> set "-o" target value;options rest
    | "--layout"::value::rest -> set "--layout" layout_path value;options rest
    | "--codes-from"::value::rest -> code_paths:= !code_paths @ [value];options rest
    | "--inline-gadget"::value::rest -> inline_gadgets:=value::!inline_gadgets;options rest
    | "--select-record-writers"::rest -> select_record_writers:=true;options rest
    | "--specialize"::value::rest ->
        (match String.split_on_char '=' value with
         | [name;natural] when name<>"" && natural<>"" &&
             String.for_all(fun c->c>='0' && c<='9') natural ->
             bindings:=(name,int_of_string natural)::!bindings
         | _ -> failwith "--specialize expects NAME=DECIMAL_NATURAL");options rest
    | "--zero-on-skip"::value::rest ->
        (match String.split_on_char ':' value with
         | [owner;producer] when owner<>"" && producer<>"" -> zero_on_skip:=(owner,producer):: !zero_on_skip
         | _ -> failwith "--zero-on-skip expects OWNER:PRODUCER");options rest
    | _ -> usage () in
  options arguments;
  let required = function Some value -> value | None -> usage () in
  let code_name=required !code_name and distance=int_of_string(required !distance) in
  let target=required !target and layout_path= !layout_path in
  if not(Filename.check_suffix source ".qppm" && Filename.check_suffix target ".qec") then
    failwith "input must be .qppm and output must be .qec";
  if distance <= 0 then failwith "code distance must be positive";
  let source_before=Artifact_io.read_file source in
  let target_before=Artifact_io.read_optional target in
  Printf.printf "Reading complete QPPM source %s\n%!" source;
  let input=Qppm_parse.parse_file source_before in
  List.iter(fun(owner,producer)->if List.mem owner !inline_gadgets || List.mem producer !inline_gadgets then
    failwith "inline-gadget cannot remove an owner or producer named by a zero-on-skip contract") !zero_on_skip;
  let input,inline_report=Qppm_inline.apply ~bindings:!bindings !inline_gadgets input in
  List.iter(fun(name,value)->Printf.eprintf
    "Specialized declared scalar %s=%d; output represents this parameter slice, not all source inputs.\n%!"
    name value) inline_report.specialized;
  if inline_report.specialized_calls<>[] then Printf.eprintf
    "Propagated constants through %d retained gadget interfaces using all in-file call sites.\n%!"
    (List.length inline_report.specialized_calls);
  if inline_report.selected<>[] then Printf.eprintf
    "Expanded %d calls to [%s] across %d source nodes; loops remain symbolic. No new syntax or refinement certificate.\n%!"
    inline_report.expanded_calls (String.concat ", " inline_report.selected) inline_report.visited_nodes;
  (* Import existing code declarations as compilation settings. The QPPM body
     and its source snapshot are unchanged; the selected concrete definitions
     are serialized into the generated QEC. Conflicting names never shadow. *)
  let code_inputs=List.map(fun path -> path,Artifact_io.read_file path) !code_paths in
  let declared=List.fold_left(fun declared (_,text) ->
    let catalog=Qec_text_input.parse text in
    List.fold_left(fun declared (code:Code.block) ->
      match List.find_opt(fun (other:Code.block) ->
        String.lowercase_ascii other.name=String.lowercase_ascii code.name) declared with
      | Some other when other=code -> declared
      | Some _ -> failwith("conflicting external code declaration: " ^ code.name)
      | None -> declared @ [code]) declared catalog.Qec_ast.codes)
      input.Qppm_ast.codes_decl code_inputs in
  let input={input with Qppm_ast.codes_decl=declared} in
  let layout_before=Option.map (fun path->path,Artifact_io.read_file path) layout_path in
  let layout=Option.map(fun(_,text)->Code_layout.parse ~declared:input.Qppm_ast.codes_decl text) layout_before in
  (* A layout's symbolic endpoints follow the specialized parameter slice. *)
  let layout=Option.map (Code_layout.specialize report.specialized) layout in
  (* The layout analysis decides a symbolic wire's family under the `requires` of the unit it is in
     plus, in a gadget, the program's global-only conjuncts (Code_layout.requires_hook);
     `--specialize` binds them like the layout. *)
  if layout<>None then begin
    let specs=Requires.of_qppm_text source_before and formals=Qec_requires.source_formals source_before in
    Code_layout.requires_source := Code_layout.requires_hook ~gadget_bind:(fun g -> List.map (fun (n, v) -> n, Gexpr.Lit v) (Option.value ~default:[] (List.assoc_opt g report.specialized_calls))) ~params:input.Qppm_ast.params
      ~formals_of:(fun g -> Option.value ~default:[] (List.assoc_opt g formals))
      ~bind:(List.map (fun (n,v) -> n,Gexpr.Lit v) report.specialized) specs
  end;
  (* Streaming (--opt stream-z): a cold logical (a layout line ending in `stream-to=T`, T a family
     or `FAM[LO, HI)`: the scratch range) that a run of leaves or a gadget call reads only as Z,
     beside hot operands, is read through a hot scratch wire between split_z and erase_z_branch.
     Every candidate is reported, never written into the artifact. *)
  let input=if not (Stream_z.enabled ()) then input else (
    let streams=match layout_before with Some (_,text) -> Code_layout.streams text | None -> [] in
    let input,r=Stream_z.apply ~bindings:report.specialized ~layout ~streams input in
    List.iter (Printf.eprintf "Stream z: %s\n%!") r.log;
    List.iter (Printf.eprintf "Stream z: fact carried as a requires conjunct: %s\n%!") r.obligations;
    Printf.eprintf "Stream z: %d reads rewritten (%d of them calls), %d candidates kept; fresh records: %s\n%!"
      r.rewritten r.calls r.kept
      (if r.records=[] then "none" else String.concat " + " (List.map Gexpr.pp r.records));
    input) in
  let code=Code.resolve ~declared:input.Qppm_ast.codes_decl code_name distance in
  if code.Code.d <> distance then
    failwith "declared code distance differs from the explicitly requested distance";
  Printf.printf "Preparing QEC using %s [[%d,%d,%d]], %d source gadgets\n%!"
    code.name code.n code.k code.d (List.length input.gadgets);
  List.iter(fun(owner,producer)->Printf.eprintf
    "Source semantic contract required: in %s, C outputs of guarded %s calls are zero when their guard is skipped. This is a compilation assumption, not a discharged proof.\n%!"
    owner producer) !zero_on_skip;
  let lowered=Rules1.compile ?layout ~zero_on_skip:!zero_on_skip
      ~select_record_writers:!select_record_writers code input in
  if lowered.Rules1.refusals<>[] then
    failwith (String.concat "\n" (List.map (fun (name,reason) -> name ^ ": " ^ reason)
      lowered.refusals));
  if Qec_ast.drops_lost lowered.drops<>0 || lowered.drops.anc_unprepared<>0 then
    failwith ("incomplete lowering: " ^ Qec_ast.drops_report lowered.drops);
  if lowered.unresolved<>[] then
    failwith ("unresolved record producers: " ^ String.concat ", " lowered.unresolved);
  (* These are obligations, not erased semantics. Keep every one with the
     generated input; compilation does not claim to discharge them. *)
  let notes=Buffer.create 1024 in
  Buffer.add_string notes "# Generated QEC input; resource and source-correctness proofs are pending.\n";
  Buffer.add_string notes (Printf.sprintf
    "# Layout obligations: %d. These require discharge before source correctness is claimed.\n"
    (List.length lowered.bounds));
  List.iter (fun (b:Rules1.bound_obligation) ->
    Buffer.add_string notes (Printf.sprintf
      "# layout %s: forall %s <= %s < %s, %s <= %s\n" b.register
      (Gexpr.pp b.lower) b.binder (Gexpr.pp b.upper)
      (Gexpr.pp b.demand) (Gexpr.pp b.ceiling))) lowered.bounds;
  List.iter (fun note -> Buffer.add_string notes ("# conservative pitch: " ^ note ^ "\n"))
    lowered.pitched;
  if layout <> None && lowering = Qec_lowering.Chain then
    Buffer.add_string notes ("# " ^ Qec_lowering.layout_status ^ "\n");
  List.iter (fun note -> Buffer.add_string notes ("# layout requires: " ^ note ^ "\n"))
    !Code_layout.obligations;
  (* the unproved ones are executable `requires` conjuncts of the .qec (Qec_families.carry_obligations) *)
  List.iter (fun (home, c) -> Buffer.add_string notes (Printf.sprintf
      "# layout requires, carried as a `requires` conjunct of %s: %s\n"
      (match home with
       | Some g -> "gadget " ^ g
       | None when lowered.Rules1.file.Qec_ast.gadgets = [] ->
           "the program: NOT CARRIED, the .qec has no program-level requires and this file no gadget"
       | None -> "the program, restated on every gadget (the .qec has no program-level requires)")
      (Requires.clause_text c))) !Code_layout.carried;
  List.iter (fun text -> Buffer.add_string notes
      ("# layout requires NOT CARRIED (the requires reader cannot read it back): " ^ text ^ "\n"))
    !Code_layout.unreadable;
  Printf.eprintf "%s%!" (Buffer.contents notes);
  let contents=Qec_print.render lowered.file in
  ignore(Qec_text_input.parse contents);
  Option.iter(fun(path,before)->if Artifact_io.read_file path<>before then
    failwith "code layout changed during compilation") layout_before;
  List.iter(fun(path,before)->if Artifact_io.read_file path<>before then
    failwith "external code declarations changed during compilation") code_inputs;
  Artifact_io.replace_if_unchanged ~source_path:source ~source_before
    ~target_path:target ~target_before ~contents ();
  Printf.printf "Prepared %s (%d bytes); system compilation and proof remain separate.\n%!"
    target (String.length contents)
with error ->
  Printf.eprintf "QEC input preparation refused: %s\n%!" (Printexc.to_string error);exit 1
