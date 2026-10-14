open Formalrv_compile

let specification gates = Printf.sprintf
  "spec factory:\n  resource { output_qubits: 7 total, workspace_qubits: 2 total, latency: 500 ns, gates: %d total, decoders: 1 total, classical_data_bandwidth: 8 bits/us, qubit_routing_bandwidth: 2 qubits/us }" gates
let source=Qppm_parse.parse_file
  "code steane\nprogram[q: 0, c: 0]:\n  prepare |T> -> ancilla[0]\n"
let qec=(Rules1.compile Code.steane source).file
let refuses f = match f () with
  | _ -> failwith "invalid factory construction accepted"
  | exception Machine_decl.Bad _ -> ()
let () =
  if Array.length Sys.argv<>1 && not(Array.length Sys.argv=3 && Sys.argv.(1)="--export") then
    invalid_arg "factory_representation [--export DIRECTORY]";
  let factory=Factory_decl.of_text(specification 9) |> Option.get in
  let fields=Factory_decl.fields factory in
  List.iter (fun (name,value) ->
    refuses(fun () -> Factory_decl.of_fields (List.remove_assoc name fields));
    refuses(fun () -> Factory_decl.of_fields ((name,value)::fields));
    refuses(fun () -> Factory_decl.of_fields ((name,-1)::List.remove_assoc name fields))) fields;
  refuses(fun () -> Factory_decl.of_fields (("unexpected",1)::fields));
  List.iter (fun (key,_) -> List.iter (fun value ->
    let contract=Factory_decl.of_fields ((key,value)::List.remove_assoc key fields) in
    let reread=Factory_decl.of_text(Factory_decl.declaration contract) |> Option.get in
    assert(Factory_decl.fields reread=Factory_decl.fields contract)) [0;1;17;max_int]) fields;
  let variants=[factory;Factory_decl.of_fields (List.rev fields);
    Factory_decl.of_fields (("workspace_qubits",17)::List.remove_assoc "workspace_qubits" fields);
    Factory_decl.of_fields (("gates",13)::List.remove_assoc "gates" fields)] in
  if Array.length Sys.argv=3 && Sys.argv.(1)="--export" then
    Artifact_io.write_file (Filename.concat Sys.argv.(2) "source.qec") (Qec_print.render qec);
  List.iteri (fun i factory ->
    let output=Rules2.compile ~m:Rules2.default_machine ~factory Code.steane qec in
    let text=Sys_ast.render output in
    let printed=Factory_decl.of_text text |> Option.get in
    assert(Factory_decl.fields printed=Factory_decl.fields factory);
    let nodes=Resource_schedule.collect (Rules2.hold_of Rules2.default_machine)
      (Some factory) output.gadgets [] [] 0 output.body in
    let request=List.find (fun (n:Resource_schedule.node) -> match n.body with
      | Sys_ast.Op {kind=RequestMagic _;_} -> true | _ -> false) nodes in
    assert(request.demand.(0)=List.assoc "gates" (Factory_decl.fields printed));
    (match request.body with
     | Sys_ast.Op op -> assert(List.length(Resource_schedule.keys [] 1 op.work)=
         Factory_decl.workspace_qubits printed)
     | _ -> assert false);
    if Array.length Sys.argv=3 && Sys.argv.(1)="--export" then
      Artifact_io.write_file (Filename.concat Sys.argv.(2)
        (Printf.sprintf "canonical_%d.sysprog" i)) text) variants;
  let converted=Factory_decl.of_text
    "spec factory:\n  resource { latency: 1 us, output_qubits: 7 total, workspace_qubits: 2 total, gates: 9 total, decoders: 1 total, classical_data_bandwidth: 8 bits/us, qubit_routing_bandwidth: 2 qubits/us }" |> Option.get in
  assert(List.assoc "latency" (Factory_decl.fields converted)=1000);
  assert(Factory_decl.fields (Factory_decl.of_text(Factory_decl.declaration converted) |> Option.get)
    =Factory_decl.fields converted);
  let schema=Contract_fields.(schema ["records",Count;"minimum_time",Time]) in
  let contract=Contract_fields.parse schema "minimum_time: 2 us, records: 6 total" in
  assert(Contract_fields.bindings contract=["records",6;"minimum_time",2000]);
  assert(Contract_fields.render contract="resource { records: 6 total, minimum_time: 2000 ns }");
  (* the preset error rate: optional, written in ppm, ppb, ppt or ppq, kept and printed in ppq *)
  let base = "output_qubits: 7 total, workspace_qubits: 2 total, latency: 500 ns, gates: 9 total, decoders: 1 total, classical_data_bandwidth: 8 bits/us, qubit_routing_bandwidth: 2 qubits/us" in
  let rated rate = Factory_decl.of_text_named "factory_y"
      (Printf.sprintf "spec factory_y:\n  resource { %s, error_rate: %s }" base rate) |> Option.get in
  assert(Factory_decl.error_rate factory = None);
  List.iter (fun (text, ppq) ->
    let c = rated text in
    assert(Factory_decl.error_rate c = Some ppq);
    let again = Factory_decl.of_text_named "factory_y" (Factory_decl.declaration_named "factory_y" c) |> Option.get in
    assert(Factory_decl.fields again = Factory_decl.fields c))
    [ "2 ppm", 2_000_000_000; "100 ppb", 100_000_000; "544 ppt", 544_000; "54400 ppq", 54_400 ];
  assert(Factory_decl.declaration_named "factory_y" (rated "1 ppt")
    = "spec factory_y:\n  resource { " ^ base ^ ", error_rate: 1000 ppq }");
  refuses (fun () -> rated "5 ns");
  refuses (fun () -> rated "0.5 ppb");
  let both = Factory_decl.of_text (Printf.sprintf "spec factory:\n  resource { %s, error_rate: 3 ppq, classical_memory: 64 bits }" base) |> Option.get in
  assert(List.map fst (Factory_decl.fields both) = List.map fst fields @ [ "classical_memory"; "error_rate" ]);
  print_endline "factory representation: one canonical contract drives admission, workspace, scheduling and emitted declarations; its optional error rate is kept in parts per 10^15"
