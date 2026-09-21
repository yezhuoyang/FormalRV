open Formalrv_compile

let check label ok = if not ok then failwith ("factory output: " ^ label)
let factory output workspace = Factory_decl.of_text (Printf.sprintf
  "spec factory:\n  resource { output_qubits: %d total, workspace_qubits: %d total, latency: 500 ns, gates: 0 total, decoders: 0 total, classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us }"
  output workspace) |> Option.get
let source state = Qppm_parse.parse_file (Printf.sprintf
  "code steane\nprogram[q: 0, c: 0]:\n  prepare |%s> -> ancilla[0]\n" state)
let target state = (Rules1.compile Code.steane (source state)).file
let compile state output workspace = Rules2.compile ~m:Rules2.default_machine
  ~factory:(factory output workspace) Code.steane (target state)
let compile_contract state factory = Rules2.compile ~m:Rules2.default_machine
  ~factory Code.steane (target state)
let malformed f = match f () with
  | _ -> failwith "malformed factory fields were accepted"
  | exception Machine_decl.Bad _ -> ()
let refuses label f = match f () with
  | _ -> failwith ("factory output accepted " ^ label)
  | exception Rules2.Refuse2 why ->
      check ("specific refusal for " ^ label) (String.starts_with ~prefix:"request_magic" why)

let () =
  if Array.length Sys.argv = 3 && Sys.argv.(1) = "--before" then begin
    List.iter (fun (name,state,output,workspace) ->
      let compiled = compile state output workspace in
      Artifact_io.write_file (Filename.concat Sys.argv.(2) (name ^ ".sysprog"))
        (Sys_ast.render compiled);
      Artifact_io.write_file (Filename.concat Sys.argv.(2) (name ^ ".qec"))
        (Qec_print.render (target state));
      Printf.printf "BEFORE: %s output=%d workspace=%d accepted\n%!" state output workspace)
      ["t_wrong_output","T",1,2;"ccz_wrong_output","CCZ",7,2;
       "t_zero_workspace","T",7,0]
  end else begin
    List.iter (fun (state,width) ->
      ignore (compile state width 2);
      List.iter (fun output -> refuses (state ^ " wrong output")
        (fun () -> compile state output 2)) [0;width-1;width+1];
      refuses (state ^ " zero workspace") (fun () -> compile state width 0))
      ["T",7;"CCZ",21];
    let valid = factory 7 2 in
    List.iter (fun field ->
      malformed (fun () -> compile_contract "T" (Factory_decl.of_fields
        (List.remove_assoc field (Factory_decl.fields valid))));
      malformed (fun () -> compile_contract "T" (Factory_decl.of_fields
        ((field,List.assoc field (Factory_decl.fields valid))::Factory_decl.fields valid))))
      ["output_qubits";"workspace_qubits"];
    malformed (fun () -> Factory_decl.of_fields
      (("workspace_qubits",-1)::List.remove_assoc "workspace_qubits" (Factory_decl.fields valid)));
    List.iter (fun factory ->
      let context = Rules2.ctx2_of ~factory Code.steane in
      let band : Qec_ast.band = {lo=Gexpr.Lit 0;hi=Gexpr.Lit 1} in
      ignore (Rules2.lower_stmt context (Qec_ast.Alloc(ALogical,band)));
      let clock, cursor = context.t, context.pa_next in
      refuses "direct lowering" (fun () -> Rules2.lower_stmt context
        (Qec_ast.Magic(MTState,Gexpr.Lit 1,Some band)));
      check "refusal precedes workspace allocation and time advance"
        (context.t=clock && context.pa_next=cursor)) [factory 1 2;factory 7 0];
    let path = "fixtures/translation/NestedPortBounds.qppm" in
    let path = if Sys.file_exists path then path else "test/" ^ path in
    let mixed_source = Qppm_parse.parse_file (Artifact_io.read_file path) in
    let mixed_target = (Rules1.compile Code.steane mixed_source).file in
    (* The current input language has one factory contract. It cannot justify
       both a seven-qubit T request and a twenty-one-qubit CCZ request. *)
    List.iter (fun output ->
      List.iter (fun target -> refuses "mixed T/CCZ with one output contract"
        (fun () -> Rules2.compile ~m:Rules2.default_machine
          ~factory:(factory output 2) Code.steane target))
        [mixed_target; Qec_text_input.parse (Qec_print.render mixed_target)]) [7;21];
    print_endline "factory output: exact encoded T/CCZ widths and positive workspace enforced"
  end
