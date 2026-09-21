open Formalrv_compile

let stage name f =
  Printf.eprintf "START %s\n%!" name;
  let start = Sys.time () and allocated = Gc.allocated_bytes () in
  let result = f () in
  Printf.eprintf "DONE %s cpu=%.6fs allocated=%.0f words\n%!"
    name (Sys.time () -. start) ((Gc.allocated_bytes () -. allocated) /. 8.);
  result

let () =
  if Array.length Sys.argv <> 3 then failwith "profile_lowering SOURCE.qppm MACHINE";
  let input = stage "parse" (fun () ->
    Qppm_parse.parse_file (Artifact_io.read_file Sys.argv.(1))) in
  let name, distance = Option.value ~default:("surface",3) input.Qppm_ast.code_decl in
  Printf.eprintf "CODE %s d=%d (diagnostic default if undeclared)\n%!" name distance;
  let code = Code.resolve ~declared:input.codes_decl name distance in
  let configuration = Artifact_io.read_file Sys.argv.(2) in
  let fields = Machine_decl.required_of_text configuration in
  let factory = Factory_decl.of_text configuration in
  let machine = Rules2.machine_of_kvs fields in
  try
    let target = stage "R1" (fun () -> (Rules1.compile code input).file) in
    ignore (stage "QEC rendering" (fun () -> Qec_print.render target));
    let output = stage "R2" (fun () -> Rules2.compile ~m:machine ?factory ~mkvs:fields code target) in
    ignore (stage "SysProg rendering" (fun () -> Sys_ast.render output));
    let witness = Option.value ~default:[] input.witness_decl in
    ignore (stage "QEC SSA" (fun () -> Ssa_check.check ~file_params:input.params target witness));
    ignore (stage "ancilla SSA" (fun () -> Ssa_check.check_ancillas ~file_params:input.params output witness));
    ignore (stage "record SSA" (fun () -> Ssa_check.check_bits ~file_params:input.params output witness));
    ignore (stage "request SSA" (fun () -> Ssa_check.check_requests ~file_params:input.params output witness));
    ignore (stage "declarations" (fun () -> Ssa_check.check_declared ~file_params:input.params output witness))
  with Rules1.Refuse1 reason | Rules2.Refuse2 reason | Gexpr.Refused reason ->
    Printf.eprintf "REFUSED %s\n%!" reason
