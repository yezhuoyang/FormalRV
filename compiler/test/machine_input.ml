open Formalrv_compile

let complete =
  "machine react=10000 ns factories=1 total " ^
  "gate1q=25 ns gate2q=50 ns measure=550 ns transit=1000 ns request_ancilla=250 ns " ^
  "request_magic=135000 ns decode_syndrome=10000 ns pauli_frame_update=25 ns " ^
  "qubits=9739 total decoders=5 total max_parallel_gates=1 total " ^
  "classical_data_bandwidth=64 bits/us qubit_routing_bandwidth=16 qubits/us ancilla_bandwidth=64 qubits/us"

let refused label action =
  match action () with
  | _ -> failwith ("machine input accepted " ^ label)
  | exception Machine_decl.Bad _ -> ()

let () =
  let fields = Machine_decl.required_of_text complete in
  refused "no declaration" (fun () -> Machine_decl.required_of_text "");
  List.iter (fun (key, _) ->
    refused ("missing " ^ key) (fun () ->
      Machine_decl.require_complete (List.remove_assoc key fields))) fields;
  refused "duplicate declaration" (fun () ->
    Machine_decl.required_of_text (complete ^ "\n" ^ complete));
  refused "unknown field" (fun () -> Machine_decl.required_of_text (complete ^ " typo=1"));
  refused "unresolved bandwidth" (fun () ->
    Machine_decl.required_of_text (complete ^ " bandwidth=??"));
  refused "conflicting decoder timing" (fun () ->
    Machine_decl.require_complete (("react", 1) :: List.remove_assoc "react" fields));
  refused "zero duration" (fun () ->
    Machine_decl.require_complete (("gate1q", 0) :: List.remove_assoc "gate1q" fields));
  let m = Rules2.machine_of_kvs fields in
  if m.gate1q_ns <> 25 then
    failwith "authored machine did not reach lowering parameters";
  let block = String.concat "\n" (Rules2.machine_block fields) in
  let has fragment =
    let n = String.length fragment in
    let rec go i = i + n <= String.length block &&
      (String.sub block i n = fragment || go (i+1)) in
    go 0 in
  List.iter (fun field -> if not (has field) then failwith ("missing emitted " ^ field))
    ["classical_data_bandwidth: 64 bits/us"; "qubit_routing_bandwidth: 16 qubits/us";
     "ancilla_bandwidth: 64 qubits/us"; "pauli_frame_update_ns: 25 ns"];
  List.iter (fun key ->
    refused ("removed " ^ key) (fun () -> Machine_decl.required_of_text
      (complete ^ " " ^ key ^ "=1000 ns"))) ["cycle"; "cycle_ns"; "factory_tiles"];
  if has "cycle_ns" || has "factory_tiles" then failwith "removed machine field emitted";
  let canonical = List.find (fun s -> String.starts_with ~prefix:"machine {" s)
      (Rules2.machine_block fields) in
  let back = Machine_decl.required_of_text canonical in
  if List.sort compare back <> List.sort compare fields then failwith "canonical machine roundtrip";
  let reject_message source fragment =
    match Machine_decl.parse_block source with
    | _ -> failwith ("accepted invalid units: " ^ source)
    | exception Machine_decl.Bad message ->
        if not (String.starts_with ~prefix:fragment message) then failwith message in
  List.iter (fun (source, message) -> reject_message source message)
    ["machine { measure_ns: 550 }", "machine: missing unit";
     "machine { measure_ns: 550 total }", "machine: wrong dimension";
     "machine { classical_data_bandwidth: 64 checks/cycle }", "machine: unknown unit";
     "machine { qubits: 9 ns }", "machine: wrong dimension";
     "machine { ancilla_bandwidth: 64 }", "machine: missing unit";
     "machine { ancilla_bandwidth: 64 bits/us }", "machine: wrong dimension";
     "machine { measure_ns: 0.5 us }", "machine: expected a nonnegative";
     "machine { qubits: 9 total, qubits: 8 total }", "`machine`: field";
     "machine { typo: 9 total }", "machine: unknown field"];
  if Machine_decl.parse_block "machine { route_latency_ns: 1 us, gate2q_ns: 1500 us }"
     <> ["route_latency_ns", 1000; "gate2q_ns", 1500000] then failwith "exact unit conversion";
  refused "unit conversion overflow" (fun () -> Machine_decl.parse_block
    (Printf.sprintf "machine { measure_ns: %d us }" max_int));
  let factory_text = "spec factory:\n  resource { output_qubits: 9 total, " ^
    "workspace_qubits: 17 total, latency: 135000 ns, gates: 1 total, decoders: 1 total, " ^
    "classical_data_bandwidth: 8 bits/us, qubit_routing_bandwidth: 2 qubits/us }" in
  let factory = Option.get (Factory_decl.of_text factory_text) in
  if Factory_decl.workspace_qubits factory <> 17 then failwith "factory physical workspace was rescaled";
  let code = Code.rotated_surface 3 in
  let context = Rules2.ctx2_of ~m ~factory code in
  let destination : Qec_ast.band = {lo=Gexpr.Lit 0;hi=Gexpr.Lit 1} in
  ignore (Rules2.lower_stmt context (Qec_ast.Alloc (Qec_ast.ALogical,destination)));
  ignore (Rules2.lower_stmt context (Qec_ast.Magic
    (Qec_ast.MTState,Gexpr.Lit 1,Some destination)));
  if context.pa_next <> Gexpr.Lit 26 then
    failwith "17 physical workspace qubits plus 9 output qubits must reserve exactly 26";
  refused "duplicate factory" (fun () -> Factory_decl.of_text (factory_text ^ "\n" ^ factory_text));
  refused "incomplete factory" (fun () -> Factory_decl.of_text
    "spec factory:\n  resource { workspace_qubits: 17 total }");
  refused "unitless factory workspace" (fun () -> Factory_decl.of_text
    "spec factory:\n  resource { workspace_qubits: 17 }");
  print_endline "machine input: missing/partial/duplicate/unknown/conflicting inputs refused; explicit fields reach output"
