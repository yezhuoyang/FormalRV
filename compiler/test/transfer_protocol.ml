open Formalrv_compile
open Gexpr
open Qppm_ast

let check name condition = if not condition then failwith("transfer: " ^ name)
let move source destination record_base =
  Ppm_transfer.move_and_reset ~qubits:3 ~source ~destination ~record_base
let machine_text = "machine { qubits: 2000 total, factories: 1 total, max_parallel_gates: 8 total, decoders: 4 total, classical_data_bandwidth: 10000 bits/us, qubit_routing_bandwidth: 10000 qubits/us, ancilla_bandwidth: 10000 qubits/us, gate1q_ns: 100 ns, gate2q_ns: 200 ns, measure_ns: 500 ns, reset_ns: 500 ns, route_latency_ns: 500 ns, decoder_latency_ns: 1000 ns, magic_state_latency_ns: 100000 ns, pauli_frame_update_ns: 100 ns }\n"
let layout_text = "Memory steane d=3 wires=[0,2)\nProcessor surface d=5 wires=[2,3)\n"
let render_source ~aux ~codes ~qubits ~bits body =
  "code " ^ aux.Code.name ^ " d=" ^ string_of_int aux.d ^ "\ncodes:\n" ^
  String.concat "\n" (List.concat_map Qec_print.code_lines codes) ^
  Printf.sprintf "\nprogram[q: %d, c: %d]:\n" qubits bits ^
  String.concat "\n" (Ppmc.render_body 2 body) ^ "\n"

let spec_for ~qubits ~runtime names =
  Printf.sprintf "spec program:\n  resource { qubits_min: 0 total, qubits: %d total, runtime_min: 0 ns, runtime: %d ns }\n" qubits runtime ^
  String.concat "\n" (List.map(fun name->Printf.sprintf
    "spec %s:\n  resource { qubits: %d total, runtime: %d ns, gates: 8 total, factories: 1 total, decoders: 4 total, classical_data_bandwidth: 10000 bits/us, qubit_routing_bandwidth: 10000 qubits/us, ancilla_bandwidth: 10000 qubits/us }\n"
    name qubits runtime) names)

(* The .qec stage is printed as prepare_qec prints it; R2 and the .sysprog printer run under
   the canonical spelling, as qec_sys enables it. *)
let canon f = Canon_emit.enable (); Fun.protect ~finally:Canon_emit.disable f

let compile_case ?output name source_text layout_text =
  let source=Qppm_parse.parse_file source_text in
  let layout=Code_layout.parse ~declared:source.codes_decl layout_text in
  let selected,distance=Option.get source.code_decl in
  let aux=Code.resolve ~declared:source.codes_decl selected distance in
  let lowered=Rules1.compile ~layout aux source in
  check "no operation or preparation dropped"
    (lowered.refusals=[] && lowered.unresolved=[] && Qec_ast.drops_lost lowered.drops=0);
  let qec_text=Qec_print.render lowered.file in
  let qec=Qec_text_input.parse qec_text in
  let family_codes=Code_layout.codes layout in
  let names=List.map(fun c->"surfaceRound__" ^ c.Code.name) family_codes @
    ["surfaceRoundLogicalAncilla__" ^ aux.name] @ List.map(fun g->g.gname) source.gadgets in
  let spec=spec_for ~qubits:2000 ~runtime:1000000000 names in
  let fields=Machine_decl.required_of_text machine_text in
  let sys=canon(fun()->Rules2.compile ~m:(Rules2.machine_of_kvs fields) ~mkvs:fields
    ~contracts:(System_contracts.of_text spec) aux qec) in
  check "both data families retain physical storage"
    (sys.Sys_ast.ftotals.t_data=Qec_families.physical_width(Qec_families.admit qec));
  Option.iter(fun directory->List.iter(fun(extension,text)->Artifact_io.write_file
    (Filename.concat directory (name ^ extension)) text)
    [".qppm",source_text;".layout",layout_text;".qec",qec_text;
     ".machine",machine_text;".sysspec",spec;".sysprog",canon(fun()->Sys_ast.render sys)]) output

let () =
  let authored_path,output=match Array.to_list Sys.argv with
    | [_;path]->path,None | [_;path;output]->path,Some output
    | _->failwith "usage: transfer_protocol example.qppm [OUTPUT_DIRECTORY]" in
  let authored_text=Artifact_io.read_file authored_path in
  let authored=Qppm_parse.parse_file authored_text in
  List.iter(fun(name,source,destination)->
    let gadget=Option.get(Qppm_ast.find_gadget authored name) in
    check "authored transfer agrees with the reusable PPM composition"
      (Ppmc.render_body 0 gadget.gbody=Ppmc.render_body 0 (move source destination 0)))
    ["memoryToProcessor",0,2;"processorToMemory",2,0];
  let source body = render_source ~aux:Code.steane
    ~codes:[Code.steane;Code.rotated_surface 5] ~qubits:3 ~bits:6 body in
  compile_case ?output "transfer_forward" (source(move 0 2 0)) layout_text;
  compile_case ?output "transfer_reverse" (source(move 2 0 0)) layout_text;
  compile_case ?output "transfer_roundtrip" authored_text layout_text;
  let repeated={authored with prog_body=Some(ForRange("i",Lit 0,Lit 2,
    Option.get authored.prog_body))} in
  let program_line="program[q: 3, c: 3]:" in
  let rec program_start i =
    if i + String.length program_line > String.length authored_text then
      failwith "missing authored program header"
    else if String.sub authored_text i (String.length program_line)=program_line then i
    else program_start(i+1) in
  let pos=program_start 0 in
  let repeated_text=String.sub authored_text 0 pos ^ program_line ^ "\n" ^
    String.concat "\n" (Ppmc.render_body 2 (Option.get repeated.prog_body)) ^ "\n" in
  compile_case ?output "transfer_repeated" repeated_text layout_text;
  let packed=render_source ~aux:Code.steane
    ~codes:[Code.steane;Code.two_logical;Code.five_qubit] ~qubits:3 ~bits:3 (move 1 2 0) in
  compile_case ?output "transfer_packed" packed
    "Memory lp2 d=2 wires=[0,2)\nProcessor fivequbit d=3 wires=[2,3)\n";
  List.iter(fun(source,destination,record_base)->
    let rejected=try ignore(move source destination record_base);false
      with Ppm_transfer.Invalid _ | Gexpr.Refused _ ->true in
    check "invalid transfer interface refused" rejected)
    [0,0,0;-1,2,0;0,3,0;0,2,-1;0,2,max_int];
  print_endline "PPM transfer: forward/reverse, retained process/return, repeated calls, packed spectator case and 5 interface refusals passed; existing QEC primitives only";
  let split source destination record_base =
    Ppm_transfer.split_z ~qubits:3 ~source ~destination ~record_base in
  let erase source destination record_base =
    Ppm_transfer.erase_z_branch ~qubits:3 ~source ~destination ~record_base in
  let streaming_text=Artifact_io.read_file(Filename.concat(Filename.dirname authored_path) "streaming.qppm") in
  let streaming=Qppm_parse.parse_file streaming_text in
  List.iter(fun(name,body)->
    let gadget=Option.get(Qppm_ast.find_gadget streaming name) in
    check "authored streaming agrees with the reusable PPM composition"
      (Ppmc.render_body 0 gadget.gbody=Ppmc.render_body 0 body))
    ["makeCorrelatedBranch",split 0 2 0;"eraseCorrelatedBranch",erase 0 2 0];
  compile_case ?output "streaming_split" (source(split 0 2 0)) layout_text;
  compile_case ?output "streaming_reverse" (source(split 2 0 0)) layout_text;
  compile_case ?output "streaming_phase" streaming_text layout_text;
  let inline=seq_all[split 0 2 0;FrameP[{reg=Q;kind=Z;qubit=Lit 2; sel = None }];erase 0 2 2] in
  compile_case ?output "streaming_inline" (source inline) layout_text;
  let packed=render_source ~aux:Code.steane
    ~codes:[Code.steane;Code.two_logical;Code.five_qubit] ~qubits:3 ~bits:3 (split 1 2 0) in
  compile_case ?output "streaming_packed" packed
    "Memory lp2 d=2 wires=[0,2)\nProcessor fivequbit d=3 wires=[2,3)\n";
  List.iter(fun operation->
    List.iter(fun(source,destination,record_base)->
      let rejected=try ignore(operation source destination record_base);false
        with Ppm_transfer.Invalid _ | Gexpr.Refused _ ->true in
      check "invalid streaming interface refused" rejected)
      [0,0,0;-1,2,0;0,3,0;0,2,-1;0,2,max_int]) [split;erase];
  print_endline "PPM streaming: split/reverse, retained and inline phase/erase, packed spectator case and 10 interface refusals passed; existing QEC primitives only"
