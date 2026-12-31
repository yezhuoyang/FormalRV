(* `guard-cuts` (feature closure, C-react): a guard on one record band is a barrier of its unit, so nothing overlaps
   it and the VM's `--reactive-uniform` can credit it.  Run with GC_OUT=DIR to write the listings for the VM. *)
open Formalrv_compile

let machine_text =
  String.concat ""
    [
      "machine { qubits: 100000000 total, decoders: 640 total, factories: 8 total, classical_data_bandwidth: \
       10000000 bits/us, ";
      "qubit_routing_bandwidth: 1000000 qubits/us, ancilla_bandwidth: 1000000 qubits/us, max_parallel_gates: \
       1000000 total, ";
      "gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: 250 ns, route_latency_ns: 100 ns, ";
      "decoder_latency_ns: 1000 ns, magic_state_latency_ns: 135000 ns, pauli_frame_update_ns: 25 ns }\n";
      "spec factory:\n\
      \  resource { output_qubits: 9 total, workspace_qubits: 1000 total, latency: 135000 ns, gates: 10 \
       total, decoders: 1 total, classical_data_bandwidth: 10 bits/us, qubit_routing_bandwidth: 9 qubits/us }\n";
      "spec factory_ccz:\n\
      \  resource { output_qubits: 27 total, workspace_qubits: 1000 total, latency: 135000 ns, gates: 10 \
       total, decoders: 1 total, classical_data_bandwidth: 10 bits/us, qubit_routing_bandwidth: 27 qubits/us \
       }\n";
    ]

let base =
  [ "derive-contracts"; "pack-calls"; "pipeline-loops"; "pack-loops"; "parallel-decode"; "late-items" ]

let opts = ref base
let fails = ref 0

let check what ok =
  if ok then Printf.printf "ok   %s\n" what
  else (
    incr fails;
    Printf.printf "FAIL %s\n" what)

let program body =
  String.concat "\n"
    ([ "gadget cell():" ] @ List.map (( ^ ) "  ") body @ [ "program[q: 5, c: 100]:"; "  cell()"; "" ])

let code = Code.resolve ~declared:[] "surface" 3

let lowered source =
  (Qec_lowering.compile_with Qec_lowering.Chain code (Qppm_parse.parse_file source)).Rules1.file

let runtime file =
  Parameter_point.point := Some [];
  let machine = Sysc_machine.of_text machine_text in
  let strip text =
    String.concat "\n"
      (List.filter
         (fun l -> not (String.starts_with ~prefix:"resource {" (String.trim l)))
         (String.split_on_char '\n' text))
  in
  let out =
    Sysc.compile ~maintain:false ~keep_ir:false ~opts:!opts
      ~machine_inputs:(Machine_text.machine_inputs machine_text)
      ~machine ~spec_text:""
      (Qec_text_input.parse (strip (Qec_print.render file)))
  in
  let text = Sys_render.render ?layout:out.Compile_output.layout out.Compile_output.file in
  let rec find = function
    | "spec program:" :: r :: _ -> r
    | _ :: rest -> find rest
    | [] -> failwith "no program contract"
  in
  let line = find (String.split_on_char '\n' text) in
  let key = "runtime: " in
  let rec at i = if String.sub line i (String.length key) = key then i + String.length key else at (i + 1) in
  let i = at 0 in
  let j = String.index_from line i ' ' in
  (int_of_string (String.sub line i (j - i)), text)

let write path text =
  let oc = open_out_bin path in
  output_string oc text;
  close_out oc

let () =
  (* a fix-up on one outcome, and a surgery that does not depend on it *)
  let f =
    lowered
      (program
         [
           "measure Z data[0] Z data[1] -> c[0]";
           "when c[0]:";
           "  measure X data[1] X data[2] -> c[1]";
           "measure Z data[3] Z data[4] -> c[2]";
         ])
  in
  opts := base;
  let t_off, l_off = runtime f in
  opts := base @ [ "guard-cuts" ];
  let t_on, l_on = runtime f in
  Printf.printf "a fix-up and an independent surgery: packed %d ns, the fix-up a cut %d ns\n" t_off t_on;
  check "guard-cuts changes the listing" (l_on <> l_off);
  check "guard-cuts can only lengthen the worst case" (t_on >= t_off);
  (match Sys.getenv_opt "GC_OUT" with
  | Some d ->
      write (d ^ "/off.sysprog") l_off;
      write (d ^ "/on.sysprog") l_on;
      write (d ^ "/m.machine") machine_text
  | None -> ());
  if !fails > 0 then exit 1;
  print_endline "guard cuts: a guarded fix-up laid as a cut of its unit"
