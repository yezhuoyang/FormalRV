(* `boundary-contacts` (feature closure, C-share): in a `mergebatch`, two commuting products on one patch that
   contact it on different boundaries start together; contacts are ordered by the physical qubits they touch,
   not by block.  Run with BC_OUT=DIR to write the listings for the resource VM. *)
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

let opts =
  [ "derive-contracts"; "pack-calls"; "pipeline-loops"; "pack-loops"; "parallel-decode"; "late-items" ]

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

let batches source =
  let f = lowered source in
  let f', n = Merge_batches.apply ~code f in
  (f, f', n)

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
    Sysc.compile ~maintain:false ~keep_ir:false ~opts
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

let with_contacts on f =
  let c = Optional_passes.boundary_contacts.cell in
  let was = !c in
  c := on;
  Fun.protect ~finally:(fun () -> c := was) f

let () =
  (* Z_0 Z_1 and X_0 X_1 commute (they anticommute on both blocks); Z_0 Z_1 and X_0 X_2 do not *)
  let two = program [ "measure Z data[0] Z data[1] -> c[0]"; "measure X data[0] X data[1] -> c[1]" ] in
  let _, _, n_off = batches two in
  check "without boundary-contacts, different kinds on a shared block stay in series" (n_off = 0);
  let f, f', n = with_contacts true (fun () -> batches two) in
  check "with boundary-contacts, the commuting pair is one batch" (n = 1);
  let _, _, n_odd =
    with_contacts true (fun () ->
        batches (program [ "measure Z data[0] Z data[1] -> c[0]"; "measure X data[0] X data[2] -> c[1]" ]))
  in
  check "an anticommuting pair stays in series with boundary-contacts too" (n_odd = 0);
  let _, _, n_three =
    with_contacts true (fun () ->
        batches
          (program
             [
               "measure Z data[0] Z data[1] -> c[0]";
               "measure X data[0] X data[1] -> c[1]";
               "measure Z data[2] Z data[3] -> c[2]";
             ]))
  in
  check "a third product on other blocks joins as before" (n_three = 1);
  let t_off, l_off = runtime f and t_on, l_on = runtime f' in
  Printf.printf "Z0 Z1 then X0 X1: in series %d ns, one batch with boundary contacts %d ns\n" t_off t_on;
  check "the batch takes under 2/3 of the series'" (t_on * 3 < t_off * 2);
  (match Sys.getenv_opt "BC_OUT" with
  | Some d ->
      write (d ^ "/off.sysprog") l_off;
      write (d ^ "/on.sysprog") l_on;
      write (d ^ "/m.machine") machine_text
  | None -> ());
  if !fails > 0 then exit 1;
  print_endline "boundary contacts: commuting products of different kinds on one patch in one batch"
