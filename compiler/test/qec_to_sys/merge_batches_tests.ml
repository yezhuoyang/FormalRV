(* `merge-batches` (Merge_batches, Expand_merge.expand_batch, Sysc_seam_rounds.fuse_batch): commuting products in one
   set of rounds.  Run with MB_OUT=DIR to write the listings for the resource VM. *)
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

(* two products share data[2]: run in series they wait for each other *)
let shared =
  program
    [
      "prepare |CCZ> -> ancilla[0]";
      "measure Z data[0] Z data[2] Z ancilla[0] -> c[0]";
      "measure Z data[1] Z data[2] Z ancilla[1] -> c[1]";
      "measure X data[3] Z ancilla[2] -> c[2]";
    ]

let rec merges = function
  | Qec_ast.Seq (a, b) -> merges a @ merges b
  | Qec_ast.ForRange (_, _, _, b) | Qec_ast.Guard (_, b) -> merges b
  | Qec_ast.Stmt ((Qec_ast.MergeOp _ | Qec_ast.MergeBatch _) as s) -> [ s ]
  | _ -> []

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

let () =
  let f, f', n = batches shared in
  check "the three surgeries are one run" (n = 1);
  (match merges (List.hd f'.Qec_ast.gadgets).Qec_ast.gbody with
  | [ Qec_ast.MergeBatch (ts, Some m) ] ->
      check "three products" (List.length ts = 3);
      let width (b : Qec_ast.band) = Gexpr.fold (Gexpr.Sub (b.Qec_ast.hi, b.Qec_ast.lo)) in
      check "a helper per product" (width m.Qec_ast.manc = Gexpr.Lit 3);
      (* the outcomes stay where a later selector reads them *)
      let first =
        match merges (List.hd f.Qec_ast.gadgets).Qec_ast.gbody with
        | Qec_ast.MergeOp (_, Some o) :: _ -> o.Qec_ast.mout
        | _ -> failwith "no merge"
      in
      check "the first product's outcome band is the batch's first slice"
        (first.Qec_ast.lo = m.Qec_ast.mout.Qec_ast.lo)
  | _ -> check "one mergebatch" false);
  let again = Qec_text_input.parse (Qec_print.render f') in
  check "the batch round-trips through the printer" (Qec_print.render again = Qec_print.render f');
  (* what must stay apart *)
  let left source =
    let _, _, n = batches source in
    n = 0
  in
  check "anticommuting products stay in series: Z_0 Z_1 and X_0 X_2"
    (left (program [ "measure Z data[0] Z data[1] -> c[0]"; "measure X data[0] X data[2] -> c[1]" ]));
  check "a statement between two surgeries ends the run"
    (left
       (program
          [ "measure Z data[0] Z data[1] -> c[0]"; "frame X data[3]"; "measure Z data[2] Z data[3] -> c[1]" ]));
  check "one surgery alone is left as it is" (left (program [ "measure Z data[0] Z data[1] -> c[0]" ]));
  check "products that share no block are left to the scheduler"
    (left (program [ "measure Z data[0] Z data[1] -> c[0]"; "measure X data[2] X data[3] -> c[1]" ]));
  let _, _, n =
    batches
      (program
         [
           "measure Z data[0] Z data[1] -> c[0]";
           "measure Z data[1] Z data[2] -> c[1]";
           "measure X data[3] X data[4] -> c[2]";
         ])
  in
  check "a run with one shared block takes its other products too" (n = 1);
  (* off: nothing in the file changes *)
  check "without a run the file is the same value"
    (let g = lowered (program [ "measure Z data[0] Z data[1] -> c[0]" ]) in
     fst (Merge_batches.apply ~code g) == g);
  (* the listing: one loop of rounds; a parent extracted once *)
  let t_off, l_off = runtime f and t_on, l_on = runtime f' in
  Printf.printf "three products sharing a block: in series %d ns, one batch %d ns\n" t_off t_on;
  (* the factory's 135 us is on both paths *)
  check "the batch's surgery takes under 2/3 of the series'" ((t_on - 135000) * 3 < (t_off - 135000) * 2);
  (match Sys.getenv_opt "MB_OUT" with
  | Some d ->
      write (d ^ "/off.sysprog") l_off;
      write (d ^ "/on.sysprog") l_on;
      write (d ^ "/m.machine") machine_text
  | None -> ());
  if !fails > 0 then exit 1;
  print_endline "merge batches: commuting products in one set of rounds"
