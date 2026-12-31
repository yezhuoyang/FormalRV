(* `factory-supply` (Sysc_machine.slot_ns; docs/design/VM_FRAME_TABLE_AND_FACTORY_SUPPLY.md, rule 2): a contract that declares
   `output_period` and `delivery` hands a request a finished state.  A chain of dependent CCZ states no longer waits a factory
   latency per state; one factory slot is held over each period, the factories' load is carried for the whole run with each
   factory's finished state, and the runtime gains one latency of warm-up.  Run with FS_OUT=DIR to write the listings for the
   resource VM. *)
open Formalrv_compile

let machine_base factories =
  Printf.sprintf
    "machine { qubits: 100000000 total, decoders: 640 total, factories: %d total, classical_data_bandwidth: \
     10000000 bits/us, qubit_routing_bandwidth: 1000000 qubits/us, ancilla_bandwidth: 1000000 qubits/us, \
     max_parallel_gates: 1000000 total, gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: \
     250 ns, route_latency_ns: 100 ns, decoder_latency_ns: 20000 ns, magic_state_latency_ns: 135000 ns, \
     pauli_frame_update_ns: 25 ns }\n"
    factories

let contract extra =
  "spec factory_ccz:\n\
  \  resource { output_qubits: 27 total, workspace_qubits: 100 total, latency: 135000 ns, gates: 10 total, \
   decoders: 1 total, classical_data_bandwidth: 5 bits/us, qubit_routing_bandwidth: 5 qubits/us" ^ extra
  ^ " }\n"

let plain = machine_base 8 ^ contract ""

let supply ?(factories = 8) period =
  machine_base factories ^ contract (Printf.sprintf ", output_period: %d ns, delivery: 1000 ns" period)

let base =
  [
    "derive-contracts";
    "pack-calls";
    "pipeline-loops";
    "pack-loops";
    "parallel-decode";
    "late-items";
    "trip-clocks";
    "factory-holds";
  ]

let fails = ref 0

let check what ok =
  if ok then Printf.printf "ok   %s\n" what
  else (
    incr fails;
    Printf.printf "FAIL %s\n" what)

let code = Code.resolve ~declared:[] "surface" 3

let source =
  String.concat "\n"
    [
      "gadget cell(i):";
      "  prepare |CCZ> -> anc[0]";
      "  measure Z q[0] Z anc[0] -> m[0]";
      "gadget walk(n):";
      "  for 0 <= i < n:";
      "    cell(i)";
      "program[q: 8, c: 2000]:";
      "  walk(200)";
      "";
    ]

let qec = lazy (Qec_lowering.compile_with Qec_lowering.Chain code (Qppm_parse.parse_file source)).Rules1.file

let listing ?(opts = base) text =
  Parameter_point.point := Some [];
  let machine = Sysc_machine.of_text text in
  let strip s =
    String.concat "\n"
      (List.filter
         (fun l -> not (String.starts_with ~prefix:"resource {" (String.trim l)))
         (String.split_on_char '\n' s))
  in
  let out =
    Sysc.compile ~maintain:false ~keep_ir:false ~opts ~machine_inputs:(Machine_text.machine_inputs text)
      ~machine ~spec_text:""
      (Qec_text_input.parse (strip (Qec_print.render (Lazy.force qec))))
  in
  Sys_render.render ?layout:out.Compile_output.layout out.Compile_output.file

let contract_of text =
  let rec find = function
    | "spec program:" :: r :: _ -> r
    | _ :: rest -> find rest
    | [] -> failwith "no program contract"
  in
  find (String.split_on_char '\n' text)

let field text key =
  let line = contract_of text and key = key ^ ": " in
  let rec at i = if String.sub line i (String.length key) = key then i + String.length key else at (i + 1) in
  let i = at 0 in
  int_of_string (String.sub line i (String.index_from line i ' ' - i))

let holds s sub =
  let n = String.length sub in
  let rec go i = i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in
  go 0

let refused f = match f () with exception Sysc_ir.Refused _ -> true | _ -> false

let write path text =
  let oc = open_out_bin path in
  output_string oc text;
  close_out oc

let () =
  let off = listing plain and on = listing ~opts:("factory-supply" :: base) (supply 135000) in
  Printf.printf "200 cells: requested at their start %d ns, from the supply %d ns (qubits %d, %d)\n"
    (field off "runtime") (field on "runtime") (field off "qubits") (field on "qubits");
  (* a shorter pitch, against two periods more at the ends: the warm-up, and the last window *)
  check "a long chain gains, less than a latency per state" (field on "runtime" < field off "runtime");
  check "the warm-up is in the runtime" (field on "runtime" >= 135000);
  check "each of the eight factories carries its 100 qubits and its finished state of 27"
    (field on "qubits" >= 8 * 127);
  check "a request names no workspace" (not (holds on "with ancilla"));
  check "the listing prints the supply" (holds on "output_period: 135000 ns" && holds on "delivery: 1000 ns");
  let slow = listing ~opts:("factory-supply" :: base) (supply ~factories:1 135000) in
  check "one factory slows the chain" (field slow "runtime" > field on "runtime");
  check "a period below the latency is refused"
    (refused (fun () -> listing ~opts:("factory-supply" :: base) (supply 45000)));
  check "a contract with a supply needs the option" (refused (fun () -> listing (supply 135000)));
  check "the option does not go with late-requests"
    (refused (fun () -> listing ~opts:("late-requests" :: "factory-supply" :: base) (supply 135000)));
  check "the option changes nothing for a contract without a supply"
    (listing plain = listing ~opts:("factory-supply" :: base) plain);
  (* The VM ends a supply request's frame at its slot window, so a loop whose window outlasts its period holds every trip
     the window covers at once (Zhou2025's `relocMajChain__s6` at a small point: the VM reserved 70,665 qubits against a
     derived 24,774, GADGET_BUDGET).  The qubit derivation reads the request's extent to the window's end. *)
  let request = Sys_ast.mk (Sys_ast.RequestMagic 1) in
  Sysc_machine.factory_supply := true;
  check "the qubit derivation reads a supply request to its window's end"
    (Gadget_qubits.op_hold (Sysc_machine.of_text (supply 135000)) request = Some (Gexpr.Lit 135000));
  Sysc_machine.factory_supply := false;
  check "without a supply, to its hold"
    (Gadget_qubits.op_hold (Sysc_machine.of_text plain) request
    = Some (Gexpr.Lit (Sysc_machine.magic_hold (Sysc_machine.of_text plain) 1)));
  (match Sys.getenv_opt "FS_OUT" with
  | Some d ->
      write (d ^ "/off.sysprog") off;
      write (d ^ "/on.sysprog") on;
      write (d ^ "/slow.sysprog") slow
  | None -> ());
  if !fails > 0 then exit 1;
  print_endline "factory supply: slots, the carried load and the warm-up"
