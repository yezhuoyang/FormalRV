(* `prompt-releases` (with `late-items`): the late placement leaves a release where the list scheduler
   put it, after the last use of its ancillas.

   `late-items` moves every item that holds no ancillas of its own as late as the items after it
   allow, releases included.  A release moved later frees nothing sooner; it keeps its ancillas
   live, and counted in the unit's peak, for longer.  The program: one |T> state from a factory with
   a 4-qubit workspace (500 ns), then 2,000 ns of gates on another qubit.  With `late-items` the
   workspace is released when the unit ends, at 3,000 ns; the factory was done at 1,500 ns.
   (Gidney2025's adder cell: 24,336 qubits held 490 us for a state delivered after 150 us.) *)
open Formalrv_compile
open Sys_ast
open Sys_render

let check label ok =
  if not ok then (
    Printf.printf "FAIL prompt releases: %s\n" label;
    exit 1)

let qec =
  String.concat "\n"
    [
      "params  n";
      "witness n=2";
      "";
      "codes:";
      "  Surface [[1,1,1]]:";
      "    logX[0] X[0]";
      "    logZ[0] Z[0]";
      "";
      "program[LogicData: 1, c: 0, ancilla: 1] (Surface[1] LogicData, Surface[1] LogicalAncilla):";
      "  alloc LogicalAncilla[0,1)";
      "  1 magic |T> -> LogicalAncilla[0,1)";
      "  alloc ancilla[0,1)";
      "  for 0 <= j < 20:";
      "    prepare |+> -> ancilla[0,1)";
      "";
    ]

let machine =
  String.concat ""
    [
      "machine { qubits: 64 total, factories: 1 total, max_parallel_gates: 16 total, decoders: 2 total, ";
      "classical_data_bandwidth: 64 bits/us, qubit_routing_bandwidth: 5 qubits/us, ancilla_bandwidth: 32 \
       qubits/us, ";
      "gate1q_ns: 100 ns, gate2q_ns: 200 ns, measure_ns: 1000 ns, reset_ns: 1000 ns, route_latency_ns: 1000 \
       ns, ";
      "decoder_latency_ns: 2000 ns, magic_state_latency_ns: 500 ns, pauli_frame_update_ns: 100 ns }\n\n";
      "spec factory:\n";
      "  resource { output_qubits: 1 total, workspace_qubits: 4 total, latency: 500 ns, gates: 4 total, \
       decoders: 1 total, ";
      "classical_data_bandwidth: 8 bits/us, qubit_routing_bandwidth: 1 qubits/us }\n";
    ]

let spec_text =
  "spec program:\n\
  \  resource { qubits_min: 1 total, qubits: 64 total, runtime_min: 1 ns, runtime: 100000000 ns }\n"

let compile (opts : string list) : sys_file =
  (Sysc.compile ~maintain:false ~keep_ir:false ~opts ~machine:(Sysc_machine.of_text machine) ~spec_text
     (Qec_text_input.parse qec))
    .Compile_output.file

let lit (e : Gexpr.idx) : int =
  match Gexpr.fold e with
  | Gexpr.Lit n -> n
  | _ ->
      Printf.printf "FAIL prompt releases: a number is not a literal\n";
      exit 1

let rec ops : prog -> op list = function
  | Skip | Call _ -> []
  | Op o -> [ o ]
  | Seq (a, b) -> ops a @ ops b
  | ForRange (_, _, _, _, b) | Guard (_, b) | GuardNot (_, b) -> ops b
  | Case (_, arms) -> List.concat_map (fun (_, b) -> ops b) arms

(* (count, time) of every release, and the listing's other operations as (kind, time) *)
let releases (f : sys_file) : (int * int) list =
  List.filter_map
    (fun (o : op) -> match o.kind with ReleaseAncilla n -> Some (lit n, lit o.at) | _ -> None)
    (ops f.body)

let others (f : sys_file) : (opkind * int) list =
  List.filter_map
    (fun (o : op) -> match o.kind with ReleaseAncilla _ -> None | k -> Some (k, lit o.at))
    (ops f.body)

(* qubit-time of the factory's workspace: its 4 qubits from the request to their release *)
let workspace_ns (f : sys_file) : int =
  let at =
    List.find_map
      (fun (o : op) -> match o.kind with RequestMagic _ -> Some (lit o.at) | _ -> None)
      (ops f.body)
  in
  match (at, List.assoc_opt 4 (releases f)) with
  | Some t0, Some t1 -> 4 * (t1 - t0)
  | _ ->
      Printf.printf
        "FAIL prompt releases: the listing has no magic request with a 4-qubit workspace release\n";
      exit 1

(* The outcome-0 branch (`when ¬c[..]:`): a factory request inside it has its request and
   releases inside the negated guard, as inside a guard.  The system-call pass walked `Guard` bodies only,
   and C4 refused the use of the delivered state (Beverland2022's PSSPC rotation). *)
let negated =
  String.concat "\n"
    [
      "params  n";
      "witness n=2";
      "";
      "codes:";
      "  Surface [[1,1,1]]:";
      "    logX[0] X[0]";
      "    logZ[0] Z[0]";
      "";
      "program[LogicData: 1, c: 1, ancilla: 0] (Surface[1] LogicData, Surface[1] LogicalAncilla):";
      "  measure Z[LogicData[0][0]] -> c[0,1)";
      "  decode rounds=1 c[0,1)";
      "  when \xc2\xacc[0,1):";
      "    alloc LogicalAncilla[0,1)";
      "    1 magic |T> -> LogicalAncilla[0,1)";
      "";
    ]

(* every operation's kind, and whether a negated guard encloses it *)
let rec under_negated (inside : bool) : prog -> (opkind * bool) list = function
  | Skip | Call _ -> []
  | Op o -> [ (o.kind, inside) ]
  | Seq (a, b) -> under_negated inside a @ under_negated inside b
  | ForRange (_, _, _, _, b) | Guard (_, b) -> under_negated inside b
  | GuardNot (_, b) -> under_negated true b
  | Case (_, arms) -> List.concat_map (fun (_, b) -> under_negated inside b) arms

let () =
  let plain = compile [ "pack-loops" ] in
  let late = compile [ "pack-loops"; "late-items" ] in
  let prompt = compile [ "pack-loops"; "late-items"; "prompt-releases" ] in
  check "without `late-items` the workspace is released when the factory is done (1,500 ns)"
    (List.assoc_opt 4 (releases plain) = Some 1500);
  check "`late-items` holds it to the unit's end (3,000 ns): the behaviour the option is for"
    (List.assoc_opt 4 (releases late) = Some 3000);
  check "with `prompt-releases` it is released when the factory is done"
    (List.assoc_opt 4 (releases prompt) = Some 1500);
  check "and every release is where it is without `late-items`" (releases prompt = releases plain);
  check "the option moves releases only: every other operation is where `late-items` put it"
    (others prompt = others late);
  check "the workspace's qubit-time: 2,000 qubit-ns with the option, 8,000 without"
    (workspace_ns prompt = 2000 && workspace_ns late = 8000);
  (* alone the option changes nothing: only `late-items` moves releases *)
  check "without `late-items` the option changes nothing"
    (render (compile [ "pack-loops"; "prompt-releases" ]) = render plain);
  let kinds =
    under_negated false
      (Sysc.compile ~maintain:false ~keep_ir:false ~opts:[] ~machine:(Sysc_machine.of_text machine) ~spec_text
         (Qec_text_input.parse negated))
        .Compile_output.file
        .body
  in
  check "a magic request in a negated guard compiles, and every request is inside the guard"
    (List.exists (fun (k, _) -> match k with RequestMagic _ -> true | _ -> false) kinds
    && List.for_all (fun (k, inside) -> match k with RequestMagic _ -> inside | _ -> true) kinds);
  check "and its workspace is released inside the guard"
    (List.exists (fun (k, inside) -> inside && match k with ReleaseAncilla _ -> true | _ -> false) kinds);
  print_endline
    "prompt releases: with `late-items` a factory's workspace was held to the unit's end; with the option it \
     is released when the factory is done, and nothing else moves"
