(* A compile pass is a function of its arguments: Sysc.compile_once starts every pass from the counters,
   tables and memos of a fresh process (each module's `reset`).  So

   - the pass `local-rounds` runs after a helper keeps its routes is the compile `keep-routes` names: the
     same listing and the same report (but for the reason the report gives for the routed helper);
   - a compile gives the same listing and report whatever was compiled before it in the process;
   - the counters that number invented names (a peeled loop's binder, a sum's binder, a listing check's
     binder) restart with a pass, where without the reset they go on from the pass before.

   The names only reach a listing in the paper-scale programs (Gidney2025's `rv_peel4..6` were numbered after
   the three of the discarded first pass), so the third part asks the counters directly. *)
open Formalrv_compile
open Sysc_ir

let check label ok =
  if not ok then (
    Printf.printf "FAIL pass state: %s\n" label;
    exit 1)

(* FormalRV/Examples/SharedPreparation/Surface_baseline: its first pass does not prove the one call of
   `surfaceRoundLogicalAncilla`, so that helper keeps its routes and the compile runs again *)
let qec =
  String.concat "\n"
    [
      "codes:";
      "  Surface [[9,1,3]]:";
      "    stab    X[1]X[2]";
      "    stab    X[0]X[1]X[3]X[4]";
      "    stab    X[4]X[5]X[7]X[8]";
      "    stab    X[6]X[7]";
      "    stab    Z[0]Z[3]";
      "    stab    Z[1]Z[2]Z[4]Z[5]";
      "    stab    Z[3]Z[4]Z[6]Z[7]";
      "    stab    Z[5]Z[8]";
      "    logX[0] X[0]X[3]X[6]";
      "    logZ[0] Z[0]Z[1]Z[2]";
      "";
      "program[LogicData: 0, c: 0, ancilla: 9] (Surface[0] LogicData, Surface[1] LogicalAncilla):";
      "  alloc LogicalAncilla[0,1)";
      "  prepare |0> -> LogicalAncilla[0,1)";
      "";
    ]

let machine =
  String.concat ""
    [
      "machine { qubits: 32 total, factories: 0 total, max_parallel_gates: 2 total, decoders: 1 total, ";
      "classical_data_bandwidth: 8 bits/us, qubit_routing_bandwidth: 5 qubits/us, ancilla_bandwidth: 2 \
       qubits/us, ";
      "gate1q_ns: 100 ns, gate2q_ns: 200 ns, measure_ns: 1000 ns, reset_ns: 1000 ns, route_latency_ns: 1000 \
       ns, ";
      "decoder_latency_ns: 2000 ns, magic_state_latency_ns: 5000 ns, pauli_frame_update_ns: 100 ns }\n";
    ]

let round =
  "  resource { qubits: 17 total, runtime: 100000 ns, gates: 2 total, factories: 0 total, decoders: 0 total, \
   classical_data_bandwidth: 8 bits/us, qubit_routing_bandwidth: 5 qubits/us, ancilla_bandwidth: 2 qubits/us \
   }\n"

let spec_text =
  String.concat ""
    [
      "spec surfaceRound:\n";
      round;
      "spec surfaceRoundLogicalAncilla:\n";
      round;
      "spec program:\n\
      \  resource { qubits_min: 9 total, qubits: 32 total, runtime_min: 21000 ns, runtime: 1000000 ns }\n";
    ]

let compile (opts : string list) : string * string list =
  let out =
    Sysc.compile ~maintain:false ~keep_ir:false ~opts ~machine:(Sysc_machine.of_text machine) ~spec_text
      (Qec_text_input.parse qec)
  in
  (Sys_render.render ?layout:out.Compile_output.layout out.Compile_output.file, out.Compile_output.report)

let routed_prefix = "L2 round blocks, routed: `surfaceRoundLogicalAncilla`"
let starts_with p s = String.length s >= String.length p && String.sub s 0 (String.length p) = p

(* the report but for the reason of a routed helper (the first pass's judgement, or `keep-routes`) *)
let but_reason (report : string list) =
  List.map (fun l -> if starts_with routed_prefix l then routed_prefix else l) report

let () =
  (* two passes, and the one pass `keep-routes` names *)
  let two, two_report = compile [ "local-rounds" ] in
  check "the example's first pass leaves `surfaceRoundLogicalAncilla` routed (the compile ran twice)"
    (List.exists (starts_with routed_prefix) two_report);
  let one, one_report = compile [ "local-rounds"; "keep-routes=surfaceRoundLogicalAncilla" ] in
  check "two passes give the listing of the one pass with `keep-routes`" (two = one);
  check "and its report, but for the routed helper's reason" (but_reason two_report = but_reason one_report);
  (* a name the round-block check makes for a loop is new where it is put *)
  let taken = ref 0 in
  let v x = Gexpr.Var x in
  check "a name nobody mentions is taken as it is"
    (Call_scopes.made_name taken "rv_l2bw7" [ v "n"; Gexpr.Add (v "rv_l2bw70", Gexpr.Lit 1) ] = "rv_l2bw7"
    && !taken = 0);
  check "a name already mentioned gives way to the next one that is new, and is counted"
    (Call_scopes.made_name taken "rv_l2bw7" [ Gexpr.Mul (v "rv_l2bw7", v "n") ] = "rv_l2bw7_2"
    && !taken = 1
    && Call_scopes.made_name taken "rv_l2bw7" [ v "rv_l2bw7"; v "rv_l2bw7_2" ] = "rv_l2bw7_3"
    && !taken = 2);
  check "a sum's own binder is not a mention"
    (Call_scopes.made_name taken "rv_l2bstep3" [ Gexpr.Sum ("rv_l2bstep3", v "n", v "rv_l2bstep3") ]
     = "rv_l2bstep3"
    && !taken = 2);
  (* whatever was compiled before *)
  let again, again_report = compile [ "local-rounds" ] in
  check "a second compile in the process gives the same listing" (again = two);
  check "and the same report" (again_report = two_report);
  let plain, plain_report = compile [] in
  let _ = compile [ "local-rounds"; "pack-calls"; "pack-loops"; "peel-first"; "trip-clocks" ] in
  let plain', plain_report' = compile [] in
  check "a compile under other options in between changes nothing"
    (plain' = plain && plain_report' = plain_report);
  (* the counters that number invented names restart with a pass *)
  let peeled () =
    (* a loop whose inner loop runs `[i >= 1]` trips: the first trip is peeled *)
    let inner =
      For ("w", Gexpr.Lit 0, Gexpr.Sub (Gexpr.Lit 1, Gexpr.Sub (Gexpr.Lit 1, Gexpr.Var "i")), Skip)
    in
    match Sysc_ir.items (Sysc_opt.peel_first (For ("i", Gexpr.Lit 0, Gexpr.Var "n", inner))) with
    | For (g, _, _, _) :: _ -> g
    | _ -> "not peeled"
  in
  Sysc.reset_pass_state ();
  check "the first peeled loop of a pass is `rv_peel1`" (peeled () = "rv_peel1");
  check "the next is `rv_peel2`" (peeled () = "rv_peel2");
  check "a sum's binder counts on"
    (Service_demand.fresh_sum "rv_trip" = "rv_trip1" && Service_demand.fresh_sum "rv_trip" = "rv_trip2");
  check "a listing check's binder counts on"
    (Record_discipline.fresh_binder () = "rv_l3_1" && Record_discipline.fresh_binder () = "rv_l3_2");
  Sysc.reset_pass_state ();
  check "a pass starts the peeled loops at `rv_peel1` again" (peeled () = "rv_peel1");
  check "and the sums' binders" (Service_demand.fresh_sum "rv_trip" = "rv_trip1");
  check "and the listing checks' binders" (Record_discipline.fresh_binder () = "rv_l3_1");
  print_endline
    "pass state: two local-rounds passes equal the keep-routes pass (listing and report); a compile does not \
     depend on the compiles before it; the name counters restart with a pass"
