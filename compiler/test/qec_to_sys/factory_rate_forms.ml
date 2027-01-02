(* The factory rate of a listing (`Factory_rate`): the numbers a listing prints, which states count, and the rate of
   loops and overlapping pieces against hand-calculated ones.  The stored listings of GidneyEkera2021 and
   Jacinto2026 evaluate in two seconds (run by hand: their runtime figures come back as 340.2 h and 45.1 d). *)
open Formalrv_compile

let fails = ref 0

let check what ok =
  if not ok then (
    incr fails;
    Printf.printf "FAIL %s\n" what)

let machine_of ~factories =
  String.concat ""
    [
      "machine { qubits: 100000000 total, decoders: 640 total, factories: ";
      string_of_int factories;
      " total, classical_data_bandwidth: 10000000 bits/us, ";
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

let latency = 135000.

(* `leaf` requests one |CCZ> state at its start and spans 100 ns. *)
let units =
  [
    "table rvPow2 = [1, 2, 4, 8]";
    "gadget leaf[data: 1](a) spans 100 ns:";
    "  @0 ns  ancilla[a] request_magic  state=|CCZ>";
    "gadget tree[data: 1](d, x) spans 1000 ns:";
    "  for 0 <= p < 1 - (1 - d) every 0 ns:";
    "    @0 ns  call tree(d - 1, x + 7)";
    "  @(Σ j < 2 . rvPow2[j]) ns  call leaf(x)";
    "gadget quiet[data: 1](a) spans 5000 ns:";
    "  @0 ns  data[a] H";
  ]

let rate ?(factories = 8) ?(point = [ ("n", 4) ]) program =
  Factory_rate.evaluate
    ~machine:(Sysc_machine.of_text (machine_of ~factories))
    ~point
    (String.concat "\n" (units @ ("program[data: 1]:" :: List.map (( ^ ) "  ") program) @ [ "" ]))

let numbers () =
  let tables = Hashtbl.of_seq (List.to_seq [ ("rvPow2", [| 1; 2; 4; 8 |]) ]) in
  let at env text = Point_numbers.value tables env (Sys_text_input.expr text) in
  check "a sum over a table" (at [] "(Σ j < 2 . rvPow2[j])" = Some 3);
  check "tablemax reads the first entries" (at [] "tablemax(rvPow2, 3)" = Some 4);
  check "a read past the table has no value" (at [] "rvPow2[4]" = None);
  check "precedence as a listing prints it" (at [ ("a", 5) ] "2*a + 2^3%5 - 1" = Some 12);
  check "a name with no value has none" (at [] "b + 1" = None);
  check "a truncated difference" (at [ ("a", 2) ] "1 - (1 - a)" = Some 1);
  check "a product too large has no value" (at [ ("a", max_int / 2) ] "a * 3" = None);
  check "a long sum is read at sixteen trips" (at [] "(Σ j < 160 . j)" = Some (160 * 75))

(* a tree of rank 3 is 4 leaves, whose address moves with the recursion *)
let states () =
  let count program = (rate program).states in
  check "a recursion" (count [ "@0 ns  call tree(3, 0)" ] = 4.);
  check "a loop over a parameter" (count [ "for 0 <= t < n every 500 ns:"; "  @0 ns  call leaf(t)" ] = 4.);
  check "the heaviest arm of a case"
    (count [ "case n:"; "  0:"; "    @0 ns  call leaf(0)"; "  1:"; "    @0 ns  call tree(1, 0)" ] = 2.);
  check "a guard counts as taken" (count [ "when c[0:0]:"; "  @0 ns  call leaf(0)" ] = 1.);
  check "a unit without a request" (count [ "@0 ns  call quiet(0)" ] = 0.)

let near a b = Float.abs (a -. b) <= 1e-9 *. Float.max 1. (Float.abs b)

(* a trip of 100 ns that costs 1000 ns of factory time *)
let repeated_trips () =
  let trip = { Rate_measure.zero with states = 1.; factory_ns = 1000.; span = 100. } in
  let all ?(serial = false) ?(trip = trip) pitch = Rate_measure.repeated ~trips:4. ~pitch ~serial trip in
  check "a trip each 50 ns" ((all 50.).rate = 20. && (all 50.).span = 250. && (all 50.).states = 4.);
  check "trips one after another are no faster than a trip's span"
    ((all ~serial:true 50.).rate = 10. && (all ~serial:true 200.).rate = 5.);
  check "every trip at one time" ((all 0.).rate = 40.);
  check "trips that overlap add their own rates" ((all ~trip:{ trip with rate = 9. } 40.).rate = 27.)

let pieces_together () =
  let piece start span rate = (start, { Rate_measure.zero with rate; span; states = 1. }) in
  let most l = (Rate_measure.together l).rate in
  check "pieces that overlap add" (most [ piece 0. 100. 2.; piece 50. 100. 3.; piece 200. 10. 4. ] = 5.);
  check "a piece that starts where another ends" (most [ piece 0. 100. 2.; piece 100. 100. 3. ] = 5.);
  check "pieces apart do not" (most [ piece 0. 100. 2.; piece 101. 100. 3. ] = 3.);
  check "the last end" ((Rate_measure.together [ piece 0. 300. 0.; piece 50. 100. 0. ]).span = 300.)

let loop pitch = [ Printf.sprintf "for 0 <= t < 10 every %d ns:" pitch; "  @0 ns  call leaf(t)" ]

(* ten states of 135000 ns from eight factories *)
let rates () =
  let r = rate (loop 20000) in
  check "a state each 20000 ns: eight factories are enough"
    (r.verdict = "PASS" && r.peak_utilization = r.average_utilization && r.peak_where = "program: loop over t");
  check "it ends with its last trip" (r.runtime_ns = (9. *. 20000.) +. 100.);
  check "nothing is missed" (r.buffer_states = 0.);
  let fast = rate (loop 10000) in
  check "a state each 10000 ns is too many"
    (fast.verdict = "FAIL" && near fast.peak_utilization (10. *. latency /. (8. *. 90100.)));
  check "the buffer: what eight factories do not deliver meanwhile"
    (near fast.buffer_states (10. -. (8. *. 90100. /. latency)));
  let nested = rate ("for 0 <= r < 2 every 400000 ns:" :: List.map (( ^ ) "  ") (loop 33750 @ loop 33750)) in
  check "two loops at one time, inside a loop, add" (nested.peak_utilization = 1. && nested.states = 40.)

let refusals () =
  let r = rate ~point:[] [ "for 0 <= t < n every 500 ns:"; "  @0 ns  call leaf(t)" ] in
  check "a bound with no value: no verdict" (r.verdict = "INCONCLUSIVE" && r.unresolved = 1);
  let refused what program why =
    match rate program with
    | _ -> check (what ^ " is refused") false
    | exception Failure said -> check (what ^ ": " ^ said) (said = why)
  in
  refused "an argument too many" [ "@0 ns  call leaf(0, 1)" ]
    "a call of `leaf` with 2 arguments, where it has 1";
  refused "a loop without a pitch"
    [ "for 0 <= t < n:"; "  @0 ns  call leaf(t)" ]
    "line 11: a loop header names `every` or `step`: `for 0 <= t < n`"

let () =
  numbers ();
  states ();
  repeated_trips ();
  pieces_together ();
  rates ();
  refusals ();
  if !fails > 0 then exit 1;
  print_endline "ok   factory rate: numbers, states, rates and refusals"
