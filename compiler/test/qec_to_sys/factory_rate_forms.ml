(* `Factory_rate` on the forms a compiled listing prints: the listing's own tables and `tablemax`, a bounded sum, a
   loop with no pitch and a `step` loop, and a recursion measured once per rank whose address moves.  The stored
   listings of GidneyEkera2021 and Jacinto2026 evaluate in about a second with these (run by hand: their runtime
   figures come back as 341.7 h and 37.2 d). *)
open Formalrv_compile

let fails = ref 0

let check what ok =
  if not ok then (
    incr fails;
    Printf.printf "FAIL %s\n" what)
  else Printf.printf "ok   %s\n" what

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

let machine = machine_of ~factories:8

let listing =
  String.concat "\n"
    [
      "table rvPow2 = [1, 2, 4, 8]";
      "gadget leaf[data: 1](a) spans 100 ns:";
      "  @0 ns  request_magic state=|CCZ> ancilla[a]";
      "gadget tree[data: 1](d, x) spans 1000 ns:";
      "  for 0 <= p < 1 - (1 - d) every 0 ns:";
      "    @0 ns  call tree(d - 1, x + 7)";
      "  @(Σ j < 2 . rvPow2[j]) ns  call leaf(x)";
      "program[data: 1]:";
      "  @0 ns  call tree(3, 0)";
      "  @1000 ns  call leaf(tablemax(rvPow2, 3))";
      "  for 0 <= s < n step 200 ns:";
      "    @0 ns  call leaf(s)";
      "  for 0 <= t < n:";
      "    @0 ns  call leaf(t)";
      "";
    ]

let () =
  let e s = Factory_rate.parse_listing_expr s in
  let tables = Factory_rate.listing_tables listing in
  let at env s = Factory_rate.eval_at ~tables env (e s) in
  check "a sum over a table" (at [] "(Σ j < 2 . rvPow2[j])" = Some 3);
  check "tablemax reads the first entries" (at [] "tablemax(rvPow2, 3)" = Some 4);
  check "precedence as a listing prints it" (at [ ("a", 5) ] "2*a + 2^3%5 - 1" = Some 12);
  check "a name with no value has none" (at [] "b + 1" = None);
  check "a truncated difference" (at [ ("a", 2) ] "1 - (1 - a)" = Some 1);
  let m = Sysc_machine.of_text machine in
  let r = Factory_rate.evaluate ~machine:m ~point:[ ("n", 4) ] listing in
  print_endline (Factory_rate.render r);
  (* a tree of rank 3 is 4 leaves; one call; two loops of 4 *)
  check "states: 4 + 1 + 4 + 4" (r.Factory_rate.states = 13.);
  check "every bound and pitch read" (r.Factory_rate.unresolved = 0);
  check "the step loop's runtime counts" (r.Factory_rate.runtime_ns >= 700.);
  if !fails > 0 then exit 1;
  print_endline "factory rate: the forms a listing prints"
