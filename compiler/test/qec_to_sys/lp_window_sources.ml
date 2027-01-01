(* The programs the window passes are tested on, each a `.qppm` text for a number of trips, and the machine and
   contracts their stages are compiled with. *)

(* a gadget of [trips] teleports: `Z q[k] Z anc[3k]` and `X q[trips + k] Z anc[3k + 1]`, the ports read out in X,
   a frame on each outcome *)
let program trips =
  String.concat "\n"
    [
      "gadget toyAdd():";
      Printf.sprintf "  for 0 <= k < %d:" trips;
      "    prepare |CCZ> -> anc[3·k]";
      "    measure Z q[k] Z anc[3·k] -> m[6·k]";
      Printf.sprintf "    measure X q[%d+k] Z anc[3·k+1] -> m[6·k+1]" trips;
      "    measure X anc[3·k] -> m[6·k+2]";
      "    measure X anc[3·k+1] -> m[6·k+3]";
      "    when m[6·k+2]:";
      "      frame Z q[k]";
      Printf.sprintf "    when m[6·k]:\n      frame Z q[%d+k]" trips;
      "";
      Printf.sprintf "program[q: %d, c: 1]:" (2 * trips);
      "  toyAdd()";
      "";
    ]

(* [trips] teleports on every third wire: `Z q[3k] Z anc[3k]`, the port read out in X, a frame on each outcome *)
let strided trips =
  String.concat "\n"
    [
      "gadget toyAdd():";
      Printf.sprintf "  for 0 <= k < %d:" trips;
      "    prepare |CCZ> -> anc[3·k]";
      "    measure Z q[3·k] Z anc[3·k] -> m[6·k]";
      "    measure X anc[3·k] -> m[6·k+2]";
      "    when m[6·k+2]:";
      "      frame Z q[3·k]";
      "    when m[6·k]:";
      "      frame Z q[3·k+1]";
      "";
      Printf.sprintf "program[q: %d, c: 1]:" (3 * trips);
      "  toyAdd()";
      "";
    ]

(* [trips] teleports in a loop from 1: R1 writes the trip's bands `(k - 1)*P + c` *)
let from_one trips =
  String.concat "\n"
    [
      "gadget toyAdd():";
      Printf.sprintf "  for 1 <= k < %d:" (trips + 1);
      "    prepare |CCZ> -> anc[3·k]";
      "    measure Z q[k+1] Z anc[3·k] -> m[6·k]";
      "    measure X anc[3·k] -> m[6·k+2]";
      "    when m[6·k+2]:";
      "      frame Z q[k+1]";
      "    when m[6·k]:";
      Printf.sprintf "      frame Z q[%d+k]" (trips + 2);
      "";
      Printf.sprintf "program[q: %d, c: 1]:" ((2 * trips) + 4);
      "  toyAdd()";
      "";
    ]

(* [trips] teleports, each beside a parity of four source cells that guards a frame *)
let with_parity trips =
  String.concat "\n"
    [
      "arrays  T";
      "";
      "gadget toyAdd():";
      Printf.sprintf "  for 0 <= k < %d:" trips;
      "    parity m[6·k+4] <- ⊕ i < 4 . (c[i] ∧ (T[i] >> k) % 2 = 1)";
      "    prepare |CCZ> -> anc[3·k]";
      "    measure Z q[k] Z anc[3·k] -> m[6·k]";
      "    measure X anc[3·k] -> m[6·k+2]";
      "    when m[6·k+2]:";
      "      frame Z q[k]";
      Printf.sprintf "    when m[6·k+4]:\n      frame Z q[%d+k]" trips;
      "";
      Printf.sprintf "program[q: %d, c: 4]:" (2 * trips);
      "  toyAdd()";
      "";
    ]

(* a table write of [trips] words of [w] bits: for each address l, a controlled-NOT from its line q[l] onto every
   bit q[trips + j] of the word that T[l] sets (the three measurements of a controlled-NOT with a |Y+> ancilla,
   which `fuse-fanout` makes one product over the set bits) *)
let write w trips =
  let bit = Printf.sprintf "q[%d+j]" trips
  and a k = Printf.sprintf "anc[3·(%d·l)+3·j+%d]" w k
  and m k = Printf.sprintf "m[6·(%d·l)+6·j+%d]" w k in
  String.concat "\n"
    [
      "arrays  T";
      "";
      "gadget toyAdd():";
      Printf.sprintf "  for 0 <= l < %d:" trips;
      Printf.sprintf "    for 0 <= j < %d:" w;
      "      if (T[l] >> j) % 2 = 1:";
      "        prepare |Y+> -> " ^ a 0;
      Printf.sprintf "        measure Z q[l] X %s Z %s -> %s" bit (a 0) (m 0);
      Printf.sprintf "        measure X %s -> %s" (a 0) (m 1);
      Printf.sprintf "        when %s:\n          frame Z q[l] X %s" (m 0) bit;
      Printf.sprintf "        when %s:\n          frame Z q[l] X %s" (m 1) bit;
      "        prepare |Y+> -> " ^ a 1;
      Printf.sprintf "        measure Z q[l] Z %s -> %s" (a 1) (m 2);
      Printf.sprintf "        measure X %s -> %s" (a 1) (m 3);
      Printf.sprintf "        when %s:\n          frame Z q[l]" (m 2);
      Printf.sprintf "        when %s:\n          frame Z q[l]" (m 3);
      "        frame Z q[l]";
      "        prepare |Y+> -> " ^ a 2;
      Printf.sprintf "        measure X %s Z %s -> %s" bit (a 2) (m 4);
      Printf.sprintf "        measure X %s -> %s" (a 2) (m 5);
      Printf.sprintf "        when %s:\n          frame X %s" (m 4) bit;
      Printf.sprintf "        when %s:\n          frame X %s" (m 5) bit;
      "        frame X " ^ bit;
      "";
      Printf.sprintf "program[q: %d, c: 1]:" (trips + w);
      "  toyAdd()";
      "";
    ]

(* [trips] trips of two teleports on one wire, the second with [letter] on the wire: `Z q[k] Z anc[3k]`, its port
   read out in X and a Z frame of the wire on that outcome, then `letter q[k] Z anc[3k + 1]` and the same *)
let twice letter trips =
  String.concat "\n"
    [
      "gadget toyAdd():";
      Printf.sprintf "  for 0 <= k < %d:" trips;
      "    prepare |CCZ> -> anc[3·k]";
      "    measure Z q[k] Z anc[3·k] -> m[6·k]";
      "    measure X anc[3·k] -> m[6·k+2]";
      "    when m[6·k+2]:";
      "      frame Z q[k]";
      Printf.sprintf "    measure %s q[k] Z anc[3·k+1] -> m[6·k+1]" letter;
      "    measure X anc[3·k+1] -> m[6·k+3]";
      "    when m[6·k+3]:";
      "      frame Z q[k]";
      "";
      Printf.sprintf "program[q: %d, c: 1]:" trips;
      "  toyAdd()";
      "";
    ]

(* [trips] trips that share the wire q[0]: a teleport on the trip's own wire q[k + 1], that wire measured into the
   trip's cell c[k], and a frame of the shared wire under that cell ([cell]: the cell the guard reads).  A second
   gadget reads the cells, which makes c a source register: the measurement stores its outcome there. *)
let stored ?(cell = "k") trips =
  String.concat "\n"
    [
      "gadget toyAdd():";
      Printf.sprintf "  for 0 <= k < %d:" trips;
      "    prepare |CCZ> -> anc[3·k]";
      "    measure Z q[k+1] Z anc[3·k] -> m[6·k]";
      "    measure X anc[3·k] -> m[6·k+2]";
      "    when m[6·k+2]:";
      "      frame Z q[k+1]";
      "    measure Z q[k+1] -> c[k]";
      Printf.sprintf "    when c[%s]:" cell;
      "      frame Z q[0]";
      "";
      "gadget toyRead():";
      Printf.sprintf "  for 0 <= j < %d:" trips;
      "    when c[j]:";
      "      frame Z q[0]";
      "";
      Printf.sprintf "program[q: %d, c: %d]:" (trips + 1) (trips + 1);
      "  toyAdd() @ id()";
      "  toyRead() @ id()";
      "";
    ]

(* a gadget of [trips] single-body measurements `Z q[k]`, a frame on each outcome *)
let readout trips =
  String.concat "\n"
    [
      "gadget toyAdd():";
      Printf.sprintf "  for 0 <= k < %d:" trips;
      "    measure Z q[k] -> m[k]";
      Printf.sprintf "    when m[k]:\n      frame X q[%d+k]" trips;
      "";
      Printf.sprintf "program[q: %d, c: 1]:" (2 * trips);
      "  toyAdd()";
      "";
    ]

(* two loops of teleports on wires of one block: the first measures Z on q[k] and X on q[20+k], the second X on
   q[30+j] and Z on q[second+j]; with [formal] the gadget takes [second] as its argument b *)
let two_loops ?(formal = false) second =
  let w = if formal then "b" else string_of_int second in
  String.concat "\n"
    [
      Printf.sprintf "gadget toyAdd(%s):" (if formal then "b" else "");
      "  for 0 <= k < 3:";
      "    prepare |CCZ> -> anc[3·k]";
      "    measure Z q[k] Z anc[3·k] -> m[6·k]";
      "    measure X q[20+k] Z anc[3·k+1] -> m[6·k+1]";
      "    measure X anc[3·k] -> m[6·k+2]";
      "    measure X anc[3·k+1] -> m[6·k+3]";
      "    when m[6·k+2]:";
      "      frame Z q[k]";
      "    when m[6·k]:";
      "      frame Z q[20+k]";
      "  for 0 <= j < 4:";
      "    prepare |CCZ> -> anc[9+3·j]";
      "    measure X q[30+j] Z anc[9+3·j] -> m[18+6·j]";
      Printf.sprintf "    measure Z q[%s+j] Z anc[9+3·j+1] -> m[18+6·j+1]" w;
      "    measure X anc[9+3·j] -> m[18+6·j+2]";
      "    measure X anc[9+3·j+1] -> m[18+6·j+3]";
      "    when m[18+6·j+2]:";
      "      frame X q[30+j]";
      Printf.sprintf "    when m[18+6·j]:\n      frame Z q[%s+j]" w;
      "";
      "program[q: 36, c: 1]:";
      Printf.sprintf "  toyAdd(%s)" (if formal then string_of_int second else "");
      "";
    ]

(* a CX from [c] onto [t] as R1 fuses it: three quarter rotations through |Y+> states (`fuse-cx`), rotation i with
   the ancilla [anc i] and the records [m i 0], [m i 1], its lines behind [pad] *)
let fused_cx pad anc m c t =
  List.concat
    (List.mapi
       (fun i (axis, last) ->
         List.map
           (fun l -> pad ^ l)
           ([
              Printf.sprintf "prepare |Y+> -> %s" (anc i);
              Printf.sprintf "measure %s Z %s -> %s" axis (anc i) (m i 0);
              Printf.sprintf "measure X %s -> %s" (anc i) (m i 1);
              Printf.sprintf "when %s:" (m i 0);
              "  frame " ^ axis;
              Printf.sprintf "when %s:" (m i 1);
              "  frame " ^ axis;
            ]
           @ if last then [ "frame " ^ axis ] else []))
       [ (c ^ " " ^ t, false); (c, true); (t, true) ])

(* [trips] teleports `Z q[k] Z anc[6k]`, each followed, when its outcome is 1, by a CX from q[trips + k] onto
   q[2 trips + k] *)
let fixed_up trips =
  String.concat "\n"
    ([
       "gadget toyAdd():";
       Printf.sprintf "  for 0 <= k < %d:" trips;
       "    prepare |CCZ> -> anc[6·k]";
       "    measure Z q[k] Z anc[6·k] -> m[12·k]";
       "    measure X anc[6·k] -> m[12·k+1]";
       "    when m[12·k+1]:";
       "      frame Z q[k]";
       "    when m[12·k]:";
     ]
    @ fused_cx "      "
        (fun i -> Printf.sprintf "anc[6·k+%d]" (3 + i))
        (fun i j -> Printf.sprintf "m[12·k+%d]" (2 + (2 * i) + j))
        (Printf.sprintf "Z q[%d+k]" trips)
        (Printf.sprintf "X q[%d+k]" (2 * trips))
    @ [ ""; Printf.sprintf "program[q: %d, c: 1]:" (3 * trips); "  toyAdd()"; "" ])

(* [trips] trips that measure q[k] into the cell c[k] and, when the cell is 1, do a CX from q[trips + k] onto
   q[2 trips + k].  A second gadget reads the cells, which makes c a source register. *)
let released trips =
  String.concat "\n"
    ([
       "gadget toyAdd():";
       Printf.sprintf "  for 0 <= k < %d:" trips;
       "    measure Z q[k] -> c[k]";
       "    when c[k]:";
     ]
    @ fused_cx "      "
        (fun i -> Printf.sprintf "anc[3·k+%d]" i)
        (fun i j -> Printf.sprintf "m[6·k+%d]" ((2 * i) + j))
        (Printf.sprintf "Z q[%d+k]" trips)
        (Printf.sprintf "X q[%d+k]" (2 * trips))
    @ [
        "";
        "gadget toyRead():";
        Printf.sprintf "  for 0 <= j < %d:" trips;
        "    when c[j]:";
        "      frame Z q[0]";
        "";
        Printf.sprintf "program[q: %d, c: %d]:" (3 * trips) trips;
        "  toyAdd() @ id()";
        "  toyRead() @ id()";
        "";
      ])

(* [trips] teleports that all measure Z on q[0], each beside an X product on a wire of its own *)
let one_wire trips =
  String.concat "\n"
    [
      "gadget toyAdd():";
      Printf.sprintf "  for 0 <= k < %d:" trips;
      "    prepare |CCZ> -> anc[3·k]";
      "    measure Z q[0] Z anc[3·k] -> m[6·k]";
      "    measure X q[4+k] Z anc[3·k+1] -> m[6·k+1]";
      "    measure X anc[3·k] -> m[6·k+2]";
      "    measure X anc[3·k+1] -> m[6·k+3]";
      "    when m[6·k+2]:";
      "      frame Z q[0]";
      "    when m[6·k+3]:";
      "      frame X q[4+k]";
      "";
      Printf.sprintf "program[q: %d, c: 1]:" (4 + trips);
      "  toyAdd()";
      "";
    ]

let machine n =
  String.concat ""
    [
      "machine { qubits: 1000000000 total, factories: 8 total, max_parallel_gates: 1000000000 total, \
       decoders: 1000000000 total, ";
      "classical_data_bandwidth: 1000000000 bits/us, qubit_routing_bandwidth: 1000000000 qubits/us, \
       ancilla_bandwidth: 1000000000 qubits/us, ";
      "gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: 250 ns, route_latency_ns: 1000 ns, \
       decoder_latency_ns: 10000 ns, ";
      "magic_state_latency_ns: 135000 ns, pauli_frame_update_ns: 25 ns }\n\n";
      Printf.sprintf
        "spec factory:\n\
        \  resource { output_qubits: %d total, workspace_qubits: 10 total, latency: 100000 ns, gates: 1 \
         total, decoders: 1 total, classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us \
         }\n\n"
        n;
      Printf.sprintf
        "spec factory_ccz:\n\
        \  resource { output_qubits: %d total, workspace_qubits: 10 total, latency: 100000 ns, gates: 1 \
         total, decoders: 1 total, classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us \
         }\n"
        (3 * n);
    ]

let spec_text =
  String.concat ""
    [
      "spec program:\n\
      \  resource { qubits_min: 1 total, qubits: 1000000000 total, runtime_min: 1 ns, runtime: \
       100000000000000 ns }\n";
      "spec toyAdd:\n\
      \  resource { qubits: 1000000000 total, runtime: 100000000000 ns, gates: 999990000 total, factories: 8 \
       total, decoders: 999990000 total, ";
      "classical_data_bandwidth: 1000000000 bits/us, qubit_routing_bandwidth: 1000000000 qubits/us, \
       ancilla_bandwidth: 1000000000 qubits/us }\n";
    ]
