(* `point-checks`: a C5 obligation the symbolic proof leaves open is decided at
   the parameter point (`--point`), each unit at its formals over the instances called there.

   A unit g(k, m) declares an ancilla frame of width k and requests ancilla[frame, frame + m): it lies
   inside its frame exactly where m <= k, which no precondition states.  A unit h(n, k, m) requests
   ancilla[frame + j*k, frame + j*k + m) in each trip of a loop over j < n: its trips are apart exactly
   where m <= k.  Without a point both are open.  At a point with m <= k (k = 3, m = 2) both are proved,
   and counted as proved at the point only; at a point with m > k (m = 5) both stay open, where they do
   fail.  A compile with the option and no `--point` is refused. *)
open Formalrv_compile
open Gexpr
open Sysc_ir
open Test_support

let check label ok =
  if not ok then (
    Printf.printf "FAIL c5 at point: %s\n" label;
    exit 1)

let frame = Var Sysc_alloc.frame_anc
let g = { uname = "g"; uformals = [ "k"; "m" ]; ubody = Op (ReqA (frame, Var "m", false)); uprogram = false }

let h =
  {
    uname = "h";
    uformals = [ "n"; "k"; "m" ];
    uprogram = false;
    ubody = For ("j", Lit 0, Var "n", Op (ReqA (Add (frame, Mul (Var "j", Var "k")), Var "m", false)));
  }

(* the open obligations of g and h, with each unit's formals at [env] when given *)
let open_of ?env () : int * int =
  Sysc_keep.reset ();
  (match env with Some e -> Allocation_overlap.point_env := fun n -> List.assoc_opt n e | None -> ());
  let rep = { Allocation_overlap.separations = 0; c5_open = [] } in
  let width_of = function
    | "g" -> Some (Var "k")
    | "h" -> Some (Add (Mul (Sub (Var "n", Lit 1), Var "k"), Var "m"))
    | _ -> None
  in
  let formals_of n = if n = "g" then g.uformals else h.uformals in
  List.iter
    (fun u ->
      ignore (Allocation_overlap.c5 ~helper_width:0 ~width_of ~formals_of ~framed:(fun _ -> true) rep u))
    [ g; h ];
  let proved_at = !Allocation_overlap.c5_point_proved in
  Sysc_keep.reset ();
  (List.length rep.Allocation_overlap.c5_open, proved_at)

let at k m =
  [
    ("g", [ ("k", Sysc_box.point k); ("m", Sysc_box.point m) ]);
    ("h", [ ("n", Sysc_box.point 4); ("k", Sysc_box.point k); ("m", Sysc_box.point m) ]);
  ]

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
      "program[LogicData: 1, c: 0, ancilla: 1] (Surface[1] LogicData):";
      "  alloc ancilla[0,1)";
      "  prepare |+> -> ancilla[0,1)";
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
      "decoder_latency_ns: 2000 ns, magic_state_latency_ns: 500 ns, pauli_frame_update_ns: 100 ns }\n";
    ]

let spec_text =
  "spec program:\n\
  \  resource { qubits_min: 1 total, qubits: 64 total, runtime_min: 1 ns, runtime: 100000000 ns }\n"

let () =
  let plain, _ = open_of () in
  check "without a point the frame and the trips are not proved" (plain = 2);
  let fits, proved = open_of ~env:(at 3 2) () in
  check "at a point with m <= k both are proved" (fits = 0);
  check "and both are counted as proved at the point only" (proved = 2);
  let overlaps, _ = open_of ~env:(at 3 5) () in
  check "control: at a point with m > k both stay open" (overlaps = 2);
  check "control: a compile with the option and no point is refused"
    (match
       Sysc.compile ~maintain:false ~keep_ir:false ~opts:[ "point-checks" ]
         ~machine:(Sysc_machine.of_text machine) ~spec_text (Qec_text_input.parse qec)
     with
    | _ -> false
    | exception Sysc_ir.Refused m -> contains m "give the point");
  print_endline
    "c5 at point: an open C5 frame and trip separation are proved at a point where they hold, stay open \
     where they do not, and are counted as proved at the point only"
