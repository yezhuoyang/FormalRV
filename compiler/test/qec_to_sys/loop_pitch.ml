(* The pitch at which a loop's trips overlap (`Pipelining.pipeline`) against a count of every pair of trips.

   A body is a few one-qubit gates at given times on qubits a * v + b.  Laid [pitch] apart, a gate of an earlier trip on a
   later trip's qubit must end before the later gate starts, and the trips in flight, each at its most gates, must stay
   within the machine's.  The pitch is the least with these two properties when every address moves alike; otherwise the
   prover may keep apart trips that never meet. *)

open Formalrv_compile
open Gexpr
open Sysc_ir

let machine gates =
  Printf.sprintf
    "machine { qubits: 1000 total, decoders: 1 total, factories: 1 total, classical_data_bandwidth: 1000 \
     bits/us, qubit_routing_bandwidth: 1000 qubits/us, ancilla_bandwidth: 1000 qubits/us, \
     max_parallel_gates: %d total, gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 50 ns, reset_ns: 50 ns, \
     route_latency_ns: 100 ns, decoder_latency_ns: 1000 ns, magic_state_latency_ns: 1000 ns, \
     pauli_frame_update_ns: 25 ns }\n\
     spec factory:\n\
    \  resource { output_qubits: 9 total, workspace_qubits: 9 total, latency: 1000 ns, gates: 1 total, \
     decoders: 1 total, classical_data_bandwidth: 10 bits/us, qubit_routing_bandwidth: 9 qubits/us }\n"
    gates

type gate = { start : int; length : int; slope : int; offset : int }

let qubit_of { slope; offset; _ } = Add (Mul (Lit slope, Var "v"), Lit offset)

let item (p_item : Packed_items.item) ~start ~length ~services : Conflicts.placed =
  { p_item; p_t = start; p_dur = length; p_end = start + length; p_d = services; p_dl = 0 }

let placed ctx gate : Conflicts.placed =
  let op = G1 ("H", QD (qubit_of gate)) in
  let facts = Service_demand.facts ctx op in
  item (SOp (op, facts)) ~start:gate.start ~length:gate.length ~services:(Option.get facts.demand)

(* The same gates as one packed call of `gadget G`, each qubit used only in its gate's window *)
let calls = ref 0

let packed (ctx : Service_demand.ctx) gates : Conflicts.placed =
  incr calls;
  let pname = Printf.sprintf "G%d" !calls in
  let start = List.fold_left (fun m g -> min m g.start) max_int gates in
  let length = List.fold_left (fun m g -> max m (g.start + g.length)) 0 gates - start in
  Hashtbl.replace ctx.formals pname [ "v" ];
  Hashtbl.replace Footprints.footprints pname
    (Some
       (List.map
          (fun g : Footprints.fp ->
            { fspace = "data"; fbase = qubit_of g; flen = Lit 1; fwrite = true; fopen = false; fguard = [] })
          gates));
  Hashtbl.replace Loop_windows.windows pname
    (Array.of_list (List.map (fun g -> (g.start - start, g.start + g.length - start)) gates));
  let services = Sysc_machine.zero_services () in
  let pacc = Conflicts.call_accesses ctx pname [ Var "v" ] in
  item
    (SCall { pname; pargs = [ Var "v" ]; pspan = length; pdemand = services; pacc; pslots = 0 })
    ~start ~length ~services

let trips = 48
let span body = List.fold_left (fun m g -> max m (g.start + g.length)) 0 body
let qubit v g = (g.slope * v) + g.offset

(* A gate of an earlier trip on a later trip's qubit ends before the later gate starts. *)
let in_order body pitch =
  let ordered d x y =
    List.for_all
      (fun v -> qubit v x <> qubit (v + d) y || x.start + x.length <= (d * pitch) + y.start)
      (List.init (trips - d) Fun.id)
  in
  List.for_all
    (fun d -> List.for_all (fun x -> List.for_all (ordered d x) body) body)
    (List.init (trips - 1) succ)

(* The trips in flight, each at its most gates *)
let within gates body pitch =
  let running t = List.length (List.filter (fun g -> g.start <= t && t < g.start + g.length) body) in
  let most = List.fold_left (fun m g -> max m (running g.start)) 0 body in
  min trips (Integers.ceil_div (span body) pitch) * most <= gates

(* [place]: the gates as the items of a placed body *)
let pitch_of ?(place = fun ctx -> List.map (placed ctx)) ~gates body =
  let ctx : Service_demand.ctx =
    {
      m = Sysc_machine.of_text (machine gates);
      spans = Hashtbl.create 1;
      formals = Hashtbl.create 1;
      batch_limit = 1;
      helper = false;
      counter = 0;
    }
  in
  Pipelining.pipeline ctx ~budget:None "v" (Lit 0) (Lit trips) (place ctx body) (span body)

let show body =
  String.concat " "
    (List.map (fun g -> Printf.sprintf "[%d+%d on %d*v+%d]" g.start g.length g.slope g.offset) body)

let random_body rng ~slopes =
  let int = Random.State.int rng in
  List.init
    (1 + int 5)
    (fun _ ->
      {
        start = int 60;
        length = 1 + int 40;
        slope = List.nth slopes (int (List.length slopes));
        offset = int 6;
      })

let admissible ~gates body pitch = in_order body pitch && within gates body pitch

(* The pitch the search starts from: 64 distances between trips are examined, all of them in a tiny body. *)
let first body = if List.length body <= 4 then 1 else Integers.ceil_div (span body) 64
let failed = ref 0

let check label ok =
  if not ok then begin
    incr failed;
    Printf.printf "FAIL loop pitch: %s\n" label
  end

let examples () =
  let gate start length slope offset = { start; length; slope; offset } in
  let pitch ?place ?(gates = 1000) body =
    Option.map (fun (p : Pipelining.piped) -> (p.pitch, p.free)) (pitch_of ?place ~gates body)
  in
  check "trips on qubits of their own start as soon as the search allows"
    (pitch [ gate 0 100 1 0 ] = Some (1, true));
  check "a shared qubit is free again after its gate"
    (pitch [ gate 0 30 0 0; gate 0 100 1 1 ] = Some (30, false));
  check "a qubit that a later trip uses after the earlier one: no wait"
    (pitch [ gate 0 10 1 2; gate 100 51 1 0 ] = Some (1, false));
  check "a qubit last used two trips later: half the wait for each"
    (pitch [ gate 100 51 1 2; gate 0 10 1 0 ] = Some (76, false));
  check "trips that hold a qubit throughout do not overlap" (pitch [ gate 0 100 0 0 ] = None);
  check "three gates at once: a third of the trip" (pitch ~gates:3 [ gate 0 100 1 0 ] = Some (34, true));
  check "no pitch for an empty body" (pitch [] = None);
  (* in a family loop the data that moves with the index is the trip's own block *)
  let own = [ gate 100 51 1 3; gate 0 10 1 1 ] and call ctx gates = [ packed ctx gates ] in
  Hashtbl.replace Expand_checks.family_binders "v" ();
  check "a family loop's trips each have their own block" (pitch own = Some (1, true));
  check "... and share the rest" (pitch (gate 0 30 0 0 :: own) = Some (30, false));
  check "... also in packed calls" (pitch ~place:call (gate 0 30 0 0 :: own) = Some (30, false));
  Hashtbl.reset Expand_checks.family_binders;
  check "the same call in another loop" (pitch ~place:call own = Some (76, false))

(* A streamed decode holds its decoder from its window's start, before the trip begins. *)
let streamed_decode () =
  let services = Sysc_machine.zero_services () in
  services.(2) <- 1;
  services.(3) <- 7;
  let facts : Service_demand.facts =
    {
      kind = DecodeSyndromeStreamed (Lit 1, Lit 8, Lit 500);
      dur = Lit 40;
      demand = Some services;
      live = Lit 0;
    }
  in
  let seg = [ item (SOp (Decode (Lit 1, [], None), facts)) ~start:60 ~length:40 ~services ] in
  let only i = Array.mapi (fun k x -> if k = i then x else 0) services in
  check "a decoder from the window's start, the data from the decode's"
    (Trip_load.trip_loads seg 100 = [ (-440, 540, only 2, 0); (60, 40, only 3, 0) ]);
  check "a trip is as wide as from its window" (Trip_load.in_flight seg ~span:100 100 = 6);
  check "no more trips than the loop has" (Trip_load.in_flight ~count:4 seg ~span:100 100 = 4)

(* [alike]: every address moves by the same step *)
let random_bodies ?place ~alike count =
  let rng = Random.State.make [| 7 |] in
  let overlapping = ref 0 and waiting = ref 0 in
  for _ = 1 to count do
    let slopes = if alike then [ Random.State.int rng 3 ] else [ 0; 1; 2; 3 ] in
    let body = random_body rng ~slopes in
    let gates = if place = None then 1 + Random.State.int rng 8 else 1000 in
    let what rule = Printf.sprintf "%s: %s, %d gates at once" rule (show body) gates in
    match pitch_of ?place ~gates body with
    | None ->
        if alike then
          check
            (what "no pitch below the trip's length")
            (not (admissible ~gates body (max (first body) (span body - 1))))
    | Some { pitch; free; _ } ->
        incr overlapping;
        if not free then incr waiting;
        check (what "no two trips may clash") (admissible ~gates body pitch);
        if alike then
          check (what "one nanosecond less clashes")
            (pitch <= first body || not (admissible ~gates body (pitch - 1)))
  done;
  check "some bodies overlap, and some of those wait for a qubit"
    (!overlapping > count / 4 && !waiting > count / 20)

(* The pairs come in decreasing order of last - first, each once, down to the bar. *)
let ranked_pairs count =
  let rng = Random.State.make [| 11 |] in
  let row () = Array.init (Random.State.int rng 7) (fun _ -> Random.State.int rng 20) in
  for _ = 1 to count do
    let last = row () and first = row () and bar = Random.State.int rng 12 in
    let seen = ref [] in
    Ranked_pairs.iter ~last ~first ~above:(fun () -> bar) (fun i j -> seen := (i, j) :: !seen);
    let gap (i, j) = last.(i) - first.(j) in
    let all =
      List.concat (List.init (Array.length last) (fun i -> List.init (Array.length first) (fun j -> (i, j))))
    in
    let gaps = List.rev_map gap !seen in
    check "ranked pairs: each pair above the bar once"
      (List.sort compare !seen = List.sort compare (List.filter (fun p -> gap p > bar) all));
    check "ranked pairs: the farthest first" (gaps = List.sort (fun a b -> compare b a) gaps)
  done

let () =
  examples ();
  random_bodies ~alike:true 400;
  random_bodies ~alike:false 400;
  (* the gates of a body in packed calls of two *)
  let rec pairs ctx = function
    | a :: b :: rest -> packed ctx [ a; b ] :: pairs ctx rest
    | rest -> List.map (placed ctx) rest
  in
  random_bodies ~place:pairs ~alike:true 400;
  streamed_decode ();
  ranked_pairs 500;
  if !failed > 0 then exit 1;
  print_endline "loop pitch: examples, 1,200 random bodies, 500 rankings"
