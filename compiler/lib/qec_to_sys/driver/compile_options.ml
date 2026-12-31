(* The options of the staged compiler (docs/design/QEC_TO_SYS_PASSES.md, section 4.6a), each off by default. *)

open Sysc_ir

let optimizations =
  [
    "bit-slots";
    "parity-hulls";
    "table-cert";
    "spacelike-trips";
    "guard-cuts";
    "contact-rounds";
    "merge-maintenance";
    "set-bits";
    "literal-members";
    "record-cases";
    "site-blocks";
    "independent-decodes";
    "factory-supply";
    "point-ends";
    "software-frames";
    "seam-rounds";
    "seam-layer";
    "patch-loads";
    "replan-once";
    "magic-in-apart";
    "late-requests";
    "case-windows";
    "call-windows";
    "exact-clocks";
    "level-clocks";
    "cat-labels";
    "monus-keys";
    "stream-records";
    "div-blocks";
    "transversal-layers";
    "late-holders";
    "reset-once";
    "frame-layers";
    "merge-prep";
    "clone-requires";
    "pack-calls";
    "unroll-small";
    "pipeline-loops";
    "colour-rounds";
    "parallel-decode";
    "cat-checks";
    "route-rounds";
    "trip-clocks";
    "round-major";
    "peel-first";
    "actual-services";
    "layered-rounds";
    "pack-loops";
    "recursion-share";
    "late-items";
    "yield-decodes";
    "adaptive-pitch";
    "independent-trips";
    "fan-ladders";
    "presence-split";
    "dyadic-clocks";
    "min-arms";
    "reserve-maintenance";
    "derive-decoders";
    "local-rounds";
    "derive-contracts";
    "region-qubits";
    "factory-holds";
    "program-room";
    "layered-windows";
    "stream-decodes";
    "prompt-releases";
    "frame-order";
    "heavy-route";
    "cell-decode";
    "distance-loops";
    "call-ranges";
    "memory-tails";
    "late-prep";
    "wide-loops";
    "guard-windows";
    "fan-literals";
    "exact-quotients";
    "table-slots";
    "scaled-presences";
    "closed-spans";
    "coarse-footprints";
    "printed-reservations";
    "bounded-peaks";
    "split-hulls";
    "reuse-instances";
    "fact-contexts";
    "normal-keys";
    "presence-cap";
    "empty-ranges";
    "atom-bounds";
    "point-checks";
    "opaque-keys";
    "census-forms";
    "lattice-surgery";
    "defer-frames";
    "early-readouts";
    "frame-widths";
    "extractors";
    "cat-gates";
    "cat-rotations-outside";
    "cover-overlap";
    "wide-powers";
    "table-numbers";
    "split-parities";
  ]

(* the value of an option written `NAME=VALUE` *)
let value_of (name : string) (o : string) : string option =
  let pre = name ^ "=" in
  let n = String.length pre in
  if String.length o > n && String.sub o 0 n = pre then Some (String.sub o n (String.length o - n)) else None

(* `NAME=K`: the option NAME with at most K trips at once *)
let cap_of (name : string) (o : string) : int option =
  Option.map (max 1) (Option.bind (value_of name o) int_of_string_opt)

(* `adaptive-pitch=K` (Loop_windows.adaptive_pitch) *)
let adaptive_cap_of = cap_of "adaptive-pitch"

(* `independent-trips=K` (Loop_windows.independent_trips) *)
let trips_cap_of = cap_of "independent-trips"

(* `round-room=K` (with `derive-contracts`): a round holds at most K check ancillas at once *)
let room_cap_of = cap_of "round-room"

(* `maintenance-routing=K`, `maintenance-classical=K` (Service_load.background_caps): a maintained
   block's round helpers schedule within K qubits/us of routing, K bits/us of classical data *)
let maintenance_routing_of = cap_of "maintenance-routing"
let maintenance_classical_of = cap_of "maintenance-classical"

(* `<service>-headroom=K` (admission control): the scheduler plans within K units of the service
   fewer than the machine has (below, after `reserve-maintenance`) *)
let headrooms =
  [
    ("gate-headroom", 0);
    ("decoder-headroom", 2);
    ("classical-headroom", 3);
    ("routing-headroom", 4);
    ("ancilla-headroom", 5);
  ]

let headroom_of (o : string) : (int * int) option =
  List.find_map (fun (name, i) -> Option.map (fun k -> (i, k)) (cap_of name o)) headrooms

(* `keep-routes=H1+H2..` (with `local-rounds`): round helpers that keep their routes from the first
   run.  L2b judges the final listing as always and still reroutes any other helper it does not
   prove; naming a helper whose calls it would prove only routes more gates (an over-charge).
   It saves the first compile when the helpers are known (Gidney2025: `surfaceRound__Surface`,
   whose first run cost 4-5 h only to be discarded). *)
let keep_routes_of (o : string) : string list option =
  Option.map (fun v -> List.filter (( <> ) "") (String.split_on_char '+' v)) (value_of "keep-routes" o)

(* the least K given; max_int where the option is not named *)
let least (cap : string -> int option) (opts : string list) : int =
  List.fold_left (fun acc o -> match cap o with Some k -> min acc k | None -> acc) max_int opts

(* refuses an option that no stage reads *)
let check (opts : string list) : unit =
  let given f o = f o <> None in
  let valued =
    [
      given adaptive_cap_of;
      given trips_cap_of;
      given room_cap_of;
      given keep_routes_of;
      given headroom_of;
      given maintenance_routing_of;
      given maintenance_classical_of;
      given (cap_of "unit-share");
      given (cap_of "footprint-limit");
      given (value_of "share-roots");
      given (value_of "premise");
    ]
  in
  List.iter
    (fun o ->
      if not (List.mem o optimizations || List.exists (fun f -> f o) valued) then
        refuse "unknown optimization `%s` (known: %s)" o (String.concat ", " optimizations))
    opts

(* The options the provers and the listing checks read, set at the start of every pass (and by the
   replay tools, from SYSC_REPLAY_OPTS); each of these rules is opt-in *)
let set_prover_options (opts : string list) =
  Exact_forms.exact_quotients := List.mem "exact-quotients" opts;
  Linear_facts.fact_contexts := List.mem "fact-contexts" opts;
  Linear_facts.normal_keys := List.mem "normal-keys" opts;
  Linear_facts.opaque_keys := List.mem "opaque-keys" opts;
  Allocation_overlap.presence_cap := List.mem "presence-cap" opts;
  Serial_loops.empty_ranges := List.mem "empty-ranges" opts;
  Sysc_prove.atom_bounds_checks := List.mem "atom-bounds" opts;
  Work_demand.census_forms := List.mem "census-forms" opts
