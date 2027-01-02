(* The cost of a unit: its charges at the profile's prices.  The costs of a node are kept by the values of its
   inputs, so that the same unit at the same values is priced once.  The tables save time only. *)

open Formalrv_compile
open Walk_costs
open Contract_nodes

(* The values of a node's inputs, and the cost at them, for each node *)
type 'key costs = ('key, summary) Hashtbl.t Node_cache.t

type t = {
  profile : profile;
  capture_plan : bool;
  values : Walk_values.t;
  stats : statistics;
  charges : (Gexpr.idx list * (int list, summary) Hashtbl.t) Node_cache.t;
  computed : int list costs;
  computed_opt : int option list costs;
  computed_placed : (int * (int option list * placement)) costs;
}

let create ~profile ~capture_plan (values : Walk_values.t) : t =
  List.iter (fun (tag, price) -> if Q.sign price < 0 then refuse ("negative price: " ^ tag)) profile.prices;
  {
    profile;
    capture_plan;
    values;
    stats = values.report.stats;
    charges = Node_cache.create 128;
    computed = Node_cache.create 64;
    computed_opt = Node_cache.create 64;
    computed_placed = Node_cache.create 64;
  }

let price (t : t) env (c : charge) : Z.t * Q.t =
  let count = Walk_values.required t.values env ("charge " ^ c.tag) c.count in
  match List.assoc_opt c.tag t.profile.prices with
  | Some price -> (Z.of_int count, Q.mul price (Q.of_int count))
  | None -> refuse ("missing price for charge: " ^ c.tag)

let evaluate (t : t) env (charges : charge list) : summary =
  t.stats.charges_computed <- t.stats.charges_computed + 1;
  let add (sum, tags) c =
    let count, span = price t env c in
    (serial sum { span; counts = Counts.singleton c.tag count; ordered_plan = None }, (c.tag, count) :: tags)
  in
  let sum, tags = List.fold_left add (zero, []) charges in
  if t.capture_plan && tags <> [] then { sum with ordered_plan = Some (Plan_charges (List.rev tags)) }
  else sum

(* What the charges depend on: the operands of their conditions and the expressions between which those
   choose, rather than the indices of the caller behind them. *)
let inputs (charges : charge list) : Gexpr.idx list =
  let found = ref [] in
  let add e = if not (List.exists (Gexpr.equal_shared e) !found) then found := e :: !found in
  let operand = function Gexpr.Lit _ -> () | e -> add e in
  let rec take (e : Gexpr.idx) =
    match e with
    | Lit _ -> ()
    | IfLt (a, b, c, d) ->
        operand a;
        operand b;
        take c;
        take d
    | (Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b)) when conditional_count e
      ->
        take a;
        take b
    | e -> add e
  in
  List.iter (fun c -> take c.count) charges;
  List.rev !found

(* What [tables] holds for a node *)
let of_node (tables : 'a Node_cache.t) (node : node) (fresh : unit -> 'a) : 'a =
  match Node_cache.find_opt tables node with
  | Some table -> table
  | None ->
      let table = fresh () in
      Node_cache.add tables node table;
      table

let recall (t : t) costs key ~(keep : (_, summary) Hashtbl.t -> summary -> unit) (compute : unit -> summary) :
    summary =
  match Hashtbl.find_opt costs key with
  | Some cost ->
      t.stats.charge_cache_hits <- t.stats.charge_cache_hits + 1;
      cost
  | None ->
      let cost = compute () in
      keep costs cost;
      cost

let of_charges (t : t) env (node : node) (charges : charge list) : summary =
  let inputs, costs = of_node t.charges node (fun () -> (inputs charges, Hashtbl.create 64)) in
  let key = List.map (Walk_values.required t.values env "charge input") inputs in
  recall t costs key ~keep:(fun costs cost -> Hashtbl.add costs key cost) (fun () -> evaluate t env charges)

(* The charges that a unit computes for one key are a new node each time.  Without an input they are evaluated
   directly: a table of their own would never be read again. *)
let of_computed (t : t) env (charges : charge list) : summary =
  let charges = normal_charges charges in
  if inputs charges = [] then evaluate t env charges else of_charges t env (Charges charges) charges

(* A node whose keys do not recur would keep one entry for each call. *)
let most_kept = 1 lsl 18
let keep_up_to_most key costs cost = if Hashtbl.length costs < most_kept then Hashtbl.add costs key cost
let new_table () = Hashtbl.create 16

let computed (t : t) env (node : node) inputs compute : summary =
  let costs = of_node t.computed node new_table in
  let key = List.map (Walk_values.required t.values env "computed contract input") inputs in
  recall t costs key ~keep:(keep_up_to_most key) (fun () -> of_computed t env (compute key))

let computed_opt (t : t) env (node : node) inputs compute : summary =
  let costs = of_node t.computed_opt node new_table in
  let key = List.map (Walk_values.natural t.values env) inputs in
  recall t costs key ~keep:(keep_up_to_most key) (fun () -> of_computed t env (compute key))

(* The hash of a list reads a bounded prefix, and the placements come after the inputs: the key has a hash of
   its own.  A key holds the placements, so the table starts again after a few thousand of them. *)
let computed_placed (t : t) (loops : Relocated_loops.t) env (node : node) inputs cells compute : summary =
  let costs = of_node t.computed_placed node new_table in
  let values = List.map (Walk_values.natural t.values env) inputs in
  let placement = Relocated_loops.placement loops env cells in
  let key = (Hashtbl.hash_param 256 1024 (values, placement), (values, placement)) in
  let keep costs cost =
    if Hashtbl.length costs >= 4096 then Hashtbl.reset costs;
    Hashtbl.add costs key cost
  in
  recall t costs key ~keep (fun () -> of_computed t env (compute values placement))
