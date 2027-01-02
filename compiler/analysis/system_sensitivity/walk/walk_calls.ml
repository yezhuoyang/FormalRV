(* The calls of a walk.  A call is computed once for each value of what its work reads. *)

open Formalrv_compile
open Walk_costs
open Contract_nodes

type t = {
  decls : (string, declaration) Hashtbl.t;
  placing : (string, Names.t) Hashtbl.t;  (** the names that place the cells of each gadget *)
  global : Walk_values.env;
  share : bool;  (** the plan of a call is shared by the places that call it *)
  values : Walk_values.t;
  loops : Relocated_loops.t;
  costs : summary Call_cache.t;
  loops_inside : (int * (string * string)) list Call_cache.t;  (** the relocated loops of a computed call *)
  active : unit Call_cache.t;
  mutable gadget : string;  (** the one being walked *)
  mutable shared : int;
  names : (string * int, string) Hashtbl.t;  (** the names of the slopes in the keys, each made once *)
}

let create ~share ~point decls placing (values : Walk_values.t) (loops : Relocated_loops.t) : t =
  {
    decls;
    placing;
    global = List.map (fun (name, value) -> (name, Some value)) point;
    share;
    values;
    loops;
    costs = Call_cache.create 1024;
    loops_inside = Call_cache.create 1024;
    active = Call_cache.create 64;
    gadget = "program";
    shared = 0;
    names = Hashtbl.create 64;
  }

(* The name in a key for the value of [formal] at the first trips, and for its slope in a loop *)
let slope_name (t : t) (formal : string) (loop : int option) : string =
  let of_loop = Option.value ~default:(-1) loop in
  match Hashtbl.find_opt t.names (formal, of_loop) with
  | Some name -> name
  | None ->
      let name =
        match loop with None -> formal ^ "#first" | Some loop -> Printf.sprintf "%s#slope%d" formal loop
      in
      Hashtbl.add t.names (formal, of_loop) name;
      name

(* The values of what the call's work reads.  Inside relocated loops, also those loops, and where the cells are
   at their first trips.  A formal that only places cells, and moves, is in the key by that value and its
   slopes alone: the call is then found again at the other trips, where every placement inside follows. *)
let key_of (t : t) (name : string) ~(needed : Names.t) ~(placed : Names.t) (frame : Walk_values.env) moving :
    Call_key.t =
  let value formal = Option.join (List.assoc_opt formal frame) in
  let only_moves formal = List.mem_assoc formal moving && not (Names.mem formal needed) in
  let read =
    List.filter_map
      (fun name -> if only_moves name then None else Some (name, value name))
      (Names.elements (Names.union needed placed))
  in
  let around = List.map (fun (l : Relocated_loops.loop) -> ("#loop", Some l.number)) t.loops.around in
  let moved (formal, slopes) =
    (slope_name t formal None, Option.map (Relocated_loops.at_first t.loops slopes) (value formal))
    :: List.map (fun (loop, slope) -> (slope_name t formal (Some loop), Some slope)) slopes
  in
  if t.loops.around = [] then (name, read)
  else (name, read @ around @ List.concat_map moved (List.sort compare moving))

let found_again (t : t) key (cost : summary) : summary =
  let stats = t.values.report.stats in
  stats.cache_hits <- stats.cache_hits + 1;
  let inside = Option.value ~default:[] (Call_cache.find_opt t.loops_inside key) in
  List.iter (fun (loop, _) -> Relocated_loops.ran t.loops loop) inside;
  t.loops.relocated <- inside @ t.loops.relocated;
  cost

let shared_plan (t : t) (cost : summary) : summary =
  match cost.ordered_plan with
  | Some plan when t.share ->
      t.shared <- t.shared + 1;
      { cost with ordered_plan = Some (Plan_shared (t.shared, plan)) }
  | _ -> cost

let compute (t : t) ~walk (name : string) key frame moving (body : node) : summary =
  if Call_cache.mem t.active key then refuse ("non-decreasing recursive cost call: " ^ name);
  let stats = t.values.report.stats and caller = t.gadget and mark = t.loops.relocated in
  Call_cache.add t.active key ();
  stats.calls_computed <- stats.calls_computed + 1;
  t.gadget <- name;
  let cost =
    Fun.protect
      ~finally:(fun () ->
        t.gadget <- caller;
        Call_cache.remove t.active key)
      (fun () -> Relocated_loops.with_moving t.loops moving (fun () -> walk frame body))
  in
  (match Relocated_loops.since t.loops mark with
  | [] -> ()
  | inside -> Call_cache.replace t.loops_inside key (List.sort_uniq compare inside));
  let cost = shared_plan t cost in
  Call_cache.add t.costs key cost;
  cost

(* The names that are free in a gadget are those of the program.  A local name of the caller cannot override
   one: only the formals enter the frame of the gadget. *)
let call (t : t) ~walk env (name : string) (arguments : Gexpr.idx list) : summary =
  let d = find t.decls name in
  let placed = placing_of t.placing name in
  let bind frame formal argument =
    if Names.mem formal d.needed || Names.mem formal placed then
      (formal, Walk_values.known t.values env argument) :: frame
    else frame
  in
  let frame = List.fold_left2 bind [] d.formals arguments @ t.global in
  let move moving formal argument =
    if not (Names.mem formal placed) then moving
    else
      match Relocated_loops.moved_slope t.loops env argument with
      | [] -> moving
      | slopes -> (formal, slopes) :: moving
  in
  let moving = if t.loops.around = [] then [] else List.fold_left2 move [] d.formals arguments in
  let key = key_of t name ~needed:d.needed ~placed frame moving in
  match Call_cache.find_opt t.costs key with
  | Some cost -> found_again t key cost
  | None -> compute t ~walk name key frame moving d.body
