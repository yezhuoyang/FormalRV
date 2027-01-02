(* A round unit of the canonical extractor (`ext_cert`). Every guard of its body is one two-qubit gate under one of
   the unit's guard cells. At a valuation of the cells the body with its guards decided is a window's layered round
   unit, and is read as one (`check_window`): every operation on one row's check qubit, the rows' operations of
   different Paulis in an order of the rows on every qubit, each row's circuit measuring the row's connected sites.
   Read at no cell, at every cell and at sampled valuations: a guarded gate is one gate of its row's ladder, so the
   sites of a row are connected one by one. *)

open Sysc_ir
open Fragment_simulation
open Window_templates
open Expand_extractor

(* The unit's rows with the sites that a valuation of its guards connects. *)
let window_at (c : ext_cert) (value : bool array) : Window_slots.window_cert =
  let connected guarded (q, _) = Option.fold ~none:true ~some:(Array.get value) (List.assoc_opt q guarded) in
  let row (check_qubit, sites, guarded, _) =
    (Skip, check_qubit, List.filter (connected guarded) sites, false)
  in
  {
    wc_unit = c.xc_unit;
    wc_name = "extractor";
    wc_layered = true;
    wc_rows = Array.to_list (Array.map row c.xc_rows);
  }

(* The body at a valuation of its guards: [guard_of] finds the guard of a cell. *)
let body_at ~unit_name ~guard_of items (value : bool array) : prog =
  let planted = ref (Extractor_plant.planted Wrong_cell) in
  let decide (item : prog) : prog =
    match item with
    | Guard ([ cell ], (Op (G2 _) as gate)) -> (
        match guard_of cell with
        | Some g ->
            let g = if !planted then (g + 1) mod Array.length value else g in
            planted := false;
            if value.(g) then gate else Skip
        | None -> mismatch "%s: a gate under a record that is no guard cell of the unit" unit_name)
    | Guard _ | GuardNot _ | Cases _ | Call _ | For _ ->
        mismatch "%s: a guard that is not one gate under one cell, a loop, a call or a case" unit_name
    | item -> item
  in
  seq_all (List.map decide items)

(* Gives the number of rows read, over the valuations. *)
let check (units : unit_ list) (c : ext_cert) : int =
  let unit_ =
    match List.find_opt (fun (u : unit_) -> u.uname = c.xc_unit) units with
    | Some u -> u
    | None -> mismatch "%s: the extractor's round unit is not among the units" c.xc_unit
  in
  let guards = Array.length c.xc_ext.guards in
  let guard_of = Hashtbl.create 256 in
  for g = 0 to guards - 1 do
    Hashtbl.replace guard_of (c.xc_cell g) g
  done;
  let items = Sysc_ir.items unit_.ubody in
  let guarded = List.exists (function Guard _ -> true | _ -> false) items in
  if c.xc_baked <> None && guarded then
    mismatch "%s: a guard in the unit of a slot of fixed factors" c.xc_unit;
  let valuations =
    if not guarded then [ Array.make guards true ]
    else
      let st = Random.State.make [| 20261113 |] in
      Array.make guards false :: Array.make guards true
      :: List.init 4 (fun _ -> Array.init guards (fun _ -> Random.State.bool st))
  in
  List.fold_left
    (fun rows value ->
      let body = body_at ~unit_name:c.xc_unit ~guard_of:(Hashtbl.find_opt guard_of) items value in
      rows + check_window ~body (window_at c value))
    0 valuations
