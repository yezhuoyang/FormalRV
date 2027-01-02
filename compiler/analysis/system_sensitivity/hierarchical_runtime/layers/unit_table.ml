(* The units of a stage. The planner asks for the charge of each call; a unit is extracted once for its
   argument slots, and a later call gets the same instance, moved to its own wires and its own source cells. *)

open Formalrv_compile

type ('unit, 'slots) t = {
  lp : Unit_forms.t;
  cells : Source_cells.cells;
  is_run : 'unit -> bool;  (** a run of statements, which a new plan numbers anew *)
  registered : (int * ('unit * 'slots), int) Hashtbl.t;
  relocated : ('unit * string, int * int) Hashtbl.t;
      (** the runs extracted once for a relocation key: the instance, and the lowest place of its data *)
  mutable fixed : string list;  (** the units extracted at their own source cells *)
}

let create lp ~is_run =
  {
    lp;
    cells = Source_cells.new_cells ();
    is_run;
    registered = Hashtbl.create 1024;
    relocated = Hashtbl.create 1024;
    fixed = [];
  }

(* The program's declared parameters, for bodies that name them: their values at the point, hidden when the input
   does not fit the machine integers (Beverland2022's 2,048-bit N; its predicates take both alternatives). *)
let globals ~point ~unknown_tables params =
  List.filter_map
    (fun name ->
      match List.assoc_opt name point with
      | Some n -> Some (name, Event_index.Known (Event_index.const n))
      | None -> if List.mem name unknown_tables then Some (name, Event_index.Hidden) else None)
    params

(* A unit's key with a hash of all of it in front. The polymorphic hash reads only the first few values, and
   the slots of one segment's calls agree there (the program's parameters come first, the loop's values later),
   so under it every call of a loop falls in one bucket and each lookup compares it with every earlier call:
   Pinnacle's QEC planning is then quadratic in its 10^5 segment calls. The hash in front changes neither the
   keys nor their equality. *)
let hashed key = (Hashtbl.hash_param 256 1024 key, key)

(* A new plan. The units of whole gadgets stay valid (the same gadget and arguments have the same events); the
   runs of statements are numbered anew, so they are dropped. *)
let restart table =
  Hashtbl.filter_map_inplace
    (fun (_, (unit, _)) instance -> if table.is_run unit then None else Some instance)
    table.registered;
  Hashtbl.reset table.relocated;
  Source_cells.reset_cells table.cells

(* Extract the events of the unit [label]. [limit]: what the extractor says when the unit has too many events
   for one list, where the planner can then cut it. *)
let extract ?limit table ~label events =
  let unit = Unit_keys.unit_of_label label in
  Source_cells.movable ~unit ~fixed:(List.mem unit table.fixed) @@ fun () ->
  try events () with Invalid_argument why when Some why = limit -> raise (Unit_keys.Unit_too_large label)

(* Register the extracted events of [label] at the placement of its first call. *)
let register table ~label ~needs ~durations ~is_local ~record_id ~cell_of placement events =
  let unit = Unit_keys.unit_of_label label in
  Source_cells.register_placed table.cells table.lp ~label ~unit ~fixed:(List.mem unit table.fixed) ~needs
    ~durations ~is_local ~record_id ~cell_of placement events

(* The charge of one call of [unit] with [slots]: the identifier of its instance. [relocation] is the key and
   the lowest data place of a run that only moves its data; the slots decide it, so such a run is found again by
   that key alone (kept by its slots as well, the textbook transform's 2.1 million rotation runs took a third
   of the planner's heap at Textbook's QEC row). [moved instance by] puts an instance on the wires of the call,
   whose data lie [by] places above those of the instance. *)
let charge table ~unit ~slots ~relocation ~moved placement extracted =
  let base, by =
    match relocation with
    | Some (key, low) -> (
        let key = (unit, Marshal.to_string key []) in
        match Hashtbl.find_opt table.relocated key with
        | Some (instance, first) -> (instance, low - first)
        | None ->
            let instance = extracted () in
            Hashtbl.add table.relocated key (instance, low);
            (instance, 0))
    | None -> (
        let key = hashed (unit, slots) in
        match Hashtbl.find_opt table.registered key with
        | Some instance -> (instance, 0)
        | None ->
            let instance = extracted () in
            Hashtbl.add table.registered key instance;
            (instance, 0))
  in
  let instance = Source_cells.place table.cells table.lp ~base (moved base by) placement in
  [ { Walk_costs.tag = Unit_keys.id_tag; count = Gexpr.Lit instance } ]
