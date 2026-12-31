(* The longest path of a complete stage under its written services: plan the
   stage into units, extract each unit's events with the layer's extractor,
   price them by the services (durations only: finite limits belong to the
   System layer), and compose with Longest_path. One driver per layer. *)
open Formalrv_compile

let fail s = invalid_arg ("layer runtime: " ^ s)

(* The layer's contract: one duration per named primitive. *)
let pure_contract (s : Runtime_spec.services) names =
  List.iter
    (fun (x : Runtime_spec.service) ->
      if not (List.mem x.sname names) then fail ("this layer prices no service " ^ x.sname))
    s.services;
  let services =
    Array.of_list
      (Event_services.ideal
      :: List.map
           (fun n ->
             if List.exists (fun (x : Runtime_spec.service) -> x.sname = n) s.services then
               Runtime_spec.event_service s n
             else fail ("services " ^ s.label ^ " declare no " ^ n))
           names)
  in
  let contract = { Event_services.tick_ns = s.tick_ns; services } in
  Event_services.validate contract;
  let index n =
    let rec go i = if services.(i).name = n then i else go (i + 1) in
    go 1
  in
  (contract, index)

(* FORMALRV_HRS_TRACE=1: one line per extracted unit (label, events, cpu). *)
let trace = Sys.getenv_opt "FORMALRV_HRS_TRACE" = Some "1"
let traced label n = if trace then Printf.eprintf "unit %s: %d events at %.1f cpu-s\n%!" label n (Sys.time ())
let id_charge iid = [ { Layer_walk.tag = Unit_keys.id_tag; count = Gexpr.Lit iid } ]

let durations (contract : Event_services.contract) (events : Prog_events.event array) =
  Array.map (fun (e : Prog_events.event) -> contract.services.(e.service).ticks) events

(* Plans can fail on a unit too large for one event list: decompose and retry.
   A run too large walks one more loop level of its owner ([split] holds the
   depth), up to [max_split]. *)
let rec with_decomposition ?seen ?(decompose = []) ?(split = []) ~max_split attempt =
  Option.iter (fun s -> s := (decompose, split)) seen;
  match attempt ~decompose ~split with
  | r -> (r, List.rev decompose)
  | exception (Prog_plan.Unit_too_large n | Qppm_plan.Unit_too_large n) when String.contains n '#' ->
      let owner = String.sub n 0 (String.index n '#') in
      let depth = 1 + Option.value ~default:0 (List.assoc_opt owner split) in
      if depth > max_split then fail ("a loop-free run is too large in " ^ owner);
      Printf.eprintf "run %s is larger than one unit; %d loop level(s) of %s are walked\n%!" n depth owner;
      with_decomposition ?seen ~decompose
        ~split:((owner, depth) :: List.remove_assoc owner split)
        ~max_split attempt
  | exception (Prog_plan.Unit_too_large n | Qppm_plan.Unit_too_large n | Qec_plan.Unit_too_large n)
    when not (List.mem n decompose) ->
      Printf.eprintf "unit %s is larger than one unit; its loops and calls become units\n%!" n;
      with_decomposition ?seen ~decompose:(n :: decompose) ~split ~max_split attempt

(* A decomposition plans again from the start: the units of whole gadgets
   extracted before stay valid (the same gadget and arguments have the same
   events); the runs of statements are numbered anew, so they are dropped. *)
(* A registered unit's key: the unit and its argument slots, with a hash of all of it in front.
   The polymorphic hash reads only the first few values, and the slots of one segment's calls
   agree there (the program's parameters come first, the loop's values later), so under it every
   call of a loop falls in one bucket and each lookup compares it with every earlier call: Pinnacle's
   QEC planning is then quadratic in its 10^5 segment calls. The hash in front changes neither the
   keys nor their equality. *)
let unit_key k = (Hashtbl.hash_param 256 1024 k, k)

let keep_gadget_units (registered : (int * ('k * 'a), int) Hashtbl.t) ~(is_run : 'k -> bool) =
  Hashtbl.filter_map_inplace (fun (_, (k, _)) v -> if is_run k then None else Some v) registered

(* Source cells. A cell of the program's record register is one record
   wherever it is named. A unit is extracted once, with the variables that
   only place its cells at one base (Event_index.placed), and each cell of
   it is then the index its form gives at the placement of the call: the
   program's cell, so that a cell stored in one unit and read in another is
   one record, and two calls of a unit on the same relative cells share its
   form, its certificates and its memo.

   Inside a relocated loop (Layer_walk: the placements move with the trips by
   fixed slopes; the loop is planned once or trip by trip, and its units get
   each placement at the first trip) a cell that moves with the trip is a
   record of the loop's frame, named by the cell of the first trip and fresh
   at each trip (Gap_floor.loop_scope). That is exact when the cells of
   the other trips are named by nothing else, which [verify_cells] checks over
   the whole plan; a loop that fails is planned again as any other loop,
   where every cell is named by its own index.

   [dense]: the record of each (kind, index); [global]: the cells named by
   their index; [moved]: the cells of relocated loops (kind, index at the
   first trips, and for each relocated loop around down to the innermost one
   the cell moves with: the loop, its trips, the cell's slope a trip);
   [forms]: for each extracted
   instance, its unit, its cells (place among its records, kind, form), the
   needs of their forms (Event_index.Moved) and the placement it was
   registered at; [placed]: an instance on a placement. *)
type cells = {
  dense : (int * int, int) Hashtbl.t;
  global : (int * int, unit) Hashtbl.t;
  moved : (int * int * (int * int * int) list, unit) Hashtbl.t;
  forms :
    ( int,
      string * (int * int * Event_index.form) list * Event_index.form list * Layer_walk.placement )
    Hashtbl.t;
  placed : (int * (int * Layer_walk.placement), int) Hashtbl.t; (* keyed with a hash of the whole placement *)
}

let new_cells () =
  {
    dense = Hashtbl.create 1024;
    global = Hashtbl.create 1024;
    moved = Hashtbl.create 64;
    forms = Hashtbl.create 1024;
    placed = Hashtbl.create 1024;
  }

(* A new plan names its cells anew; the extracted instances stay. *)
let reset_cells cells =
  Hashtbl.reset cells.global;
  Hashtbl.reset cells.moved;
  Hashtbl.reset cells.placed

(* A unit whose cells must be extracted at their own indices: two of them are
   one program cell at some call, or an index does not move with a placement. *)
exception Cells_fixed of string

(* A form at the placement [p]: its value at the first trips of the relocated
   loops around, and its slope a trip of each (0 where it does not move). *)
let form_at ~label (coefficients, zero) (p : Layer_walk.placement) =
  List.fold_left
    (fun (x, slopes) (j, c) ->
      match List.nth_opt p.cells j with
      | Some (Some t, ts) ->
          ( x + (c * t),
            List.map
              (fun (loop, s) -> (loop, s + (c * Option.value ~default:0 (List.assoc_opt loop ts))))
              slopes )
      | _ -> fail ("the placement of a source cell of " ^ label ^ " is unavailable at the input"))
    (zero, List.map (fun (loop, _) -> (loop, 0)) p.trips)
    coefficients

(* The record of the cell with [form] at the placement [p]: the program's cell
   when it moves with no relocated loop around, and else a record of the frame
   of the innermost loop it moves with, named by the cell of the first trips. *)
let cell_record cells ~label ~kind form (p : Layer_walk.placement) : Unit_forms.record_id =
  let index, slopes = form_at ~label form p in
  let id =
    match Hashtbl.find_opt cells.dense (kind, index) with
    | Some i -> i
    | None ->
        let i = Hashtbl.length cells.dense in
        Hashtbl.add cells.dense (kind, index) i;
        i
  in
  (* the loops around, outermost first, down to the innermost one the cell moves with *)
  let rec path = function
    | [] -> []
    | ((loop, n), (_, s)) :: rest -> (
        match path rest with [] when s = 0 -> [] | inner -> (loop, n, s) :: inner)
  in
  match path (List.combine p.trips slopes) with
  | [] ->
      Hashtbl.replace cells.global (kind, index) ();
      Unit_forms.Program id
  | moving ->
      Hashtbl.replace cells.moved (kind, index, moving) ();
      let scope, _, _ = List.nth moving (List.length moving - 1) in
      Unit_forms.Frame (Gap_floor.loop_scope scope, id)

(* An extraction of [unit] whose cell indices must move with its placements. *)
let movable ~unit ~fixed extract =
  try extract ()
  with
  | Invalid_argument m
  when (not fixed) && String.ends_with ~suffix:"does not move with its record placement" m
  ->
    Printf.eprintf "%s: %s\n%!" unit m;
    raise (Cells_fixed unit)

(* The needs of a unit's cell forms hold at the placement [p]: at every trip
   of the relocated loops around (a form moves by fixed slopes, so its least
   value is at a corner of the trips). *)
let check_needs ~unit needs (p : Layer_walk.placement) =
  List.iter
    (fun form ->
      let x, slopes = form_at ~label:unit form p in
      let least = List.fold_left2 (fun x (_, n) (_, s) -> x + min 0 (s * (n - 1))) x p.trips slopes in
      if least < 0 then begin
        Printf.eprintf "%s: a source cell's index truncates at a record placement\n%!" unit;
        raise (Cells_fixed unit)
      end)
    needs

(* Register a unit's events with its cells at the placement [p]: [record_id]
   names every other record, [cell_of] gives a record's cell (kind, form). *)
let register_placed cells lp ~label ~unit ~fixed ~needs ~durations ~is_local ~record_id ~cell_of
    (p : Layer_walk.placement) events =
  check_needs ~unit needs p;
  let found = ref [] in
  let record_id r =
    match cell_of r with
    | Some (kind, form) ->
        found := (r, kind, form) :: !found;
        cell_record cells ~label ~kind form p
    | None -> record_id r
  in
  let positions = Hashtbl.create 16 in
  let iid =
    try Unit_forms.register lp ~label ~durations ~is_local ~record_id ~positions events
    with
    | Invalid_argument m when (not fixed) && !found <> [] && String.ends_with ~suffix:"are named alike" m ->
      Printf.eprintf "%s: two of its source cells are one cell at a record placement\n%!" unit;
      raise (Cells_fixed unit)
  in
  Hashtbl.replace cells.forms iid
    ( unit,
      List.filter_map
        (fun (r, kind, form) -> Option.map (fun place -> (place, kind, form)) (Hashtbl.find_opt positions r))
        !found,
      needs,
      p );
  iid

(* The instance [j] (the extracted instance [base], or a copy of it on other
   wires) on the placement [p]. *)
let place cells lp ~base j (p : Layer_walk.placement) =
  match Hashtbl.find cells.forms base with
  (* no cells, at its own placement: the instance itself, as the table would give *)
  | _, [], [], registered_at when p = registered_at -> j
  | _ -> (
      let key = (Hashtbl.hash_param 256 1024 (j, p), (j, p)) in
      match Hashtbl.find_opt cells.placed key with
      | Some i -> i
      | None ->
          let unit, positions, needs, registered_at = Hashtbl.find cells.forms base in
          check_needs ~unit needs p;
          let changes =
            List.map
              (fun (place, kind, form) -> (place, cell_record cells ~label:unit ~kind form p))
              positions
          in
          let i =
            if p = registered_at then j
            else
              try Unit_forms.with_records lp j changes
              with Gap_floor.Named_alike _ ->
                Printf.eprintf "%s: two of its source cells are one cell at a record placement\n%!" unit;
                raise (Cells_fixed unit)
          in
          Hashtbl.add cells.placed key i;
          i)

(* A class of a relocated loop: the cells of one kind that move with the loop
   by one slope and with the loops around it by the same slopes. [c_points]:
   its cells that move with no loop inside (at the first trips, taken to the
   least cell when the slope is negative); [c_children]: its classes of the
   loops inside; [c_lo, c_hi]: the range of one trip of the loop, the loops
   inside over all their trips; [c_fits]: that range is narrower than the
   stride, so the trips of the loop are apart. *)
type cell_class = {
  c_loop : int;
  c_trips : int;
  c_stride : int;
  mutable c_points : int list;
  mutable c_children : cell_class list;
  mutable c_lo : int;
  mutable c_hi : int;
  c_set : (int, unit) Hashtbl.t;
  c_residues : (int, int list) Hashtbl.t;
  mutable c_fits : bool;
}

(* The relocated loops whose moved cells are not theirs alone. A cell that
   moves with the loops L1 .. Lk around its unit (outermost first), by the
   slopes s1 .. sk, with the cell b at their first trips, is the cells
   b + s1 t1 + .. + sk tk over the trips; it is a record of Lk's frame, fresh
   at each trip of Lk. That is exact when these cells are distinct at distinct
   trips, and are cells of no other name of the plan. Checked class by class:
   (0) a cell moves with every relocated loop around the innermost one it
       moves with (else it is the same cell at each trip of a loop around,
       and the loops inside that one are not relocated);
   (1) in a class with no loop inside, no two cells are a multiple of the
       stride apart within the trips' reach;
   (2) in a class with loops inside, the range of one trip is narrower than
       the stride (else the loops inside are not relocated, and the class is
       checked by (1) in the next plan);
   (3) the ranges two classes of one loop, or of two loops side by side,
       sweep over their trips do not meet;
   (4) no cell named by its index, and inside a class no cell of the loop
       itself, is a cell of a class (of the loops inside): found exactly, by
       taking the cell to its trip's range and looking inside it.
   A unit that reads every source cell at once (`walk wide-parities`) names no
   cell: it reads Program_all, whose marks join those of every program cell,
   the cells of relocated loops' frames included (Unit_forms.program_cell),
   so it orders no loop. [repeated]: loops whose plan runs again on the same
   cells (Layer_walk). The loops to plan again as any other. *)
let verify_cells cells ~repeated =
  let bad = Hashtbl.create 8 in
  let blame loop = Hashtbl.replace bad loop () in
  List.iter blame repeated;
  let push t k v = Hashtbl.replace t k (v :: Option.value ~default:[] (Hashtbl.find_opt t k)) in
  begin
    let classes = Hashtbl.create 64 and roots = Hashtbl.create 4 in
    Hashtbl.iter
      (fun (kind, index, path) () ->
        match List.find_opt (fun (_, _, s) -> s = 0) path with
        | Some _ ->
            (* (0): the loops inside the first loop it does not move with *)
            let rec after = function
              | (_, _, 0) :: rest -> List.iter (fun (loop, _, s) -> if s <> 0 then blame loop) rest
              | _ :: rest -> after rest
              | [] -> ()
            in
            after path
        | None ->
            let least =
              List.fold_left (fun x (_, n, s) -> if s < 0 then x + (s * (n - 1)) else x) index path
            in
            let rec place parent prefix = function
              | [] -> ()
              | ((loop, n, s) as step) :: rest ->
                  let key = (kind, List.rev (step :: prefix)) in
                  let c =
                    match Hashtbl.find_opt classes key with
                    | Some c -> c
                    | None ->
                        let c =
                          {
                            c_loop = loop;
                            c_trips = n;
                            c_stride = abs s;
                            c_points = [];
                            c_children = [];
                            c_lo = max_int;
                            c_hi = min_int;
                            c_set = Hashtbl.create 16;
                            c_residues = Hashtbl.create 16;
                            c_fits = true;
                          }
                        in
                        Hashtbl.add classes key c;
                        (match parent with
                        | Some (q : cell_class) -> q.c_children <- c :: q.c_children
                        | None -> push roots kind c);
                        c
                  in
                  if rest = [] then c.c_points <- least :: c.c_points
                  else place (Some c) (step :: prefix) rest
            in
            place None [] path)
      cells.moved;
    let reach (c : cell_class) = c.c_stride * (c.c_trips - 1) in
    (* (3) over the classes of one level *)
    let apart (cs : cell_class list) =
      let a = Array.of_list (List.map (fun (c : cell_class) -> (c.c_lo, c.c_hi + reach c, c.c_loop)) cs) in
      Array.sort compare a;
      let last = ref None in
      Array.iter
        (fun (lo, hi, loop) ->
          match !last with
          | Some (top, owner) ->
              if lo <= top then begin
                blame loop;
                blame owner
              end;
              if hi > top then last := Some (hi, loop)
          | None -> last := Some (hi, loop))
        a
    in
    (* whether the cell [x] (the loops around the class at their first trips) is a cell of the class *)
    let rec member x (c : cell_class) =
      x >= c.c_lo
      && x <= c.c_hi + reach c
      &&
      if c.c_children = [] then
        match Hashtbl.find_opt c.c_residues (x mod c.c_stride) with
        | Some bs ->
            List.exists
              (fun b -> x >= b && (x - b) mod c.c_stride = 0 && (x - b) / c.c_stride <= c.c_trips - 1)
              bs
        | None -> false
      else if not c.c_fits then true
      else begin
        let r = (x - c.c_lo) mod c.c_stride in
        r <= c.c_hi - c.c_lo
        &&
        let y = c.c_lo + r in
        Hashtbl.mem c.c_set y || List.exists (member y) c.c_children
      end
    in
    let rec settle (c : cell_class) =
      List.iter settle c.c_children;
      List.iter
        (fun b ->
          Hashtbl.replace c.c_set b ();
          push c.c_residues (b mod c.c_stride) b)
        c.c_points;
      c.c_lo <-
        List.fold_left min
          (List.fold_left (fun m (q : cell_class) -> min m q.c_lo) max_int c.c_children)
          c.c_points;
      c.c_hi <-
        List.fold_left max
          (List.fold_left (fun m (q : cell_class) -> max m (q.c_hi + reach q)) min_int c.c_children)
          c.c_points;
      if c.c_children = [] then
        (* (1) *)
        Hashtbl.iter
          (fun _ bs ->
            let a = Array.of_list bs in
            Array.sort Int.compare a;
            for i = 1 to Array.length a - 1 do
              if a.(i) - a.(i - 1) <= reach c then blame c.c_loop
            done)
          c.c_residues
      else begin
        (* (2) *)
        c.c_fits <- c.c_hi - c.c_lo < c.c_stride;
        if not c.c_fits then List.iter (fun (q : cell_class) -> blame q.c_loop) c.c_children;
        apart c.c_children;
        (* (4) inside the class *)
        List.iter
          (fun b -> List.iter (fun (q : cell_class) -> if member b q then blame q.c_loop) c.c_children)
          c.c_points
      end
    in
    let globals = Hashtbl.create 4 in
    Hashtbl.iter (fun (kind, index) () -> push globals kind index) cells.global;
    Hashtbl.iter
      (fun kind (cs : cell_class list) ->
        List.iter settle cs;
        apart cs;
        (* (4) for the cells named by their index *)
        match Hashtbl.find_opt globals kind with
        | None -> ()
        | Some l ->
            let g = Array.of_list l in
            Array.sort Int.compare g;
            List.iter
              (fun (c : cell_class) ->
                let rec first l r =
                  if l >= r then l
                  else
                    let mid = (l + r) / 2 in
                    if g.(mid) < c.c_lo then first (mid + 1) r else first l mid
                in
                let i = ref (first 0 (Array.length g)) and top = c.c_hi + reach c in
                while !i < Array.length g && g.(!i) <= top do
                  if member g.(!i) c then blame c.c_loop;
                  incr i
                done)
              cs)
      roots
  end;
  List.sort compare (Hashtbl.fold (fun loop () acc -> loop :: acc) bad [])

(* Plan a stage until its relocated loops are sound and its placed units are
   placeable: [attempt ~fixed ~still] plans with the units of [fixed]
   extracted at their own cells and the loops of [still] (gadget, binder)
   walked trip by trip, and returns the plan's relocated loops. *)
let rec plan_cells ?(fixed = []) ?(still = []) cells attempt =
  reset_cells cells;
  match attempt ~fixed ~still with
  | exception Cells_fixed unit ->
      if List.mem unit fixed then fail ("the source cells of " ^ unit ^ " cannot be told apart");
      Printf.eprintf "the source cells of %s are extracted at their own indices\n%!" unit;
      plan_cells ~fixed:(unit :: fixed) ~still cells attempt
  | r, (relocated : (int * (string * string)) list), repeated -> (
      (* a loop that was tried and then walked trip by trip left cells that are in no plan *)
      match
        List.sort_uniq compare
          (List.filter_map (fun l -> List.assoc_opt l relocated) (verify_cells cells ~repeated))
      with
      | [] -> (r, fixed, still, List.length relocated)
      | keys ->
          if List.for_all (fun k -> List.mem k still) keys then
            fail "a relocated loop of the plan is not found";
          List.iter
            (fun (g, v) ->
              Printf.eprintf
                "loop %s of %s is planned as any other loop: its source cells are not its own at every trip\n\
                 %!"
                v g)
            keys;
          plan_cells ~fixed ~still:(keys @ still) cells attempt)

(* The unit whose cells a refusal names: a gadget, or the gadget that owns a run. *)
let unit_of label = match String.rindex_opt label '#' with Some i -> String.sub label 0 i | None -> label

(* What a report says of a stage's source cells. *)
let cells_summary cells ~fixed ~still ~relocated =
  [
    ( "source_cells",
      `Assoc
        [
          ("cells_named_by_their_index", `Int (Hashtbl.length cells.global));
          ("relocated_loops", `Int relocated);
          ("cells_of_relocated_loops", `Int (Hashtbl.length cells.moved));
          ("loops_walked_trip_by_trip", `List (List.map (fun (g, v) -> `String (g ^ ":" ^ v)) still));
          ("units_extracted_at_their_own_cells", `List (List.map (fun s -> `String s) fixed));
        ] );
  ]

let base_name n =
  let cut c n = match String.index_opt n c with Some i -> String.sub n 0 i | None -> n in
  cut '@' (cut '#' n)

(* [local_ticks]: the summed lifetime of the wires private to their unit (the
   fresh PPM qubits; the logical ancilla blocks of a QEC program). *)
type result = {
  ticks : int;
  counts : (string * Z.t) list;
  local_ticks : Z.t;
  json : Yojson.Safe.t;
  plan : Layer_walk.execution_plan;
}

(* A planned stage: its plan and the summary fields of planning; the units are
   in the walker. [cache] (file, key) stores it after planning and reloads it
   when the key matches, so a restart or a later check does not plan again; the
   key is the caller's digest of the executable, program, inputs and services. *)
type planned = { p_plan : Layer_walk.execution_plan; p_extra : (string * Yojson.Safe.t) list }

let planned ?cache (lp : Unit_forms.t) (plan_stage : unit -> planned) =
  let load (path, key) =
    if not (Sys.file_exists path) then None
    else
      let ch = open_in_bin path in
      Fun.protect
        ~finally:(fun () -> close_in ch)
        (fun () ->
          let (k : string) = Marshal.from_channel ch in
          if k <> key then None
          else begin
            let (s : Longest_path.snapshot) = Marshal.from_channel ch in
            let (p : planned) = Marshal.from_channel ch in
            Longest_path.restore lp s;
            Printf.eprintf "plan loaded from %s\n%!" path;
            Some p
          end)
  in
  match Option.bind cache load with
  | Some p -> p
  | None ->
      let p = plan_stage () in
      (match cache with
      | Some (path, key) ->
          let ch = open_out_bin (path ^ ".tmp") in
          Marshal.to_channel ch key [];
          Marshal.to_channel ch (Longest_path.snapshot lp) [];
          Marshal.to_channel ch p [];
          close_out ch;
          (try Sys.remove path with _ -> ());
          Sys.rename (path ^ ".tmp") path
      | None -> ());
      p

(* Walk a planned stage. A plan refused because a gadget calls itself between
   two uses of a record of its frame (Frame_checks.check_frames) is refused in
   the layer's words: [record] names a record of a frame, and [statements]
   gives the statements of a run of statements, where the stage was planned
   here (a plan loaded from a file has the runs' labels only). *)
let walk_planned ?record ?statements lp (pl : planned) =
  try Longest_path.run lp pl.p_plan
  with Frame_checks.Frame_crossed c -> fail (Frame_checks.crossing_text ?record ?statements c)

let summary (lp : Unit_forms.t) extra =
  `Assoc
    ([
       ("unit_forms", `Int (Hashtbl.length lp.forms));
       ("unit_instances", `Int (Hashtbl.length lp.instances));
       ("unit_applications_computed", `Int lp.applied);
       ("memo_hits", `Int lp.memo_hits);
       ("certificates_checked", `Int lp.checked);
       ("certificates", `Int (Hashtbl.length lp.certificates));
       ("longest_unit_alone_ticks", `Int lp.d_max);
     ]
    @ extra)

(* .prog: Toffoli services by timed macro (innermost on the gadget stack). *)
(* The program's declared parameters: their input values, hidden when the input
   does not fit the machine integers. *)
let program_globals ~point ~unknown_tables params =
  List.filter_map
    (fun v ->
      match List.assoc_opt v point with
      | Some n -> Some (v, Event_index.Known (Event_index.const n))
      | None -> if List.mem v unknown_tables then Some (v, Event_index.Hidden) else None)
    params

(* [wide_parity]: `walk wide-parities` (Prog_events.extract). *)
let prog ?cache ?wide_parity ?(decompose = []) ?(split = []) ~(lp : Unit_forms.t)
    ~(services : Runtime_spec.services) ~(macros : (string * string) list) ~point ~arrays ~unknown_tables
    (file : Prog.prog_file) =
  let names = List.sort_uniq compare (List.map snd macros) in
  let contract, index = pure_contract services names in
  let extended = ref file in
  let uncovered = ref 0 in
  let classify ~stack gate =
    if gate <> "CCX" then 0
    else
      match List.find_map (fun g -> List.assoc_opt (base_name g) macros) stack with
      | Some s -> index s
      | None ->
          incr uncovered;
          0
  in
  let options = { Prog_events.unknown_tables; unitary_only = false; event_limit = 8_000_000; classify } in
  let registered = Hashtbl.create 1024 in
  let cells = new_cells () and fixed_units = ref [] in
  let globals = program_globals ~point ~unknown_tables file.fparams in
  let register (call : Prog_plan.unit_call) placement =
    let k = unit_key (call.gadget, call.arguments) in
    let iid =
      match Hashtbl.find_opt registered k with
      | Some i -> i
      | None ->
          let unit = unit_of call.label in
          let fixed = List.mem unit !fixed_units in
          let table = Event_index.cell_table () in
          let x =
            movable ~unit ~fixed @@ fun () ->
            try
              Prog_events.extract ~globals ~cells:table ~probe:call.probe ?wide_parity options ~arrays
                !extended ~gadget:call.gadget ~arguments:call.arguments
            with Invalid_argument m when m = "source events: event limit exceeded" ->
              raise (Prog_plan.Unit_too_large call.label)
          in
          (* every record of a program is a source cell; a wide parity's names none,
         and only an extraction with [wide_parity] emits it *)
          let wide r = wide_parity <> None && r = Event_index.prog_all_records in
          let cell_of r =
            if wide r then None
            else
              Some
                ( 0,
                  match Hashtbl.find_opt table.cell_forms (r - Event_index.prog_moved_base) with
                  | Some form when r >= Event_index.prog_moved_base -> form
                  | _ -> ([], r) )
          in
          traced
            (call.gadget ^ "("
            ^ String.concat ","
                (List.map
                   (function
                     | Event_index.Value n -> string_of_int n
                     | Withheld_argument -> "?"
                     | Record_origin -> "o"
                     | Placed _ -> "c"
                     | Rebased _ -> "b")
                   call.arguments)
            ^ ")")
            (Array.length x.events);
          let iid =
            register_placed cells lp ~label:call.label ~unit ~fixed ~needs:table.cell_needs
              ~durations:(durations contract x.events)
              ~is_local:(fun _ -> false)
              ~record_id:(fun r -> if wide r then Unit_forms.Program_all else Unit_forms.Program r)
              ~cell_of placement x.events
          in
          Hashtbl.add registered k iid;
          iid
    in
    id_charge (place cells lp ~base:iid (Unit_forms.translate lp iid call.shift) placement)
  in
  let timed = List.map fst macros in
  let pl =
    planned ?cache lp (fun () ->
        (* A run found too large has every loop level walked; a written split, its depth. *)
        let written = split in
        let seen = ref (decompose, split) in
        let (plan, decomposed), fixed, still, relocated =
          plan_cells cells (fun ~fixed ~still ->
              fixed_units := fixed;
              let (plan : Prog_plan.plan), decomposed =
                with_decomposition ~seen ~decompose:(fst !seen) ~split:(snd !seen) ~max_split:1
                  (fun ~decompose ~split ->
                    let split =
                      List.map (fun (g, d) -> (g, if List.mem_assoc g written then d else max_int)) split
                    in
                    keep_gadget_units registered ~is_run:(fun g -> String.contains g '#');
                    reset_cells cells;
                    Prog_plan.plan ~decompose ~split ~fixed_cells:fixed ~no_relocate:still
                      ~on_segments:(fun segs -> extended := { file with fgadgets = file.fgadgets @ segs })
                      ~point ~arrays ~unknown_tables ~timed file ~register)
              in
              ((plan, decomposed), plan.interpreted.relocated, plan.interpreted.repeated))
        in
        if !uncovered > 0 then
          fail (Printf.sprintf "%d Toffolis outside the timed macros have no service" !uncovered);
        {
          p_plan = plan.plan;
          p_extra =
            [
              ("unit_gadgets", `List (List.map (fun s -> `String s) plan.unit_gadgets));
              ("decomposed", `List (List.map (fun s -> `String s) decomposed));
              ("unresolved_branches", `Int plan.interpreted.stats.unknown_branches);
            ]
            @ cells_summary cells ~fixed ~still ~relocated;
        })
  in
  let ticks, counts = walk_planned lp pl in
  let counts, local_ticks = Unit_forms.split_local counts in
  let counts = List.map (fun (k, v) -> (contract.services.(k).name, v)) counts in
  { ticks; counts; local_ticks; plan = pl.p_plan; json = summary lp pl.p_extra }

(* .qppm: every event priced by its kind. *)
let qppm_services =
  [
    "joint_pauli_product_measurement";
    "single_qubit_measurement";
    "measured_outcome_reaction";
    "ccz_state_preparation";
    "t_state_preparation";
    "y_state_preparation";
    "rotation_t_step";
  ]

let qppm_service = function
  | "M" -> Some "joint_pauli_product_measurement"
  | "M1" -> Some "single_qubit_measurement"
  | "settle" -> Some "measured_outcome_reaction"
  | "prep:CCZ" | "prep:AutoCCZ" -> Some "ccz_state_preparation"
  | "prep:T" -> Some "t_state_preparation"
  | "prep:Y" -> Some "y_state_preparation"
  | "rot:T" -> Some "rotation_t_step"
  | "frame" | "parity" -> None
  | g -> fail ("unpriced PPM event kind " ^ g)

(* PPM records (Ppm_events.ppm_extract): a source record is the program's;
   an outcome of the call frame a run of statements belongs to (frame 1 of the
   run) is a record of its gadget's frame, fresh at each call, and the run's
   outcomes are named in runs of consecutive indices, each run as one record
   (naming several records alike only adds dependencies; a table write's row
   then names two runs, not two records per cell); an outcome of a unit
   gadget's frames lives inside the unit; the frame record of a data wire is
   that wire's (moved with it), an ancilla's is local. *)
let ppm_record_id ~owner (events : Prog_events.event array) =
  let index r = (r lsr 3) land ((1 lsl 33) - 1) and reg r = if r land 7 = 3 then 1 else 0 in
  let own r = (r land 7 = 2 || r land 7 = 3) && Event_services.record_frame r = Some 1 in
  let runs = Hashtbl.create 64 in
  if owner <> None then begin
    let seen = [| Hashtbl.create 64; Hashtbl.create 64 |] in
    let see r = if own r then Hashtbl.replace seen.(reg r) (index r) () in
    Array.iter
      (fun (e : Prog_events.event) ->
        Array.iter see e.reads;
        Array.iter see e.writes)
      events;
    Array.iteri
      (fun g t ->
        let rec go = function
          | [] -> ()
          | lo :: rest ->
              let rec extend hi = function
                | k :: rest when k = hi -> extend (hi + 1) rest
                | rest -> (hi, rest)
              in
              let hi, rest = extend (lo + 1) rest in
              for k = lo to hi - 1 do
                Hashtbl.replace runs (g, k) (lo, hi)
              done;
              go rest
        in
        go (List.sort Int.compare (Hashtbl.fold (fun k () acc -> k :: acc) t [])))
      seen
  end;
  fun r ->
    match r land 7 with
    | 0 | 1 -> Unit_forms.Program r
    | 2 | 3 -> (
        match owner with
        | Some o when own r ->
            let lo, hi = Hashtbl.find runs (reg r, index r) in
            Unit_forms.Run (o, reg r, lo, hi)
        | _ -> Unit_forms.Local)
    | 4 ->
        let w = r lsr 3 in
        if w land 1 = 0 then Unit_forms.Wire_frame w else Unit_forms.Local
    | 5 -> Unit_forms.Program_all
    | _ -> fail "an unknown PPM record kind"

(* [wide_parity]: `walk wide-parities` (Ppm_events.ppm_extract). [one_record]:
   `walk one-record <root>` (Qppm_plan.one_record_gadgets), checked before
   planning (Qppm_plan.one_record_check). Two variations serve the
   regressions and nothing else: [one_record_skip] leaves one gadget of the
   subtree out of the merge (a broken merge, which must be caught), and
   [one_record_keep_cut] plans as without the option (the subtree's formals
   still place records) while the extraction merges, so the merged walk and
   the exact walk have the same cut. *)
let qppm ?cache ?wide_parity ?free_table_indices ?(decompose = []) ?(split = []) ?one_record ?one_record_skip
    ?(one_record_keep_cut = false) ~(lp : Unit_forms.t) ~(services : Runtime_spec.services) ~timed ~point
    ~arrays ~unknown_tables (file : Qppm_ast.qppm_file) =
  let merged =
    match one_record with Some root -> Qppm_plan.one_record_gadgets file root | None -> Qppm_plan.SS.empty
  in
  (* a run's label is its owner's name and '#' *)
  let owner_of g = match String.index_opt g '#' with Some i -> String.sub g 0 i | None -> g in
  let used = match one_record_skip with Some g -> Qppm_plan.SS.remove g merged | None -> merged in
  let one_record_of =
    if one_record = None then None else Some (fun g -> Qppm_plan.SS.mem (owner_of g) used)
  in
  let contract, index = pure_contract services qppm_services in
  let classify g = match qppm_service g with Some n -> index n | None -> 0 in
  let extended = ref file in
  let registered = Hashtbl.create 1024 in
  (* Runs extracted once per relocation key (marshalled, so the hash reads all
     of it): the instance and its lowest data qubit. *)
  let relocated = Hashtbl.create 1024 in
  let cells = new_cells () and fixed_units = ref [] in
  let relocation_key (call : Qppm_plan.unit_call) k = (call.gadget, Marshal.to_string k []) in
  let globals = program_globals ~point ~unknown_tables file.params in
  let register key (call : Qppm_plan.unit_call) placement =
    let base, on =
      match call.relocation with
      | Some (k, low) when Hashtbl.mem relocated (relocation_key call k) ->
          let iid, low0 = Hashtbl.find relocated (relocation_key call k) in
          (iid, Unit_forms.translate lp iid (2 * (low - low0 + call.shift)))
      | _ ->
          let owner =
            match key with
            | Qppm_plan.Unit_segment _ -> Some (String.sub call.label 0 (String.rindex call.label '#'))
            | Qppm_plan.Unit_gadget _ -> None
          in
          let k = unit_key (call.gadget, call.arguments) in
          let iid =
            match Hashtbl.find_opt registered k with
            | Some i -> i
            | None ->
                let unit = unit_of call.label in
                let fixed = List.mem unit !fixed_units in
                let table = Event_index.cell_table () in
                let x =
                  movable ~unit ~fixed @@ fun () ->
                  try
                    Ppm_events.ppm_extract ~globals ?wide_parity ?one_record:one_record_of ~cells:table
                      ~rotations:true ~event_limit:8_000_000 ~unknown_tables ~arrays ~classify !extended
                      ~gadget:call.gadget ~arguments:call.arguments
                  with Invalid_argument m when m = "source events: PPM event limit exceeded" ->
                    raise (Qppm_plan.Unit_too_large call.label)
                in
                traced call.gadget (Array.length x.events);
                (* a source record, raw or settled (Event_services.source_record): its cell *)
                let cell_of r =
                  if r land 7 > 1 then None
                  else begin
                    let payload = r lsr 3 in
                    let index = payload lsr 1 and kind = (r land 1) + (2 * (payload land 1)) in
                    Some
                      ( kind,
                        match Hashtbl.find_opt table.cell_forms (index - Event_index.ppm_moved_base) with
                        | Some form when index >= Event_index.ppm_moved_base -> form
                        | _ -> ([], index) )
                  end
                in
                let iid =
                  register_placed cells lp ~label:call.label ~unit ~fixed ~needs:table.cell_needs
                    ~durations:(durations contract x.events) ~is_local:Event_services.ppm_ancilla
                    ~record_id:(ppm_record_id ~owner x.events) ~cell_of placement x.events
                in
                Hashtbl.add registered k iid;
                iid
          in
          Option.iter
            (fun (k, low) -> Hashtbl.replace relocated (relocation_key call k) (iid, low))
            call.relocation;
          (* Data qubit q is wire 2q: a shift of s qubits moves wires by 2s. *)
          (iid, Unit_forms.translate lp iid (2 * call.shift))
    in
    id_charge (place cells lp ~base on placement)
  in
  let pl =
    planned ?cache lp (fun () ->
        let checked =
          Option.map
            (fun root ->
              let calls, compared = Qppm_plan.one_record_check ~point ~arrays ~unknown_tables file root in
              Printf.eprintf
                "one-record %s: %d gadgets, %d calls from outside, %d outside record indices apart\n%!" root
                (Qppm_plan.SS.cardinal merged) calls compared;
              ( "one_record",
                `Assoc
                  [
                    ("root", `String root);
                    ("gadgets", `List (List.map (fun g -> `String g) (Qppm_plan.SS.elements merged)));
                    ("calls", `Int calls);
                    ("outside_record_indices", `Int compared);
                  ] ))
            one_record
        in
        let seen = ref (decompose, split) in
        let (plan, decomposed), fixed, still, moved =
          plan_cells cells (fun ~fixed ~still ->
              fixed_units := fixed;
              let (plan : Qppm_plan.plan), decomposed =
                with_decomposition ~seen ~decompose:(fst !seen) ~split:(snd !seen) ~max_split:16
                  (fun ~decompose ~split ->
                    keep_gadget_units registered ~is_run:(fun g -> String.contains g '#');
                    Hashtbl.reset relocated;
                    reset_cells cells;
                    Qppm_plan.plan ~decompose ~split ~fixed_cells:fixed ~no_relocate:still
                      ~one_record:(if one_record_keep_cut then Qppm_plan.SS.empty else used)
                      ~on_segments:(fun segs -> extended := { file with gadgets = file.gadgets @ segs })
                      ~point ~arrays ~unknown_tables ~timed file ~register)
              in
              ((plan, decomposed), plan.interpreted.relocated, plan.interpreted.repeated))
        in
        {
          p_plan = plan.plan;
          p_extra =
            [
              ("unit_gadgets", `List (List.map (fun s -> `String s) plan.unit_gadgets));
              ("decomposed", `List (List.map (fun s -> `String s) decomposed));
              ("unresolved_branches", `Int plan.interpreted.stats.unknown_branches);
            ]
            @ Option.to_list checked
            @ cells_summary cells ~fixed ~still ~relocated:moved;
        })
  in
  (* an outcome of a run's frame: register 0 as measured, register 1 as settled *)
  let record : Unit_forms.record_key -> string option = function
    | K_run (_, reg, lo, hi) ->
        Some
          (Printf.sprintf "%s %s"
             (if hi = lo + 1 then Printf.sprintf "m[%d]" lo else Printf.sprintf "m[%d] to m[%d]" lo (hi - 1))
             (if reg = 1 then "as settled" else "as measured"))
    | _ -> None
  in
  let statements label =
    match List.find_opt (fun (g : Qppm_ast.gadget) -> g.gname = label) !extended.gadgets with
    | Some g -> ( try Ppmc.render_body 0 g.gbody with _ -> [])
    | None -> []
  in
  let ticks, counts = walk_planned ~record ~statements lp pl in
  let counts, local_ticks = Unit_forms.split_local counts in
  let counts = List.map (fun (k, v) -> (contract.services.(k).name, v)) counts in
  let census = Qppm_plan.census ?free_table_indices ~point ~arrays ~unknown_tables !extended in
  let get k l = Option.value ~default:Z.zero (List.assoc_opt k l) in
  List.iter
    (fun (kind, service) ->
      if not (Z.equal (get kind census) (get service counts)) then
        fail
          (Printf.sprintf "%s: census %s, scheduled %s" kind
             (Z.to_string (get kind census))
             (Z.to_string (get service counts))))
    [ ("prep:T", "t_state_preparation"); ("rot:T", "rotation_t_step") ];
  if
    not
      (Z.equal
         (Z.add (get "prep:CCZ" census) (get "prep:AutoCCZ" census))
         (get "ccz_state_preparation" counts))
  then fail "CCZ preparations differ from the census";
  {
    ticks;
    counts;
    local_ticks;
    plan = pl.p_plan;
    json =
      summary lp
        (pl.p_extra @ [ ("census", `Assoc (List.map (fun (k, v) -> (k, `String (Z.to_string v))) census)) ]);
  }

(* .qec: merges and extractions take their rounds, readouts their rounds,
   decodes the reaction, magic-state production its latency; requests,
   preparations, frames and parities take no time. Data blocks are program
   wires, and their Pauli frame records move with them; a source cell is the
   program's; the bands of a run of statements are its gadget's frame's
   (Qec_events.qec_extract ~record_names); every other record and every
   logical ancilla lives inside its unit. A logical ancilla used in one unit
   and allocated in another is refused: nothing would order the two. *)
let qec_names = [ "syndrome_round"; "readout_round"; "decode_reaction"; "magic_state_production" ]

let qec ?cache ?wide_parity ?wide_inputs ?(decompose = []) ?(loop_runs = false) ?(shared_calls = false)
    ~(lp : Unit_forms.t) ~(services : Runtime_spec.services) ~timed ~point ~arrays ~unknown_tables
    (file : Qec_ast.qec_file) =
  let contract, index = pure_contract services qec_names in
  let tick name = contract.services.(index name).ticks in
  let duration gate =
    let kind, _, _, r = Qec_plan.gate_parts gate in
    match kind with
    | "merge" | "extract" -> r * tick "syndrome_round"
    | "readout" -> r * tick "readout_round"
    | "decode" -> tick "decode_reaction"
    | "magic" -> tick "magic_state_production"
    | _ -> 0
  in
  (* Events are counted by kind; a CCZ or AutoCCZ request is its own class, so
     the requests can be compared with the source Toffoli census. *)
  let classify ~template:_ gate =
    let kind, _, _, _ = Qec_plan.gate_parts gate in
    match kind with
    | "merge" | "extract" -> 1
    | "readout" -> 2
    | "decode" -> 3
    | "magic" -> if gate = "magic:CCZ" || gate = "magic:AutoCCZ" then 5 else 4
    | _ -> 0
  in
  (* The program's parameters at the point, for gadget bodies that name them; a
     parameter without a value (Beverland2022's 2,048-bit N) is hidden, as at
     the other layers, and its predicates take both alternatives. *)
  let globals = program_globals ~point ~unknown_tables file.params in
  let blocks = Hashtbl.create 4096 and block_of = Hashtbl.create 4096 in
  let global (fam, block) =
    match Hashtbl.find_opt blocks (fam, block) with
    | Some g -> g
    | None ->
        let g = Hashtbl.length blocks in
        Hashtbl.add blocks (fam, block) g;
        Hashtbl.add block_of g (fam, block);
        g
  in
  (* Runs extracted once per relocation key (marshalled, so the hash reads all
     of it): the instance and its lowest data block; and the instances moved. *)
  let relocated = Hashtbl.create 1024 and moved = Hashtbl.create 1024 in
  let relocation_key key k =
    ((match key with Qec_plan.Unit_segment i -> i | Unit_gadget _ -> -1), Marshal.to_string k [])
  in
  let move iid d =
    if d = 0 then iid
    else
      match Hashtbl.find_opt moved (iid, d) with
      | Some j -> j
      | None ->
          let j =
            Unit_forms.relabel lp iid (fun w ->
                let fam, block = Hashtbl.find block_of (w / 2) in
                2 * global (fam, block + d))
          in
          Hashtbl.add moved (iid, d) j;
          j
  in
  let cells = new_cells () in
  let fixed_units = ref [] in
  let registered = Hashtbl.create 1024 in
  (* A unit gadget with calls inside (a lookup and its table writes) is walked
     through its loops and calls once it has been extracted for more than
     [repeats] distinct arguments at more than [composite_limit] events each:
     its large callees then depend on fewer arguments than it does (not on the
     window's address register), so they are extracted once and shared by every
     window instead of once per window. A large unit extracted for few
     arguments stays whole. *)
  let composite = Hashtbl.create 64 in
  let rec calls (p : Qec_ast.prog) =
    match p with
    | Qec_ast.Call _ -> true
    | Seq (a, b) -> calls a || calls b
    | ForRange (_, _, _, b) | Guard (_, b) -> calls b
    | Skip | Stmt _ -> false
  in
  List.iter
    (fun (g : Qec_ast.gadget) -> if calls g.gbody then Hashtbl.replace composite g.gname ())
    file.gadgets;
  let composite_limit = 1_000_000 and repeats = 16 in
  let large = Hashtbl.create 16 in
  (* the statements of each run of statements, for a refusal that names it *)
  let run_bodies = Hashtbl.create 64 in
  let register key slots segment relocation placement =
    let base, on =
      match relocation with
      | Some (k, low) when Hashtbl.mem relocated (relocation_key key k) ->
          let iid, low0 = Hashtbl.find relocated (relocation_key key k) in
          (iid, move iid (low - low0))
      | _ ->
          let k = unit_key (key, slots) in
          let iid =
            match Hashtbl.find_opt registered k with
            | Some i -> i
            | None ->
                let names = Hashtbl.create 64
                and outside = Hashtbl.create 16
                and record_names = Hashtbl.create 64 in
                let cell_needs = ref [] in
                (* the unit a refusal of its cells names: the gadget, or the gadget that owns the run *)
                let unit =
                  match (key, segment) with
                  | Qec_plan.Unit_gadget n, _ -> n
                  | _, Some (name, _, _) -> unit_of name
                  | _ -> "program"
                in
                let fixed = List.mem unit !fixed_units in
                let label, x =
                  movable ~unit ~fixed @@ fun () ->
                  try
                    match (key, segment) with
                    | _, Some ((name, _, body) as seg) ->
                        Hashtbl.replace run_bodies name body;
                        ( name,
                          Qec_events.qec_extract ?wide_parity ?wide_inputs ~event_limit:8_000_000
                            ~intern_data:true ~data_names:names ~outside ~record_names ~cell_needs
                            ~segment:seg ~globals ~unknown_tables ~arrays ~classify file ~gadget:name
                            ~arguments:[] )
                    | Qec_plan.Unit_gadget n, None ->
                        let x =
                          Qec_events.qec_extract ?wide_parity ?wide_inputs ~event_limit:8_000_000
                            ~intern_data:true ~data_names:names ~outside ~record_names ~cell_needs
                            ~call_values:slots ~globals ~unknown_tables ~arrays ~classify file ~gadget:n
                            ~arguments:[]
                        in
                        if Hashtbl.mem composite n && Array.length x.events > composite_limit then begin
                          let c = 1 + Option.value ~default:0 (Hashtbl.find_opt large n) in
                          Hashtbl.replace large n c;
                          if c > repeats then raise (Qec_plan.Unit_too_large n)
                        end;
                        (n, x)
                    | Qec_plan.Unit_segment _, None -> fail "segment unit without its statements"
                  with
                  | Invalid_argument why
                  when why = "source events: QEC event limit exceeded"
                       && match key with Qec_plan.Unit_gadget _ -> true | _ -> false
                  ->
                    raise
                      (Qec_plan.Unit_too_large (match key with Qec_plan.Unit_gadget n -> n | _ -> "segment"))
                in
                if Hashtbl.length outside > 0 then
                  fail
                    (Printf.sprintf "%s uses %d logical ancillas allocated in another unit" label
                       (Hashtbl.length outside));
                let data w =
                  match Hashtbl.find_opt names w with
                  | Some fb -> 2 * global fb
                  | None -> fail ("unnamed data wire in " ^ label)
                in
                let events =
                  Array.map
                    (fun (e : Prog_events.event) ->
                      { e with quantum = Array.map (fun w -> if w land 1 = 0 then data w else w) e.quantum })
                    x.events
                in
                (* The gadget whose frame a run of statements runs in. *)
                let owner =
                  match key with
                  | Qec_plan.Unit_segment _ -> Some (String.sub label 0 (String.rindex label '#'))
                  | Qec_plan.Unit_gadget _ -> None
                in
                let reg_index = function Qec_ast.CSyn -> 0 | Qec_ast.CRec -> 1 in
                let record_id r : Unit_forms.record_id =
                  match Hashtbl.find_opt record_names r with
                  | Some (Qec_events.Qec_frame w) -> if w land 1 = 0 then Wire_frame (data w) else Local
                  | Some (Qec_band_read (reg, lo, hi)) -> Band_read (Option.get owner, reg_index reg, lo, hi)
                  | Some (Qec_band_write (reg, lo, hi)) -> Band_write (Option.get owner, reg_index reg, lo, hi)
                  | Some Qec_all_sources -> Program_all
                  | Some (Qec_source _ | Qec_cell _) | None -> Local
                in
                (* a source cell: its register and whether it is origin-relative, its form *)
                let cell_of r =
                  match Hashtbl.find_opt record_names r with
                  | Some (Qec_events.Qec_source (c, o, b)) ->
                      Some (((if c then 1 else 0) + if o then 2 else 0), ([], b))
                  | Some (Qec_cell (c, coefficients, zero)) ->
                      Some ((if c then 1 else 0), (coefficients, zero))
                  | _ -> None
                in
                traced label (Array.length events);
                let durations = Array.map (fun (e : Prog_events.event) -> duration e.gate) events in
                let iid =
                  register_placed cells lp ~label ~unit ~fixed ~needs:!cell_needs ~durations
                    ~is_local:(fun w -> w land 1 = 1)
                    ~record_id ~cell_of placement events
                in
                (* A run with a relocation key is found again by that key, which its
         slots decide, and both tables are emptied together when a plan
         restarts: keyed by its slots as well it only takes memory (the
         textbook transform's 2.1 million rotation runs, a third of the
         planner's heap at Textbook's QEC row). *)
                if relocation = None then Hashtbl.add registered k iid;
                iid
          in
          Option.iter (fun (k, low) -> Hashtbl.replace relocated (relocation_key key k) (iid, low)) relocation;
          (iid, iid)
    in
    id_charge (place cells lp ~base on placement)
  in
  let seen = ref (decompose, []) in
  let pl =
    planned ?cache lp (fun () ->
        let (plan, decomposed), fixed, still, relocated =
          plan_cells cells (fun ~fixed ~still ->
              fixed_units := fixed;
              let (plan : Qec_plan.plan), decomposed =
                with_decomposition ~seen ~decompose:(fst !seen) ~max_split:0 (fun ~decompose ~split:_ ->
                    keep_gadget_units registered ~is_run:(function
                      | Qec_plan.Unit_segment _ -> true
                      | _ -> false);
                    Hashtbl.reset relocated;
                    Hashtbl.reset moved;
                    reset_cells cells;
                    Qec_plan.plan ~decompose ~loop_runs ~shared_calls ~fixed_cells:fixed ~no_relocate:still
                      ~point ~arrays ~unknown_tables ~timed file ~register)
              in
              ((plan, decomposed), plan.interpreted.relocated, plan.interpreted.repeated))
        in
        {
          p_plan = plan.plan;
          p_extra =
            [
              ("unit_gadgets", `List (List.map (fun s -> `String s) plan.unit_gadgets));
              ("decomposed", `List (List.map (fun s -> `String s) decomposed));
              ("data_blocks", `Int (Hashtbl.length blocks));
              ("unresolved_branches", `Int plan.interpreted.stats.unknown_branches);
            ]
            @ cells_summary cells ~fixed ~still ~relocated;
        })
  in
  let record : Unit_forms.record_key -> string option = function
    | K_band_read (_, reg, lo, hi) | K_band_write (_, reg, lo, hi) ->
        Some (Printf.sprintf "%s[%d,%d)" (if reg = 0 then "syndrome" else "c") lo hi)
    | _ -> None
  in
  let statements label =
    match Hashtbl.find_opt run_bodies label with
    | Some body -> ( try Qec_print.prog_lines "" 0 body with _ -> [])
    | None -> []
  in
  let ticks, counts = walk_planned ~record ~statements lp pl in
  let counts, local_ticks = Unit_forms.split_local counts in
  let counts =
    List.map
      (fun (k, v) ->
        ( (match k with
          | 1 -> "syndrome_or_merge_rounds_events"
          | 2 -> "readout_events"
          | 3 -> "decode_events"
          | 4 -> "magic_requests_other"
          | 5 -> "magic_requests_ccz"
          | _ -> "ideal_events"),
          v ))
      counts
  in
  { ticks; counts; local_ticks; plan = pl.p_plan; json = summary lp pl.p_extra }
