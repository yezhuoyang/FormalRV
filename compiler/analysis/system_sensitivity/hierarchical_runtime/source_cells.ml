(* The source cells that placed units read and write, and which of them move with a loop. *)

open Runtime_units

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
      string * (int * int * Event_index.form) list * Event_index.form list * Contract_nodes.placement )
    Hashtbl.t;
  placed : (int * (int * Contract_nodes.placement), int) Hashtbl.t;
      (* keyed with a hash of the whole placement *)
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
let form_at ~label (coefficients, zero) (p : Contract_nodes.placement) =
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
let cell_record cells ~label ~kind form (p : Contract_nodes.placement) : Unit_forms.record_id =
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
let check_needs ~unit needs (p : Contract_nodes.placement) =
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
    (p : Contract_nodes.placement) events =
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
let place cells lp ~base j (p : Contract_nodes.placement) =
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
