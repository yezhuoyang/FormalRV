(* Which relocated loops own their moved source cells.

   A cell that moves with the loops L1 .. Lk around its unit (outermost first), by the slopes s1 .. sk, with the
   cell b at their first trips, is the cells b + s1 t1 + .. + sk tk over the trips; it is a record of Lk's
   frame, fresh at each trip of Lk. That is exact when these cells are distinct at distinct trips, and are cells
   of no other name of the plan. Checked class by class:
   (0) a cell moves with every relocated loop around the innermost one it moves with (else it is the same cell
       at each trip of a loop around, and the loops inside that one are not relocated);
   (1) in a class with no loop inside, no two cells are a multiple of the stride apart within the trips' reach;
   (2) in a class with loops inside, the range of one trip is narrower than the stride (else the loops inside
       are not relocated, and the class is checked by (1) in the next plan);
   (3) the ranges two classes of one loop, or of two loops side by side, sweep over their trips do not meet;
   (4) no cell named by its index, and inside a class no cell of the loop itself, is a cell of a class (of the
       loops inside): found exactly, by taking the cell to its trip's range and looking inside it.
   A unit that reads every source cell at once (`walk wide-parities`) names no cell: it reads Program_all, whose
   marks join those of every program cell, the cells of relocated loops' frames included
   (Unit_forms.program_cell), so it orders no loop. *)

(* A class of a relocated loop: the cells of one kind that move with the loop by one slope and with the loops
   around it by the same slopes. *)
type cell_class = {
  loop : int;
  trips : int;
  stride : int;
  mutable points : int list;
      (** its cells that move with no loop inside, at the first trips (at the least cell of a negative slope)
      *)
  mutable inside : cell_class list;  (** its classes of the loops inside *)
  mutable lo : int;  (** [lo, hi]: the range of one trip of the loop, the loops inside over all their trips *)
  mutable hi : int;
  cells : (int, unit) Hashtbl.t;
  residues : (int, int list) Hashtbl.t;  (** the points by their remainder under the stride *)
  mutable fits : bool;  (** the range is narrower than the stride, so the trips are apart *)
}

(* A moved cell: its kind, its index at the first trips, and for each relocated loop around down to the innermost
   one it moves with, outermost first: the loop, its trips and the cell's slope a trip. *)
type moved = int * int * (int * int * int) list

let push table key value =
  Hashtbl.replace table key (value :: Option.value ~default:[] (Hashtbl.find_opt table key))

let new_class loop trips slope =
  {
    loop;
    trips;
    stride = abs slope;
    points = [];
    inside = [];
    lo = max_int;
    hi = min_int;
    cells = Hashtbl.create 16;
    residues = Hashtbl.create 16;
    fits = true;
  }

(* What the trips of the loop add to a cell of the class. *)
let reach c = c.stride * (c.trips - 1)

(* The classes of the outermost loops by the kind of their cells, and check (0). *)
let classes ~blame (moved : (moved, unit) Hashtbl.t) =
  let known = Hashtbl.create 64 and outermost = Hashtbl.create 4 in
  let class_of ~parent kind path (loop, trips, slope) =
    match Hashtbl.find_opt known (kind, path) with
    | Some c -> c
    | None ->
        let c = new_class loop trips slope in
        Hashtbl.add known (kind, path) c;
        (match parent with Some outer -> outer.inside <- c :: outer.inside | None -> push outermost kind c);
        c
  in
  let rec add ~parent kind least around = function
    | [] -> ()
    | step :: inner ->
        let around = step :: around in
        let c = class_of ~parent kind (List.rev around) step in
        if inner = [] then c.points <- least :: c.points else add ~parent:(Some c) kind least around inner
  in
  let rec blame_inside_still = function
    | (_, _, 0) :: inner -> List.iter (fun (loop, _, slope) -> if slope <> 0 then blame loop) inner
    | _ :: inner -> blame_inside_still inner
    | [] -> ()
  in
  Hashtbl.iter
    (fun (kind, index, path) () ->
      if List.exists (fun (_, _, slope) -> slope = 0) path then blame_inside_still path
      else
        let least =
          List.fold_left
            (fun x (_, trips, slope) -> if slope < 0 then x + (slope * (trips - 1)) else x)
            index path
        in
        add ~parent:None kind least [] path)
    moved;
  outermost

(* Check (3) over the classes of one level. *)
let check_apart ~blame classes =
  let swept = Array.of_list (List.map (fun c -> (c.lo, c.hi + reach c, c.loop)) classes) in
  Array.sort compare swept;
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
    swept

(* Whether the cell [x] (the loops around the class at their first trips) is a cell of the class. *)
let rec member x c =
  x >= c.lo
  && x <= c.hi + reach c
  &&
  if c.inside = [] then
    List.exists
      (fun point -> x >= point && (x - point) mod c.stride = 0 && (x - point) / c.stride <= c.trips - 1)
      (Option.value ~default:[] (Hashtbl.find_opt c.residues (x mod c.stride)))
  else
    (not c.fits)
    ||
    let offset = (x - c.lo) mod c.stride in
    offset <= c.hi - c.lo
    &&
    let x = c.lo + offset in
    Hashtbl.mem c.cells x || List.exists (member x) c.inside

(* Check (1): the points of one remainder, in order, are further apart than the trips reach. *)
let check_points ~blame c =
  Hashtbl.iter
    (fun _ points ->
      let sorted = Array.of_list points in
      Array.sort Int.compare sorted;
      for i = 1 to Array.length sorted - 1 do
        if sorted.(i) - sorted.(i - 1) <= reach c then blame c.loop
      done)
    c.residues

(* The ranges of a class and of the classes inside it, with the checks inside the class. *)
let rec settle ~blame c =
  List.iter (settle ~blame) c.inside;
  List.iter
    (fun point ->
      Hashtbl.replace c.cells point ();
      push c.residues (point mod c.stride) point)
    c.points;
  let over_inside pick value first =
    List.fold_left pick (List.fold_left (fun m c -> pick m (value c)) first c.inside) c.points
  in
  c.lo <- over_inside min (fun c -> c.lo) max_int;
  c.hi <- over_inside max (fun c -> c.hi + reach c) min_int;
  if c.inside = [] then check_points ~blame c
  else begin
    (* (2) *)
    c.fits <- c.hi - c.lo < c.stride;
    if not c.fits then List.iter (fun inner -> blame inner.loop) c.inside;
    check_apart ~blame c.inside;
    (* (4) inside the class *)
    List.iter
      (fun point -> List.iter (fun inner -> if member point inner then blame inner.loop) c.inside)
      c.points
  end

(* Check (4) for the cells named by their index, in order. *)
let check_named ~blame named c =
  let rec first_from l r =
    if l >= r then l
    else
      let mid = (l + r) / 2 in
      if named.(mid) < c.lo then first_from (mid + 1) r else first_from l mid
  in
  let top = c.hi + reach c in
  let rec from i =
    if i < Array.length named && named.(i) <= top then begin
      if member named.(i) c then blame c.loop;
      from (i + 1)
    end
  in
  from (first_from 0 (Array.length named))

(* The loops to plan again as any other: those whose moved cells are not theirs alone, and [repeated], whose plan
   runs again on the same cells (Layer_walk). [named]: the cells named by their index (kind, index). *)
let shared ~moved ~(named : (int * int, unit) Hashtbl.t) ~repeated =
  let loops = Hashtbl.create 8 in
  let blame loop = Hashtbl.replace loops loop () in
  List.iter blame repeated;
  let indices = Hashtbl.create 4 in
  Hashtbl.iter (fun (kind, index) () -> push indices kind index) named;
  Hashtbl.iter
    (fun kind classes ->
      List.iter (settle ~blame) classes;
      check_apart ~blame classes;
      let named = Array.of_list (Option.value ~default:[] (Hashtbl.find_opt indices kind)) in
      Array.sort Int.compare named;
      List.iter (check_named ~blame named) classes)
    (classes ~blame moved);
  List.sort compare (Hashtbl.fold (fun loop () loops -> loop :: loops) loops [])
