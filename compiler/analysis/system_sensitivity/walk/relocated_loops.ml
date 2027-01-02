(* The loops whose trips do the same work on other cells.  Inside such a loop a unit is told where its cells
   are at the first trip, and by how much they move with each trip ([Contract_nodes.Computed_placed]), so that
   one walk of the body can stand for all trips. *)

open Formalrv_compile
open Contract_nodes

(* A placement that is not `value + slope * trip` over the trips: the loop is then walked as any other. *)
exception Unmovable

type loop = { number : int; trips : int; mutable trip : int  (** the one being walked, from 0 *) }

(* A name or an expression moves by these amounts a trip, by the number of the loop, in increasing order. *)
type slopes = (int * int) list

(* What makes a loop met again the same loop: the loops around it, its trips, and where its binder and every
   name that places a cell of its body are at the first trips, with their slopes. *)
type identity = int list * int * (string * int option * slopes) list

type t = {
  values : Walk_values.t;
  mutable around : loop list;  (** the relocated loops being walked, innermost first *)
  mutable moving : (string * slopes) list;  (** the names of the gadget being walked that move *)
  mutable relocated : (int * (string * string)) list;
      (** one entry for each run of a loop: its number, its gadget and its binder *)
  mutable repeated : int list;  (** loops that ran twice on the same cells *)
  mutable count : int;
  numbers : (int * identity, int) Hashtbl.t Node_cache.t;
  last_run : (int, int list) Hashtbl.t;  (** the trips around a loop at its last run *)
}

let create (values : Walk_values.t) : t =
  {
    values;
    around = [];
    moving = [];
    relocated = [];
    repeated = [];
    count = 0;
    numbers = Node_cache.create 64;
    last_run = Hashtbl.create 64;
  }

(* ---- Slopes ---- *)

(* c x + d y, without the entries that cancel *)
let rec mix c (x : slopes) d (y : slopes) : slopes =
  let cons (i, k) rest = if k = 0 then rest else (i, k) :: rest in
  match (x, y) with
  | [], y -> List.fold_right (fun (j, l) rest -> cons (j, d * l) rest) y []
  | x, [] -> List.fold_right (fun (i, k) rest -> cons (i, c * k) rest) x []
  | (i, k) :: xs, (j, l) :: ys ->
      if i < j then cons (i, c * k) (mix c xs d y)
      else if j < i then cons (j, d * l) (mix c x d ys)
      else cons (i, (c * k) + (d * l)) (mix c xs d ys)

let scale c x = mix c x 0 []

(* A sum over the loops that [slopes] names *)
let over_loops (t : t) (slopes : slopes) (term : loop -> int -> int) : int =
  let add sum (number, slope) = sum + term (List.find (fun l -> l.number = number) t.around) slope in
  List.fold_left add 0 slopes

(* A value at the trips being walked, taken back to the first trips *)
let at_first (t : t) (slopes : slopes) (value : int) : int =
  value - over_loops t slopes (fun l s -> s * l.trip)

(* A truncated difference is exact when it keeps one sign over all the trips: it is then the plain difference,
   or zero, throughout.  Its least and greatest values are at the corners of the trips. *)
let difference (t : t) (slopes : slopes) (now : int) : slopes option =
  let first = at_first t slopes now in
  let extreme pick = first + over_loops t slopes (fun l s -> pick 0 (s * (l.trips - 1))) in
  if extreme min >= 0 then Some slopes else if extreme max <= 0 then Some [] else None

(* The slopes of an expression: at every trip of every loop, it is its value at the first trips plus, for each
   loop, the slope times the trip.  [None] when that is not shown.  Sums, and products by a value that does
   not move, are exact; any other operation only when nothing in it moves. *)
let rec slope (t : t) env (e : Gexpr.idx) : slopes option =
  let still es = if List.for_all (fun e -> slope t env e = Some []) es then Some [] else None in
  if t.moving = [] then Some []
  else
    match e with
    | Lit _ -> Some []
    | Var x -> Some (Option.value ~default:[] (List.assoc_opt x t.moving))
    | Add (a, b) -> (
        match (slope t env a, slope t env b) with Some x, Some y -> Some (mix 1 x 1 y) | _ -> None)
    | Sub (a, b) -> (
        match (slope t env a, slope t env b) with
        | Some [], Some [] -> Some []
        | Some x, Some y -> (
            match (Walk_values.known t.values env a, Walk_values.known t.values env b) with
            | Some va, Some vb -> difference t (mix 1 x (-1) y) (va - vb)
            | _ -> None)
        | _ -> None)
    | Mul (a, b) -> (
        match (slope t env a, slope t env b) with
        | Some [], Some [] -> Some []
        | Some [], Some y -> Option.map (fun va -> scale va y) (Walk_values.known t.values env a)
        | Some x, Some [] -> Option.map (fun vb -> scale vb x) (Walk_values.known t.values env b)
        | _ -> None)
    | Pow (a, b) | Div (a, b) | Mod (a, b) | Sum (_, a, b) -> still [ a; b ]
    | Arr (_, a) | TableMax (_, a) -> still [ a ]
    | IfLt (a, b, c, d) -> still [ a; b; c; d ]
    | RecBand (a, b, c) -> still [ a; b; c ]

let moved_slope (t : t) env (e : Gexpr.idx) : slopes =
  match slope t env e with Some slopes -> slopes | None -> raise Unmovable

(* Where a unit's cells are *)
let placement (t : t) env (cells : Gexpr.idx list) : placement =
  let cell e =
    let slopes = if t.around = [] then [] else moved_slope t env e in
    (Option.map (at_first t slopes) (Walk_values.natural t.values env e), slopes)
  in
  { cells = List.map cell cells; trips = List.rev_map (fun l -> (l.number, l.trips)) t.around }

(* ---- Runs ---- *)

(* A loop that runs again at the same trips of the loops around it runs on the same cells. *)
let ran (t : t) (number : int) : unit =
  let trips = List.map (fun l -> l.trip) t.around in
  if Hashtbl.find_opt t.last_run number = Some trips then t.repeated <- number :: t.repeated
  else Hashtbl.replace t.last_run number trips

(* The runs since [relocated] was [mark] *)
let since (t : t) mark =
  let rec go entries =
    if entries == mark then [] else match entries with entry :: rest -> entry :: go rest | [] -> []
  in
  go t.relocated

(* Met again at another trip of the loops around it, a loop is the same loop, on cells that move. *)
let number (t : t) (body : node) (identity : identity) : int =
  let numbers =
    match Node_cache.find_opt t.numbers body with
    | Some numbers -> numbers
    | None ->
        let numbers = Hashtbl.create 4 in
        Node_cache.add t.numbers body numbers;
        numbers
  in
  let key = (Hashtbl.hash_param 256 1024 identity, identity) in
  match Hashtbl.find_opt numbers key with
  | Some number -> number
  | None ->
      t.count <- t.count + 1;
      Hashtbl.add numbers key t.count;
      t.count

(* Runs [f] where the names that move are [moving]. *)
let with_moving (t : t) moving (f : unit -> 'a) : 'a =
  let outer = t.moving in
  t.moving <- moving;
  Fun.protect ~finally:(fun () -> t.moving <- outer) f

(* Each relocated loop once, in the order of the first runs *)
let all (t : t) : (int * (string * string)) list =
  let seen = Hashtbl.create 16 in
  let first (number, _) =
    let first = not (Hashtbl.mem seen number) in
    Hashtbl.replace seen number ();
    first
  in
  List.filter first (List.rev t.relocated)
