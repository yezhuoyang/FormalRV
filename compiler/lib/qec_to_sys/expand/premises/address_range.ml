(* The least and the largest value of an address over the loops around it, and sets of the ranges found. *)

open Gexpr

(** A loop: its index, its least start and its largest end. *)
type loop = { index : string; start : idx; past : idx }

(* Whether [e] grows ([up]) or shrinks (not [up]) with [v]. In a truncated difference the subtrahend goes the other
   way. *)
let rec monotone ~(up : bool) (v : string) (e : idx) : bool =
  let free x = not (mentions v x) in
  free e
  ||
  match e with
  | Var _ -> up
  | Add (a, b) -> monotone ~up v a && monotone ~up v b
  | Mul (a, b) -> (free a && monotone ~up v b) || (free b && monotone ~up v a)
  | Sub (a, b) -> monotone ~up v a && monotone ~up:(not up) v b
  | Div (a, b) -> free b && monotone ~up v a
  | Pow (Lit b, x) when b >= 1 -> monotone ~up v x
  | _ -> false

(** The least and the largest value of [e] over [loops], each index at one end of its range. [Error v]: [e]
    neither grows nor shrinks with the index [v]. *)
let extremes (loops : loop list) (e : idx) : (idx * idx, string) result =
  let rec go least largest = function
    | [] -> Ok (fold (subst_env (List.rev least) e), fold (subst_env (List.rev largest) e))
    | { index; start; past } :: rest ->
        let last = fold (Sub (past, Lit 1)) in
        let at low high = go ((index, low) :: least) ((index, high) :: largest) rest in
        if not (mentions index e) then go least largest rest
        else if monotone ~up:true index e then at start last
        else if monotone ~up:false index e then at last start
        else Error index
  in
  go [] [] loops

(* The terms of a sum with their factors, and its number. A truncated difference is one term. *)
let rec sum (e : idx) : (idx * int) list * int =
  match fold e with
  | Lit c -> ([], c)
  | Add (a, b) ->
      let x, c = sum a and y, d = sum b in
      (x @ y, c + d)
  | Mul (Lit k, x) | Mul (x, Lit k) ->
      let terms, c = sum x in
      (List.map (fun (t, j) -> (t, k * j)) terms, k * c)
  | t -> ([ (t, 1) ], 0)

let gathered (terms : (idx * int) list) : (idx * int) list =
  let add terms (t, k) =
    (t, k + Option.value ~default:0 (List.assoc_opt t terms)) :: List.remove_assoc t terms
  in
  List.filter (fun (_, k) -> k <> 0) (List.fold_left add [] terms)

(* The least and the largest that [x] less [y] can be, as integers, whatever their variables are. [None]: their forms
   do not say. Equal terms cancel; what is left are truncated differences, compared by their parts. *)
let rec difference (x : idx) (y : idx) : (int * int) option =
  let x, c = sum x and y, d = sum y in
  let rec pair (least, largest) = function
    | [] -> Some (least, largest)
    | (t, k) :: rest ->
        let partner (t', k') = if k' = -k then Option.map (fun b -> (t', b)) (of_truncated t t') else None in
        Option.bind (List.find_map partner rest) (fun (t', (low, high)) ->
            pair
              (least + min (k * low) (k * high), largest + max (k * low) (k * high))
              (List.remove_assoc t' rest))
  in
  pair (c - d, c - d) (gathered (x @ List.map (fun (t, k) -> (t, -k)) y))

(* Of two terms, one of them a truncated difference at least: cut off at 0, two numbers are at most as far apart as
   before, and on the same side of each other. *)
and of_truncated (t : idx) (t' : idx) : (int * int) option =
  let parts = function Sub (a, b) -> (a, b) | a -> (a, Lit 0) in
  match (t, t') with
  | Sub _, _ | _, Sub _ -> (
      let (a, b), (a', b') = (parts t, parts t') in
      match (difference a a', difference b b') with
      | Some (low, high), Some (low', high') -> Some (min 0 (low - high'), max 0 (high - low'))
      | _ -> None)
  | _ -> None

let difference (x : idx) (y : idx) = difference (Polynomial_forms.simplify x) (Polynomial_forms.simplify y)

(** The most that [high] can be above [low], where that is a number (the addresses of several families,
    `(rv_database + k - 1280)*625`). *)
let span (high : idx) (low : idx) : int option =
  match difference high low with Some (_, most) when most >= 0 -> Some most | _ -> None

(* A literal bound of [e] from its form, whatever its variables: a truncated difference is at most its minuend, a
   remainder below its divisor, a table's entry at most its largest. *)
let rec at_most (e : idx) : int option =
  let both op a b = match (at_most a, at_most b) with Some x, Some y -> Some (op x y) | _ -> None in
  match fold e with
  | Lit c -> Some c
  | Sub (a, _) -> at_most a
  | Mod (_, Lit m) when m > 0 -> Some (m - 1)
  | Add (a, b) -> both ( + ) a b
  | Mul (a, b) -> both ( * ) a b
  | Div (a, Lit d) when d > 0 -> Option.map (fun x -> x / d) (at_most a)
  | Arr (n, _) | TableMax (n, _) ->
      Option.map (Array.fold_left max 0) (Hashtbl.find_opt Sys_ast.listing_tables n)
  | _ -> None

(** The loop `for start <= index < past` inside [loops], from its least start to its largest end, so that
    every trip it may make is covered. A loop of few trips by the form of its bound (a presence loop, `1 -
    (…)`) has all of them where the bound says no more. [Error (bound, v)]: [bound] neither grows nor shrinks
    with [v]. *)
let of_loop (loops : loop list) ({ start; past; _ } as loop : loop) : (loop, idx * string) result =
  let extreme pick e = Result.map pick (Result.map_error (fun v -> (e, v)) (extremes loops e)) in
  let all l h = Lit (max l h) in
  let grows = List.for_all (fun outer -> monotone ~up:true outer.index past) loops in
  match (fold start, at_most past) with
  | Lit l, Some h when not grows -> Ok { loop with start = Lit l; past = all l h }
  | _ ->
      Result.bind (extreme snd past) @@ fun past ->
      Result.map
        (fun start ->
          match (span past start, fold start, at_most past) with
          | None, Lit l, Some h -> { loop with start; past = all l h }
          | _ -> { loop with start; past })
        (extreme fst start)

(** Whether a loop has no trip, whatever its variables are. *)
let never_runs (loop : loop) : bool = Polynomial_forms.simplify (Sub (loop.past, loop.start)) = Lit 0

(** A range: its first address, and how far its last is beyond. *)
type range = idx * int

(** Ranges, one for the addresses that differ by a number alone: the address without its number, and the least
    and the largest number. *)
type set = (string, idx * int * int) Hashtbl.t

let empty () : set = Hashtbl.create 16

(** Takes the addresses [low] to [low + width] into [set]. *)
let add (set : set) (low : idx) (width : int) : unit =
  let low = Polynomial_forms.simplify low in
  let signature, c = Linear_terms.split low in
  let base = Polynomial_forms.simplify (Sub (low, Lit c)) in
  let range =
    match Hashtbl.find_opt set signature with
    | Some (base, a, b) -> (base, min a c, max b (c + width))
    | None -> (base, c, c + width)
  in
  Hashtbl.replace set signature range

(** The ranges of [set]. Two are one where the start of the second is at or after the first's by at most a
    number, so that no two ranges of an operation overlap unseen. *)
let joined (set : set) : range list =
  let rec join (start, width) = function
    | [] -> [ (start, width) ]
    | (first, width') :: rest -> (
        match difference start first with
        | Some (least, most) when least >= 0 -> (first, max width' (most + width)) :: rest
        | Some (least, most) when most <= 0 -> (start, max width (width' - least)) :: rest
        | _ -> (first, width') :: join (start, width) rest)
  in
  let ranges = List.map snd (List.sort compare (List.of_seq (Hashtbl.to_seq set))) in
  let range (base, low, high) = (Polynomial_forms.simplify (Add (base, Lit low)), high - low) in
  List.fold_left (fun joined r -> join (range r) joined) [] ranges
