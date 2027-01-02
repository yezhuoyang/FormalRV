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

(* A sum of numbers times terms, and a number, where a truncated difference is taken as a true one. *)
module Terms = Map.Make (String)

let rec terms (e : idx) : int Terms.t * int =
  let plus = Terms.union (fun _ p q -> Some (p + q)) in
  match fold e with
  | Lit c -> (Terms.empty, c)
  | Var v -> (Terms.singleton v 1, 0)
  | Add (a, b) ->
      let x, c = terms a and y, d = terms b in
      (plus x y, c + d)
  | Sub (a, b) ->
      let x, c = terms a and y, d = terms b in
      (plus x (Terms.map Int.neg y), c - d)
  | Mul (Lit k, x) | Mul (x, Lit k) ->
      let y, c = terms x in
      (Terms.map (fun j -> k * j) y, k * c)
  | x -> (Terms.singleton ("(" ^ pp x ^ ")") 1, 0)

(** [high] less [low] as a number, when they differ by one with every truncated difference taken as a true one
    (the addresses of several families, `(rv_database + k - 1280)*625`). A truncated difference grows by at
    most what its minuend grows by, so the range of this width from the true [low] covers every value. *)
let span (high : idx) (low : idx) : int option =
  match Polynomial_forms.simplify (Sub (high, low)) with
  | Lit w -> Some w
  | _ ->
      let x, c = terms high and y, d = terms low in
      let nonzero = Terms.filter (fun _ k -> k <> 0) in
      if Terms.equal ( = ) (nonzero x) (nonzero y) && c >= d then Some (c - d) else None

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

(** A range: its base, and the least and the largest number beside it. *)
type range = idx * int * int

(** Ranges, one for the addresses that differ by a number alone. *)
type set = (string, range) Hashtbl.t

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

(** The ranges of [set], those whose starts differ by a number (`span`) joined into one, so that no two ranges
    of an operation overlap unseen. *)
let joined (set : set) : range list =
  let join ranges ((base, low, high) : range) =
    let start = Polynomial_forms.simplify (Add (base, Lit low)) and width = high - low in
    let rec go = function
      | [] -> [ (start, 0, width) ]
      | (base, a, b) :: rest -> (
          match (span start base, span base start) with
          | Some d, _ -> (base, min a d, max b (d + width)) :: rest
          | None, Some d -> (start, 0, max width (d + b)) :: rest
          | None, None -> (base, a, b) :: go rest)
    in
    go ranges
  in
  List.sort compare (List.of_seq (Hashtbl.to_seq set)) |> List.map snd |> List.fold_left join []
