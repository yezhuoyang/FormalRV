(* P2 expand: whether two blocks of one family are shown to be different, at every value of the enclosing loops
   that the unit's `requires` admit. *)

open Gexpr
open Expand_env

(* The statement is in the arm the cat-measure pass made for the blocks' being different: a loop of one trip where
   `[pa = pb]` is 0 (Cat_measure_pass, `by_classes`). *)
let in_arm_of_different (e : env) (pa : idx) (pb : idx) : bool =
  let arm x y = fold (Qec_ast.idx_equal (Qec_ast.idx_equal x y) (Lit 0)) in
  let candidates = [ arm pa pb; arm pb pa ] in
  List.exists (fun (_, lo, hi) -> fold lo = Lit 0 && List.mem (fold hi) candidates) e.loops

(* [y] is [x] plus a number, or [x] less a number while [x] is not 0 over the statement's loops (x - c is x only at
   x = 0: a lane's relay, `(q + 65)/4 - 17` beside `(q + 65)/4`, which is at least 16). *)
let shifted_by_number (e : env) (x : idx) (y : idx) : bool =
  let least x =
    let ib = List.map (fun (v, lo, hi) -> (v, (lo, hi))) e.loops in
    try Option.map fst (Code_layout.interval ib (fold x)) with _ -> None
  in
  match fold y with
  | Sub (x', Lit c) when c > 0 && fold x' = fold x -> ( match least x with Some l -> l >= 1 | None -> false)
  | Add (x', Lit c) when c > 0 && fold x' = fold x -> true
  | Add (Lit c, x') when c > 0 && fold x' = fold x -> true
  | _ -> false

(* The unit's carried `requires`, as pairs (x, y) with x >= y. *)
let carried (e : env) : (idx * idx) list =
  match Hashtbl.find_opt unit_requires e.unit_name with
  | Some r -> ( try Linear_bounds.ge_pairs r with _ -> [])
  | None -> []

(* [x] with the values that the `requires` pin put in (a copy of the square's step runs at si = 126 alone). *)
let pin (requires : (idx * idx) list) : idx -> idx =
  let pinned =
    List.filter_map
      (fun (x, y) ->
        match (fold x, fold y) with
        | Var v, Lit k when List.exists (fun (x', y') -> fold x' = Lit k && fold y' = Var v) requires ->
            Some (v, Lit k)
        | _ -> None)
      requires
  in
  fun x -> if pinned = [] then fold x else fold (subst_idx pinned x)

(* The blocks are (x + c1)/n and (x + c2)/n with c1 and c2 at least n apart, or A/n and B/n where A + n <= B: then
   B/n >= A/n + 1 (the square step's (q + si + 1)/4 and (2·si + q + 1)/4 under 126 <= si). *)
let quotients_apart ~(le : idx -> idx -> bool) (pa : idx) (pb : idx) : bool =
  let shifted x =
    match fold x with
    | Div (a, Lit n) when n > 0 -> (
        match fold a with Add (b, Lit c) | Add (Lit c, b) -> Some (b, c, n) | b -> Some (b, 0, n))
    | _ -> None
  in
  match (shifted pa, shifted pb) with
  | Some (b, c, n), Some (b', c', n') when b = b' && n = n' && abs (c - c') >= n -> true
  | _ -> (
      match (fold pa, fold pb) with
      | Div (a, Lit n), Div (b, Lit n') when n = n' && n > 0 -> le (Add (a, Lit n)) b || le (Add (b, Lit n)) a
      | _ -> false)

(* The difference of the two indices folds to a number. *)
let literal_difference (pa : idx) (pb : idx) : bool =
  match (fold (Sub (pa, pb)), fold (Sub (pb, pa))) with
  | Lit 0, Lit 0 -> false
  | Lit _, _ | _, Lit _ -> true
  | _ -> false

(** Whether blocks [pa] and [pb] of one family are shown to be different: by the arm the statement is in, by
    the form of their indices, or by the prover, which orders them under the unit's carried `requires` and the
    loops around the statement (`I[1]` beside `I[(16 - q)/20]`, which is 0 at every q). *)
let shown (e : env) (pa : idx) (pb : idx) : bool =
  in_arm_of_different e pa pb
  ||
  let requires = carried e in
  let pa = pin requires pa and pb = pin requires pb in
  let hyps =
    List.map (fun (x, y) -> (y, x)) requires
    @ List.concat_map (fun (v, lo, hi) -> [ (lo, Var v); (Add (Var v, Lit 1), hi) ]) e.loops
  in
  let le x y = try Nat_inequality.le ~hyps ~monus:true x y with _ -> false in
  let below x y = le (Add (x, Lit 1)) y in
  shifted_by_number e pa pb || shifted_by_number e pb pa || quotients_apart ~le pa pb || below pa pb
  || below pb pa || literal_difference pa pb
