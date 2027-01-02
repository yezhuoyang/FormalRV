(* C4b: group bounds (obligation 3)

   Every element `QG (g, e)` a unit uses lies inside its group: the maximum of `e` over every enclosing loop's
   range is below the group's width. An index that none of the rules below proves in bounds is returned as an
   obligation (it is not silently accepted). Each rule proves `e < w` at every trip of [loops]. *)

open Sysc_ir

(* Loop by loop, innermost first: if the index is exactly linear in the binder v with coefficient c >= 0, then on
   a nonempty loop e(v) <= e(hi - 1) = e(hi) - c; with a negative coefficient e(v) <= e(lo). With the slacks c
   summed, e + 1 <= w follows from e_k + 1 <= w + slack. No truncated subtraction is ever formed. *)
let linear loops w e =
  let rec go e slack : Loop_bounds.loop list -> bool = function
    | [] -> Polynomial_forms.geq (Gexpr.Add (w, Lit slack)) (Gexpr.Add (e, Lit 1))
    | (v, _, _) :: outer when not (Loop_bounds.reads v e) -> go e slack outer
    | (v, lo, hi) :: outer -> (
        match Loop_bounds.coefficient v (Gexpr.fold e) with
        | None -> false
        | Some c when c >= 0 -> go (Loop_bounds.at v hi e) (slack + c) outer
        | Some _ -> go (Loop_bounds.at v lo e) slack outer)
  in
  go e 0 loops

(* A presence loop `for p < 1 - (1 - (A - B))` runs only when B < A: an index e <= B of a group of width w >= A
   is in bounds inside it. *)
let guarded loops w e =
  List.exists
    (fun (_, lo, hi) ->
      match (Gexpr.fold lo, Gexpr.fold hi) with
      | Gexpr.Lit 0, Gexpr.Sub (Gexpr.Lit 1, Gexpr.Sub (Gexpr.Lit 1, Gexpr.Sub (a, b))) ->
          Polynomial_forms.geq b e && Polynomial_forms.geq w a
      | _ -> false)
    loops

(* A loop bound min(a, b) is written a - (a - b). *)
let min_sides = function Gexpr.Sub (a, Gexpr.Sub (a', b)) when a = a' -> Some (a, b) | _ -> None

(* A loop bound A - c (possibly one side of a min) has trips only when v + c < A: an index e <= v + c of a group
   of width w >= A is in bounds inside it. *)
let shortened loops w e =
  List.exists
    (fun (v, _, hi) ->
      let hi = Gexpr.fold hi in
      let sides = match min_sides hi with Some (a, b) -> [ a; b ] | None -> [ hi ] in
      List.exists
        (function
          | Gexpr.Sub (big, c) -> Polynomial_forms.geq (Gexpr.Add (Var v, c)) e && Polynomial_forms.geq w big
          | _ -> false)
        sides)
    loops

let rec terms : Gexpr.idx -> Gexpr.idx list = function Add (a, b) -> terms a @ terms b | x -> [ x ]

(* The block term (v + c) * W of an index: v, c and W. *)
let block_term : Gexpr.idx -> (string * int * Gexpr.idx) option = function
  | Mul (Var v, block) | Mul (block, Var v) -> Some (v, 0, block)
  | Mul (Add (Var v, Lit c), block)
  | Mul (block, Add (Var v, Lit c))
  | Mul (Add (Lit c, Var v), block)
  | Mul (block, Add (Lit c, Var v)) ->
      Some (v, c, block)
  | _ -> None

(* The maximum over the loops' ranges is below the width, and the difference never truncates. *)
let below_maximum loops w e =
  match Loop_bounds.upper ~linear:false loops (e, 0) with
  | None -> false
  | Some (top, _) -> (
      match (Gexpr.fold top, Gexpr.fold w) with
      | Lit a, Lit b -> a + 1 <= b
      | _ ->
          let rest = Gexpr.Sub (w, Add (top, Lit 1)) in
          let terms, constant = Exact_forms.exact (Gexpr.fold rest) in
          constant >= 0
          && List.for_all (fun (v, k) -> k >= 0 && String.length v > 0 && v.[0] <> '(') terms
          && Polynomial_forms.equal (Gexpr.Add (rest, Add (top, Lit 1))) w)

let rec proved loops w e =
  linear loops w e || guarded loops w e || shortened loops w e || blocked loops w e || literal_block loops w e
  || below_min loops w e || below_maximum loops w e

(* An index s * W + t, s a loop index over [0, S), of a group of width S * W, is in bounds when t < W is:
   s * W + t <= (S - 1) * W + W - 1. Also (s + c) * W + t in a group of width at least (S + c) * W (`seam-rounds`
   names the next trip's cat). *)
and blocked loops w e =
  let parts = terms (Gexpr.fold e) in
  List.exists
    (fun part ->
      match block_term part with
      | None -> false
      | Some (v, c, block) -> (
          match List.find_opt (fun (x, lo, _) -> x = v && Gexpr.fold lo = Lit 0) loops with
          | Some (_, _, hi)
            when (not (Loop_bounds.reads v block))
                 && ((Polynomial_forms.equal (Gexpr.Mul (hi, block)) w && c = 0)
                    || Polynomial_forms.geq w (Gexpr.Mul (Add (hi, Lit c), block))) ->
              let others = List.filter (fun t -> t != part) parts in
              let t = List.fold_left (fun sum x -> Gexpr.Add (sum, x)) (Gexpr.Lit 0) others in
              let inner = List.filter (fun (x, _, _) -> x <> v) loops in
              (not (Loop_bounds.reads v t)) && proved inner block t
          | _ -> false))
    parts

(* At a literal block (the loop over the blocks unrolled): an index c * W + t, c a literal, of a group of width
   S * W, S a literal above c, is in bounds when t < W is. *)
and literal_block loops w e =
  match (Gexpr.fold w, Gexpr.fold e) with
  | (Mul (Lit s, block) | Mul (block, Lit s)), Add (a, b) when s >= 2 ->
      let at x t =
        List.exists
          (fun c -> Polynomial_forms.equal x (Gexpr.Mul (Lit (c + 1), block)))
          (List.init (s - 1) Fun.id)
        && proved loops block t
      in
      at a b || at b a
  | _ -> false

(* A loop bound min(a, b): both a and b bound the index. *)
and below_min loops w e =
  List.exists
    (fun (v, lo, hi) ->
      match min_sides (Gexpr.fold hi) with
      | Some (a, b) ->
          let with_bound hi = List.map (fun ((x, _, _) as l) -> if x = v then (v, lo, hi) else l) loops in
          proved (with_bound b) w e || proved (with_bound a) w e
      | None -> false)
    loops

(* The elements of [u] not proved inside their groups. *)
let unproved (u : unit_) : string list =
  let widths =
    Sysc_check.first_bindings
      (fold_prog (fun acc -> function Def (g, w, _) -> (g, w) :: acc | _ -> acc) [] u.ubody)
  in
  let found = ref [] in
  (* one answer per (group, index, enclosing loops): expanded templates repeat the same element indices many
     times *)
  let memo = Hashtbl.create 1024 in
  let check context loops = function
    | QG (g, e) when Hashtbl.mem widths g ->
        let w = Hashtbl.find widths g in
        let key = (g, e, context) in
        let ok =
          match Hashtbl.find_opt memo key with
          | Some ok -> ok
          | None ->
              let ok = proved loops w e in
              Hashtbl.replace memo key ok;
              ok
        in
        if not ok then
          found :=
            Printf.sprintf "%s: element %s of group %s (width %s) not proved in bounds" u.uname
              (Gexpr.pp (Gexpr.fold e))
              g
              (Gexpr.pp (Gexpr.fold w))
            :: !found
    | _ -> ()
  in
  (* [context] numbers the enclosing loops, the memo's third key *)
  let contexts = ref 0 in
  let rec go context loops = function
    | Skip | Def _ | IDef _ | Call _ -> ()
    | Seq _ as p -> List.iter (go context loops) (items p)
    | For (v, lo, hi, b) ->
        incr contexts;
        go !contexts ((v, lo, hi) :: loops) b
    | Guard (_, b) | GuardNot (_, b) -> go context loops b
    | Cases (_, alts) -> List.iter (fun (_, b) -> go context loops b) alts
    | Op o -> List.iter (check context loops) (op_qubits o)
  in
  go 0 [] u.ubody;
  List.sort_uniq compare !found
