(* C6, trips: when a loop's trips start and end, and whether they run one after another. *)

open Gexpr
module S = Sys_ast
open Canonical_keys
open Operation_keys
open Scope_order
open Trip_proofs

(* the unit whose loops are read: its name, its carried preconditions as pairs x >= y, and the
   duration of an operation *)
type unit_reading = { unit_name : string; pre : (idx * idx) list; dur : S.op -> idx }

(* a loop of at most one trip (a presence: `< x % 2`, or hi <= lo + 1) *)
let at_most_one (lo : idx) (hi : idx) : bool =
  match (fold lo, fold hi) with
  | Lit 0, Mod (_, Lit (1 | 2)) -> true
  | _ -> ( match Listing_walk.lit_diff hi lo with Some k -> k <= 1 | None -> false)

(* the span that a call of `n` charges, None for a callee that the listing does not hold *)
let call_span (n : string) (args : idx list) : (S.gadget * (string * idx) list * idx) option =
  match List.find_opt (fun (g : S.gadget) -> g.S.gname = n) !c6_gadgets with
  | Some g when List.length g.S.gformals = List.length args ->
      let bind = List.combine g.S.gformals args in
      Some (g, bind, Table_numbers.settle (fold (subst_idx bind g.S.gspan)))
  | _ -> None

(* a time, with the facts under which it exists as pairs (x, y) for x >= y (the times of a nested
   loop exist when it runs a trip: hi >= lo + 1) *)
type time = idx * (idx * idx) list

(* every start and end of a body, the times of nested loops at their first and last trips.  Exit
   where a time cannot be read. *)
let rec times (u : unit_reading) (p : S.prog) : time list * time list =
  let both = List.fold_left (fun (a, b) (a', b') -> (a @ a', b @ b')) ([], []) in
  match p with
  | S.Op o -> ([ (fold o.S.at, []) ], [ (fold (Add (o.S.at, u.dur o)), []) ])
  | S.Call (n, args, at) -> (
      match call_span n args with
      | Some (_, _, span) -> ([ (fold at, []) ], [ (fold (Add (at, span)), []) ])
      | None -> raise Exit)
  | S.Seq _ -> both (List.map (times u) (s_items p))
  | S.ForRange (v, lo, hi, _, b) when at_most_one lo hi -> times u (Serial_loops.only_trip v lo b)
  | S.ForRange (v, lo, hi, per, b) ->
      (* trip i runs the body at v := i plus (i - lo) periods; with times that never decrease in v,
         the first trip holds the earliest start and the last trip the latest end *)
      if S.declared_step v per then raise Exit;
      let st, en = times u b in
      if not (List.for_all (fun (e, _) -> Monotone.nondecreasing v e) (st @ en)) then raise Exit;
      let at i e = fold (subst_idx [ (v, i) ] e) in
      let at_facts i fs = (fold hi, fold (Add (lo, Lit 1))) :: List.map (fun (x, y) -> (at i x, at i y)) fs in
      let last = fold (Mul (Sub (Sub (hi, lo), Lit 1), per)) in
      let hl = fold (Sub (hi, Lit 1)) in
      ( List.map (fun (e, fs) -> (at lo e, at_facts lo fs)) st,
        List.map (fun (e, fs) -> (fold (Add (at hl e, last)), at_facts hl fs)) en )
  | S.Guard (_, b) | S.GuardNot (_, b) -> times u b
  | S.Case (_, arms) -> both (List.map (fun (_, b) -> times u b) arms)
  | S.Skip -> ([], [])

(* the extreme time of each class whose members differ by a literal *)
let extremes (better : int -> int -> bool) (l : time list) : time list =
  let groups = Hashtbl.create 16 in
  List.iter
    (fun (e, fs) ->
      let terms, c = exact_of e in
      let k = (List.sort compare terms, fs) in
      match Hashtbl.find_opt groups k with
      | Some (c0, _) when not (better c c0) -> ()
      | _ -> Hashtbl.replace groups k (c, (e, fs)))
    l;
  Hashtbl.fold (fun _ (_, e) acc -> e :: acc) groups []

(* the trips of the loop `for v in lo..hi every per` run one after another: the period is at least
   every end over every start (the largest end and smallest start of each class) *)
let sequential_loop (u : unit_reading) ~(lo : idx) ~(hi : idx) (v : string) (per : idx) (b : S.prog) : bool =
  let context = u.pre @ [ (Var v, lo); (hi, Add (Var v, Lit 2)) ] in
  let next e = fold (subst_idx [ (v, Add (Var v, Lit 1)) ] e) in
  (* an end that never decreases in v, against a next start that does not read v: v <= hi - 2 where
     trips v and v + 1 both run, so the end at hi - 2 bounds it *)
  let ends_by_its_last nt e =
    Gexpr.mentions v e
    && (not (Gexpr.mentions v nt))
    && Monotone.nondecreasing v e
    && proved_ge ~context:(u.pre @ [ (hi, Add (lo, Lit 2)) ]) nt (fold (subst_idx [ (v, Sub (hi, Lit 2)) ] e))
  in
  (* the end `e` of trip v and the start `t` of trip v + 1, each where it exists *)
  let ordered (e, end_facts) (t, start_facts) =
    let nt = fold (Add (per, subst_idx [ (v, Add (Var v, Lit 1)) ] t)) in
    let context = context @ end_facts @ List.map (fun (x, y) -> (next x, next y)) start_facts in
    proved_ge ~context nt e || ends_by_its_last nt e
  in
  match try Some (times u b) with Exit -> None with
  | None -> false
  | Some ([], _) | Some (_, []) -> true
  | Some (starts, ends) ->
      let ends = extremes ( > ) ends and starts = extremes ( < ) starts in
      List.for_all (fun e -> List.for_all (ordered e) starts) ends
