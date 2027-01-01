(* Index expressions, sharing: equality and printing over a shared graph, and bounded memos. *)

open Index_expr

(* Index terms are immutable. Reuse normalization of shared subterms instead of traversing
   the same inherited gadget clocks and register bounds at every instruction. Weak keys keep
   separate compilations from retaining each other's ASTs. Keys use exact syntax equality:
   a miss still runs exactly the original rewrite rules, with all overflow refusals intact. *)
(* Give each immediate child its own bounded hash budget. A single polymorphic
   hash can consume its budget inside a shared clock prefix and fail to inspect
   the distinguishing offset. Equality is unchanged; collisions never identify
   expressions. No heap addresses are used, so collection/compaction is safe. *)
let index_node_hash = function
  | Add (a, b) -> Hashtbl.hash (0, Hashtbl.hash a, Hashtbl.hash b)
  | Sub (a, b) -> Hashtbl.hash (1, Hashtbl.hash a, Hashtbl.hash b)
  | Mul (a, b) -> Hashtbl.hash (2, Hashtbl.hash a, Hashtbl.hash b)
  | Pow (a, b) -> Hashtbl.hash (3, Hashtbl.hash a, Hashtbl.hash b)
  | Div (a, b) -> Hashtbl.hash (4, Hashtbl.hash a, Hashtbl.hash b)
  | Mod (a, b) -> Hashtbl.hash (5, Hashtbl.hash a, Hashtbl.hash b)
  | Arr (n, a) -> Hashtbl.hash (6, n, Hashtbl.hash a)
  | TableMax (n, a) -> Hashtbl.hash (7, n, Hashtbl.hash a)
  | e -> Hashtbl.hash e

let index_pair_hash (a, b) = Hashtbl.hash (index_node_hash a, index_node_hash b)

module IndexPairs = Hashtbl.Make (struct
  type t = idx * idx

  let equal (a, b) (c, d) = a == c && b == d
  let hash = index_pair_hash
end)

(* Exact equality over a shared DAG. Polymorphic equality re-visits both occurrences of an
   equal shared child and can expand a compact doubling tree exponentially. *)
let active_equality_memo = ref None

exception Equality_budget_exhausted

let bounded_direct_equality a b =
  let remaining = ref 32 in
  let rec equal a b =
    if a == b then true
    else begin
      if !remaining = 0 then raise Equality_budget_exhausted;
      decr remaining;
      match (a, b) with
      | Lit x, Lit y -> x = y
      | Var x, Var y -> x = y
      | Add (a, b), Add (c, d)
      | Sub (a, b), Sub (c, d)
      | Mul (a, b), Mul (c, d)
      | Pow (a, b), Pow (c, d)
      | Div (a, b), Div (c, d)
      | Mod (a, b), Mod (c, d) ->
          equal a c && equal b d
      | Arr (n, a), Arr (m, b) | TableMax (n, a), TableMax (m, b) -> n = m && equal a b
      | Sum (w, a, b), Sum (u, c, d) -> w = u && equal a c && equal b d
      | _ -> false
    end
  in
  try Some (equal a b) with Equality_budget_exhausted -> None

let equal_shared a b =
  if a == b then true
  else if Hashtbl.hash a <> Hashtbl.hash b then false
  else
    let seen =
      match !active_equality_memo with
      | None -> IndexPairs.create 16
      | Some seen ->
          if IndexPairs.length seen > 65536 then IndexPairs.clear seen;
          seen
    in
    let rec equal a b =
      if a == b then true
      else
        match bounded_direct_equality a b with
        | Some same -> same
        | None -> (
            match IndexPairs.find_opt seen (a, b) with
            | Some same -> same
            | None ->
                let same =
                  match (a, b) with
                  | Lit x, Lit y -> x = y
                  | Var x, Var y -> x = y
                  | Add (a, b), Add (c, d)
                  | Sub (a, b), Sub (c, d)
                  | Mul (a, b), Mul (c, d)
                  | Pow (a, b), Pow (c, d)
                  | Div (a, b), Div (c, d)
                  | Mod (a, b), Mod (c, d) ->
                      equal a c && equal b d
                  | Arr (n, a), Arr (m, b) | TableMax (n, a), TableMax (m, b) -> n = m && equal a b
                  | Sum (w, a, b), Sum (u, c, d) -> w = u && equal a c && equal b d
                  | _ -> false
                in
                IndexPairs.replace seen (a, b) same;
                same)
    in
    equal a b

module FoldMemo = Ephemeron.K1.Make (struct
  type t = idx

  let equal a b = a == b || equal_shared a b
  let hash x = Hashtbl.hash x
end)

module IndexNodes = Hashtbl.Make (struct
  type t = idx

  (* Leaf values are cheap and immutable. Coalesce their independently allocated
     copies without introducing deep structural comparisons on clock-cache hits. *)
  let equal a b = a == b || match (a, b) with Lit x, Lit y -> x = y | Var x, Var y -> x = y | _ -> false
  let hash = index_node_hash
end)

(* Evicting memo for pure immutable-expression results only. Hash collisions
   never identify nodes; bounded chains avoid quadratic identity scans. Missing
   entries must always be recomputed, so this is not a general mutable table. *)
module BoundedIndexMemo = struct
  (* Per hash value, the 32 most recent (expression, value) pairs, searched newest first.  They
     are kept in a ring, written in place: structurally equal but unshared expressions share a
     hash, so a bucket is often full, and a list rebuilt on every insert copies 31 cells (a
     fifth of a large unit's allocation in P6). *)
  type 'a ring = { entries : (idx * 'a) array; mutable next : int; mutable count : int }
  type 'a t = (int, 'a ring) Hashtbl.t

  let capacity = 32
  let create n = Hashtbl.create n
  let clear = Hashtbl.clear
  let same a b = a == b || match (a, b) with Lit x, Lit y -> x = y | Var x, Var y -> x = y | _ -> false

  let find_opt table expression =
    match Hashtbl.find_opt table (index_node_hash expression) with
    | None -> None
    | Some r ->
        let rec look k =
          if k >= r.count then None
          else
            let key, value = r.entries.((r.next - 1 - k + capacity) mod capacity) in
            if same key expression then Some value else look (k + 1)
        in
        look 0

  let mem table expression = Option.is_some (find_opt table expression)

  (* At most [buckets] hash values.  A compile whose queries keep naming fresh variables (the
     layout's trip facts rename each binder `rv_pfN` per query) folds expressions that never
     recur; the memo is emptied when full instead of keeping each one (IonQ: 18 GB in one unit). *)
  let buckets = 1 lsl 20

  let add table expression value =
    if Hashtbl.length table >= buckets then Hashtbl.reset table;
    let key = index_node_hash expression in
    match Hashtbl.find_opt table key with
    | None ->
        Hashtbl.replace table key
          { entries = Array.make capacity (expression, value); next = 1 mod capacity; count = 1 }
    | Some r ->
        r.entries.(r.next) <- (expression, value);
        r.next <- (r.next + 1) mod capacity;
        if r.count < capacity then r.count <- r.count + 1
end

(* Preserve the ordinary printer's exact spelling and precedence while sharing
   repeated immutable subexpressions. Bound retained strings: printing a large
   artifact must not retain every prefix of every line indefinitely. *)
let shared_printer () =
  let module Printed = Hashtbl.Make (struct
    type t = idx

    let equal a b = a == b || match (a, b) with Lit x, Lit y -> x = y | Var x, Var y -> x = y | _ -> false

    let hash = function
      | Add (a, b) -> Hashtbl.hash (0, Hashtbl.hash a, Hashtbl.hash b)
      | Sub (a, b) -> Hashtbl.hash (1, Hashtbl.hash a, Hashtbl.hash b)
      | Mul (a, b) -> Hashtbl.hash (2, Hashtbl.hash a, Hashtbl.hash b)
      | Pow (a, b) -> Hashtbl.hash (3, Hashtbl.hash a, Hashtbl.hash b)
      | Div (a, b) -> Hashtbl.hash (4, Hashtbl.hash a, Hashtbl.hash b)
      | Mod (a, b) -> Hashtbl.hash (5, Hashtbl.hash a, Hashtbl.hash b)
      | e -> Hashtbl.hash e
  end) in
  let caches = Array.init 4 (fun _ -> Printed.create 128) and retained = ref 0 in
  let rec show p e =
    match Printed.find_opt caches.(p) e with
    | Some text -> text
    | None ->
        let paren need s = if need then "(" ^ s ^ ")" else s in
        let text =
          match e with
          | Lit n -> string_of_int n
          | Var v -> v
          | Add (a, b) -> paren (p > 0) (show 0 a ^ " + " ^ show 1 b)
          | Sub (a, b) -> paren (p > 0) (show 0 a ^ " - " ^ show 1 b)
          | Mul (a, b) -> paren (p > 1) (show 1 a ^ "*" ^ show 2 b)
          | Div (a, b) -> paren (p > 1) (show 1 a ^ "/" ^ show 2 b)
          | Mod (a, b) -> paren (p > 1) (show 1 a ^ "%" ^ show 2 b)
          | Pow (a, b) -> paren (p > 2) (show 3 a ^ "^" ^ show 3 b)
          | Arr (name, e) -> name ^ "[" ^ show 0 e ^ "]"
          | TableMax (name, e) -> "tablemax(" ^ name ^ ", " ^ show 0 e ^ ")"
          | Sum (w, n, b) -> "(\xce\xa3 " ^ w ^ " < " ^ show 0 n ^ " . " ^ show 0 b ^ ")"
          | IfLt _ | RecBand _ -> no_index_image e
        in
        let size = String.length text in
        if size <= 65536 then begin
          if !retained + size > 16777216 then begin
            Array.iter Printed.clear caches;
            retained := 0
          end;
          Printed.replace caches.(p) e text;
          retained := !retained + size
        end;
        text
  in
  show 0
