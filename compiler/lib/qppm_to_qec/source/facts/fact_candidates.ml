(* The facts proposed for the formals of a gadget. A candidate is a guess: `Site_proofs` proves it at every call
   or drops it. *)
open Gexpr
open Qppm_ast

(** The side of `low <= high` that reads the formals, and so takes the actuals at a call; the other side is a
    fixed bound. *)
type side = Low | High | Both

type t = {
  low : idx;
  high : idx;
  formals_in : side;
  globals : string list;  (** the parameters of the program that the claim reads *)
}

let at_most ?(globals = []) low high = { low; high; formals_in = Low; globals }
let at_least low high = { low; high; formals_in = High; globals = [] }
let plus_one e = Add (e, Lit 1)

(** The wires' bases against the limits of every family of the layout. *)
let within_families (layout : Code_layout.t) (uses : Formal_uses.t) =
  let bases = List.map (fun p -> Var p) uses.bases in
  let sums = List.map (fun (p, q) -> Add (Var p, Var q)) uses.pairs in
  List.concat_map
    (fun (f : Code_layout.family) ->
      (if fold f.lo = Lit 0 then [] else List.map (at_least f.lo) bases)
      @ List.concat_map
          (fun es -> List.map (fun e -> at_most e f.hi) es @ List.map (fun e -> at_most (plus_one e) f.hi) es)
          [ bases; sums ]
      @ List.map (fun (e, globals) -> at_most ~globals e f.hi) uses.ends)
    layout

let rec unit_affine = function
  | Var _ | Lit _ -> true
  | Add (x, y) | Sub (x, y) -> unit_affine x && unit_affine y
  | _ -> false

let rec minuend = function Sub (x, _) -> minuend x | e -> e
let folded e = try fold e with Refused _ -> e

(** A formal that is no wire base but scales one (`pnR + k*w3`), or that the gadget passes on (`j` of
    `pnReverseRound`), is below the range its callers pass: `k + 1 <= W3b`. The bound proposed is that of the
    loop an actual runs over, when the actual is a sum or difference of names and literals (`W3a-1-x`, where
    it may also be the leading minuend), or the bound that the caller has for the formal it passes on. Only
    bounds over the program's parameters are kept. [caller_facts]: the facts of a gadget after the last round.
*)
let below_loops ~caller_facts (file : qppm_file) (g : gadget) (uses : Formal_uses.t) sites =
  let scales p = List.exists (fun e -> Formal_uses.(reads p e && not (additive p e))) uses.wires in
  let scaled =
    List.filter
      (fun p -> (not (List.mem p uses.bases)) && (List.exists (Formal_uses.reads p) uses.passed || scales p))
      g.gparams
  in
  let bounds (site : Site_calls.t) actual =
    let over = List.filter (fun (v, _, _) -> Formal_uses.reads v actual) site.loops in
    (if over = [] || not (unit_affine actual) then []
     else
       List.map (fun (_, _, hi) -> folded hi) over @ match actual with Sub _ -> [ minuend actual ] | _ -> [])
    @
    match (actual, site.caller) with
    | Var q, Some caller ->
        List.filter_map
          (function Add (Var q', Lit 1), bound when q' = q -> Some bound | _ -> None)
          (caller_facts caller)
    | _ -> []
  in
  let global name = List.mem name file.params && not (List.mem name g.gparams) in
  let propose p bound =
    match Formal_uses.names bound with
    | Some globals when List.for_all global globals -> Some (at_most ~globals (plus_one (Var p)) bound)
    | _ -> None
  in
  List.sort_uniq compare
    (List.concat_map
       (fun site ->
         List.concat_map
           (fun p ->
             match Site_calls.actual g site p with
             | Some actual -> List.filter_map (propose p) (bounds site (folded actual))
             | None -> [])
           scaled)
       sites)

(* A literal bound of the formal [p] at each of the [sites]; none when one of them has no bound. *)
let literals bound (g : gadget) sites p =
  let found =
    List.map
      (fun (site : Site_calls.t) ->
        Option.bind (Site_calls.actual g site p) (bound (Code_layout.facts_of_unit site.caller) site.loops))
      sites
  in
  if List.mem None found then [] else List.filter_map Fun.id found

(** The largest literal a wire's formal takes over the calls: the GCD step's register width `min(n + 2, …)`.
*)
let literal_upper (g : gadget) (uses : Formal_uses.t) sites =
  List.filter_map
    (fun p ->
      match literals Actual_bounds.largest g sites p with
      | [] -> None
      | bounds -> Some (at_most (plus_one (Var p)) (Lit (List.fold_left max 0 bounds + 1))))
    (List.filter (fun p -> List.exists (Formal_uses.reads p) uses.wires) g.gparams)

(** The least literal above 0 that a formal of a wire or a call takes over the calls: a copy called from one
    part of a loop that `Split_conditions.part_calls` cuts at a family's limit has the GCD flag store's j >=
    36. *)
let literal_lower (g : gadget) (uses : Formal_uses.t) sites =
  List.filter_map
    (fun p ->
      match literals Actual_bounds.smallest g sites p with
      | [] -> None
      | bounds ->
          let least = List.fold_left min max_int bounds in
          if least > 0 then Some (at_least (Lit least) (Var p)) else None)
    (List.filter (fun p -> List.exists (Formal_uses.reads p) (uses.wires @ uses.passed)) g.gparams)

(** A formal subtracted in a wire from a sum naming another (`D + uB - tr`, the GCD step's low end) is at most
    that one: without `tr <= D` the wire's low end is not known. *)
let orders (g : gadget) (uses : Formal_uses.t) =
  let rec subtracted e =
    (match e with Sub (x, Var q) when List.mem q g.gparams -> [ (x, q) ] | _ -> [])
    @ List.concat_map subtracted (children e)
  in
  List.sort_uniq compare
    (List.concat_map
       (fun (x, q) ->
         List.filter_map
           (fun p ->
             if p <> q && Formal_uses.additive p x then
               Some { low = Var q; high = Var p; formals_in = Both; globals = [] }
             else None)
           g.gparams)
       (List.concat_map subtracted uses.wires))

let all ~wide ~caller_facts layout file (g : gadget) (uses : Formal_uses.t) sites =
  let ranges =
    if not wide then []
    else
      below_loops ~caller_facts file g uses sites
      @ literal_upper g uses sites @ orders g uses @ literal_lower g uses sites
  in
  if uses.bases = [] && uses.ends = [] && ranges = [] then [] else within_families layout uses @ ranges
