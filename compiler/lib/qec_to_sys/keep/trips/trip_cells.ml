(* C6, trips: whether two accesses of different trips may touch a common cell. *)

open Gexpr
open Canonical_keys
open Trip_proofs
open Trip_accesses

(* the distances d >= 1 between two trips that are asked about: up to a literal, or every one *)
type distances = Up_to of int | Every

(* what the block comparison reads of an access *)
type cells = string * int * idx option * int * int

(* the loop `for v in lo..hi` whose trips are compared, with the answers found so far.  The answers
   are kept under the facts in force (`proved`) or for the loop's own facts (`blocks`). *)
type loop = {
  unit_reading : Trip_times.unit_reading;
  v : string;
  lo : idx;
  hi : idx;
  hi_form : Linear_facts.form;
  proved : (int * Linear_facts.form, bool) Hashtbl.t;
  blocks : (cells * cells * distances, bool) Hashtbl.t;
}

let loop unit_reading v lo hi : loop =
  { unit_reading; v; lo; hi; hi_form = exact_of hi; proved = Hashtbl.create 64; blocks = Hashtbl.create 64 }

let literal (e : idx) : int option = match fold e with Lit n -> Some n | _ -> None

(* some trip index w with a < k w < b, lo <= w, and w <= hi - 1 - d when the loop's bound is a
   literal (the earlier trip of a pair at distance d; without a literal bound, no upper limit: a
   superset of the trips) *)
let some_index (l : loop) ~(d : int) (k : int) (a : int) (b : int) : bool =
  let below w = match literal l.hi with Some h -> w <= h - 1 - d | None -> true in
  if k = 0 then a < 0 && 0 < b
  else
    match literal l.lo with
    | None -> true
    | Some lo ->
        (* the least w >= lo inside the open interval, when there is one *)
        if k > 0 then
          let w = max lo (Integers.floor_div a k + 1) in
          k * w < b && below w
        else
          let w = max lo (Integers.floor_div (-b) (-k) + 1) in
          k * w > a && below w

(* f >= 0; past two facts, an exact Farkas certificate over the facts that share its atoms *)
let proved_form (l : loop) (f : Linear_facts.form) : bool =
  let key = (!Linear_facts.facts_gen, f) in
  match Hashtbl.find_opt l.proved key with
  | Some r -> r
  | None ->
      let r =
        Linear_bounds.provable_ge f
        ||
        let fs = Farkas_certificates.relevant !Linear_facts.facts_ge f in
        fs <> [] && try Farkas_certificates.farkas fs f with _ -> false
      in
      Hashtbl.replace l.proved key r;
      r

(* a literal that divides an expression at every valuation *)
let rec literal_factor (e : idx) : int =
  match fold e with
  | Lit k | Mul (Lit k, _) | Mul (_, Lit k) -> k
  | Add (a, b) -> Integers.gcd (literal_factor a) (literal_factor b)
  | _ -> 1

let rec divided_by (g : int) (e : idx) : idx =
  match fold e with
  | Lit k -> Lit (k / g)
  | Mul (Lit k, a) | Mul (a, Lit k) -> fold (Mul (Lit (k / g), a))
  | Add (a, b) -> Add (divided_by g a, divided_by g b)
  | e -> e

(* Both in blocks of g cells (g the gcd of every coefficient) cut at one shift s: a range
   g I + [lo, hi) with lo = s + g q + r, 0 <= r and r + (hi - lo) <= g, lies in block I + q.  Apart
   when the block indices differ, x's at v and y's at v + d, with d a fresh variable (1 <= d,
   v + d <= hi - 1, d <= dmax), the unit's quantified clauses instantiated at v and v + d.  The
   shifts tried are 0 and each range's own start (a register whose blocks do not start at a
   multiple of g, or whose offset is negative after an exact subtraction). *)
let blocks_apart (l : loop) (x : access) (y : access) (distances : distances) : bool =
  let coefs (a : access) =
    List.map snd a.rest @ [ a.coef ] @ match a.sym_coef with Some e -> [ literal_factor e ] | None -> []
  in
  x.patch = None && y.patch = None
  &&
  let g = List.fold_left (fun acc k -> Integers.gcd acc (abs k)) 0 (coefs x @ coefs y) in
  g > 1
  &&
  let block s (a : access) =
    let q = Integers.floor_div (a.first - s) g in
    if a.past - s - (q * g) <= g then Some q else None
  in
  let residue first = first - (g * Integers.floor_div first g) in
  (* the index of the block that the access `a` starts in on trip `at` *)
  let index (a : access) at =
    let moving =
      Add
        ( Mul (Lit (a.coef / g), at),
          match a.sym_coef with Some e -> Mul (divided_by g e, at) | None -> Lit 0 )
    in
    fold (List.fold_left (fun acc (t, k) -> Add (acc, Mul (Lit (k / g), atom_idx t))) moving a.rest)
  in
  let d = "rv_tripd" in
  let later = Add (Var l.v, Var d) in
  let distance_facts =
    [ ([ (d, 1) ], -1); Linear_facts.fsub l.hi_form ([ (l.v, 1); (d, 1) ], 1) ]
    @ match distances with Up_to dmax -> [ ([ (d, -1) ], dmax) ] | Every -> []
  in
  Linear_bounds.with_facts ~ge:distance_facts @@ fun () ->
  let ge, ne =
    if !Conditional_facts.quantified = [] then ([], []) else Conditional_facts.instances [ Var l.v; later ]
  in
  Linear_bounds.with_facts ~ge ~ne @@ fun () ->
  (* any shift at which both ranges fit a block and the indices are known distinct *)
  List.exists
    (fun s ->
      match (block s x, block s y) with
      | Some qx, Some qy -> (
          let ix = fold (Add (index x (Var l.v), Lit (qx - min qx qy)))
          and iy = fold (Add (index y later, Lit (qy - min qx qy))) in
          try Conditional_facts.known_distinct ix iy with _ -> false)
      | _ -> false)
    (List.sort_uniq compare [ 0; residue x.first; residue y.first ])

(* the last resort, kept by what it reads *)
let in_blocks_apart (l : loop) (x : access) (y : access) (distances : distances) : bool =
  let cells (a : access) = (a.key, a.coef, a.sym_coef, a.first, a.past) in
  let key = (cells x, cells y, distances) in
  match Hashtbl.find_opt l.blocks key with
  | Some r -> r
  | None ->
      let r = blocks_apart l x y distances in
      Hashtbl.replace l.blocks key r;
      r

(* A symbolic coefficient C (the same on both, the same key): trip v + d's cells start C d above trip
   v's, so C >= (x's end) - (y's start) keeps them apart, for C >= 0.  A stride that is not proved
   nonnegative proves nothing here (`n*(K - 1 - v)` strides down by n: with a bound of at most 0 it
   would be taken as apart). *)
let apart_by_stride (l : loop) (x : access) (y : access) : bool =
  let stride (a : access) = fold (Add (Lit a.coef, Option.value ~default:(Lit 0) a.sym_coef)) in
  x.key = y.key
  && stride x = stride y
  && proved_ge ~context:l.unit_reading.pre (stride x) (Lit (max (x.past - y.first) 0))

(* literal coefficients on the same symbolic terms: decided by integers *)
let literal_cells_meet (l : loop) (x : access) (y : access) (distances : distances) : bool =
  let floor_div = Integers.floor_div in
  let c = y.coef in
  match distances with
  | Up_to dmax when x.coef = c ->
      (* c d lies strictly between (x's start - y's end) and (x's end - y's start) *)
      let least, most =
        if c = 0 then if x.first - y.past < 0 && 0 < x.past - y.first then (1, max_int) else (1, 0)
        else if c > 0 then (floor_div (x.first - y.past) c + 1, floor_div (x.past - y.first - 1) c)
        else (floor_div (y.first - x.past) (-c) + 1, floor_div (y.past - x.first - 1) (-c))
      in
      max 1 least <= min most dmax
  | Up_to dmax ->
      let rec from d =
        d <= dmax
        && (some_index l ~d (x.coef - c) (y.first + (c * d) - x.past) (y.past + (c * d) - x.first)
           || from (d + 1))
      in
      dmax > 4096 || from 1
  | Every when x.coef = c ->
      if c = 0 then x.first < y.past && y.first < x.past
      else if c > 0 then c * max 1 (floor_div (x.first - y.past) c + 1) < x.past - y.first
      else -c * max 1 (floor_div (y.first - x.past) (-c) + 1) < y.past - x.first
  | Every -> true

(* different symbolic terms: apart when y lies above x, or x above y, at both ends of the distance
   range (each side is linear in d) *)
let ordered_apart (l : loop) (x : access) (y : access) (distances : distances) : bool =
  let open Linear_facts in
  let v = l.v in
  let moved = ([ (v, y.coef - x.coef) ], 0) in
  (* d as a form: a literal, or hi - 1 - v (the last trip) *)
  let above (d : form) =
    fadd (fsub (y.rest, 0) (x.rest, 0)) (fadd moved (fadd (fscale y.coef d) ([], y.first - x.past)))
  in
  let below (d : form) =
    fadd (fsub (x.rest, 0) (y.rest, 0)) (fsub ([], x.first - y.past) (fadd moved (fscale y.coef d)))
  in
  let to_last = fsub l.hi_form ([ (v, 1) ], 1) in
  (* it holds on 1 .. min(dmax, hi - 1 - v) when it holds at d = 1 and at that end (d = dmax where
     v + dmax <= hi - 1, d = hi - 1 - v where v + dmax >= hi); with no literal dmax, at d = 1 and
     d = hi - 1 - v *)
  let holds side =
    let proved d = proved_form l (side d) in
    proved ([], 1)
    &&
    match distances with
    | Up_to dmax ->
        Linear_bounds.with_facts ~ge:[ fsub l.hi_form ([ (v, 1) ], 1 + dmax) ] (fun () -> proved ([], dmax))
        && Linear_bounds.with_facts ~ge:[ fsub ([ (v, 1) ], dmax) l.hi_form ] (fun () -> proved to_last)
    | Every -> proved to_last
  in
  holds above || holds below

(* may x's cells in trip v meet y's in trip v + d, one of them writing, for some d of `distances`? *)
let meet (l : loop) (x : access) (y : access) (distances : distances) : bool =
  x.space = y.space && (x.writes || y.writes)
  (* `frame-order` (C4c): a `.qec` record and an invented record of one run share no cell, in
     whatever trips *)
  && (not (x.patch = None && y.patch = None && Address_separation.frame_apart_terms x.rest y.rest))
  &&
  match (x.patch, y.patch) with
  (* the same injective block index on both: distinct trips, distinct blocks *)
  | Some px, Some py -> not (px = py && x.key = y.key)
  | Some _, None | None, Some _ -> true
  | None, None ->
      if x.sym_coef <> None || y.sym_coef <> None then
        not (apart_by_stride l x y || in_blocks_apart l x y distances)
      else if x.key = y.key then literal_cells_meet l x y distances
      else not (ordered_apart l x y distances || in_blocks_apart l x y distances)
