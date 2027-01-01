(* C6, dependences between the trips of a loop (F32).

   C6 dependences compare the operations of one scope in program order.  A loop whose trips
   overlap in time (a period below its trip's span: `pipeline-loops`, and the options built on
   it) also needs every operation of trip v to end before a conflicting operation of a later
   trip v + d starts: end_x <= d * per + start_y, for every pair on a common cell with one
   writing.  This check reads the listing alone.  A cell's address is linear in the loop
   index (`exact` form); trip v + d shifts it by d times its coefficient of v.  For a literal
   period and trip span S, the distances d < ceil(S / per) are compared one by one (further
   trips start after trip v ends); otherwise d >= 1 is compared at once, as d = 1 + e.  A
   body with control statements, an address non-linear in the index, a symbolic length:
   not compared (counted). *)

open Gexpr
module S = Sys_ast
open Canonical_keys
open Operation_keys
open Scope_order
open Trip_proofs
open Trip_times
open Trip_accesses

type report = {
  mutable pairs : int;  (** the pairs of accesses compared, and the loops proved serial *)
  mutable not_compared : int;
  mutable conflicts : string list;  (** proved: an operation starts before one that it depends on ends *)
  mutable unverified : string list;
}

let report () : report = { pairs = 0; not_compared = 0; conflicts = []; unverified = [] }
let count_pair (rep : report) : unit = rep.pairs <- rep.pairs + 1
let conflict (rep : report) (m : string) : unit = rep.conflicts <- m :: rep.conflicts
let unverified (rep : report) (m : string) : unit = rep.unverified <- m :: rep.unverified

(* A loop the check does not compare: fine when its trips run one after another; otherwise listed
   (its trips may overlap and nothing checks them). *)
let uncompared rep (u : unit_reading) v lo hi per b why : unit =
  rep.not_compared <- rep.not_compared + 1;
  if not (sequential_loop u ~lo ~hi v per b) then
    unverified rep
      (Printf.sprintf "%s: the trips of the loop over `%s` may overlap and are not compared (%s)" u.unit_name
         v why)

(* A declared trip clock: trip v runs at its body's times plus the steps before it, so trip v + 1
   starts `per` (the step of trip v) after trip v.  Its trips run one after another when every start
   of trip v + 1, plus that step, is at or after every end of trip v: the sequential test with the
   step as the period, or the span check's proof.  Proved: counted as ordered.  Otherwise listed (its
   trips may overlap and nothing else compares them). *)
let declared_step rep (u : unit_reading) ~clocked v lo hi per b : unit =
  let fits =
    Serial_loops.all_fit ~unit_name:u.unit_name ~binder:v ~step:(pp (fold per)) (Lazy.force clocked)
  in
  if fits || sequential_loop u ~lo ~hi v per b then count_pair rep
  else begin
    rep.not_compared <- rep.not_compared + 1;
    unverified rep
      (Printf.sprintf
         "%s: the trips of the declared-step loop over `%s` are not proved to run one after another"
         u.unit_name v)
  end

(* the trips of one loop that are compared: the loop, its period and body, the items of a trip, and
   their accesses by space, each with its item's number *)
type trips = {
  rep : report;
  loop : Trip_cells.loop;
  per : idx;
  body : S.prog;
  items : item array;
  by_space : (string, (int * access) list) Hashtbl.t;
  definite_only : bool;  (** an address was not read: only a definite conflict is listed *)
}

let add_to (h : ('k, 'a list) Hashtbl.t) (k : 'k) (a : 'a) : unit =
  Hashtbl.replace h k (a :: Option.value ~default:[] (Hashtbl.find_opt h k))

(* Each item's start and end from a base common to all of them; None when they differ in their
   symbolic terms or read the index. *)
let relative_times (t : trips) : (int array * int array) option =
  let forms = Array.map (fun it -> (exact_of it.starts, exact_of it.ends)) t.items in
  let terms (f : Linear_facts.form) = List.sort compare (fst f) in
  let base = terms (fst forms.(0)) in
  let free e = not (Gexpr.mentions t.loop.v e) in
  if
    Array.for_all (fun (s, e) -> terms s = base && terms e = base) forms
    && Array.for_all (fun it -> free it.starts && free it.ends) t.items
  then Some (Array.map (fun (s, _) -> snd s) forms, Array.map (fun (_, e) -> snd e) forms)
  else None

(* the same literal cells at a distance d <= dmax that the loop's literal bounds reach *)
let same_cells_within (l : Trip_cells.loop) (dmax : int) (a : access) (b : access) : bool =
  a.exact && b.exact && a.key = b.key && a.sym_coef = None && b.sym_coef = None && a.patch = None
  && b.patch = None && a.coef = b.coef
  &&
  let c = b.coef in
  let least =
    if c = 0 then 1
    else if c > 0 then Integers.floor_div (a.first - b.past) c + 1
    else Integers.floor_div (b.first - a.past) (-c) + 1
  in
  let d = max 1 least in
  match (Trip_cells.literal l.lo, Trip_cells.literal l.hi) with
  | Some lo, Some hi -> d <= dmax && hi - lo >= d + 1
  | _ -> false

(* Literal times and period: for each pair, the distances where the later trip starts before the
   earlier one's item ends (1 .. dmax), and whether the cells meet there. *)
let compare_literal (t : trips) (period : int) ((starts, ends) : int array * int array) : unit =
  let l = t.loop in
  let v = l.v in
  let furthest i j =
    let gap = ends.(i) - starts.(j) in
    let dmax = if gap <= 0 then 0 else Integers.floor_div (gap - 1) period in
    (* no further than the loop's trips reach: two trips of a loop of n are at most n - 1 apart, and
       at a greater distance the cells of two rows may coincide *)
    match (Trip_cells.literal l.lo, Trip_cells.literal l.hi) with
    | Some lo, Some hi -> min dmax (hi - lo - 1)
    | _ -> dmax
  in
  let list_pair (i, a) (j, b) dmax =
    let message cells =
      Printf.sprintf
        "%s: in the loop over `%s`, trip %s+d's `%s` (1 <= d <= %d) starts before trip %s's `%s` ends (by %d \
         ns at d = 1), on %s (%s; %s)"
        l.unit_reading.unit_name v v t.items.(j).label dmax v t.items.(i).label
        (ends.(i) - period - starts.(j))
        cells (pretty v a) (pretty v b)
    in
    if same_cells_within l dmax a b then conflict t.rep (message "a common cell")
    else if not t.definite_only then unverified t.rep (message "cells not proved apart")
  in
  let compare_space _ accesses =
    let listed = Hashtbl.create 16 in
    let compare_pair (i, a) (j, b) =
      if not (Hashtbl.mem listed (i, j)) then
        let dmax = furthest i j in
        if dmax >= 1 then begin
          count_pair t.rep;
          if Trip_cells.meet l a b (Up_to dmax) then begin
            Hashtbl.replace listed (i, j) ();
            list_pair (i, a) (j, b) dmax
          end
        end
    in
    List.iter (fun x -> List.iter (compare_pair x) accesses) accesses
  in
  Hashtbl.iter compare_space t.by_space

(* A definite conflict at d = 1: the same exact cells on every trip (no index in the address), trip
   v + 1's item provably starting before trip v's ends (a literal difference), in a loop of at least
   two trips.  The first one found is listed. *)
let next_trip_conflict (t : trips) : bool =
  let l = t.loop in
  let v = l.v in
  let two_trips =
    match (Trip_cells.literal l.lo, Trip_cells.literal l.hi) with
    | Some lo, Some hi -> hi - lo >= 2
    | _ -> proved_ge ~context:l.unit_reading.pre l.hi (Add (l.lo, Lit 2))
  in
  let found = ref false in
  if two_trips then begin
    let candidates = Hashtbl.create 64 in
    Hashtbl.iter
      (fun _ ->
        List.iter (fun (i, a) ->
            if a.exact && a.coef = 0 && a.sym_coef = None && a.patch = None && a.inner_coefs = [] then
              add_to candidates a.key (i, a)))
      t.by_space;
    (* each item's end and next-trip start as linear forms, read once *)
    let form e =
      let terms, c = exact_of e in
      (List.sort compare terms, c)
    in
    let ends = Array.map (fun it -> lazy (form it.ends)) t.items in
    let next_starts =
      Array.map
        (fun it -> lazy (form (fold (Add (t.per, subst_idx [ (v, Add (Var v, Lit 1)) ] it.starts)))))
        t.items
    in
    let compare_pair (i, a) (j, b) =
      if (not !found) && (a.writes || b.writes) && a.first < b.past && b.first < a.past then
        let end_terms, end_ = Lazy.force ends.(i) and start_terms, start = Lazy.force next_starts.(j) in
        if end_terms = start_terms && end_ > start then begin
          found := true;
          conflict t.rep
            (Printf.sprintf
               "%s: in the loop over `%s`, trip %s+1's `%s` starts %d ns before trip %s's `%s` ends, on a \
                common cell (%s; %s)"
               l.unit_reading.unit_name v v t.items.(j).label (end_ - start) v t.items.(i).label (pretty v a)
               (pretty v b))
        end
    in
    Hashtbl.iter
      (fun _ accesses -> List.iter (fun x -> List.iter (compare_pair x) accesses) accesses)
      candidates
  end;
  !found

(* a symbolic period: the later trip at d = 1 (later trips start later still) *)
let compare_next_trip (t : trips) : unit =
  let l = t.loop in
  let v = l.v in
  let compare_space _ accesses =
    let listed = Hashtbl.create 16 in
    let compare_pair (i, a) (j, b) =
      if (not (Hashtbl.mem listed (i, j))) && Trip_cells.meet l a b Every then begin
        count_pair t.rep;
        let ends = t.items.(i).ends and next = fold (Add (t.per, t.items.(j).starts)) in
        if not (proved_ge ~context:l.unit_reading.pre next ends) then begin
          Hashtbl.replace listed (i, j) ();
          unverified t.rep
            (Printf.sprintf
               "%s: in the loop over `%s`, trip %s+1's `%s` starts at %s, not proved after trip %s's `%s` \
                ends (at %s), on cells not proved apart (%s; %s)"
               l.unit_reading.unit_name v v t.items.(j).label (pp next) v t.items.(i).label (pp ends)
               (pretty v a) (pretty v b))
        end
      end
    in
    List.iter (fun x -> List.iter (compare_pair x) accesses) accesses
  in
  Hashtbl.iter compare_space t.by_space

(* times or a period that are not literal *)
let compare_any (t : trips) : unit =
  let l = t.loop in
  if (not t.definite_only) && sequential_loop l.unit_reading ~lo:l.lo ~hi:l.hi l.v t.per t.body then
    count_pair t.rep
  else if (not (next_trip_conflict t)) && not t.definite_only then
    let reads_index it = Gexpr.mentions l.v it.starts || Gexpr.mentions l.v it.ends in
    if Array.exists reads_index t.items then
      unverified t.rep
        (Printf.sprintf "%s: the trips of the loop over `%s` may overlap and their times read the index"
           l.unit_reading.unit_name l.v)
    else compare_next_trip t

let compare_trips (t : trips) : unit =
  let name = t.loop.unit_reading.unit_name and n = Array.length t.items in
  k6_where := Printf.sprintf "trips %s: loop over %s, %d items: comparing" name t.loop.v n;
  let t0 = Unix.gettimeofday () in
  let how =
    match (fold t.per, relative_times t) with
    | Lit p, Some times when p > 0 ->
        compare_literal t p times;
        Printf.sprintf "period %d" p
    | _ ->
        compare_any t;
        "any distance"
  in
  if k6_stats then
    Printf.eprintf "[trips] %s %s: %d items, compare %.1f s over %s\n%!" name t.loop.v n
      (Unix.gettimeofday () -. t0)
      how

(* one loop with a period *)
let periodic rep (u : unit_reading) v lo hi per b : unit =
  (* the accesses are read with lo <= v <= hi - 1, and the frame facts re-derived there *)
  Linear_bounds.with_facts ~ge:(range_facts v lo hi) @@ fun () ->
  Linear_bounds.with_facts ~ge:(frame_forms u.unit_name) @@ fun () ->
  let r = reader u v in
  let items = items r [] b in
  (* a body none of whose items could be read has no items and is not compared either: the failure is
     asked first (otherwise a loop of one call to a callee without a footprint is passed over in
     silence) *)
  match r.unread with
  | Some why -> uncompared rep u v lo hi per b why
  | None when items = [] -> ()
  | None ->
      Option.iter (uncompared rep u v lo hi per b) r.opaque;
      (* a pair of trips v and v + d >= v + 1 runs only where v <= hi - 2 (each access's form was
         read on the whole range, so it holds at v + d too) *)
      let two_run = Linear_facts.fsub (exact_of hi) ([ (v, 1) ], 2) in
      (* a bound written `a - x` (truncated; min(a, b) is `a - (a - b)`) is at most a *)
      let below_minuend =
        match fold hi with Sub (a, _) -> [ Linear_facts.fsub (exact_of a) (exact_of hi) ] | _ -> []
      in
      Linear_bounds.with_facts ~ge:(two_run :: below_minuend) @@ fun () ->
      Linear_bounds.with_facts ~ge:(frame_forms u.unit_name) @@ fun () ->
      let by_space = Hashtbl.create 16 in
      List.iteri (fun i it -> List.iter (fun a -> add_to by_space a.space (i, a)) it.accesses) items;
      compare_trips
        {
          rep;
          loop = Trip_cells.loop u v lo hi;
          per;
          body = b;
          items = Array.of_list items;
          by_space;
          definite_only = r.opaque <> None;
        }

let rec loops rep (u : unit_reading) ~clocked (p : S.prog) : unit =
  match p with
  | S.Seq _ -> List.iter (loops rep u ~clocked) (s_items p)
  (* `empty-ranges`: a loop of one trip at most has no two trips to order; its loops are read at its
     only index, as the span check reads them (their steps are the ones its fits name) *)
  | S.ForRange (v, lo, hi, _, b) when !Serial_loops.empty_ranges && Sysc_ir.at_most_one lo hi ->
      loops rep u ~clocked (Serial_loops.only_trip v lo b)
  | S.ForRange (v, lo, hi, per, b) ->
      k6_where := Printf.sprintf "trips %s: loop over %s: reading" u.unit_name v;
      if S.declared_step v per then declared_step rep u ~clocked v lo hi per b
      else periodic rep u v lo hi per b;
      (* the loops of the body run within one trip of this loop: its range holds for them (an address
         `(k + a - (1 + v)) - 1280` of an inner loop is linear only once v <= k - 1 is known, and
         until then its block is not proved apart from any other) *)
      Linear_bounds.with_facts ~ge:(range_facts v lo hi) (fun () -> loops rep u ~clocked b)
  | S.Guard (_, b) | S.GuardNot (_, b) -> loops rep u ~clocked b
  | S.Case (_, arms) -> List.iter (fun (_, b) -> loops rep u ~clocked b) arms
  | S.Skip | S.Op _ | S.Call _ -> ()

(* The loops of the unit `unit_name`, under its carried preconditions (every call establishes them),
   then its frame facts (P6: its invented frames lie above its `.qec` frames' extents). *)
let c6_trips ~(dur : S.op -> idx) (rep : report) (unit_name : string) (body : S.prog) : unit =
  let clocked = lazy (Serial_loops.clocked_loops body) in
  let framed pre () =
    Linear_bounds.with_facts ~ge:(frame_forms unit_name) (fun () ->
        loops rep { unit_name; pre; dur } ~clocked body)
  in
  let q0 = !Conditional_facts.quantified in
  Fun.protect ~finally:(fun () -> Conditional_facts.quantified := q0) @@ fun () ->
  match Hashtbl.find_opt Expand_env.unit_requires unit_name with
  | Some r ->
      Conditional_facts.quantified := Conditional_facts.quantified_of r;
      let ge, ne = Linear_bounds.facts_of_requires r in
      Linear_bounds.with_facts ~ge ~ne (framed (Linear_bounds.ge_pairs r))
  | None ->
      Conditional_facts.quantified := [];
      framed [] ()
