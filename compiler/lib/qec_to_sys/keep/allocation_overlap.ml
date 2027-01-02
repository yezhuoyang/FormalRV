(* C5: the ancilla allocations of a placed unit never overlap.

   Read from the allocated program alone.  An allocation is a request `[base, base + n)`, the
   workspace of a magic request, the frame a call hands its callee (`[frame, frame + width)`,
   the width the callee declares), or the check ancillas of a round-helper call
   (`[abase, abase + |S|)`).

   Every statement gets an extent (`Allocation_extent`).  The checks, each proved for every valuation
   under the ranges of the enclosing loops (`Allocation_order`):
   - two statements of one block are separated: every end of one is at most every start of
     the other, or one of the two candidates is absent.  Statements that surely allocate are
     compared in program order (each with the next); otherwise every pair is compared;
   - the trips of a loop are separated: every end of trip v is at most every start of trip
     v + 1; the loop's extent is then from its first trip's starts to its last trip's ends,
     present where the loop has a trip;
   - a unit's extent lies inside the frame it declares: `[rv_anc, rv_anc + width)`.
   The arms of a dispatch share one extent (one arm runs).  A loop of at most one trip has
   its trip's extent, present where it has the trip.

   With K5 (every group at one base) and C4b (every element below its group's width), two
   distinct live ancillas then have distinct addresses. *)

open Gexpr
open Sysc_ir
open Presence_bounds
open Allocation_extent
open Allocation_order

type report = { mutable separations : int; mutable unproved : string list }

(* the separations proved at the parameter point only (`Known_facts.point_env`) *)
let proved_at_point = ref 0

(* What the check of one unit reads, and where it reports. *)
type unit_check = {
  where : string;  (** the unit's name *)
  helper_width : int;  (** the check ancillas of a round-helper call *)
  width_of : string -> idx option;  (** the ancilla width that a unit declares *)
  formals_of : string -> string list;
  framed : string -> bool;  (** units that are called with a frame *)
  point : Sysc_box.env option;  (** `point-checks`: the unit's environment at the parameter point *)
  report : report;
}

let not_proved (check : unit_check) fmt =
  Printf.ksprintf
    (fun message ->
      check.report.unproved <- Printf.sprintf "%s: %s" check.where message :: check.report.unproved)
    fmt

let separated ?(count = 1) (check : unit_check) = check.report.separations <- check.report.separations + count

(* `point-checks`: does [holds] hold at the parameter point, with its facts and its substitution? *)
let holds_at_point (check : unit_check) (known : Known_facts.t) holds : bool =
  match check.point with
  | None -> false
  | Some env ->
      let sub, known = Known_facts.at_point known env in
      let proved = holds known sub in
      if proved then incr proved_at_point;
      proved

(* Calls *)

let call_extent (check : unit_check) (callee : string) (args : idx list) : Allocation_extent.t =
  if callee = Expand_env.round_data || callee = Expand_env.round_port then (
    match args with
    | [ _; abase; _ ] -> band abase (Lit check.helper_width)
    | _ ->
        not_proved check "a round-helper call without three arguments";
        nothing)
  else if not (check.framed callee) then nothing
  else
    let arity = List.length args in
    match check.width_of callee with
    | Some width when arity >= 3 ->
        let formals = check.formals_of callee in
        band
          (List.nth args (arity - 3))
          (if List.length formals = arity then fold (subst_idx (List.combine formals args) width) else width)
    | _ ->
        not_proved check "the call of `%s` has no declared ancilla width" callee;
        nothing

(* Dispatches: an arm allocates only where the dispatch selects it, so its extent is weighted by that
   condition (the step and the base case of a recursion are told apart) *)

let arm_presence (selector : idx) (arm : int) : idx =
  match (fold selector, arm) with
  | (Sub (Lit 1, Sub (Lit 1, _)) as present), 1 -> present
  | (Sub (Lit 1, Sub (Lit 1, _)) as present), 0 -> Sub (Lit 1, present)
  | _ -> Qec_ast.idx_equal selector (Lit arm)

(* Loops *)

(* Every end of a trip is at most every start of the next, the candidates read through [sub]. *)
let trips_in_order (known : Known_facts.t) (v : string) (sub : idx -> idx) (x : Allocation_extent.t) : bool =
  let next e = sub (fold (subst_idx [ (v, Add (Var v, Lit 1)) ] e)) in
  let read f = List.map (fun (e, p) -> (f e, f p)) in
  all_before known (read sub x.ends) (read next x.starts)

let trips_separated (check : unit_check) (known : Known_facts.t) v lo hi (x : Allocation_extent.t) : bool =
  trips_in_order (Known_facts.inside known v lo hi) v Fun.id x
  (* counted from zero: v = v' + lo with 0 <= v' < hi - lo (a change of variable over the naturals), so
        that `v - lo` and its kin are exact *)
  || (fold lo <> Lit 0
     && (not (Gexpr.mentions v lo))
     &&
     let from_zero e = fold (subst_idx [ (v, Add (Var v, lo)) ] e) in
     trips_in_order (Known_facts.inside known v (Lit 0) (fold (Sub (hi, lo)))) v from_zero x)
  || holds_at_point check known (fun known sub ->
         trips_in_order (Known_facts.inside known v (sub lo) (sub hi)) v sub x)

(* The extent of `for v in lo..hi` whose body has the extent [x]. *)
let loop_extent (check : unit_check) (known : Known_facts.t) v lo hi (x : Allocation_extent.t) :
    Allocation_extent.t =
  let at k e = fold (subst_idx [ (v, k) ] e) in
  let at_trip k ~weight =
    List.map (fun (e, p) -> (at k e, presence_mul weight (if small_presence p then at k p else Lit 1)))
  in
  let count = fold (Sub (hi, lo)) in
  if x.starts = [] then nothing
  else if at_most_one lo hi then
    { starts = at_trip lo ~weight:count x.starts; ends = at_trip lo ~weight:count x.ends }
  else begin
    if trips_separated check known v lo hi x then separated check
    else
      not_proved check "the trips of the loop over `%s` are not proved separated (ends %s; next starts %s)" v
        (show x.ends)
        (show (List.map (fun (s, p) -> (at (Add (Var v, Lit 1)) s, p)) x.starts));
    (* present where the loop has a trip *)
    let weight = fold (Sub (Lit 1, Sub (Lit 1, count))) in
    { starts = at_trip lo ~weight x.starts; ends = at_trip (fold (Sub (hi, Lit 1))) ~weight x.ends }
  end

(* Blocks *)

(* Is item i before item j?  Through a hub where there is one: an item surely present whose every start is
   at most its every end.  Item i before hub k and hub k before item j put i before j wherever both are
   present (E_i <= S_k <= E_k <= S_j); one comparison per neighbour instead of one per pair. *)
let order_through_hubs (known : Known_facts.t) (items : Allocation_extent.t array) : int -> int -> bool =
  let surely = List.map (fun (e, _) -> (e, Lit 1)) in
  let hub =
    Array.map
      (fun x ->
        surely_allocates x
        && List.for_all (fun s -> List.for_all (fun e -> le known s e) (surely x.ends)) (surely x.starts))
      items
  in
  let memo = Hashtbl.create 64 in
  let rec ordered i j =
    match Hashtbl.find_opt memo (i, j) with
    | Some r -> r
    | None ->
        let rec first_hub k = if k >= j then None else if hub.(k) then Some k else first_hub (k + 1) in
        let r =
          (match first_hub (i + 1) with Some k -> ordered i k && ordered k j | None -> false)
          || before known items.(i) items.(j)
        in
        Hashtbl.replace memo (i, j) r;
        r
  in
  ordered

(* every pair of the items separated, in either order *)
let check_pairs (check : unit_check) (known : Known_facts.t) (items : Allocation_extent.t array) : unit =
  let n = Array.length items in
  if n > 600 then not_proved check "a block of %d allocations is not in increasing order" n
  else
    let ordered = order_through_hubs known items in
    for i = 0 to n - 1 do
      for j = i + 1 to n - 1 do
        let a = items.(i) and b = items.(j) in
        if
          ordered i j || before known b a
          || holds_at_point check known (fun known sub ->
                 let a = Allocation_extent.subst sub a and b = Allocation_extent.subst sub b in
                 before known a b || before known b a)
        then separated check
        else
          not_proved check "two allocations are not proved separated: [%s, %s) and [%s, %s)" (show a.starts)
            (show a.ends) (show b.starts) (show b.ends)
      done
    done

let block_extent (check : unit_check) (known : Known_facts.t) (items : Allocation_extent.t list) :
    Allocation_extent.t =
  let rec in_order = function a :: (b :: _ as rest) -> before known a b && in_order rest | _ -> true in
  match List.filter (fun x -> x.starts <> []) items with
  | [] -> nothing
  | [ x ] -> x
  | first :: rest as items when List.for_all surely_allocates items && in_order items ->
      separated ~count:(List.length rest) check;
      { starts = first.starts; ends = (List.nth rest (List.length rest - 1)).ends }
  | items ->
      check_pairs check known (Array.of_list items);
      join items

(* Units *)

let rec extent (check : unit_check) (known : Known_facts.t) (p : prog) : Allocation_extent.t =
  match p with
  | Skip | Def _ | IDef _ -> nothing
  | Op (ReqA (base, count, _)) -> band base count
  | Op (Magic (_, _, (QA first :: _ as work))) -> band first (Lit (List.length work))
  | Op _ -> nothing
  | Call (callee, args) -> call_extent check callee args
  | Guard (_, body) | GuardNot (_, body) -> extent check known body
  | Cases (selector, arms) ->
      join (List.map (fun (j, arm) -> weigh (arm_presence selector j) (extent check known arm)) arms)
  | For (v, lo, hi, body) ->
      loop_extent check known v lo hi (prune (extent check (Known_facts.inside known v lo hi) body))
  | Seq _ -> block_extent check known (List.map (extent check known) (items p))

(* the allocations of a unit inside the frame `[origin, origin + width)` it declares *)
let check_frame (check : unit_check) (known : Known_facts.t) ~(origin : idx) ~(width : idx)
    (x : Allocation_extent.t) : unit =
  let limit = fold (Add (origin, width)) in
  List.iter
    (fun s ->
      if le known (origin, Lit 1) s then separated check
      else
        not_proved check "an allocation at %s is not proved at or above the frame of the unit"
          (pp (fold (fst s))))
    x.starts;
  List.iter
    (fun (e, p) ->
      if
        le known (e, p) (limit, Lit 1)
        || holds_at_point check known (fun known sub -> le known (sub e, sub p) (sub limit, Lit 1))
      then separated check
      else
        not_proved check "an allocation ending at %s is not proved inside the declared width %s"
          (pp (fold e))
          (pp (fold width)))
    x.ends

let check ~(helper_width : int) ~(width_of : string -> idx option) ~(formals_of : string -> string list)
    ~(framed : string -> bool) ?(requires : Requires.t = []) (report : report) (u : unit_) : unit =
  let check =
    {
      where = u.uname;
      helper_width;
      width_of;
      formals_of;
      framed;
      report;
      point = !Known_facts.point_env u.uname;
    }
  in
  let known = Known_facts.of_requires requires in
  let x = extent check known u.ubody in
  match width_of u.uname with
  | Some width when u.uprogram -> check_frame check known ~origin:(Lit 0) ~width x
  | Some width when framed u.uname -> check_frame check known ~origin:(Var Sysc_alloc.frame_anc) ~width x
  | _ -> ()

let reset () = proved_at_point := 0
