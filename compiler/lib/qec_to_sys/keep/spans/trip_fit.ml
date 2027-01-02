(* C6, spans: every trip of a loop with a trip clock ends within its step.

   By the listing tables when the body dispatches on a table read at the step's own position, else by the prover with
   lo <= v <= hi - 1.  A loop whose trips fit, each of its statements starting at the base or later, runs its trips
   one after another (`Serial_loops`, which C6 trips reads). *)

open Gexpr
module S = Sys_ast
open Canonical_keys
open Operation_keys
open Span_scope
open Statement_ends

(* The body is one dispatch on a table read at the position of the step, with a literal end in every arm: the first
   position whose step is too short, or None; no answer for another body *)
let by_tables u place (c : clock) : int option option =
  let statements = List.filter (fun x -> x <> S.Skip) (s_items c.body) in
  match (fold c.step, statements, fold c.base) with
  | Arr (steps, at), [ S.Case (Arr (codes, at'), arms) ], Lit base when fold at = fold at' -> (
      let arm_end (code, body) =
        let latest most e = match (most, fold e) with Some m, Lit k -> Some (max m k) | _ -> None in
        let ends = Statement_ends.ends u place ~clocks:(ref []) (c.binder :: c.enclosing) body in
        Option.map (fun k -> (code, k)) (Option.bind ends (List.fold_left latest (Some 0)))
      in
      match
        ( Hashtbl.find_opt S.listing_tables steps,
          Hashtbl.find_opt S.listing_tables codes,
          all (List.map arm_end arms) )
      with
      | Some steps, Some codes, Some needed ->
          let need code = Option.value (List.assoc_opt code needed) ~default:0 in
          let too_short i code = i >= Array.length steps || base + steps.(i) < need code in
          Some (Array.find_mapi (fun i code -> if too_short i code then Some i else None) codes)
      | _ -> None)
  | _ -> None

(* One end of a trip within the step [step], the base included.  [named] reads an expression with its dyadic
   quotients named; [dyadic]: the facts of [trip] relate them. *)
let end_fits u (trip : place) ~named ~dyadic (c : clock) step e =
  let v = c.binder in
  let at_least = at_least trip in
  (* an end that never decreases in the loop index is at most its value at the last trip, `hi - 1` *)
  let at_last_trip () =
    Monotone.nondecreasing v e
    && (not (mentions v c.hi))
    && at_least step (fold (subst_idx [ (v, Sub (c.hi, Lit 1)) ] e))
  in
  at_least step e
  (* with no context at all: a bound that holds everywhere holds on the range, and the range's facts can make the
     prover split too deep *)
  || holds (fun () -> Sysc_prove.geq step e)
  || (dyadic && at_least (named step) (named e))
  || at_last_trip ()
  || Template_fit.at_most v (fold e) step (fun a b -> at_least b a)
  || Presence_bounds.geq_by_bounds at_least step e
  || holds_at_point u trip (fun at ctx -> at_least_at_point ctx (at step) (at e))
  || Table_numbers.at_every_trip v c.lo c.hi (fun at -> at_least (at step) (at e))

(* Each end of a trip against the step *)
let by_prover u place (c : clock) =
  let v = c.binder in
  let step = fold (Add (c.base, c.step)) in
  let trip = in_trip place v c.lo c.hi in
  let equal a b = holds (fun () -> Sysc_prove.equal ~ctx:trip.known.ctx a b) in
  let named, facts, ctx = Loop_clocks.with_dyadic_facts ~equal trip.known.ctx (step :: c.trip_ends) in
  let trip = { trip with known = { trip.known with ctx } } in
  let check e =
    k6_where := Printf.sprintf "spans %s: a trip of the loop over %s" u.name v;
    let ok = end_fits u trip ~named ~dyadic:(facts <> []) c step e in
    trace u (fun () -> Printf.sprintf "trip of %s: %s <= step %s: %b" v (pp (fold e)) (pp (fold step)) ok);
    if ok then proved u
    else begin
      trace u (fun () ->
          "  sampled violation: " ^ Option.value (Sysc_prove.sample_violation step e) ~default:"none");
      left_open u "a trip of the loop over `%s` ends at %s, not proved within its step %s" v
        (pp (fold e))
        (pp (fold step))
    end
  in
  List.iter check c.trip_ends

let rec starts (p : S.prog) : idx list =
  match p with
  | S.Op o -> [ o.at ]
  | S.Call (_, _, at) -> [ at ]
  | S.Seq _ -> List.concat_map starts (s_items p)
  | S.ForRange (_, _, _, _, body) | S.Guard (_, body) | S.GuardNot (_, body) -> starts body
  | S.Case (_, arms) -> List.concat_map (fun (_, body) -> starts body) arms
  | S.Skip -> []

let starts_after_base u place (c : clock) =
  match fold c.base with
  | Lit 0 -> true
  | base ->
      let after t =
        at_least place (fold t) base
        || holds_at_point u (in_trip place c.binder c.lo c.hi) (fun at ctx ->
               holds (fun () -> Sysc_prove.geq ~ctx (at (fold t)) (at base)))
      in
      List.for_all after (starts c.body)

let check u place (c : clock) =
  let v = c.binder in
  let open_before = List.length u.report.span_open in
  (match by_tables u place c with
  | Some None ->
      trace u (fun () -> Printf.sprintf "trip clock over %s: fits by the tables" v);
      proved u
  | Some (Some i) ->
      left_open u "the trip clock of the loop over `%s` is below a trip's end at table position %d" v i
  | None ->
      trace u (fun () ->
          Printf.sprintf "trip clock over %s: %d trip ends against the step" v (List.length c.trip_ends));
      by_prover u place c);
  let fits = List.length u.report.span_open = open_before in
  if fits && starts_after_base u place c then
    Serial_loops.record_fit ~unit_name:u.name ~binder:v ~step:(pp (fold c.step))
