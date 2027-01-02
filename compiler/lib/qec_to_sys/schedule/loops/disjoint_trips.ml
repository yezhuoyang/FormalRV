(* `independent-trips`: the proof that the calls of two trips of a loop touch disjoint cells, at every distance. *)

open Gexpr
open Service_demand
open Footprints

(* A footprint entry of a call, at the call's arguments.  Its accesses happen only where its loops (hi, lo) run. *)
type entry = { space : string; write : bool; base : idx; len : idx; loops : (idx * idx) list }

(* The entries of the calls (footprint, arguments by formal) in the trip [later] after the first *)
let entries (loop : Two_trips.loop) (later : idx) (calls : (fp list * (string * idx) list) list) : entry list
    =
  let trip = Two_trips.at loop later in
  let of_call (footprint, arguments) =
    let arguments = List.map (fun (formal, e) -> (formal, fold (subst_idx trip e))) arguments in
    let at e = fold (subst_idx arguments e) in
    let entry f =
      {
        space = f.fspace;
        write = f.fwrite;
        base = at f.fbase;
        len = at f.flen;
        loops = List.map (fun (hi, lo) -> (at hi, at lo)) f.fguard;
      }
    in
    List.map entry footprint
  in
  List.concat_map of_call calls

(* Under the facts in force *)
let apart_now (a : entry) (b : entry) : bool =
  let ge x y =
    Linear_bounds.provable_ge (Linear_facts.fsub (Linear_bounds.form_of x) (Linear_bounds.form_of y))
  in
  let span e len = Linear_terms.span_of e.base (Lit len) in
  let literal_spans_apart =
    match (lit a.len, lit b.len) with
    | Some x, Some y -> not (Address_separation.may_overlap (span a x) (span b y))
    | _ -> false
  in
  lit a.len = Some 0
  || lit b.len = Some 0
  || literal_spans_apart
  || ge b.base (fold (Add (a.base, a.len)))
  || ge a.base (fold (Add (b.base, b.len)))

let apart (a : entry) (b : entry) : bool =
  let running (hi, lo) = Loop_range.not_empty lo hi :: Loop_range.presence lo hi in
  let loops = a.loops @ b.loops in
  apart_now a b
  || (loops <> [] && Linear_bounds.with_facts ~ge:(List.concat_map running loops) (fun () -> apart_now a b))

let proved (loop : Two_trips.loop) (calls : (fp list * (string * idx) list) list) : bool =
  Two_trips.(compared loop any_later) @@ fun () ->
  Linear_bounds.with_fact_atoms @@ fun () ->
  let first = entries loop (Lit 0) calls and later = entries loop Two_trips.any_later calls in
  let agree a b = a.space <> b.space || (not (a.write || b.write)) || apart a b in
  (* each entry against itself first: an operand that the trips share fails there at once *)
  List.for_all2 agree first later && List.for_all (fun a -> List.for_all (agree a) later) first
