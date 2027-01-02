(* The faults a replay can plant in its listing, each a control of one check: the check must refuse the listing.

     SYSC_K6_MUTATE=unit,k,d     in that unit, the k-th operation on a qubit whose start is no literal starts d ns
                                 earlier; with d past its slack it overlaps what it depends on, and C6 must report the
                                 order violated
     SYSC_TRIPS_MUTATE=1         every literal loop period of 2 or more is halved (trips overlap that did not)
     SYSC_L3_MUTATE=unit[,k]     the k-th decode (default the first) inside a loop whose bound reads a 0/1 indicator
                                 `1 - y` reads its band one bit later *)

open Formalrv_compile
open Sys_ast

let map_body (file : sys_file) (name : string) (f : prog -> prog) : sys_file =
  let map (g : gadget) = if g.gname = name then { g with gbody = f g.gbody } else g in
  { file with gadgets = List.map map file.gadgets }

(* [f] on each operation in listing order; [enter] gives what [f] is told inside a loop, from its bound. *)
let rec map_operations ~(enter : 'a -> Gexpr.idx -> 'a) (f : 'a -> op -> op) (here : 'a) (p : prog) : prog =
  let map = map_operations ~enter f in
  match p with
  | Seq (a, b) ->
      let a = map here a in
      Seq (a, map here b)
  | ForRange (v, lo, hi, per, b) -> ForRange (v, lo, hi, per, map (enter here hi) b)
  | Guard (bits, b) -> Guard (bits, map here b)
  | Case (sel, arms) -> Case (sel, List.map (fun (j, b) -> (j, map here b)) arms)
  | Op o -> Op (f here o)
  | p -> p

(* [f] on the k-th operation that [counts] *)
let at_count k counts f =
  let seen = ref 0 in
  fun here o ->
    if not (counts here o) then o
    else begin
      let n = !seen in
      incr seen;
      if n = k then f o else o
    end

let start_earlier (file : sys_file) (fault : string) : sys_file =
  let target, k, d =
    match String.split_on_char ',' fault with
    | [ u; k; d ] -> (u, int_of_string k, int_of_string d)
    | _ -> failwith "SYSC_K6_MUTATE=unit,k,d"
  in
  let clocked () o = o.sites <> [] && match Gexpr.fold o.at with Lit _ -> false | _ -> true in
  let earlier o =
    let at = Gexpr.fold (Sub (o.at, Lit d)) in
    let text = Gexpr.pp at in
    Printf.printf "K6 mutate: %s, operation %d: `%s` starts at %s\n%!" target k (opkind_pretty o.kind)
      (if String.length text > 120 then String.sub text 0 120 ^ " ..." else text);
    { o with at }
  in
  map_body file target (map_operations ~enter:(fun () _ -> ()) (at_count k clocked earlier) ())

let halve_periods (file : sys_file) : sys_file =
  let rec halve = function
    | ForRange (v, lo, hi, per, b) ->
        let per = match Gexpr.fold per with Lit k when k >= 2 -> Gexpr.Lit (k / 2) | e -> e in
        ForRange (v, lo, hi, per, halve b)
    | Seq (a, b) -> Seq (halve a, halve b)
    | Guard (bits, b) -> Guard (bits, halve b)
    | Case (sel, arms) -> Case (sel, List.map (fun (j, b) -> (j, halve b)) arms)
    | p -> p
  in
  let gadgets = List.map (fun (g : gadget) -> { g with gbody = halve g.gbody }) file.gadgets in
  { file with body = halve file.body; gadgets }

let read_later (file : sys_file) (fault : string) : sys_file =
  let target, k =
    match String.split_on_char ',' fault with
    | [ u ] -> (u, 0)
    | [ u; k ] -> (u, int_of_string k)
    | _ -> failwith "SYSC_L3_MUTATE=unit[,k]"
  in
  let rec has_indicator : Gexpr.idx -> bool = function
    | Sub (Lit 1, y) -> ( match y with Lit _ -> false | _ -> true)
    | Add (a, b) | Sub (a, b) | Mul (a, b) -> has_indicator a || has_indicator b
    | _ -> false
  in
  let enter inside hi = inside || has_indicator (Gexpr.fold hi) in
  let is_decode inside o =
    inside && match o.kind with DecodeSyndrome _ | DecodeSyndromeInput _ -> true | _ -> false
  in
  let later o =
    Printf.eprintf "[l3 mutate] %s: decode %d reads one bit later\n%!" target k;
    { o with reads = List.map (fun band -> { band with rbase = Gexpr.Add (band.rbase, Lit 1) }) o.reads }
  in
  map_body file target (map_operations ~enter (at_count k is_decode later) false)
