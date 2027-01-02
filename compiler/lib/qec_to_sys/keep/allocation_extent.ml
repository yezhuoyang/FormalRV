(* The extent of a statement's ancilla allocations: candidate starts and candidate ends, each an address
   with its presence (0 where the statement allocates nothing there, as an empty loop).  The allocations lie
   between the least present start and the greatest present end. *)

open Gexpr
open Canonical_keys
open Presence_bounds

type bound = idx * idx (* (address, presence) *)
type t = { starts : bound list; ends : bound list }

let nothing = { starts = []; ends = [] }

(* `[base, base + count)`, surely allocated *)
let band (base : idx) (count : idx) : t =
  { starts = [ (fold base, Lit 1) ]; ends = [ (fold (Add (base, count)), Lit 1) ] }

let map (f : bound -> bound) (x : t) : t = { starts = List.map f x.starts; ends = List.map f x.ends }

(* every address and presence rewritten *)
let subst (sub : idx -> idx) : t -> t = map (fun (e, p) -> (sub e, sub p))

(* present only where [w] is *)
let weigh (w : idx) : t -> t = map (fun (e, p) -> (e, presence_mul w p))
let surely_allocates (x : t) = List.for_all (fun (_, p) -> fold p = Lit 1) (x.starts @ x.ends)

(* the first of each (address, presence) by canonical keys, in order (keys computed once each) *)
let distinct (l : bound list) : bound list =
  let seen = Hashtbl.create 16 in
  List.filter
    (fun (e, p) ->
      let key = (ck e, ck p) in
      if Hashtbl.mem seen key then false
      else (
        Hashtbl.replace seen key ();
        true))
    l

let join (xs : t list) : t =
  {
    starts = distinct (List.concat_map (fun x -> x.starts) xs);
    ends = distinct (List.concat_map (fun x -> x.ends) xs);
  }

(* Of the ends that differ by a literal at every valuation and have the same presence, only the largest
   bounds the others (both are present together, the others never later); of such starts only the
   smallest.  A trip comparison of every end with every next start then compares the bounding ones only (a
   loop body of a lookup has hundreds of each). *)
let prune (x : t) : t =
  let pick better l =
    let best = Hashtbl.create 16 and order = ref [] in
    List.iter
      (fun (e, p) ->
        let terms, c = Exact_forms.exact (fold e) in
        let key = (ck p, List.sort compare terms) in
        match Hashtbl.find_opt best key with
        | None ->
            Hashtbl.replace best key (c, (e, p));
            order := key :: !order
        | Some (c0, _) -> if better c c0 then Hashtbl.replace best key (c, (e, p)))
      l;
    List.rev_map (fun key -> snd (Hashtbl.find best key)) !order
  in
  { starts = pick (fun c c0 -> c < c0) x.starts; ends = pick (fun c c0 -> c > c0) x.ends }

(* the addresses, for a message *)
let show (l : bound list) : string = String.concat " | " (List.map (fun (e, _) -> pp (fold e)) l)
