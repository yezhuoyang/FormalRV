(* The cells that a call touches, read from the callee's printed body. *)

open Gexpr
module S = Sys_ast

(* The cells [first, past) past a formal. *)
type cells = { space : string; formal : string; first : int; past : int }

(* The gadgets of the listing under check, and the footprints found so far. *)
let gadgets : S.gadget list ref = ref []
let known : (string, cells list option) Hashtbl.t = Hashtbl.create 32

let read_listing (of_listing : S.gadget list) : unit =
  gadgets := of_listing;
  Hashtbl.reset known

let reset () =
  gadgets := [];
  Hashtbl.reset known

(* The gadget that a call names and what its formals are bound to; None when the listing does not hold it. *)
let callee (name : string) (args : idx list) : (S.gadget * (string * idx) list) option =
  match List.find_opt (fun (g : S.gadget) -> g.S.gname = name) !gadgets with
  | Some g when List.length g.S.gformals = List.length args -> Some (g, List.combine g.S.gformals args)
  | _ -> None

(* The span that a call charges. *)
let span ((g, bind) : S.gadget * (string * idx) list) : idx =
  Table_numbers.settle (fold (subst_idx bind g.S.gspan))

(* A body being read: per space and formal, the hull of the offsets it touches. *)
type reading = {
  formals : string list;
  hulls : (string * string, int * int) Hashtbl.t;
  mutable complete : bool;  (** every cell so far is `formal + literal` *)
}

(* The least and the greatest value of c plus the terms in loop indices, each index over its literal range. *)
let over_ranges ranges terms c =
  List.fold_left
    (fun (least, greatest) (v, k) ->
      let lo, hi = List.assoc v ranges in
      let a = k * lo and b = k * (hi - 1) in
      (least + min a b, greatest + max a b))
    (c, c) terms

(* [length] cells of [space] from [e] on, inside loops over [ranges]. *)
let note (r : reading) ranges (space : string) (e : idx) (length : int option) : unit =
  let terms, c = Canonical_keys.exact_of e in
  match (length, List.partition (fun (v, _) -> List.mem_assoc v ranges) terms) with
  | Some n, (indices, [ (f, 1) ]) when List.mem f r.formals ->
      let least, greatest = over_ranges ranges indices c in
      if least < 0 then r.complete <- false
      else
        let first, past = Option.value ~default:(max_int, min_int) (Hashtbl.find_opt r.hulls (space, f)) in
        Hashtbl.replace r.hulls (space, f) (min first least, max past (greatest + n))
  | _ -> r.complete <- false

let note_operation (r : reading) ranges (o : S.op) : unit =
  List.iter
    (fun (s : S.site) ->
      note r ranges (Accessed_cells.space_of_site s) s.S.sidx (Accessed_cells.site_length s))
    (S.held_sites o @ o.S.work);
  List.iter
    (fun (b : S.rec_band) ->
      let length = match fold b.S.rlen with Lit n -> Some n | _ -> None in
      note r ranges (Accessed_cells.space_of_records b) b.S.rbase length)
    (o.S.writes @ o.S.reads)

(* A gadget whose body names every qubit and record as `formal + literal`, where a loop of literal bounds may add
   a multiple of its index and a call may pass `formal + literal` arguments to a callee of the same kind. None for
   any other, a recursive one included. It is read under the gadget's own facts: it is kept for every caller, so
   it must not depend on the first caller's. *)
let rec of_gadget (g : S.gadget) : cells list option =
  match Hashtbl.find_opt known g.S.gname with
  | Some footprint -> footprint
  | None ->
      Hashtbl.replace known g.S.gname None;
      let body = Sys_census.gadget_body_for_export ~gadgets:!gadgets g in
      let r = { formals = g.S.gformals; hulls = Hashtbl.create 8; complete = true } in
      Own_facts.under_own_facts g.S.gname (fun () -> read_body r [] body);
      let cells (space, formal) (first, past) found = { space; formal; first; past } :: found in
      let footprint = if r.complete then Some (Hashtbl.fold cells r.hulls []) else None in
      Hashtbl.replace known g.S.gname footprint;
      footprint

and read_body (r : reading) ranges (p : S.prog) : unit =
  match p with
  | S.Skip -> ()
  | S.Seq (a, b) ->
      read_body r ranges a;
      read_body r ranges b
  | S.ForRange (v, lo, hi, _, b) -> (
      match (fold lo, fold hi) with
      | Lit l, Lit h -> if h > l then read_body r ((v, (l, h)) :: ranges) b
      | _ -> r.complete <- false)
  | S.Guard (_, b) | S.GuardNot (_, b) -> read_body r ranges b
  | S.Case (_, arms) -> List.iter (fun (_, b) -> read_body r ranges b) arms
  | S.Op o -> note_operation r ranges o
  | S.Call (name, args, _) -> (
      match callee name args with
      | None -> r.complete <- false
      | Some (g, bind) -> (
          match of_gadget g with
          | None -> r.complete <- false
          | Some footprint ->
              List.iter
                (fun c ->
                  note r ranges c.space
                    (Add (List.assoc c.formal bind, Lit c.first))
                    (Some (c.past - c.first)))
                footprint))
