(* A control statement of a listing as one item of its scope: the cells that its body names without an index of
   its own, each from the first start to the last end. *)

open Gexpr
open Operation_keys
module S = Sys_ast

type access = { cells : Accessed_cells.t; starts : idx; ends : idx; approximate : bool }

(* [free]: whether an expression reads no index of the loops around, inside the statement. *)
let of_operation ~skip ~(free : idx -> bool) (duration : S.op -> idx) (o : S.op) : access list option =
  if not (free o.S.at) then None
  else
    let free_site (s : S.site) = free s.S.sidx
    and free_band (b : S.rec_band) = free b.S.rbase && free b.S.rlen in
    let cells =
      Accessed_cells.of_operation ~skip
        {
          o with
          S.sites = List.filter free_site o.S.sites;
          work = List.filter free_site o.S.work;
          writes = List.filter free_band o.S.writes;
          reads = List.filter free_band o.S.reads;
        }
    in
    let cells =
      match o.S.kind with
      | S.ParityRecord _ -> List.filter (fun (c : Accessed_cells.t) -> c.written) cells
      | _ -> cells
    in
    let ends = fold (Add (o.S.at, duration o)) in
    Some (List.map (fun cells -> { cells; starts = o.S.at; ends; approximate = false }) cells)

(* A call over its whole interval on its callee's footprint (a hull), so approximate. *)
let of_call ~(free : idx -> bool) (name : string) (args : idx list) (at : idx) : access list option =
  let on_footprint ((_, bind) as callee) footprint =
    let ends = fold (Add (at, Call_footprints.span callee)) in
    let access (c : Call_footprints.cells) =
      let base = fold (Add (List.assoc c.formal bind, Lit c.first)) in
      if not (free base) then None
      else
        let terms, first = Canonical_keys.exact_of base in
        let past = first + (c.past - c.first) in
        let cells =
          { Accessed_cells.name = Accessed_cells.name c.space terms; first; past; written = true }
        in
        Some { cells; starts = at; ends; approximate = true }
    in
    List.filter_map access footprint
  in
  Option.bind (Call_footprints.callee name args) (fun ((g, _) as callee) ->
      Option.map (on_footprint callee) (Call_footprints.of_gadget g))

(* The accesses of a statement inside loops over [indices]; None when a time depends on an index or a call hides
   its footprint. Every part is read even then, for what it passes to [skip]. *)
let rec of_statement ~(skip : unit -> unit) (duration : S.op -> idx) (indices : string list) (p : S.prog) :
    access list option =
  let inside indices = of_statement ~skip duration indices in
  let free e = not (List.exists (fun v -> List.mem v indices) (Sysc_ir.expr_vars e)) in
  let all parts =
    if List.exists Option.is_none parts then None else Some (List.concat_map Option.get parts)
  in
  match p with
  | S.Skip -> Some []
  | S.Op o -> of_operation ~skip ~free duration o
  | S.Seq _ -> all (List.map (inside indices) (s_items p))
  | S.ForRange (v, lo, hi, per, b) ->
      if S.declared_step v per || not (free per) then None
      else
        (* from an access of the first trip to that of the last one, a tail of periods later *)
        let over_trips accesses =
          let tail = fold (Mul (Sub (Sub (hi, lo), Lit 1), per)) in
          List.map (fun a -> { a with ends = fold (Add (a.ends, tail)) }) accesses
        in
        Option.map over_trips (inside (v :: indices) b)
  | S.Guard (_, b) | S.GuardNot (_, b) -> inside indices b
  | S.Case (_, arms) -> all (List.map (fun (_, b) -> inside indices b) arms)
  | S.Call (name, args, at) -> if free at then of_call ~free name args at else None
