(* The covers of a unit while its schedule is walked: the n-th operation of the schedule is the n-th of the unit,
   so it has the roles that the unit's covers gave it, and the schedule gives its time. *)

open Gexpr
open Cover_verdict
open Cover_supports
module S = Sys_ast

type cover = {
  stmt : string;
  width : int option;
  mutable scope : int; (* the sequence of its request *)
  mutable depth : int; (* the loops around that sequence *)
  mutable start : idx option;
  mutable place : string * int; (* the address of its first qubit, split *)
  mutable release : idx option;
  mutable read : (int * idx) list; (* a qubit read in the sequence, the end of its readout *)
  mutable read_elsewhere : bool;
  mutable faced : (bool * idx) list; (* single qubits it is coupled to *)
  mutable blocks : chunk list; (* the rows of a `coverLayer` call *)
  mutable anywhere : string option;
  mutable closed : bool;
}

type t = {
  name : string; (* the unit *)
  measure_ns : int;
  roles : Cover_roles.t option; (* none: the unit holds no cover of its own *)
  covers : cover array;
  mutable loops : (string * idx * idx) list; (* around the point, innermost first *)
  mutable ops : int;
  mutable calls : int;
  mutable scopes : int;
}

let start ~measure_ns name (roles : Cover_roles.t option) : t =
  let cover stmts width =
    {
      stmt = Cover_roles.statements stmts;
      width;
      scope = -1;
      depth = 0;
      start = None;
      place = ("", 0);
      release = None;
      read = [];
      read_elsewhere = false;
      faced = [];
      blocks = [];
      anywhere = None;
      closed = false;
    }
  in
  let covers = match roles with None -> [||] | Some r -> Array.map2 cover r.stmts r.widths in
  { name; measure_ns; roles; covers; loops = []; ops = 0; calls = 0; scopes = 0 }

(* A sequence of the walk, by its number. *)
let enter (t : t) =
  t.scopes <- t.scopes + 1;
  t.scopes - 1

let in_loop (t : t) loop f =
  let around = t.loops in
  t.loops <- loop :: around;
  let result = f () in
  t.loops <- around;
  result

(* The cover faces the qubits at [address] (with [offsets]: the sites of a row above it). An address read inside
   loops that the cover's sequence is not in stands for every value of their indices. *)
let face (t : t) (c : cover) ?offsets ~anc (address : idx) =
  let inner = List.filteri (fun k _ -> k < List.length t.loops - c.depth) t.loops in
  let over values (v, lo, hi) =
    match (values, fold lo, fold hi) with
    | Some es, Lit l, Lit h when (h - l) * List.length es <= 4096 ->
        let at x k = fold (subst_idx [ (v, Lit (l + k)) ] x) in
        Some (List.concat_map (fun x -> List.init (max 0 (h - l)) (at x)) es)
    | _ -> None
  in
  let read = List.filter (fun (v, _, _) -> reads v address) inner in
  match (List.fold_left over (Some [ address ]) read, offsets) with
  | None, _ -> c.anywhere <- Some "its layer is in a loop whose range is not a number"
  | Some es, None -> c.faced <- List.map (fun base -> (anc, base)) es @ c.faced
  | Some es, Some offs -> c.blocks <- List.map (fun base -> { anc; base; offs }) es @ c.blocks

let displaced (t : t) (c : cover) what =
  fail
    "%s: the schedule does not list the unit's operations in the unit's order (the %s of the cover of `%s` \
     names other qubits): the check cannot place its covers"
    t.name what c.stmt

(* Whether an address is of the cover's group: qubit [k] of it when given, else any of its qubits, where the
   address has the request's symbolic part. *)
let of_cover (c : cover) ?k (address : idx) : bool =
  let symbolic, at = Linear_terms.split address and symbolic0, first = c.place in
  match (k, c.width) with
  | Some k, _ -> symbolic = symbolic0 && at = first + k
  | None, _ when symbolic <> symbolic0 -> true
  | None, Some width -> at >= first && at < first + width
  | None, None -> at >= first

let play (t : t) scope (o : S.op) (role : Cover_roles.role) =
  let only what c = match o.sites with [ site ] -> site.sidx | _ -> displaced t c what in
  match role with
  | Request id ->
      let c = t.covers.(id) in
      c.place <- Linear_terms.split (only "request" c);
      c.scope <- scope;
      c.depth <- List.length t.loops;
      c.start <- Some o.at
  | Release id ->
      let c = t.covers.(id) in
      if not (of_cover c ~k:0 (only "release" c)) then displaced t c "release";
      if c.scope = scope then c.release <- Some o.at
  | Read (id, k) -> (
      let c = t.covers.(id) in
      if not (of_cover c ?k (only "readout" c)) then displaced t c "readout";
      match k with
      | Some k when c.scope = scope -> c.read <- (k, fold (Add (o.at, Lit t.measure_ns))) :: c.read
      | _ -> c.read_elsewhere <- true)
  | Couple (id, operand) -> (
      let c = t.covers.(id) in
      match (List.nth_opt o.sites operand, List.nth_opt o.sites (1 - operand)) with
      | Some site, Some own when site.shi = None && own.shi = None ->
          if own.sreg = S.RData || not (of_cover c own.sidx) then displaced t c "layer";
          face t c ~anc:(site.sreg <> S.RData) site.sidx
      | _ -> displaced t c "layer")

(* An operation of the schedule, in the sequence [scope]. *)
let listed (t : t) scope (o : S.op) =
  Option.iter
    (fun (r : Cover_roles.t) ->
      if t.ops >= Bytes.length r.kinds || Bytes.get r.kinds t.ops <> Cover_roles.kind_of_listed o then
        fail
          "%s: the schedule does not list the unit's operations in the unit's order (operation %d): the \
           check cannot place its covers"
          t.name t.ops;
      List.iter (play t scope o) (Option.value ~default:[] (Hashtbl.find_opt r.ops t.ops)))
    t.roles;
  t.ops <- t.ops + 1

(* A call, which may lay the layer of a cover: [helpers] has the sites of each layer's rows. *)
let called (t : t) helpers callee args =
  let layer = Option.bind t.roles (fun (r : Cover_roles.t) -> Hashtbl.find_opt r.calls t.calls) in
  (match (layer, args) with
  | None, _ -> ()
  | Some id, _ :: block :: dbase :: _ ->
      let c = t.covers.(id) in
      let offsets =
        match Hashtbl.find_opt helpers callee with
        | Some sites -> sites
        | None -> fail "%s: the rows of %s are not read" t.name callee
      in
      if not (of_cover c block) then displaced t c "layer";
      face t c ~offsets ~anc:false dbase
  | Some _, _ -> fail "%s: a call of %s without its block" t.name callee);
  t.calls <- t.calls + 1

(* The end of the last readout, when every qubit of the group is read in the sequence of its request: the latest of
   ends with one symbolic part. *)
let last_readout (c : cover) : idx option =
  let all_read width =
    (not c.read_elsewhere) && width > 0
    && List.sort_uniq compare (List.map fst c.read) = List.init width Fun.id
  in
  if not (Option.fold ~none:false ~some:all_read c.width) then None
  else
    let ends = List.map (fun (_, e) -> (Linear_terms.split e, e)) c.read in
    let (symbolic, _), _ = List.hd ends in
    if List.exists (fun ((s, _), _) -> s <> symbolic) ends then None
    else
      let latest (at, e) ((_, at'), e') = if at' > at then (at', e') else (at, e) in
      Some (snd (List.fold_left latest (min_int, Option.get c.start) ends))

(* The covers whose request is in the sequence [scope], once it is walked. *)
let close (t : t) scope : Cover_lives.life list =
  let life (c : cover) =
    c.closed <- true;
    incr covers;
    let who = Printf.sprintf "the cover of `%s`" c.stmt in
    let until =
      match (last_readout c, c.release) with
      | Some e, _ | None, Some e -> e
      | None, None ->
          fail "%s: %s is not released in the sequence that requests it: its lifetime is not read" t.name who
    in
    let faced = match c.anywhere with Some why -> Any why | None -> Qubits (c.blocks @ chunks_of c.faced) in
    Cover_lives.life who faced (Option.get c.start) [ until ]
  in
  List.filter_map
    (fun c -> if c.scope = scope && not c.closed then Some (life c) else None)
    (Array.to_list t.covers)

(* The walk has read every operation and every cover of the unit. *)
let finish (t : t) =
  Option.iter
    (fun (r : Cover_roles.t) ->
      if t.ops <> Bytes.length r.kinds then
        fail "%s: the schedule lists %d operations and the unit has %d: the check cannot place its covers"
          t.name t.ops (Bytes.length r.kinds);
      Array.iter
        (fun (c : cover) ->
          if not c.closed then
            fail "%s: the request of the cover of `%s` is not in the schedule" t.name c.stmt)
        t.covers;
      if t.covers <> [||] then incr units_with_covers)
    t.roles
