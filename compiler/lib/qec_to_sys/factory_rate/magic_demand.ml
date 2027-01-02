(* The magic states that a listing requests: its units and its program reduced to the requests and to the calls,
   loops and arms that lead to them, each with its start. *)

open Gexpr
module S = Sys_ast

type item =
  | Request of int  (** of a magic kind *)
  | Call of string * idx list
  | Loop of loop
  | Arms of timed list list  (** of a selector: one of them runs *)
  | Block of timed list  (** under a guard *)

and timed = { at : idx; item : item }

and loop = {
  binder : string;
  first : idx;
  past : idx;
  pitch : idx;
  serial : bool;  (** a declared step: the trips run one after another *)
  body : timed list;
  varies : bool;  (** the body reads the binder *)
}

type unit_ = {
  formals : string list;
  span : idx;
  body : timed list;
  key : string list;  (** the formals that can change what a call of the unit requests *)
}

(* [units]: those that request a state, themselves or through a call. *)
type t = { units : (string, unit_) Hashtbl.t; program : timed list }

let rec reads (v : string) (items : timed list) : bool =
  let item = function
    | Request _ -> false
    | Call (_, args) -> List.exists (mentions v) args
    | Loop l -> List.exists (mentions v) [ l.first; l.past; l.pitch ] || reads v l.body
    | Arms arms -> List.exists (reads v) arms
    | Block body -> reads v body
  in
  List.exists (fun t -> mentions v t.at || item t.item) items

(* The items of a body, in order, before those of [rest]. *)
let rec items (p : S.prog) (rest : timed list) : timed list =
  let within item = { at = Lit 0; item } :: rest in
  match p with
  | S.Skip -> rest
  | S.Seq (a, b) -> items a (items b rest)
  | S.Op { kind = S.RequestMagic kind; at; _ } -> { at; item = Request kind } :: rest
  | S.Op _ -> rest
  | S.Call (name, args, at) -> { at; item = Call (name, args) } :: rest
  | S.ForRange (binder, first, past, pitch, body) ->
      let body = items body [] in
      let serial = S.declared_step binder pitch and varies = reads binder body in
      within (Loop { binder; first; past; pitch; serial; body; varies })
  | S.Case (_, arms) -> within (Arms (List.map (fun (_, arm) -> items arm []) arms))
  | S.Guard (_, body) | S.GuardNot (_, body) -> within (Block (items body []))

let rec iter (f : item -> unit) (items : timed list) : unit =
  List.iter
    (fun t ->
      f t.item;
      match t.item with
      | Request _ | Call _ -> ()
      | Loop { body; _ } | Block body -> iter f body
      | Arms arms -> List.iter (iter f) arms)
    items

let collect (f : item -> 'a option) (items : timed list) : 'a list =
  let found = ref [] in
  iter (fun item -> Option.iter (fun x -> found := x :: !found) (f item)) items;
  !found

let calls : timed list -> (string * idx list) list =
  collect (function Call (name, args) -> Some (name, args) | _ -> None)

let requests_itself (items : timed list) : bool =
  collect (function Request kind -> Some kind | _ -> None) items <> []

(* The units that request a state, themselves or through a call. *)
let requesting (bodies : (string, timed list) Hashtbl.t) : (string, unit) Hashtbl.t =
  let callers = Hashtbl.create 64 and found = Hashtbl.create 64 in
  let rec mark name =
    if not (Hashtbl.mem found name) then (
      Hashtbl.replace found name ();
      List.iter mark (Hashtbl.find_all callers name))
  in
  Hashtbl.iter
    (fun name body -> List.iter (fun (callee, _) -> Hashtbl.add callers callee name) (calls body))
    bodies;
  Hashtbl.iter (fun name body -> if requests_itself body then mark name) bodies;
  found

(* Without the loops that lead to no request. *)
let rec prune (found : (string, unit) Hashtbl.t) (items : timed list) : timed list =
  let leads body =
    requests_itself body || List.exists (fun (name, _) -> Hashtbl.mem found name) (calls body)
  in
  let keep t =
    match t.item with
    | Request _ | Call _ -> Some t
    | Loop l ->
        if leads l.body then Some { t with item = Loop { l with body = prune found l.body } } else None
    | Arms arms -> Some { t with item = Arms (List.map (prune found) arms) }
    | Block body -> Some { t with item = Block (prune found body) }
  in
  List.filter_map keep items

(* A recursive unit is measured once per rank: its key holds only the formals that its self calls pass unchanged or
   lowered by a number (`d - 1`); an address that moves with the recursion would make every node a walk of its own.
   The values of the others are those of the first node of that rank reached. None for a unit that is not
   recursive. *)
let rank_formals (name : string) (u : unit_) : string list option =
  let lowered f = function Var v | Sub (Var v, Lit _) -> v = f | _ -> false in
  match List.filter (fun (callee, _) -> callee = name) (calls u.body) with
  | [] -> None
  | own ->
      let rank i f =
        List.for_all (fun (_, args) -> Option.fold ~none:false ~some:(lowered f) (List.nth_opt args i)) own
      in
      Some (List.filteri rank u.formals)

(* Set the keys: a formal counts that a loop's bound or pitch reads, or that is passed on to one that counts. *)
let set_keys (units : (string, unit_) Hashtbl.t) : unit =
  let in_loops u =
    let bounds = collect (function Loop l -> Some [ l.first; l.past; l.pitch ] | _ -> None) u.body in
    List.filter (fun f -> List.exists (List.exists (mentions f)) bounds) u.formals
  in
  let update f = Hashtbl.filter_map_inplace (fun name u -> Some { u with key = f name u }) units in
  update (fun _ u -> in_loops u);
  let passed = Hashtbl.create 64 in
  Hashtbl.iter (fun name u -> Hashtbl.replace passed name (calls u.body)) units;
  let counts f (callee, args) =
    match Hashtbl.find_opt units callee with
    | Some u when List.compare_lengths u.formals args = 0 ->
        List.exists2 (fun formal arg -> List.mem formal u.key && mentions f arg) u.formals args
    | _ -> false
  in
  let rec grow () =
    let changed = ref false in
    update (fun name u ->
        let fresh f = (not (List.mem f u.key)) && List.exists (counts f) (Hashtbl.find passed name) in
        match List.filter fresh u.formals with
        | [] -> u.key
        | more ->
            changed := true;
            more @ u.key);
    if !changed then grow ()
  in
  grow ();
  update (fun name u -> Option.value ~default:u.key (rank_formals name u))

let of_listing (file : S.sys_file) : t =
  let bodies = Hashtbl.create 64 in
  List.iter (fun (g : S.gadget) -> Hashtbl.replace bodies g.gname (items g.gbody [])) file.gadgets;
  let found = requesting bodies in
  let units = Hashtbl.create 64 in
  List.iter
    (fun (g : S.gadget) ->
      if Hashtbl.mem found g.gname then
        let body = Hashtbl.find bodies g.gname in
        Hashtbl.replace units g.gname { formals = g.gformals; span = g.gspan; body; key = [] })
    file.gadgets;
  set_keys units;
  Hashtbl.filter_map_inplace (fun _ u -> Some { u with body = prune found u.body }) units;
  { units; program = prune found (items file.body []) }
