(* The operations of a unit that belong to a cover, read after P4, where groups have names. *)

open Gexpr
open Sysc_ir
open Cover_verdict
module S = Sys_ast

type role =
  | Request of int
  | Release of int
  | Read of int * int option (* the qubit's index in the group, when a number *)
  | Couple of int * int (* the operand that is the covered qubit: 0 or 1 *)

(* The covers of a unit: [kinds] one letter an operation, in the unit's order; [ops] and [calls] the roles of the
   n-th operation and the cover whose layer the n-th call is; a cover's statements and the width of its group. *)
type t = {
  kinds : Bytes.t;
  ops : (int, role list) Hashtbl.t;
  calls : (int, int) Hashtbl.t;
  stmts : string list array;
  widths : int option array;
}

let kind_of_op : op -> char = function
  | G1 _ -> 'g'
  | G2 _ -> 'G'
  | Meas _ -> 'm'
  | Decode _ -> 'd'
  | Frame _ -> 'f'
  | Parity _ -> 'p'
  | Magic _ -> 'k'
  | Rotate _ -> 'o'
  | Req _ | ReqA _ -> 'q'
  | Rel _ | RelA _ -> 'l'
  | Route _ -> 'r'
  | Premise _ -> 'x'

let kind_of_listed (o : S.op) : char =
  match o.S.kind with
  | S.Gate1q _ -> 'g'
  | S.Gate2q _ -> 'G'
  | S.Measure _ -> 'm'
  | S.DecodeSyndrome _ | S.DecodeSyndromeInput _ | S.DecodeSyndromeStreamed _ -> 'd'
  | S.PauliFrameUpdate | S.PauliFrameTable -> 'f'
  | S.ParityRecord _ -> 'p'
  | S.RequestMagic _ -> 'k'
  | S.PpmRotate _ -> 'o'
  | S.RequestAncilla _ -> 'q'
  | S.ReleaseAncilla _ -> 'l'
  | S.Route -> 'r'
  | S.Premise _ -> 'x'
  | S.IdleExtract _ -> 'i'

(* the sites of every row a `coverLayer` helper lays a block over, from the helper's alternatives *)
let helper_sites (u : unit_) : int array =
  let at_zero e =
    try Some (idx_eval (fun v -> if v = "dbase" then 0 else raise Not_found) e) with _ -> None
  in
  let sites =
    List.concat_map
      (function
        | G2 (_, a, b) ->
            List.filter_map
              (function
                | (QD e | QP e) when List.mem "dbase" (expr_vars e) -> (
                    match at_zero e with
                    | Some q -> Some q
                    | None ->
                        fail "%s: the site %s of a row is not a number above the block's base" u.uname (pp e))
                | _ -> None)
              [ a; b ]
        | _ -> [])
      (ops_of u.ubody)
  in
  Array.of_list (List.sort_uniq compare sites)

let statements (stmts : string list) = String.concat "` and `" stmts
let has_prefix = Expand_env.has_prefix

(* The groups whose base an operand names. *)
let groups_of (e : idx) =
  List.filter_map
    (fun v -> if Expand_env.is_base_var v then Some (Expand_env.group_of_base_var v) else None)
    (expr_vars e)

let iter_prog f body = ignore (fold_prog (fun () p -> f p) () body)

(* A call of a `coverLayer` helper names its cover by the group's base: one that no statement recorded is a cover
   the table does not hold. *)
let refuse_unrecorded (u : unit_) =
  iter_prog
    (function
      | Call (name, [ _; cw; _ ]) when has_prefix Expand_env.cover_prefix name ->
          fail
            "%s: the call of %s lays the block at %s over a row, and no statement of the unit is recorded \
             for it"
            u.uname name (pp cw)
      | _ -> ())
    u.ubody

(* The covers of a unit: the group of each, numbered in the order of the requests. *)
type found = {
  unit_ : unit_;
  ids : (string, int) Hashtbl.t;
  of_cover : string list array; (* the statements of each *)
  group_widths : int option array;
}

let find (u : unit_) recorded : found =
  let of_group g = List.filter (fun (_, h, _) -> h = Some (group_origin g)) recorded in
  let ids = Hashtbl.create 8 and widths = Hashtbl.create 8 and groups = ref [] in
  iter_prog
    (function
      | Def (g, w, _) when of_group g <> [] ->
          Hashtbl.replace widths g (match fold w with Lit k -> Some k | _ -> None)
      | Op (Req g) when of_group g <> [] ->
          if Hashtbl.mem ids g then fail "%s: the group %s of a cover is requested twice" u.uname g;
          Hashtbl.replace ids g (Hashtbl.length ids);
          groups := g :: !groups
      | _ -> ())
    u.ubody;
  let groups = Array.of_list (List.rev !groups) in
  {
    unit_ = u;
    ids;
    of_cover = Array.map (fun g -> List.sort_uniq compare (List.map (fun (_, _, s) -> s) (of_group g))) groups;
    group_widths = Array.map (fun g -> Option.join (Hashtbl.find_opt widths g)) groups;
  }

let cover c = function QG (g, _) -> Hashtbl.find_opt c.ids g | _ -> None

(* Whether the other operand of a gate is a qubit of a block: data, an absolute address, or a group that holds
   encoded blocks. *)
let covered c ~own = function
  | QD _ | QP _ | QA _ -> true
  | QG (h, _) ->
      (match own with QG (g, _) -> h <> g | _ -> true)
      && (List.mem (c.unit_.uname, group_origin h) !Expand_env.port_groups
         || Hashtbl.mem Expand_env.port_group_n (group_origin h))

let roles_of_op c (o : op) : role list =
  let role id make = Option.to_list (Option.map make id) in
  match o with
  | Req g -> role (Hashtbl.find_opt c.ids g) (fun id -> Request id)
  | Rel g -> role (Hashtbl.find_opt c.ids g) (fun id -> Release id)
  | Meas (_, (QG (_, e) as q), _) ->
      role (cover c q) (fun id -> Read (id, match fold e with Lit k -> Some k | _ -> None))
  | G2 (_, a, b) ->
      let couple own other operand =
        if covered c ~own other then role (cover c own) (fun id -> Couple (id, operand)) else []
      in
      couple b a 0 @ couple a b 1
  | Premise (name, qubits, _) ->
      List.iter
        (fun q ->
          Option.iter
            (fun id ->
              fail "%s: the premise %s acts on the cover of `%s`" c.unit_.uname name
                (statements c.of_cover.(id)))
            (cover c q))
        qubits;
      []
  | _ -> []

(* The cover whose layer a call is. A cover is followed in the unit that prepares it: no other unit gets one. *)
let layer_of_call c name args : int option =
  let covers_in e = List.filter_map (Hashtbl.find_opt c.ids) (groups_of e) in
  let first () = statements c.of_cover.(List.hd (List.concat_map covers_in args)) in
  match args with
  | [ _; block; _ ] when has_prefix Expand_env.cover_prefix name -> (
      match covers_in block with
      | [ id ] -> Some id
      | _ ->
          fail
            "%s: the call of %s lays the block at %s over a row, and the block is not one cover of the unit"
            c.unit_.uname name (pp block))
  | [ _; check; _ ]
    when (has_prefix Expand_env.ladder_prefix name || has_prefix Expand_env.fan_prefix name)
         && covers_in check <> [] ->
      fail "%s: a qubit of the cover of `%s` is the check qubit of %s" c.unit_.uname (first ()) name
  | _ ->
      if
        List.exists (fun e -> covers_in e <> []) args
        && not (Expand_env.is_round_helper name || Expand_env.is_dispatch_helper name)
      then
        fail "%s: the cover of `%s` is handed to %s: a cover is followed in the unit that prepares it"
          c.unit_.uname (first ()) name;
      None

let of_found (c : found) : t =
  let ops = Hashtbl.create 64 and calls = Hashtbl.create 8 and kinds = Buffer.create 1024 in
  let call = ref 0 in
  iter_prog
    (function
      | Op o ->
          let roles = roles_of_op c o in
          if roles <> [] then Hashtbl.replace ops (Buffer.length kinds) roles;
          Buffer.add_char kinds (kind_of_op o)
      | Call (name, args) ->
          Option.iter (Hashtbl.replace calls !call) (layer_of_call c name args);
          incr call
      | _ -> ())
    c.unit_.ubody;
  { kinds = Buffer.to_bytes kinds; ops; calls; stmts = c.of_cover; widths = c.group_widths }

(* The covers of every unit that holds one, by unit, and the sites of the `coverLayer` helpers. *)
let of_units (units : unit_ list) : (string, t) Hashtbl.t * (string, int array) Hashtbl.t =
  let by_unit = Hashtbl.create 16 and helpers = Hashtbl.create 4 in
  List.iter
    (fun (u : unit_) ->
      if has_prefix Expand_env.cover_prefix u.uname then Hashtbl.replace helpers u.uname (helper_sites u))
    units;
  List.iter
    (fun (u : unit_) ->
      let recorded = List.filter (fun (n, _, _) -> n = u.uname) !Expand_env.cover_groups in
      List.iter
        (fun (_, group, statement) ->
          if group = None then
            fail
              "%s: `%s` lays a stored block over the rows: a cover the check follows is a block its unit \
               prepares and reads"
              u.uname statement)
        recorded;
      if recorded = [] then refuse_unrecorded u
      else Hashtbl.replace by_unit u.uname (of_found (find u recorded)))
    units;
  (by_unit, helpers)
