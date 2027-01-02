(* C6, dependences within a scope: the listing keeps the order of operations that depend on each other.

   The scheduler (P6) places the operations of a segment by a list scheduler. Two operations that touch a common
   qubit, or a common record that one of them writes, keep program order in time: the later starts no earlier
   than the earlier ends. This is read from the allocated program (program order) and the listing (times), scope
   by scope; the i-th occurrence of an operation in one is the i-th occurrence in the other (K6 matched them).

   Addresses are compared through their exact linear forms (Accessed_cells): two qubits are the same when the
   forms are equal, two record bands overlap when their forms differ by a constant smaller than the lengths.
   Accesses whose forms differ in their variable part are not compared (P6 separates them by facts this check
   does not repeat). A loop, a guard or a dispatch is one item of its scope (Scope_extents), then its body is a
   scope of its own. What could not be compared is counted. *)

open Gexpr
open Sysc_ir
module S = Sys_ast
open Canonical_keys
open Operation_keys

(* The reading of one unit: its name, its operations' durations, and the pairs of forms proved in order. *)
type reading = { unit_name : string; duration : S.op -> idx; proved : Scope_cells.proved }

let key_of_listing (o : S.op) : string option =
  match o with
  | { S.kind = S.RequestAncilla n; S.sites = [ site ]; _ } -> Some (site_request_key site n)
  | _ -> ( try listing_key o with Changed _ -> None)

let key_of_allocated (o : op) : string option =
  match o with
  | ReqA (base, n, _) -> Some (request_key base n)
  | _ -> ( try asc_key o with Changed _ -> None)

(* The operations of a listing's scope by key, each key's in order, and its control statements in order. *)
let listing_scope (listing : S.prog) : (string, S.op Queue.t) Hashtbl.t * S.prog list =
  let by_key : (string, S.op Queue.t) Hashtbl.t = Hashtbl.create 64 in
  let add o key =
    match Hashtbl.find_opt by_key key with
    | Some occurrences -> Queue.add o occurrences
    | None ->
        let occurrences = Queue.create () in
        Queue.add o occurrences;
        Hashtbl.replace by_key key occurrences
  in
  let control = function
    | S.Op o ->
        Option.iter (add o) (key_of_listing o);
        None
    | (S.ForRange _ | S.Guard _ | S.GuardNot _ | S.Case _) as statement -> Some statement
    | _ -> None
  in
  let controls = List.filter_map control (s_items listing) in
  (by_key, controls)

(* Two exclusive presences that the listing merged into one dispatch are one dispatch here too, each arm its
   loop's body at trip 0. *)
let merge_presences (controls : S.prog list) (statements : prog list) : prog list =
  let dispatched selector =
    List.exists
      (function
        | S.Case (selector', arms) ->
            same selector selector' && List.sort compare (List.map fst arms) = [ 0; 1 ]
        | _ -> false)
      controls
  in
  let rec merge = function
    | (For _ as a) :: (For _ as b) :: rest -> (
        match exclusive_presences a b with
        | Some (selector, present, absent) when dispatched selector ->
            Cases (selector, [ (1, at_trip_0 present); (0, at_trip_0 absent) ]) :: merge rest
        | _ -> a :: merge (b :: rest))
    | statement :: rest -> statement :: merge rest
    | [] -> []
  in
  merge statements

(* A control statement of the listing has the shape of one of the allocated program. *)
let same_shape (statement : prog) (listed : S.prog) : bool =
  match (statement, listed) with
  | For (v, lo, hi, _), S.ForRange (v', lo', hi', _, _) -> v = v' && same lo lo' && same hi hi'
  | Guard _, S.Guard _ | GuardNot _, S.GuardNot _ -> true
  | Cases (_, alternatives), S.Case (_, arms) -> List.length alternatives = List.length arms
  | _ -> false

(* The first of [controls] with a statement's shape and those after it. The scheduler's own loops, the batches of
   a request and the 0/1-trip wrappers are passed over. *)
let rec next_of_shape (statement : prog) (controls : S.prog list) : (S.prog * S.prog list) option =
  match controls with
  | [] -> None
  | listed :: rest ->
      if same_shape statement listed then Some (listed, rest) else next_of_shape statement rest

let check_operation (r : reading) cells by_key (o : op) : unit =
  let in_order key (listed : S.op) =
    let finish = fold (Add (listed.S.at, r.duration listed)) in
    List.iter
      (fun range ->
        Scope_cells.check cells ~approximate:false key [ listed.S.at ] range;
        Scope_cells.record cells ~approximate:false finish range)
      (Accessed_cells.of_operation ~skip:Order_report.not_compared listed)
  in
  match key_of_allocated o with
  | None -> ()
  | Some key -> Option.iter (in_order key) (Option.bind (Hashtbl.find_opt by_key key) Queue.take_opt)

(* A control statement as one item: every access first against what came before, then recorded. *)
let check_control (r : reading) cells (listed : S.prog) : unit =
  match Scope_extents.of_statement ~skip:Order_report.not_compared r.duration [] listed with
  | None -> Order_report.not_compared ()
  | Some accesses ->
      List.iter
        (fun (a : Scope_extents.access) ->
          Scope_cells.check cells ~approximate:a.approximate "an operation of a loop or guard" [ a.starts ]
            a.cells)
        accesses;
      List.iter
        (fun (a : Scope_extents.access) -> Scope_cells.record cells ~approximate:a.approximate a.ends a.cells)
        accesses

let rec check_scope (r : reading) (allocated : prog) (listing : S.prog) : unit =
  k6_where := "c6 scope";
  let by_key, controls = listing_scope listing in
  let cells = Scope_cells.create r.unit_name r.proved in
  let statements = merge_presences controls (items allocated) in
  let alone = match statements with [ _ ] -> true | _ -> false in
  let check controls statement =
    match statement with
    | Op o ->
        check_operation r cells by_key o;
        controls
    | For _ | Guard _ | GuardNot _ | Cases _ -> (
        match next_of_shape statement controls with
        | None ->
            Order_report.not_compared ();
            controls
        | Some (listed, rest) ->
            (* a control statement alone in its scope (a representative helper's dispatch over a thousand arms) has
               nothing to be ordered against: its accesses are not read *)
            if not alone then check_control r cells listed;
            check_bodies r statement listed;
            rest)
    | _ -> controls
  in
  ignore (List.fold_left check controls statements)

and check_bodies (r : reading) (statement : prog) (listed : S.prog) : unit =
  match (statement, listed) with
  | For (_, _, _, body), S.ForRange (_, _, _, _, listed)
  | Guard (_, body), S.Guard (_, listed)
  | GuardNot (_, body), S.GuardNot (_, listed) ->
      check_scope r body listed
  | Cases (_, alternatives), S.Case (_, arms) ->
      (* arms by their label: a merged pair of presences lists arm 1 first *)
      List.iter
        (fun (label, body) ->
          match List.assoc_opt label arms with
          | Some listed -> check_scope r body listed
          | None -> Order_report.not_compared ())
        alternatives
  | _ -> ()

let c6_order (unit_name : string) (allocated : prog) (listing : S.prog) : unit =
  match !Operation_durations.charged with
  | None ->
      failwith
        "C6 (order of dependent operations): the operations' durations are not set, so the check cannot run"
  | Some duration -> check_scope { unit_name; duration; proved = Hashtbl.create 64 } allocated listing
