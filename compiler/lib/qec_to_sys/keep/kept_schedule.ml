(* K6: the schedule only chooses times.

   In every scope the listing holds the operations and calls of the allocated program, and its loops, guards and
   dispatches in order, with equal bounds, conditions and selectors (Sysc_keep lists the three shapes that the
   scheduler introduces). Operations and calls are compared as counts of their keys. *)

open Gexpr
open Sysc_ir
module S = Sys_ast
open Canonical_keys
open Operation_keys

type counts = (string, int) Hashtbl.t

let count (t : counts) key = Option.value ~default:0 (Hashtbl.find_opt t key)
let bump (t : counts) key by = Hashtbl.replace t key (by + count t key)

(* One scope of a unit, in the allocated program and in the listing. *)
type scope = {
  unit_name : string;
  recursive : string -> bool;
  allocated : counts;
  listed : counts;
  mutable controls : prog list;  (** the allocated control statements that the listing has not reached *)
  requests : counts;  (** the listing's ancilla requests, each as one operation *)
  mutable batches : (string * idx * idx * idx) list;  (** and those that it splits into batches *)
  under_presence : (string, unit) Hashtbl.t;
      (** an operation of symbolic width under a 0/1-trip loop: one occurrence, however many exclusive forms
          it is written in *)
}

let refuse (s : scope) fmt = Printf.ksprintf (fun why -> changed "%s: %s" s.unit_name why) fmt

(* A recursive unit is passed its span as a last argument. *)
let listed_call_key (s : scope) name args =
  let args = if s.recursive name then List.filteri (fun i _ -> i < List.length args - 1) args else args in
  call_key name args

let same_loop (v, lo, hi) = function
  | For (v', lo', hi', _) -> v = v' && same lo lo' && same hi hi'
  | _ -> false

(* The loop that the scheduler puts around an operation of symbolic width. *)
let presence_operation (p : S.prog) : string option =
  match p with
  | S.ForRange (v, lo, hi, _, S.Op o)
    when fold lo = Lit 0 && at_most_one lo hi && not (List.mem v (expr_vars o.S.at)) ->
      listing_key o
  | _ -> None

(* The ancilla requests of the allocated program, in order; its other statements go into the scope. *)
let read_allocated (s : scope) (allocated : prog) : (idx * idx) list =
  let request = function
    | Op (ReqA (base, n, _)) -> Some (base, n)
    | statement ->
        (match statement with
        | Op o -> Option.iter (fun key -> bump s.allocated key 1) (asc_key o)
        | Call (name, args) -> bump s.allocated (call_key name args) 1
        | For _ | Guard _ | GuardNot _ | Cases _ -> s.controls <- statement :: s.controls
        | Skip -> ()
        | Seq _ | Def _ | IDef _ -> refuse s "an unplaced statement reached scheduling");
        None
  in
  let requests = List.filter_map request (items allocated) in
  s.controls <- List.rev s.controls;
  requests

(* Every request of the allocated program is in the listing, as one operation or as its batches, and no other. *)
let check_requests (s : scope) (requests : (idx * idx) list) : unit =
  let find (base, n) =
    let key = request_key base n in
    if count s.requests key > 0 then bump s.requests key (-1)
    else
      match List.partition (batch_of base n) s.batches with
      | _ :: more, rest -> s.batches <- more @ rest
      | [], _ ->
          refuse s "the request of %s ancillas at %s is not in the listing" (pp (fold n)) (pp (fold base))
  in
  List.iter find requests;
  Hashtbl.iter
    (fun key left -> if left > 0 then refuse s "the listing has `%s`, the allocated program does not" key)
    s.requests;
  if s.batches <> [] then refuse s "the listing has a batched request the allocated program does not have"

let count_under_presence (s : scope) : unit =
  Hashtbl.iter
    (fun key () ->
      if Hashtbl.mem s.listed key then
        refuse s "`%s` is in the listing both plainly and under a presence loop" key;
      Hashtbl.replace s.listed key 1)
    s.under_presence

(* A second reading, only where the plain keys disagree: the operations and calls whose keys are counted
   differently on the two sides are keyed again under the symbolic nest identity (`ck_nest`) and counted again.
   Equal keys still denote equal naturals, so what differs after it is a real difference. An operation under a
   presence loop keeps its plain key. *)
let read_again (s : scope) (allocated : prog) (listing : S.prog) : unit =
  let odd : (string, unit) Hashtbl.t = Hashtbl.create 8 in
  Hashtbl.iter (fun key n -> if count s.listed key <> n then Hashtbl.replace odd key ()) s.allocated;
  Hashtbl.iter (fun key n -> if count s.allocated key <> n then Hashtbl.replace odd key ()) s.listed;
  if Hashtbl.length odd > 0 then begin
    k6_where := "k6 nest keys";
    let rekey counts key_of =
      match key_of () with
      | Some plain when Hashtbl.mem odd plain ->
          let move nested =
            if nested <> plain then (
              bump counts plain (-1);
              bump counts nested 1)
          in
          Option.iter move (with_nest_keys key_of)
      | _ -> ()
    in
    List.iter
      (function
        | Op (ReqA _) -> ()
        | Op o -> rekey s.allocated (fun () -> asc_key o)
        | Call (name, args) -> rekey s.allocated (fun () -> Some (call_key name args))
        | _ -> ())
      (items allocated);
    List.iter
      (function
        | S.Op { S.kind = S.RequestAncilla _; _ } -> ()
        | S.Op o -> rekey s.listed (fun () -> listing_key o)
        | S.Call (name, args, _) -> rekey s.listed (fun () -> Some (listed_call_key s name args))
        | _ -> ())
      (s_items listing);
    let drop_zero = Hashtbl.filter_map_inplace (fun _ n -> if n = 0 then None else Some n) in
    drop_zero s.allocated;
    drop_zero s.listed;
    k6_where := "k6 after nest keys"
  end

(* Every key counted differently, both sides: a key that the listing spells another way shows up as one missing
   and one extra. *)
let check_counts (s : scope) : unit =
  let missing key n found =
    if count s.listed key = n then found
    else
      Printf.sprintf "the allocated program has `%s` %d time(s), the listing %d" key n (count s.listed key)
      :: found
  and extra key n found =
    if Hashtbl.mem s.allocated key then found
    else Printf.sprintf "the listing has `%s` (%d), the allocated program does not" key n :: found
  in
  match List.sort compare (Hashtbl.fold extra s.listed (Hashtbl.fold missing s.allocated [])) with
  | [] -> ()
  | differences -> refuse s "%s" (String.concat "; " differences)

let rec check_scope ~(recursive : string -> bool) (unit_name : string) (allocated : prog) (listing : S.prog) :
    unit =
  let s =
    {
      unit_name;
      recursive;
      allocated = Hashtbl.create 64;
      listed = Hashtbl.create 64;
      controls = [];
      requests = Hashtbl.create 8;
      batches = [];
      under_presence = Hashtbl.create 8;
    }
  in
  let requests = read_allocated s allocated in
  k6_where := "k6 statements";
  List.iter (take s) (s_items listing);
  k6_where := "k6 requests";
  if s.controls <> [] then
    refuse s "%d loops, guards or dispatches of the allocated program are missing from the listing"
      (List.length s.controls);
  check_requests s requests;
  count_under_presence s;
  read_again s allocated listing;
  check_counts s

(* One statement of the listing. A control statement is the next one of the allocated program. *)
and take (s : scope) (statement : S.prog) : unit =
  let inside body listed = check_scope ~recursive:s.recursive s.unit_name body listed in
  match statement with
  | S.Skip -> ()
  | S.Op { S.kind = S.RequestAncilla n; S.sites = [ site ]; _ } -> bump s.requests (site_request_key site n) 1
  | S.Op o -> Option.iter (fun key -> bump s.listed key 1) (listing_key o)
  | S.Call (name, args, _) -> bump s.listed (listed_call_key s name args) 1
  | S.Seq _ -> List.iter (take s) (s_items statement)
  | S.ForRange (v, lo, hi, _, listed) -> take_loop s statement (v, lo, hi) listed
  | S.Guard (bands, listed) -> (
      match s.controls with
      | Guard (bands', body) :: rest when List.map band_key bands = List.map bkey bands' ->
          s.controls <- rest;
          inside body listed
      | _ -> refuse s "the listing has a guard the allocated program does not have there")
  | S.GuardNot (bands, listed) -> (
      match s.controls with
      | GuardNot (bands', body) :: rest when List.map band_key bands = List.map bkey bands' ->
          s.controls <- rest;
          inside body listed
      | _ -> refuse s "the listing has a negated guard the allocated program does not have there")
  | S.Case (selector, arms) -> take_dispatch s selector arms

and take_loop (s : scope) (statement : S.prog) ((v, lo, hi) as loop) (listed : S.prog) : unit =
  match s.controls with
  | (For (_, _, _, body) as control) :: rest when same_loop loop control -> (
      s.controls <- rest;
      let inside = check_scope ~recursive:s.recursive s.unit_name in
      (* a body that runs at most once runs where the count of its trips is 1: the scheduler can have read the
         count so, and a scope that differs is read again with it *)
      try inside body listed
      with Changed _ when fold lo = Lit 0 && expr_vars hi <> [] && at_most_one lo hi ->
        let once e = Gexpr.replace ~part:(fold hi) ~by:(Lit 1) (fold e) in
        inside (Unit_rewrites.map_idx_prog once body) (S.map_indices once listed))
  | controls -> (
      let empty = function For (_, _, _, Skip) as control -> same_loop loop control | _ -> false in
      match batch statement with
      | Some batch -> s.batches <- batch :: s.batches
      (* an empty presence has no operation to keep in order, and `case-windows` and `frame-layers` place it
         without closing the segment before it *)
      | None when listed = S.Skip && List.exists empty controls ->
          let rec drop = function c :: rest -> if empty c then rest else c :: drop rest | [] -> [] in
          s.controls <- drop controls
      | None -> (
          match presence_operation statement with
          | Some key -> Hashtbl.replace s.under_presence key ()
          | None -> refuse s "the listing has a loop over `%s` where the allocated program has none" v))

and take_dispatch (s : scope) (selector : idx) (arms : (int * S.prog) list) : unit =
  let inside body listed = check_scope ~recursive:s.recursive s.unit_name body listed in
  match s.controls with
  | Cases (selector', alternatives) :: rest
    when same selector selector' && List.map fst arms = List.map fst alternatives ->
      s.controls <- rest;
      List.iter2 (fun (_, listed) (_, body) -> inside body listed) arms alternatives
  | (For (_, lo1, _, _) as a) :: (For (_, lo2, _, _) as b) :: rest when fold lo1 = Lit 0 && fold lo2 = Lit 0
    -> (
      match exclusive_presences a b with
      | None ->
          refuse s
            "the listing has a dispatch where the allocated program has two loops that are not exclusive \
             presences"
      | Some (presence, _, _) when not (same selector presence) ->
          refuse s "a dispatch does not select on the presence its loops had"
      | Some (_, present, absent) ->
          s.controls <- rest;
          let arm = function
            | 1, listed -> inside (at_trip_0 present) listed
            | 0, listed -> inside (at_trip_0 absent) listed
            | label, _ -> refuse s "a presence dispatch has an arm %d" label
          in
          List.iter arm arms)
  | _ -> refuse s "the listing has a dispatch the allocated program does not have there"

let k6 ~(recursive : string -> bool) (unit_name : string) (allocated : prog) (listing : S.prog) : unit =
  check_scope ~recursive unit_name allocated listing;
  let before = List.length Order_report.current.violations in
  Scope_order.c6_order unit_name allocated listing;
  match Order_report.current.violations with
  | latest :: _ as all when List.length all > before -> changed "%s" latest
  | _ -> ()
