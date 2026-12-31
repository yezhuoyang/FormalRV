(* `--fan`: the faults of the fan-out ladders (`--opt fan-ladders`, design 4.6b).  In three arms of each fan helper (the
   first fanned, the longest, a negative one): an unfan CNOT dropped, a fan CNOT reversed, a chunk gate moved before its
   copy, a site dropped, a site doubled, the sign moved to the workspace.  At each fan call: the workspace aliased to the
   check qubit or moved one cell, its request one cell narrower than the helper uses, and an operation of the caller retargeted onto it.
   Each is refused.  The arm rule itself is tested in `test/qec_to_sys/fan_ladder_arms.ml`. *)

open Formalrv_compile
open Gexpr
open Mutant_faults
open Mutant_session
module S = Sys_ast

(* the workspace cell a site of an arm names *)
let cell (site : S.site) =
  match site.S.sreg with S.RAnc | S.RAncPatch -> Listing_walk.lit_diff site.S.sidx (Var "cw") | _ -> None

let in_workspace site = cell site <> None

let is_copy (o : S.op) =
  match (o.S.kind, o.S.sites) with
  | S.Gate2q "CNOT", [ a; b ] -> in_workspace a && in_workspace b
  | _ -> false

let is_chunk_gate (o : S.op) =
  match (o.S.kind, o.S.sites) with
  | S.Gate2q _, [ a; b ] -> in_workspace a && not (in_workspace b)
  | _ -> false

let is_sign (o : S.op) = o.S.kind = S.Gate1q "Z"

(* the operations of an arm, each with its number among the nodes *)
let operations body =
  List.filter_map Fun.id (List.mapi (fun k -> function S.Op o -> Some (k, o) | _ -> None) (nodes_of body))

let first body p = List.find_opt (fun (_, o) -> p o) (operations body)
let last body p = List.find_opt (fun (_, o) -> p o) (List.rev (operations body))

let start_of body =
  List.fold_left
    (fun acc (_, (o : S.op)) -> match fold o.S.at with Lit t -> min acc t | _ -> acc)
    max_int (operations body)

(* the faults of an arm: (fault, the arm with it) *)
let arm_faults body =
  let at found f =
    match found with None -> [] | Some (k, o) -> List.map (fun (what, x) -> (what, at_node k x body)) (f o)
  in
  at (last body is_copy) (fun _ -> [ ("unfan CNOT dropped", S.Skip) ])
  @ at (first body is_copy) (fun o -> [ ("fan CNOT reversed", S.Op { o with S.sites = List.rev o.S.sites }) ])
  @ at
      (first body (fun o ->
           is_chunk_gate o && match o.S.sites with a :: _ -> cell a <> Some 0 | [] -> false))
      (fun o -> [ ("chunk gate before its copy", S.Op { o with S.at = Lit (start_of body) }) ])
  @ at (first body is_chunk_gate) (fun o ->
        let later = match fold o.S.at with Lit t -> Lit (t + 1) | e -> e in
        [ ("site dropped", S.Skip); ("site doubled", S.Seq (S.Op o, S.Op { o with S.at = later })) ])
  @ at (first body is_sign) (fun o ->
        let moved = List.map (fun (s : S.site) -> { s with S.sidx = Var "cw" }) o.S.sites in
        [ ("sign moved to the workspace", S.Op { o with S.sites = moved }) ])

let mutate_helper session tally name = function
  | S.Case (selector, arms) -> (
      let has p (_, body) = first body p <> None and size (_, body) = List.length (operations body) in
      match List.filter (has is_copy) arms with
      | [] -> ()
      | fanned ->
          let longest =
            List.fold_left (fun a b -> if size b > size a then b else a) (List.hd fanned) fanned
          in
          let picks = [ List.hd fanned; longest ] @ Option.to_list (List.find_opt (has is_sign) fanned) in
          List.iter
            (fun j ->
              List.iter
                (fun (what, body) ->
                  let arms = List.map (fun (i, x) -> (i, if i = j then body else x)) arms in
                  attempt tally session
                    (Printf.sprintf "%s arm %d: %s" name j what)
                    (with_body session name (S.Case (selector, arms))))
                (arm_faults (List.assoc j arms)))
            (List.sort_uniq compare (List.map fst picks)))
  | _ -> ()

(* the cells of the workspace that the arms of a helper name *)
let cells_used session helper =
  match List.assoc_opt helper (units session) with
  | None -> 0
  | Some body ->
      let sites = List.concat_map (fun (_, (o : S.op)) -> o.S.sites) (operations body) in
      List.fold_left (fun n site -> match cell site with Some i -> max n (i + 1) | None -> n) 0 sites

(* a request or release of the workspace at [cw], of [count] cells *)
let narrowed ~count cw = function
  | S.Op ({ S.kind = (S.RequestAncilla _ | S.ReleaseAncilla _) as kind; S.sites = [ site ]; _ } as o)
    when Listing_walk.lit_diff site.S.sidx cw = Some 0 ->
      let kind =
        match kind with
        | S.RequestAncilla _ -> S.RequestAncilla (Lit count)
        | _ -> S.ReleaseAncilla (Lit count)
      and last _ = fold (Add (cw, Lit (count - 1))) in
      Some (S.Op { o with S.kind; S.sites = [ { site with S.shi = Option.map last site.S.shi } ] })
  | _ -> None

(* the first call of a fan helper in a unit *)
let mutate_caller session tally name body =
  let nodes = List.mapi (fun k node -> (k, node)) (nodes_of body) in
  let fan_call = function
    | k, S.Call (c, [ selector; check; block; workspace ], at)
      when Expand_env.has_prefix Expand_env.fan_prefix c ->
        Some (k, c, selector, check, block, workspace, at)
    | _ -> None
  in
  match List.find_map fan_call nodes with
  | None -> ()
  | Some (k, callee, selector, check, block, workspace, at) -> (
      let plant what body =
        attempt tally session
          (Printf.sprintf "%s, call of %s: %s" name callee what)
          (with_body session name body)
      in
      let on cell = at_node k (S.Call (callee, [ selector; check; block; cell ], at)) body in
      let next = fold (Add (workspace, Lit 1)) in
      plant "workspace aliased to the check qubit" (on check);
      plant "workspace moved one cell" (on next);
      let count = cells_used session callee - 1 in
      plant "workspace requested one cell narrower than the helper uses"
        (List.fold_left
           (fun body (k, node) ->
             match narrowed ~count workspace node with Some node -> at_node k node body | None -> body)
           body nodes);
      match List.find_opt (function _, S.Op { S.kind = S.Gate1q _; _ } -> true | _ -> false) nodes with
      | Some (k, S.Op o) ->
          let sites = List.map (fun (s : S.site) -> { s with S.sreg = S.RAnc; S.sidx = next }) o.S.sites in
          plant "an operation of the caller retargeted onto the workspace"
            (at_node k (S.Op { o with S.sites }) body)
      | _ -> ())

let run session =
  let tally = tally () in
  each_unit session (fun name body ->
      if Expand_env.has_prefix Expand_env.fan_prefix name then mutate_helper session tally name body);
  each_authored_unit session (mutate_caller session tally);
  print_summary "fan" tally;
  passed tally
