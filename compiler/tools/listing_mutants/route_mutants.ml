(* `--routes`: faults for the route rule (`local-rounds`, Expand_checks.local_rounds), each refused.

   In the listing: every route dropped (in a round helper of a code that is not one planar patch,
   Expand_checks.planar_patch, its routes stay required); in a round helper, a two-qubit gate moved out of its patch
   extraction (its block operand to `dbase + n`, or its ancilla operand to an ancilla the helper does not request); and the
   faults of the calls of round helpers (Round_call_mutants).  When the example is compiled here (not `--dump`), the same
   route drops and moves on the VSC, against C4 with the rule in force. *)

open Formalrv_compile
open Gexpr
open Mutant_faults
open Mutant_session
module S = Sys_ast

let kind_of_unit name =
  if Expand_env.is_round_helper name then "round helper"
  else if Expand_env.is_local_helper name then "helper"
  else "authored unit"

let block_size session name = (Expand_env.helper_code session.checked.Listing_report.lcode name).Code.n
let local_rounds session = session.checked.Listing_report.llocal_rounds

(* the operations of a unit that satisfy [p], a sample of them, each with its node number *)
let sampled session body p =
  sample session.limit
    (List.filter_map Fun.id
       (List.mapi (fun k -> function S.Op o when p o -> Some (k, o) | _ -> None) (nodes_of body)))

let mutate_listing session tally name body =
  let plant k kind repl =
    count tally ~what:(Printf.sprintf "%s node %d" name k) ~kind:("listing: " ^ kind)
      (refusal session (with_body session name (at_node k repl body)))
  in
  List.iter
    (fun (k, _) -> plant k ("route dropped (" ^ kind_of_unit name ^ ")") S.Skip)
    (sampled session body (fun o -> o.S.kind = S.Route));
  if Expand_env.is_round_helper name && local_rounds session then
    List.iter
      (fun (k, (o : S.op)) ->
        let in_block (s : S.site) = Listing_walk.lit_diff s.S.sidx (Var "dbase") <> None in
        (* a site list the move leaves as it was is no mutant *)
        let move kind f =
          let sites = List.map f o.S.sites in
          if sites <> o.S.sites then plant k kind (S.Op { o with S.sites })
        in
        move "round gate's block operand moved out of the patch" (fun s ->
            if in_block s then { s with S.sidx = fold (Add (Var "dbase", Lit (block_size session name))) }
            else s);
        move "round gate's ancilla operand moved to an unrequested ancilla" (fun s ->
            if in_block s then s else { s with S.sidx = fold (Add (s.S.sidx, Lit 1000000)) }))
      (sampled session body (fun o -> match o.S.kind with S.Gate2q _ -> true | _ -> false))

(* C4 under the compile's own rule: none for a round helper that keeps its routes *)
let c4_refusal session (u : Sysc_ir.unit_) =
  let local_rounds =
    if local_rounds session then
      Expand_checks.c4_local_rounds session.checked.Listing_report.lcode u.Sysc_ir.uname
    else None
  in
  match Sysc_check.syscalls ?local_rounds u with () -> None | exception Sysc_check.Violation m -> Some m

let mutate_vsc session tally (u : Sysc_ir.unit_) =
  let name = u.Sysc_ir.uname in
  let sampled p =
    let found = ref [] in
    ignore
      (ir_map_ops
         (fun k o ->
           if p o then found := k :: !found;
           Sysc_ir.Op o)
         u.Sysc_ir.ubody);
    sample session.limit (List.rev !found)
  in
  let plant k kind f =
    let ubody = ir_map_ops (fun j o -> if j = k then f o else Sysc_ir.Op o) u.Sysc_ir.ubody in
    count tally
      ~what:(Printf.sprintf "%s VSC op %d" name k)
      ~kind:("C4: " ^ kind)
      (c4_refusal session { u with Sysc_ir.ubody })
  in
  List.iter
    (fun k -> plant k ("route dropped (" ^ kind_of_unit name ^ ")") (fun _ -> Sysc_ir.Skip))
    (sampled (function Sysc_ir.Route _ -> true | _ -> false));
  if Expand_env.is_round_helper name && local_rounds session then
    List.iter
      (fun k ->
        let move kind f =
          let operand = function
            | Sysc_ir.QD e -> Sysc_ir.QD (f e)
            | Sysc_ir.QP e -> Sysc_ir.QP (f e)
            | q -> q
          in
          plant k kind (function
            | Sysc_ir.G2 (g, a, b) -> Sysc_ir.Op (Sysc_ir.G2 (g, operand a, operand b))
            | o -> Sysc_ir.Op o)
        in
        move "round gate's block operand moved out of the patch" (fun _ ->
            fold (Add (Var "dbase", Lit (block_size session name))));
        move "round gate's block operand moved to another block" (fun e ->
            fold (Add (e, Var "rv_otherBlock"))))
      (sampled (function Sysc_ir.G2 _ -> true | _ -> false))

let run session =
  let tally = tally () and block_moves = Hashtbl.create 4 in
  each_unit session (fun name body ->
      mutate_listing session tally name body;
      if local_rounds session then Round_call_mutants.mutate session tally block_moves name body);
  let units = List.filter (fun (u : Sysc_ir.unit_) -> wanted session u.Sysc_ir.uname) session.vsc in
  let clean =
    List.for_all
      (fun u ->
        match c4_refusal session u with
        | Some m ->
            Printf.printf "C4 refuses the clean VSC of %s: %s\n" u.Sysc_ir.uname m;
            false
        | None -> true)
      units
  in
  if clean then List.iter (mutate_vsc session tally) units;
  print_summary "route" tally;
  if session.vsc = [] then print_endline "no VSC: the C4 controls need a compile, not --dump";
  print_reasons session tally;
  Hashtbl.iter
    (fun kind (accepted, planted) ->
      Printf.printf "block moves without K6 (not counted above): %s: %d, %d refused, %d accepted\n" kind
        planted (planted - accepted) accepted)
    block_moves;
  clean && tally.accepted = 0
