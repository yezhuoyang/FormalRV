(* The default mode: a fault of every kind in every unit.

   In a compiler helper (round, representative, encoder): every kind of operation.  In an authored unit: the work the .qec
   demands (a call, the last trip of a loop, a decode, the last bit of a decode, a magic request).  `--gaps` also plants, in
   authored units, dropped gates, measurements, routes, requests and frame updates.  L1 to L3 do not read those (but a
   dropped route, which L1r refuses when no other route in the scope covers the gate); K6 (Sysc_keep), which compares the
   listing with the allocated program, does, except for requests.  Their verdicts are printed and do not fail the
   control. *)

open Formalrv_compile
open Gexpr
open Mutant_faults
open Mutant_session
module S = Sys_ast

let earlier_start = "starts with the previous operation on one of its qubits"

(* the faults of node [k] of a unit: (fault, replacement, whether the checks need not refuse it) *)
let faults ~gaps ~helper ~arm nodes k =
  let asked = List.map (fun (fault, repl) -> (fault, repl, false)) in
  if helper then asked (helper_faults ~arm nodes k)
  else
    asked (demand_faults nodes.(k))
    @ asked (record_faults nodes.(k))
    @ List.filter_map
        (fun (fault, repl) ->
          if fault = earlier_start then Some ("(authored unit) " ^ fault, repl, false) else None)
        (helper_faults ~arm nodes k)
    @ if gaps then List.map (fun (fault, repl) -> (fault, repl, true)) (gap_faults nodes.(k)) else []

let node_line = function
  | S.Op o -> Sys_lines.op_line o
  | S.Call (n, _, _) -> "call " ^ n
  | S.ForRange (v, _, hi, _, _) -> Printf.sprintf "for %s < %s" v (pp hi)
  | _ -> "?"

let mutate ~gaps session tally gap_kinds name body =
  let nodes = Array.of_list (nodes_of body) in
  let info = node_info body in
  let helper = Expand_env.is_local_helper name and arm = Array.map fst info in
  let sites : (string * bool, (int * S.prog) list) Hashtbl.t = Hashtbl.create 32 in
  Array.iteri
    (fun k node ->
      let operation =
        match node with
        | S.Op o -> List.hd (String.split_on_char ' ' (S.opkind_pretty o.S.kind)) ^ " "
        | _ -> ""
      in
      if not (snd info.(k)) then
        List.iter
          (fun (fault, repl, gap) ->
            let key = (operation ^ fault, gap) in
            Hashtbl.replace sites key ((k, repl) :: Option.value ~default:[] (Hashtbl.find_opt sites key)))
          (faults ~gaps ~helper ~arm nodes k))
    nodes;
  Hashtbl.iter
    (fun (kind, gap) found ->
      List.iter
        (fun (k, repl) ->
          let verdict = refusal session (with_body session name (at_node k repl body)) in
          if gap then
            let accepted, planted = Option.value ~default:(0, 0) (Hashtbl.find_opt gap_kinds kind) in
            Hashtbl.replace gap_kinds kind ((if verdict = None then accepted + 1 else accepted), planted + 1)
          else
            count tally ~what:(Printf.sprintf "%s, node %d (%s)" name k (node_line nodes.(k))) ~kind verdict)
        (sample session.limit (List.rev found)))
    sites

let run ~gaps session =
  let tally = tally () and gap_kinds : (string, int * int) Hashtbl.t = Hashtbl.create 16 in
  each_unit session (fun name body ->
      mutate ~gaps session tally gap_kinds name body;
      if session.verbose then
        Printf.printf "%s: %d mutants so far, %d accepted\n%!" name tally.planted tally.accepted);
  print_summary "listing" tally;
  print_reasons session tally;
  if gaps then begin
    let kinds = List.sort compare (List.of_seq (Hashtbl.to_seq gap_kinds)) in
    let sum f = List.fold_left (fun n (_, counts) -> n + f counts) 0 kinds in
    Printf.printf "outside the listing checks so far: %d faults planted, %d accepted\n" (sum snd) (sum fst);
    List.iter (fun (kind, (a, t)) -> Printf.printf "  %4d of %4d accepted  %s\n" a t kind) kinds
  end;
  tally.accepted = 0
