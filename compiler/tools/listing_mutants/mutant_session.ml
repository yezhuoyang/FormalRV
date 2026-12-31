(* The listing a mode of `sysc_listing_mutants` plants its faults in, and the verdicts on its mutants. *)

open Formalrv_compile
module S = Sys_ast

type t = {
  checked : Listing_report.listing_inputs;
  file : S.sys_file;
  vsc : Sysc_ir.unit_ list; (* of an example compiled here; empty for a dumped listing *)
  limit : int; (* the sites taken of each kind of fault in a unit, spread over the unit *)
  only : string list option; (* the units asked for *)
  verbose : bool; (* a line for each refused mutant too *)
}

let session ?(vsc = []) ?(limit = 3) ?only ?(verbose = false) checked file =
  (* the durations the dependence check of K6 needs (C6, first part) *)
  Scope_order.c6_durations := Some (Scope_order.durations_of checked.Listing_report.lmachine);
  { checked; file; vsc; limit; only; verbose }

(* `--no-k6`: the listing checks alone, so that a fault K6 would catch shows what L1 to L3 see *)
let without_k6 session = { session with checked = { session.checked with Listing_report.lasc = [] } }
let has_k6 session = session.checked.Listing_report.lasc <> []
let wanted session name = match session.only with None -> true | Some names -> List.mem name names

(* the lines the listing checks print, or their refusal *)
let report session file =
  Kept_schedule.c6_report.Scope_order.c6_open <- [];
  match Gexpr.with_physical_fold_cache (fun () -> Listing_report.listing_report session.checked file) with
  | lines -> Ok lines
  | exception Sysc_ir.Refused m -> Error m

let refusal session file = match report session file with Ok _ -> None | Error m -> Some m

let with_body session name body =
  let file = session.file in
  if name = "program" then { file with S.body }
  else
    {
      file with
      S.gadgets =
        List.map
          (fun (g : S.gadget) -> if g.S.gname = name then { g with S.gbody = body } else g)
          file.S.gadgets;
    }

let units session =
  ("program", session.file.S.body)
  :: List.map (fun (g : S.gadget) -> (g.S.gname, g.S.gbody)) session.file.S.gadgets

(* [f] on each unit asked for *)
let each_unit session f =
  List.iter (fun (name, body) -> if wanted session name then f name body) (units session)

let each_authored_unit session f =
  each_unit session (fun name body -> if not (Expand_env.is_local_helper name) then f name body)

type tally = {
  mutable planted : int;
  mutable accepted : int;
  reasons : (string, int) Hashtbl.t; (* the refusals of each kind of fault, without their numbers *)
}

let tally () = { planted = 0; accepted = 0; reasons = Hashtbl.create 16 }
let refused tally = tally.planted - tally.accepted
let truncated n m = if String.length m > n then String.sub m 0 n else m

(* one mutant and its verdict, a line each; with [listed], a line of the report that starts so is a refusal *)
let attempt ?listed tally session what mutant =
  if mutant = session.file then failwith (what ^ ": the mutant is the listing itself");
  tally.planted <- tally.planted + 1;
  match report session mutant with
  | Error m -> if session.verbose then Printf.printf "refused   %s: %s\n%!" what (truncated 160 m)
  | Ok lines -> (
      match Option.bind listed (fun prefix -> List.find_opt (String.starts_with ~prefix) lines) with
      | Some line -> if session.verbose then Printf.printf "listed    %s: %s\n%!" what line
      | None ->
          tally.accepted <- tally.accepted + 1;
          Printf.printf "ACCEPTED  %s\n%!" what)

(* a verdict counted by its reason; only an accepted mutant has a line of its own *)
let count tally ~what ~kind = function
  | Some m ->
      tally.planted <- tally.planted + 1;
      let digit c = c >= '0' && c <= '9' in
      let reason = truncated 110 (String.of_seq (Seq.filter (fun c -> not (digit c)) (String.to_seq m))) in
      let key = kind ^ " -> " ^ reason in
      Hashtbl.replace tally.reasons key (1 + Option.value ~default:0 (Hashtbl.find_opt tally.reasons key))
  | None ->
      tally.planted <- tally.planted + 1;
      tally.accepted <- tally.accepted + 1;
      Printf.printf "ACCEPTED: %s: %s\n%!" what kind

let print_reasons session tally =
  if session.verbose then
    List.iter
      (fun (reason, n) -> Printf.printf "  %4d  %s\n" n reason)
      (List.sort compare (List.of_seq (Hashtbl.to_seq tally.reasons)))

let print_summary name tally =
  Printf.printf "%s controls: %d mutants, %d refused, %d accepted\n" name tally.planted (refused tally)
    tally.accepted

(* a mode passes when it planted faults and every one was refused *)
let passed tally = tally.accepted = 0 && tally.planted > 0
