(* P4 and C4: requests, releases and routes, and the check of them. *)

open Sysc_ir
open Stage_trace
open Compile_job

let c4_reported () = Sys.getenv_opt "SYSC_C4" = Some "report"

(* `local-rounds`: P4's patch-local operands of a round helper, and C4's own rule (neither for a helper that keeps
   its routes) *)
let local ({ code; _ } : t) (u : unit_) = Sysc_syscall.patch_local ~code u
let local_rounds ({ code; _ } : t) (u : unit_) = Expand_checks.c4_local_rounds code u.uname

(* P4's route size: one route holds what the routing bandwidth delivers in a route's latency;
   a helper under a share is routed within its share *)
let route_limit ({ machine; _ } : t) (u : unit_) : int =
  match Hashtbl.find_opt Service_load.background_caps u.uname with
  | Some cap ->
      Sysc_syscall.route_limit
        { machine with Sysc_machine.routing_bw = min machine.Sysc_machine.routing_bw cap.(4) }
  | None -> Sysc_syscall.route_limit machine

let lower (job : t) ~(one_route : bool) (u : unit_) : unit_ =
  Sysc_syscall.unit_ ~one_route ?local:(local job u) ~limit:(route_limit job u) u

let check (job : t) (u : unit_) : unit =
  try Sysc_check.syscalls ?local_rounds:(local_rounds job u) u
  with Sysc_check.Violation m -> refuse "C4 (system calls) refused: %s" m

(* SYSC_C4=report: the VM checks register bounds itself; the listing is then not C4-checked *)
let check_bounds (bounds : string list) : unit =
  if bounds <> [] && c4_reported () then
    Printf.eprintf "[sysc] C4 group bounds, not proved (SYSC_C4=report): %d\n%!" (List.length bounds)
  else if bounds <> [] then refuse "C4 (group bounds) refused: %s" (String.concat "; " bounds)

(* Every unit's system calls, checked, and the bounds not proved. *)
let units (job : t) (units : unit_ list) : unit_ list =
  let one_route (u : unit_) =
    !Expand_checks.route_rounds
    && (Expand_env.is_round_helper u.uname
       || (!Expand_windows.layered_windows && Expand_windows.is_window_unit u.uname)
       || Expand_lattice.is_lattice_unit u.uname)
  in
  let vsc = timed "P4 syscalls" (fun () -> List.map (fun u -> lower job ~one_route:(one_route u) u) units) in
  timed "C4 syscalls" (fun () -> List.iter (check job) vsc);
  vsc

(* K4, K5, K6: the passes after C2 keep each unit's operations (Sysc_keep); [kept] counts the units compared. *)
let keep (kept : int ref) (stage : string) (compare_unit : unit -> unit) : unit =
  try
    compare_unit ();
    incr kept
  with Canonical_keys.Changed m ->
    if Sys.getenv_opt "SYSC_KEEP_REPORT" = Some "1" then Printf.eprintf "[keep] %s: %s\n%!" stage m
    else refuse "%s refused: %s" stage m

(* the covering blocks of each unit and the operations on them (`cover-overlap`), read here, where a group has its
   name and its request; their lifetimes are compared on the schedule, after P6 (Sysc_cover_overlap) *)
let cover_roles (job : t) (vsc : unit_ list) =
  if not (has job "cover-overlap") then None
  else
    Some
      (timed "cover-overlap roles" (fun () ->
           try Sysc_cover_overlap.roles vsc
           with Sysc_cover_overlap.Overlap m -> refuse "cover-overlap refused: %s" m))
