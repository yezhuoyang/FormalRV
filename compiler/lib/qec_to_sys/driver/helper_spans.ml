(* The scheduled span of every round helper, before P2: what an idle block of a multi-code file is maintained for. *)

open Gexpr
open Stage_trace
open Compile_job

(* Multi-code explicit maintenance by wall time (Expand_maintenance.maintain_register's [wall]): an
   idle block gets the rounds of its own helper that cover the extraction's wall time, so P2
   needs each round helper's scheduled span before it expands anything.  Every round helper
   of the file's codes (data and port registers, every phase and all checks) is compiled
   here on its own with the passes an emitted one gets (the optional loop passes, P4, C4, P5,
   P6), as the maintenance-only helpers of background mode are; one that does not compile
   alone has no span, and P2 refuses only if it needs it.  Single-code files and the other
   maintenance modes skip this: their bytes cannot move. *)
let compute ({ f; code; families; _ } as job : t) =
  Hashtbl.reset Expand_maintenance.helper_spans;
  if families <> None && !Expand_maintenance.explicit_maintenance then
    timed "P2 helper spans" (fun () ->
        Expand_env.file_codes := f.Qec_ast.codes;
        Schedule_options.set job;
        let ctx = schedule_context job and answers = Lone_helper.no_answers () in
        let span_of name =
          let u = Lone_helper.placed job answers (Round_helpers.round_helper_named code name) in
          let budget = cap_private job name (contract_room job name) in
          Hashtbl.reset Sysc_syscall.key_memo;
          let _, sp = Gexpr.with_physical_fold_cache (fun () -> Sysc_schedule.unit_ ctx ~budget u) in
          match fold sp with Lit v -> Some v | _ -> None
        in
        List.iter
          (fun (c : Code.block) ->
            List.iter
              (fun port ->
                List.iter
                  (fun phase ->
                    let name = Expand_env.round_helper_name ~code:c.Code.name ~port phase in
                    match
                      try span_of name
                      with Sysc_ir.Refused _ | Sysc_check.Violation _ | Failure _ | Invalid_argument _ ->
                        None
                    with
                    | Some v -> Hashtbl.replace Expand_maintenance.helper_spans name v
                    | None -> ())
                  (None :: List.map (fun (ph : Code.phase) -> Some ph.Code.pname) c.Code.phases))
              [ false; true ])
          f.Qec_ast.codes)
