(* Per-unit checkpoints of a long compile (SYSC_P6_CACHE=dir). *)

(* The digests of a compile's input files (the .qec, machine, point and budgets texts), set by the
   caller; the P6 checkpoints (SYSC_P6_CACHE) are keyed by them.  Empty: no checkpoints. *)
let inputs : string ref = ref ""

(* After P6 schedules a unit (before K6, so a K6
   refusal keeps the schedule) its Sysc_schedule.unit_checkpoint is written; a later compile with
   the same key restores the unit instead of scheduling it again, and K6 checks it again.  A
   unit K5 accepted leaves a marker the same way.  The key is the compiler binary, the input
   digests ([inputs]), the SYSC_ settings that change a compile, this pass's options
   and the unit; SYSC_P6_CACHE_KEY=tag stands in for the binary (a change outside P1-P6, such as a
   checker, under the user's responsibility), and SYSC_P6_CACHE_BINARY=path keys them by another
   binary's digest (a change that keeps every answer, gated byte-identical). *)
type t = { dir : string option; key : string Lazy.t; restored : int ref; written : int ref }

let make
    ({ opts; extra; maintain; listing_checks; budgets; machine_inputs; spec_text; machine; routed; _ } :
      Compile_job.t) : t =
  let dir =
    match Sys.getenv_opt "SYSC_P6_CACHE" with
    | Some d when !inputs <> "" ->
        (try if not (Sys.file_exists d) then Sys.mkdir d 0o755 with _ -> ());
        Some d
    | _ -> None
  in
  let key =
    lazy
      (* SYSC_P6_CACHE_FORCE_KEY=key: the checkpoints written under that key (a checkpoint file's
       name starts with it), under the user's responsibility: a change that keeps every restored
       schedule valid, such as a machine capacity raised (a schedule within the old capacities is
       within the new ones).  K6 checks each restored unit again; the VM checks the listing *)
      (match Sys.getenv_opt "SYSC_P6_CACHE_FORCE_KEY" with
      | Some k -> k
      | None ->
          let binary =
            match Sys.getenv_opt "SYSC_P6_CACHE_KEY" with
            | Some tag -> "key:" ^ tag
            | None -> (
                (* SYSC_P6_CACHE_BINARY=path: the checkpoints of that binary, read by this one (a change
             that keeps every answer, such as a prover speed-up gated byte-identical) *)
                let exe = Option.value ~default:Sys.executable_name (Sys.getenv_opt "SYSC_P6_CACHE_BINARY") in
                try Digest.to_hex (Digest.file exe) with _ -> "unknown binary")
          in
          let settings =
            List.sort compare
              (List.filter
                 (fun kv ->
                   String.length kv > 5
                   && String.sub kv 0 5 = "SYSC_"
                   && not
                        (List.exists
                           (fun p -> String.starts_with ~prefix:p kv)
                           [
                             "SYSC_P6_CACHE";
                             "SYSC_PROFILE";
                             "SYSC_BACKTRACE";
                             "SYSC_DUMP_";
                             "SYSC_KEEP_REPORT";
                             "SYSC_LISTING_REPORT_ONLY";
                             "SYSC_LISTING_CHECKS";
                             "SYSC_C5=";
                             "SYSC_C4=";
                             "SYSC_P6_ONLY";
                           ]))
                 (Array.to_list (Unix.environment ())))
          in
          let pass =
            Digest.to_hex
              (Digest.string
                 (Marshal.to_string
                    ( opts,
                      Array.to_list extra,
                      maintain,
                      listing_checks,
                      budgets,
                      machine_inputs,
                      spec_text,
                      machine,
                      routed )
                    [ Marshal.Closures ]))
          in
          Digest.to_hex (Digest.string (String.concat "\000" (binary :: !inputs :: pass :: settings))))
  in
  { dir; key; restored = ref 0; written = ref 0 }

let path (c : t) name ext =
  Option.map
    (fun d -> Filename.concat d (Lazy.force c.key ^ "-" ^ Digest.to_hex (Digest.string name) ^ ext))
    c.dir

let write (c : t) name ext v =
  match path c name ext with
  | Some f -> (
      try
        let tmp = f ^ ".tmp" in
        let oc = open_out_bin tmp in
        Marshal.to_channel oc v [];
        close_out oc;
        (try Sys.remove f with _ -> ());
        Sys.rename tmp f;
        incr c.written
      with e -> Printf.eprintf "[sysc] checkpoint %s%s not written: %s\n%!" name ext (Printexc.to_string e))
  | None -> ()

let read (c : t) name ext =
  match path c name ext with
  | Some f when Sys.file_exists f -> (
      try
        let ic = open_in_bin f in
        Fun.protect ~finally:(fun () -> close_in_noerr ic) (fun () -> Some (Marshal.from_channel ic))
      with _ -> None)
  | _ -> None

let report (c : t) =
  if c.dir <> None then
    Printf.eprintf "[sysc] checkpoints (SYSC_P6_CACHE): %d restored, %d written\n%!" !(c.restored)
      !(c.written)
