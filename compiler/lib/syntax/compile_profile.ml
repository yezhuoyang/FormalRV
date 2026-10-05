(* Opt-in local diagnostics; never written into a compiled artifact. *)
let stage name run =
  if Sys.getenv_opt "FORMALRV_PROFILE" <> Some "1" then run () else begin
    let start = Sys.time () and allocated = Gc.allocated_bytes () in
    Printf.eprintf "START %s\n%!" name;
    let result = run () in
    Printf.eprintf "DONE %s cpu=%.6fs allocated=%.0f words\n%!" name
      (Sys.time () -. start) ((Gc.allocated_bytes () -. allocated) /. 8.);
    result
  end

(* Trusted local diagnostic data, not a compiler input or a certificate. Keep
   sharing so a renderer/checker can be profiled without repeating lowering. *)
let snapshot variable value =
  if Sys.getenv_opt "FORMALRV_PROFILE" = Some "1" then
    match Sys.getenv_opt variable with
    | None -> ()
    | Some path ->
        let out = open_out_bin path in
        Fun.protect ~finally:(fun () -> close_out out)
          (fun () -> Marshal.to_channel out value [])
