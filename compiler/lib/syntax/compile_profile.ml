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

(* Collector setting for paper-scale compiles: a 64 MiB minor heap (8M words, against the runtime's
   default 256K) nearly halves the staged compile of the paper programs, whose values mostly die
   young.  It changes when memory is reclaimed, never an output.  OCAMLRUNPARAM, when set, keeps the
   runtime's own parsing of it. *)
let gc_defaults () =
  if Sys.getenv_opt "OCAMLRUNPARAM" = None && Sys.getenv_opt "CAMLRUNPARAM" = None then
    Gc.set { (Gc.get ()) with Gc.minor_heap_size = 8 * 1024 * 1024 }
