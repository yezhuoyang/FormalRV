(* Re-run the listing checkers (Sysc_listing: L1, L2, L3) on a listing dumped by
   `SYSC_DUMP_LISTING=path qec_sys_staged ...`.

     sysc_listing_replay path

   A paper listing takes minutes to compile and seconds to check; this is how the checkers are
   developed and how a refusal is examined.  The dump is OCaml's Marshal format: it must be
   read by a binary built from the same sources as the one that wrote it. *)

open Formalrv_compile

let () =
  let path = match Array.to_list Sys.argv with
    | [ _; p ] -> p | _ -> prerr_endline "usage: sysc_listing_replay dump"; exit 2 in
  (* the same normal form of printed operands as at compile time *)
  Canon_emit.enable ();
  let ic = open_in_bin path in
  let (checked, file, tables, explicit) :
    Sysc.listing_inputs * Sys_ast.sys_file * (string * int array) list * bool = Marshal.from_channel ic in
  close_in ic;
  List.iter (fun (k, v) -> Sys_ast.register_table k v) tables;
  Sysc_expand.explicit_maintenance := explicit;
  Gexpr.tight_division := true;
  let t0 = Unix.gettimeofday () in
  match Gexpr.with_physical_fold_cache (fun () -> Sysc.listing_report checked file) with
  | lines ->
      List.iter print_endline lines;
      Printf.printf "accepted in %.1f s (%d case splits, %d prover control evaluations)\n"
        (Unix.gettimeofday () -. t0) !Sysc_prove.splits !Sysc_prove.controls
  | exception Sysc_ir.Refused m ->
      Printf.printf "refused in %.1f s: %s\n" (Unix.gettimeofday () -. t0) m; exit 1
