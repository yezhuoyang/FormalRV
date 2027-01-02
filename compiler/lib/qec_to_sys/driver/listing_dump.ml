(* A finished listing with what its checkers read, saved by SYSC_DUMP_LISTING=path.  A paper listing takes minutes to
   compile and seconds to check, so `tools/sysc_listing_replay` and `tools/sysc_listing_mutants` start from the saved
   one.  The format is OCaml's Marshal: a dump is read by a binary built from the same sources as the one that wrote
   it. *)

type saved =
  Listing_report.listing_inputs
  * Sys_ast.sys_file
  * (string * int array) list
  * bool (* explicit maintenance *)

let save (checked : Listing_report.listing_inputs) (file : Sys_ast.sys_file) : unit =
  Stage_trace.dump "SYSC_DUMP_LISTING" (fun () : saved ->
      (checked, file, Stage_trace.listing_tables (), !Expand_maintenance.explicit_maintenance))

(* The state of the compile that the checkers read: its listing tables and its choices. *)
let restore_state (tables : (string * int array) list) (explicit_maintenance : bool) : unit =
  List.iter (fun (name, table) -> Sys_ast.register_table name table) tables;
  Expand_maintenance.explicit_maintenance := explicit_maintenance;
  Gexpr.tight_division := true

let read (path : string) : Listing_report.listing_inputs * Sys_ast.sys_file =
  let ((checked, file, tables, explicit) : saved) = Stage_trace.read_dump path in
  restore_state tables explicit;
  (checked, file)
