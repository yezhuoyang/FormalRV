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
  (* the operations' durations, for the dependence check of K6 (C6, first part) *)
  let m = checked.Sysc.lmachine in
  Sysc_keep.c6_durations := Some (fun (o : Sys_ast.op) -> match o.Sys_ast.kind with
    | Sys_ast.Gate1q _ -> m.Sysc_machine.gate1q_ns | Sys_ast.Gate2q _ -> m.Sysc_machine.gate2q_ns
    | Sys_ast.Measure _ -> m.Sysc_machine.measure_ns | Sys_ast.Route -> m.Sysc_machine.route_ns
    | Sys_ast.RequestAncilla _ -> m.Sysc_machine.reset_ns | Sys_ast.ReleaseAncilla _ -> 0
    | Sys_ast.PauliFrameUpdate | Sys_ast.ParityRecord _ -> m.Sysc_machine.frame_ns
    | Sys_ast.RequestMagic _ -> m.Sysc_machine.magic_ns
    | Sys_ast.DecodeSyndrome _ -> m.Sysc_machine.decoder_ns
    | Sys_ast.DecodeSyndromeInput (_, i) ->
        m.Sysc_machine.decoder_ns + (match Gexpr.fold i with Gexpr.Lit n -> n | _ -> 0)
    | _ -> 0);
  let t0 = Unix.gettimeofday () in
  match Gexpr.with_physical_fold_cache (fun () -> Sysc.listing_report checked file) with
  | lines ->
      List.iter print_endline lines;
      (* spans: every unit ends within its declared span *)
      let sr = { Sysc_keep.span_proved = 0; span_not_compared = 0; span_open = [] } in
      let dur = Option.get !Sysc_keep.c6_durations in
      Sysc_keep.c6_spans ~dur ~program:file.Sys_ast.body sr file.Sys_ast.gadgets;
      Printf.printf "C6 spans: %d ends proved within their unit's declared span, %d not compared, %d not proved\n"
        sr.Sysc_keep.span_proved sr.Sysc_keep.span_not_compared (List.length sr.Sysc_keep.span_open);
      let per_unit = Hashtbl.create 16 in
      List.iter (fun m -> let u = List.hd (String.split_on_char ':' m) in
        Hashtbl.replace per_unit u (1 + Option.value ~default:0 (Hashtbl.find_opt per_unit u))) sr.Sysc_keep.span_open;
      Hashtbl.iter (fun u n -> Printf.printf "C6 SPAN NOT PROVED: %s: %d\n" u n) per_unit;
      if Sys.getenv_opt "SYSC_SPAN_DETAIL" = Some "1" then
        List.iter (fun m -> print_endline ("C6 SPAN DETAIL: " ^ m)) (List.rev sr.Sysc_keep.span_open);
      let r = Sysc_keep.c6_report in
      Printf.printf "C6 dependences (within scopes): %d orderings proved, %d not compared, %d violated\n"
        r.Sysc_keep.ordered r.Sysc_keep.not_compared (List.length r.Sysc_keep.c6_open);
      List.iteri (fun i m -> if i < 20 then print_endline ("C6 VIOLATED: " ^ m)) (List.rev r.Sysc_keep.c6_open);
      Printf.printf "accepted in %.1f s (%d case splits, %d prover control evaluations)\n"
        (Unix.gettimeofday () -. t0) !Sysc_prove.splits !Sysc_prove.controls
  | exception Sysc_ir.Refused m ->
      Printf.printf "refused in %.1f s: %s\n" (Unix.gettimeofday () -. t0) m; exit 1
