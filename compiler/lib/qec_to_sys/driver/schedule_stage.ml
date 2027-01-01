(* P6: every unit scheduled, and K6 after each. *)

open Gexpr
open Sysc_ir
open Stage_trace
open Compile_options

type t = {
  units : (unit_ * (Sys_ast.prog * idx)) list (* each without its body, its schedule and its span *);
  placed : unit_ list (* the allocated units, when kept *);
  helper_port : (string, bool) Hashtbl.t (* a derived helper's block is an encoded ancilla's *);
  helper_reads : (string, band list) Hashtbl.t (* the bands a derived helper reads *);
}

(* SYSC_P6_ONLY=unit (development): P6 of that unit and its callees only, then exit; a
   profile harness for one unit without the hours of the others *)
let only (units : unit_ array) =
  match Sys.getenv_opt "SYSC_P6_ONLY" with
  | None -> None
  | Some target ->
      let by_name = Hashtbl.create 64 in
      Array.iter (fun (u : unit_) -> Hashtbl.replace by_name u.uname u) units;
      let need = Hashtbl.create 16 in
      let rec calls (p : prog) =
        match p with
        | Call (n, _) -> visit n
        | Seq (a, b) ->
            calls a;
            calls b
        | For (_, _, _, b) | Guard (_, b) | GuardNot (_, b) -> calls b
        | Cases (_, arms) -> List.iter (fun (_, b) -> calls b) arms
        | _ -> ()
      and visit n =
        if not (Hashtbl.mem need n) then begin
          Hashtbl.replace need n ();
          match Hashtbl.find_opt by_name n with Some u -> calls u.ubody | None -> ()
        end
      in
      visit target;
      Some (target, need)

(* `share-roots=G1+G2..` (with `unit-share=N`): the named units and every unit they reach *)
let share_roots ({ opts; _ } : Compile_job.t) (units : unit_ array) : unit =
  match List.find_map (fun o -> Option.map (String.split_on_char '+') (value_of "share-roots" o)) opts with
  | None -> Service_load.share_units := None
  | Some roots ->
      let t = Hashtbl.create 64 in
      let body = Hashtbl.create 64 in
      Array.iter (fun u -> Hashtbl.replace body u.uname u.ubody) units;
      let rec visit g =
        if not (Hashtbl.mem t g) then begin
          Hashtbl.replace t g ();
          match Hashtbl.find_opt body g with
          | Some b -> ignore (fold_prog (fun () -> function Call (h, _) -> visit h | _ -> ()) () b)
          | None -> ()
        end
      in
      List.iter visit roots;
      Printf.eprintf "[sysc] unit-share applies to %d units reached from %s\n%!" (Hashtbl.length t)
        (String.concat "+" roots);
      Service_load.share_units := Some t

(* What P7 needs of a derived helper's body (its footprint), taken before the body
   is dropped: after P6 a unit is kept without its body, so the placed program of a
   large helper is not held alongside its listing. *)
let run ({ derive; keep_ir; listing_checks; _ } as job : Compile_job.t) ~keep ~budget
    (checkpoints : Checkpoints.t) (boxes : Instance_boxes.t) ctx (placed : unit_ list) : t =
  let units = Array.of_list placed in
  let helper_port : (string, bool) Hashtbl.t = Hashtbl.create 8 in
  let helper_reads : (string, band list) Hashtbl.t = Hashtbl.create 8 in
  (* the allocated units are kept only for a dump or the mutation controls *)
  let keep_asc = keep_ir || (not listing_checks) || Sys.getenv_opt "SYSC_DUMP_LISTING" <> None in
  let asc_kept = ref [] in
  let p6_only = only units in
  share_roots job units;
  let scheduled =
    timed "P6 schedule" (fun () ->
        Array.to_list
          (Array.mapi
             (fun i u ->
               match p6_only with
               | Some (_, need) when not (Hashtbl.mem need u.uname) ->
                   ({ u with ubody = Skip }, (Sys_ast.Skip, Lit 0))
               | _ ->
                   units.(i) <- { u with ubody = Skip };
                   if keep_asc then asc_kept := u :: !asc_kept;
                   if Expand_env.is_derived_helper u.uname then begin
                     let ops = ops_of u.ubody in
                     Hashtbl.replace helper_port u.uname
                       (List.exists
                          (function QP e -> List.mem "dbase" (expr_vars e) | _ -> false)
                          (List.concat_map op_qubits ops));
                     Hashtbl.replace helper_reads u.uname
                       (List.sort_uniq compare (List.concat_map op_reads ops))
                   end;
                   ( { u with ubody = Skip },
                     Sysc_ir.timed_hook ("P6 " ^ u.uname) (fun () ->
                         (* Caches of expression analyses grow with every expression a unit builds;
           they are dropped between units (each unit folds under its own physical
           cache).  Sysc_lin's atom table is not a cache: it is kept. *)
                         Hashtbl.reset Sysc_syscall.key_memo;
                         Hashtbl.reset Sysc_ir.vars_memo;
                         Sysc_ir.vars_added := 0;
                         Exact_forms.PhysMemo.reset Exact_forms.exact_memo;
                         Exact_forms.PhysMemo.reset Polynomial_forms.poly_memo;
                         Exact_forms.PhysMemo.reset Polynomial_forms.simp_memo;
                         Gexpr.with_physical_fold_cache (fun () ->
                             if derive then Derived_contract.box_env := Instance_boxes.env boxes u.uname;
                             (* a unit's checkpoint is its `.p6` record and the listing tables scheduling it
             registered (`.tables`); a `.p6` without them derives its step tables again *)
                             let tables_back (c : Sysc_schedule.unit_checkpoint) =
                               match
                                 (Checkpoints.read checkpoints u.uname ".tables"
                                   : (string * int array) list option)
                               with
                               | Some ts ->
                                   List.iter (fun (n, e) -> Sys_ast.register_table n e) ts;
                                   true
                               | None -> Sysc_schedule.rederive_step_tables ctx u c.Sysc_schedule.ck_body
                             in
                             let r =
                               match
                                 (Checkpoints.read checkpoints u.uname ".p6"
                                   : Sysc_schedule.unit_checkpoint option)
                               with
                               | Some c when c.Sysc_schedule.ck_name = u.uname && tables_back c ->
                                   incr checkpoints.Checkpoints.restored;
                                   Printf.eprintf "[sysc] scheduler (P6): %s restored from its checkpoint\n%!"
                                     u.uname;
                                   Sysc_schedule.restore_checkpoint ctx u c
                               | _ ->
                                   let known = Hashtbl.copy Sys_ast.listing_tables in
                                   let r = Sysc_schedule.unit_ ctx ~budget:(budget u) u in
                                   Checkpoints.write checkpoints u.uname ".p6"
                                     (Sysc_schedule.checkpoint_of ctx u.uname r);
                                   Checkpoints.write checkpoints u.uname ".tables"
                                     (Hashtbl.fold
                                        (fun n e acc -> if Hashtbl.mem known n then acc else (n, e) :: acc)
                                        Sys_ast.listing_tables []);
                                   r
                             in
                             keep "K6 (the scheduler keeps the operations)" (fun () ->
                                 Kept_schedule.k6 ~recursive:(Hashtbl.mem Sysc_alloc.recursions) u.uname
                                   u.ubody (fst r));
                             (match p6_only with
                             | Some (target, _) when target = u.uname ->
                                 Printf.eprintf "[sysc] SYSC_P6_ONLY: %s scheduled, span %s; stopping\n%!"
                                   target
                                   (pp (fold (snd r)));
                                 (* SYSC_P6_ONLY_OUT=FILE: the unit's scheduled body, as the listing would print it *)
                                 (match Sys.getenv_opt "SYSC_P6_ONLY_OUT" with
                                 | Some path ->
                                     let oc = open_out_bin path in
                                     List.iter
                                       (fun l ->
                                         output_string oc l;
                                         output_char oc '\n')
                                       (Sys_lines.prog_lines 1 (fst r));
                                     close_out oc
                                 | None -> ());
                                 exit 0
                             | _ -> ());
                             r)) ))
             units))
  in
  Checkpoints.report checkpoints;
  { units = scheduled; placed = List.rev !asc_kept; helper_port; helper_reads }
