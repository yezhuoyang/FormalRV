(* What a replay takes from the compile that wrote the dump: its options, its parameter point, and the preconditions
   that its units carry (the listing dump does not hold them).

     SYSC_REPLAY_OPTS=a,b        the prover and check options (`Compile_options.set_prover_options`)
     SYSC_REPLAY_POINT=file      `point-checks` at that point (`name=value` lines, as --point)
     SYSC_QEC=file               the carried preconditions and the frame facts, from the `.qec` of the compile
     SYSC_QPPM=file              with SYSC_QEC: the `.qppm` the `.qec` was lowered from, its preconditions carried as
                                 `prepare_qec --requires` does (for a `.qec` prepared without them)
     SYSC_REQUIRES_FROM=c5dump   the carried preconditions, from a C5 dump of the same compile
     SYSC_C6_STATS=1             every 30 s, where K6, C6 and L2 are *)

open Formalrv_compile

let set_options () : unit =
  let set text =
    Compile_options.set_prover_options (String.split_on_char ',' text);
    (* a replay runs checks only: `atom-bounds` is on throughout *)
    Sysc_prove.atom_bounds := !Sysc_prove.atom_bounds_checks
  in
  Option.iter set (Sys.getenv_opt "SYSC_REPLAY_OPTS")

let report_progress () : unit =
  let rec report () =
    Thread.delay 30.0;
    Printf.eprintf "[where] %s; L2 %s (%d statements)\n%!" !Canonical_keys.k6_where
      (String.concat " / " (List.rev !Work_census.l2_where))
      !Work_census.l2_count;
    report ()
  in
  if Replayed_listing.switch_on "SYSC_C6_STATS" then ignore (Thread.create report ())

(* Each unit's formals over the instances called at the point (no maintenance rounds as roots). *)
let set_point (units : Sysc_ir.unit_ list) : unit =
  let set path =
    let box = Sysc_box.compute ~params:(Point_file.read_numbers path) ~roots:[] units in
    (Known_facts.point_env := fun name -> Some (Sysc_box.env_of box name));
    Work_demand.l2_point_envs := Some (Sysc_box.envs_of box)
  in
  Option.iter set (Sys.getenv_opt "SYSC_REPLAY_POINT")

let read_qec (path : string) : Qec_ast.qec_file =
  let qec = Qec_text_input.parse (Qec_text_input.without_resource_lines (Artifact_io.read_file path)) in
  match Sys.getenv_opt "SYSC_QPPM" with
  | None -> qec
  | Some source ->
      let qec, carried = Qec_requires.attach ~source:(Artifact_io.read_file source) qec in
      Printf.eprintf "[replay] carried requires: %d gadgets\n%!" carried;
      qec

let set_requires () : unit =
  let of_qec path =
    let qec = read_qec path in
    Hashtbl.reset Expand_env.unit_requires;
    List.iter
      (fun (g : Qec_ast.gadget) ->
        if g.grequires <> [] then Hashtbl.replace Expand_env.unit_requires g.gname g.grequires)
      qec.gadgets;
    Hashtbl.reset Scope_facts.frame_facts;
    List.iter
      (fun (name, (syndrome, records)) ->
        Hashtbl.replace Scope_facts.frame_facts name
          [
            (Sysc_alloc.frame_is, Expand_env.qec_syn_frame, syndrome);
            (Sysc_alloc.frame_ic, Expand_env.qec_rec_frame, records);
          ])
      (Sysc_expand.qec_extents qec)
  in
  let of_c5_dump path =
    let ((inputs, _, _) : Allocation_stage.c5_dump) = Stage_trace.read_dump path in
    List.iter (fun (name, r) -> Hashtbl.replace Expand_env.unit_requires name r) inputs.c5_requires
  in
  Option.iter of_qec (Sys.getenv_opt "SYSC_QEC");
  Option.iter of_c5_dump (Sys.getenv_opt "SYSC_REQUIRES_FROM")
