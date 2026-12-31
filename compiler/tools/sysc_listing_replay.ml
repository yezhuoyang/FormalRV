(* Re-run the listing checkers (Sysc_listing: L1, L2, L3) on a listing dumped by
   `SYSC_DUMP_LISTING=path qec_sys_staged ...`.

     sysc_listing_replay path

   A paper listing takes minutes to compile and seconds to check; this is how the checkers are
   developed and how a refusal is examined.  The dump is OCaml's Marshal format: it must be
   read by a binary built from the same sources as the one that wrote it. *)

open Formalrv_compile

(* SYSC_REPLAY_POINT=file (`name=value` lines, as --point): `point-checks` at that point, each unit's
   formals over the instances called there (no maintenance rounds as roots) *)
let replay_point (units : Sysc_ir.unit_ list) =
  match Sys.getenv_opt "SYSC_REPLAY_POINT" with
  | Some file ->
      let params =
        List.filter_map
          (fun l ->
            match String.split_on_char '=' (String.trim l) with
            | [ k; v ] -> Option.map (fun n -> (String.trim k, n)) (int_of_string_opt (String.trim v))
            | _ -> None)
          (String.split_on_char '\n' (Artifact_io.read_file file))
      in
      let b = Sysc_box.compute ~params ~roots:[] units in
      (Allocation_overlap.point_env := fun n -> Some (Sysc_box.env_of b n));
      Work_demand.l2_point_envs := Some (Sysc_box.envs_of b)
  | None -> ()

let () =
  let path =
    match Array.to_list Sys.argv with
    | [ _; p ] -> p
    | _ ->
        prerr_endline "usage: sysc_listing_replay dump";
        exit 2
  in
  (* the same normal form of printed operands as at compile time *)
  Canon_emit.enable ();
  (* SYSC_REPLAY_OPTS=a,b: the prover and check options of the compile (`Compile_options.set_prover_options`) *)
  (match Sys.getenv_opt "SYSC_REPLAY_OPTS" with
  | Some s ->
      Compile_options.set_prover_options (String.split_on_char ',' s);
      (* a replay runs checks only: `atom-bounds` is on throughout *)
      Sysc_prove.atom_bounds := !Sysc_prove.atom_bounds_checks
  | None -> ());
  (* SYSC_C6_STATS=1: a heartbeat of where K6 and C6 are, every 30 s *)
  if Sys.getenv_opt "SYSC_C6_STATS" = Some "1" then
    ignore
      (Thread.create
         (fun () ->
           while true do
             Thread.delay 30.0;
             Printf.eprintf "[where] %s; L2 %s (%d statements)\n%!" !Canonical_keys.k6_where
               (String.concat " / " (List.rev !Work_census.l2_where))
               !Work_census.l2_count
           done)
         ());
  (* SYSC_REPLAY_C5=1: the path is a C5 dump (SYSC_C5_DUMP); C5 on its units (SYSC_C5_UNITS
     selects), every open separation printed *)
  if Sys.getenv_opt "SYSC_REPLAY_C5" = Some "1" then begin
    let ic = open_in_bin path in
    let (i, tables, explicit) : Allocation_stage.c5_inputs * (string * int array) list * bool =
      Marshal.from_channel ic
    in
    close_in ic;
    List.iter (fun (k, v) -> Sys_ast.register_table k v) tables;
    (* SYSC_REPLAY_TABLE=name: that listing table's first 80 entries *)
    (match Sys.getenv_opt "SYSC_REPLAY_TABLE" with
    | Some n -> (
        match List.assoc_opt n tables with
        | Some v ->
            Printf.printf "table %s (%d entries): %s\n%!" n (Array.length v)
              (String.concat " "
                 (List.map string_of_int (Array.to_list (Array.sub v 0 (min 80 (Array.length v))))))
        | None -> Printf.printf "table %s: none\n%!" n)
    | None -> ());
    Expand_maintenance.explicit_maintenance := explicit;
    Gexpr.tight_division := true;
    replay_point i.Allocation_stage.c5_units;
    (* SYSC_REPLAY_C5_EXCEPT=a,b: C5 on every unit but these (a long paper C5 in parts) *)
    (match Sys.getenv_opt "SYSC_REPLAY_C5_EXCEPT" with
    | Some l ->
        let skip = String.split_on_char ',' l in
        Unix.putenv "SYSC_C5_UNITS"
          (String.concat ","
             (List.filter_map
                (fun (u : Sysc_ir.unit_) ->
                  if List.mem u.Sysc_ir.uname skip then None else Some u.Sysc_ir.uname)
                i.Allocation_stage.c5_units))
    | None -> ());
    let t0 = Unix.gettimeofday () in
    let r = Gexpr.with_physical_fold_cache (fun () -> Allocation_stage.run i) in
    Printf.printf "C5 allocation: %d separations proved, %d not proved, %.1f s\n"
      r.Allocation_overlap.separations
      (List.length r.Allocation_overlap.c5_open)
      (Unix.gettimeofday () -. t0);
    if !Allocation_overlap.c5_point_proved > 0 then
      Printf.printf "C5 at the parameter point: %d of those separations\n" !Allocation_overlap.c5_point_proved;
    List.iter (fun m -> print_endline ("C5 not proved: " ^ m)) (List.rev r.Allocation_overlap.c5_open);
    exit 0
  end;
  (* SYSC_QEC=file: the units' carried preconditions and frame facts, from the `.qec` the
     listing was compiled from (the listing dump does not carry them) *)
  (match Sys.getenv_opt "SYSC_QEC" with
  | Some q ->
      let text =
        Artifact_io.read_file q
        |> String.split_on_char (Char.chr 10)
        |> List.filter (fun l -> not (String.starts_with ~prefix:"resource {" (String.trim l)))
        |> String.concat (String.make 1 (Char.chr 10))
      in
      let f = Qec_text_input.parse text in
      (* SYSC_QPPM=file: the `.qppm` the `.qec` was lowered from, its specs' preconditions carried
          as `prepare_qec --requires` does (a `.qec` prepared without them) *)
      let f =
        match Sys.getenv_opt "SYSC_QPPM" with
        | Some src ->
            let f, n = Qec_requires.attach ~source:(Artifact_io.read_file src) f in
            Printf.eprintf "[replay] carried requires: %d gadgets%s%!" n (String.make 1 (Char.chr 10));
            f
        | None -> f
      in
      Hashtbl.reset Expand_env.unit_requires;
      List.iter
        (fun (g : Qec_ast.gadget) ->
          if g.Qec_ast.grequires <> [] then
            Hashtbl.replace Expand_env.unit_requires g.Qec_ast.gname g.Qec_ast.grequires)
        f.Qec_ast.gadgets;
      Hashtbl.reset Pipelining.frame_facts;
      List.iter
        (fun (name, (syn, rc)) ->
          Hashtbl.replace Pipelining.frame_facts name
            [
              (Sysc_alloc.frame_is, Expand_env.qec_syn_frame, syn);
              (Sysc_alloc.frame_ic, Expand_env.qec_rec_frame, rc);
            ])
        (Sysc_expand.qec_extents f)
  | None -> ());
  (* SYSC_REQUIRES_FROM=c5dump: the units' carried preconditions, from a C5 dump of the same
     compile (the listing dump does not carry them) *)
  (match Sys.getenv_opt "SYSC_REQUIRES_FROM" with
  | Some f ->
      let ic = open_in_bin f in
      let (i, _, _) : Allocation_stage.c5_inputs * (string * int array) list * bool =
        Marshal.from_channel ic
      in
      close_in ic;
      List.iter (fun (k, r) -> Hashtbl.replace Expand_env.unit_requires k r) i.Allocation_stage.c5_requires
  | None -> ());
  let ic = open_in_bin path in
  let (checked, file, tables, explicit) :
      Listing_report.listing_inputs * Sys_ast.sys_file * (string * int array) list * bool =
    Marshal.from_channel ic
  in
  close_in ic;
  List.iter (fun (k, v) -> Sys_ast.register_table k v) tables;
  Expand_maintenance.explicit_maintenance := explicit;
  Gexpr.tight_division := true;
  replay_point checked.Listing_report.lasc;
  (* the round helpers' names are read with the file's codes (listing_report sets them; a partial
     replay does not go through it) *)
  Expand_env.file_codes :=
    if Qec_families.is_multi checked.Listing_report.lqec then checked.Listing_report.lqec.Qec_ast.codes
    else [];
  (* the operations' durations (listing_report sets them too: C6 runs inside K6) *)
  Scope_order.c6_durations := Some (Scope_order.durations_of checked.Listing_report.lmachine);
  (* SYSC_REPLAY_QUBITS=point file: the `qubits` of the derived contracts (Qubits_replay.qubits_replay),
     from the dumped listing and its kept units, without the compile *)
  (match Sys.getenv_opt "SYSC_REPLAY_QUBITS" with
  | Some point ->
      let params =
        List.filter_map
          (fun l ->
            match String.split_on_char '=' (String.trim l) with
            | [ k; v ] -> Option.map (fun n -> (String.trim k, n)) (int_of_string_opt (String.trim v))
            | _ -> None)
          (String.split_on_char (Char.chr 10) (Artifact_io.read_file point))
      in
      List.iter print_endline
        (Gexpr.with_physical_fold_cache (fun () ->
             Qubits_replay.qubits_replay
               ~region:(Sys.getenv_opt "SYSC_REPLAY_REGION" = Some "1")
               ~params checked file));
      exit 0
  | None -> ());
  (* SYSC_RENDER=path: the dumped listing as text (a refused compile writes none) *)
  (match Sys.getenv_opt "SYSC_RENDER" with
  | Some out ->
      let oc = open_out_bin out in
      output_string oc (Sys_render.render file);
      close_out oc
  | None -> ());
  (* SYSC_REPLAY_SPANS=a,b: only the span check on these units (a paper listing's full checks
     take hours); `program` in the selection checks the span arguments of the program's calls *)
  (match Sys.getenv_opt "SYSC_REPLAY_SPANS" with
  | Some l ->
      let only =
        if l = "*" then
          "program" :: List.map (fun (g : Sys_ast.gadget) -> g.Sys_ast.gname) file.Sys_ast.gadgets
        else String.split_on_char ',' l
      in
      let sr = { Declared_spans.span_proved = 0; span_not_compared = 0; span_open = [] } in
      let t0 = Unix.gettimeofday () in
      Declared_spans.c6_spans
        ~dur:(Scope_order.durations_of checked.Listing_report.lmachine)
        ~only
        ?program:(if List.mem "program" only then Some file.Sys_ast.body else None)
        sr file.Sys_ast.gadgets;
      Printf.printf "C6 spans (%s): %d proved, %d not compared, %d not proved, %.1f s\n" l
        sr.Declared_spans.span_proved sr.Declared_spans.span_not_compared
        (List.length sr.Declared_spans.span_open)
        (Unix.gettimeofday () -. t0);
      if !Allocation_overlap.c6_point_proved > 0 then
        Printf.printf "C6 spans at the parameter point: %d of those\n" !Allocation_overlap.c6_point_proved;
      List.iteri
        (fun i m -> if i < 400 then print_endline ("C6 SPAN DETAIL: " ^ m))
        (List.rev sr.Declared_spans.span_open);
      exit 3
  | None -> ());
  (* SYSC_REPLAY_K6=a,b: only K6 with the C6 dependences on these units (`program` for the
     program); a partial run, so it exits 3 *)
  (match Sys.getenv_opt "SYSC_REPLAY_K6" with
  | Some l ->
      let only =
        if l = "*" then
          "program" :: List.map (fun (g : Sys_ast.gadget) -> g.Sys_ast.gname) file.Sys_ast.gadgets
        else String.split_on_char ',' l
      in
      if
        not
          (List.exists (fun (u : Sysc_ir.unit_) -> List.mem u.Sysc_ir.uname only) checked.Listing_report.lasc)
      then (
        Printf.printf "K6: NO UNIT SELECTED (none of %s is a kept unit of the dump)\n%!" l;
        exit 2);
      (* SYSC_K6_MUTATE=unit,k,d (a control of the order check where times are clocks, not
          literals): in that unit, the k-th operation on a qubit whose start is not a literal
          starts d ns earlier.  With d past its slack it overlaps what it depends on: C6 must
          report the order violated *)
      let file =
        match Sys.getenv_opt "SYSC_K6_MUTATE" with
        | None -> file
        | Some spec ->
            let target, k, d =
              match String.split_on_char ',' spec with
              | [ u; k; d ] -> (u, int_of_string k, int_of_string d)
              | _ -> failwith "SYSC_K6_MUTATE=unit,k,d"
            in
            let seen = ref 0 in
            let rec mut (p : Sys_ast.prog) : Sys_ast.prog =
              match p with
              | Sys_ast.Seq (a, b) ->
                  let a = mut a in
                  Sys_ast.Seq (a, mut b)
              | Sys_ast.ForRange (v, lo, hi, per, b) -> Sys_ast.ForRange (v, lo, hi, per, mut b)
              | Sys_ast.Guard (bs, b) -> Sys_ast.Guard (bs, mut b)
              | Sys_ast.Case (sel, arms) -> Sys_ast.Case (sel, List.map (fun (j, b) -> (j, mut b)) arms)
              | Sys_ast.Op o
                when o.Sys_ast.sites <> []
                     && match Gexpr.fold o.Sys_ast.at with Gexpr.Lit _ -> false | _ -> true ->
                  let n = !seen in
                  incr seen;
                  if n <> k then p
                  else begin
                    let at = Gexpr.fold (Gexpr.Sub (o.Sys_ast.at, Gexpr.Lit d)) in
                    Printf.printf "K6 mutate: %s, operation %d: `%s` starts at %s%s%!" target k
                      (Sys_ast.opkind_pretty o.Sys_ast.kind)
                      (let t = Gexpr.pp at in
                       if String.length t > 120 then String.sub t 0 120 ^ " ..." else t)
                      (String.make 1 (Char.chr 10));
                    Sys_ast.Op { o with Sys_ast.at }
                  end
              | p -> p
            in
            {
              file with
              Sys_ast.gadgets =
                List.map
                  (fun (g : Sys_ast.gadget) ->
                    if g.Sys_ast.gname = target then { g with Sys_ast.gbody = mut g.Sys_ast.gbody } else g)
                  file.Sys_ast.gadgets;
            }
      in
      Scope_order.c6_gadgets := file.Sys_ast.gadgets;
      Hashtbl.reset Scope_order.c6_footprints;
      let rep = Kept_schedule.c6_report in
      rep.Scope_order.ordered <- 0;
      rep.Scope_order.not_compared <- 0;
      rep.Scope_order.c6_open <- [];
      List.iter
        (fun (u : Sysc_ir.unit_) ->
          if List.mem u.Sysc_ir.uname only then begin
            let body =
              if u.Sysc_ir.uprogram then Some file.Sys_ast.body
              else
                Option.map
                  (fun (g : Sys_ast.gadget) -> g.Sys_ast.gbody)
                  (List.find_opt
                     (fun (g : Sys_ast.gadget) -> g.Sys_ast.gname = u.Sysc_ir.uname)
                     file.Sys_ast.gadgets)
            in
            let t0 = Unix.gettimeofday () in
            let verdict =
              match body with
              | None -> "the listing has no such unit"
              | Some b -> (
                  try
                    Gexpr.with_physical_fold_cache (fun () ->
                        Kept_schedule.k6
                          ~recursive:(fun n -> List.mem n checked.Listing_report.lrecursive)
                          u.Sysc_ir.uname u.Sysc_ir.ubody b);
                    "kept"
                  with Canonical_keys.Changed m -> "REFUSED: " ^ m)
            in
            Printf.printf "K6+C6 %s: %s, %.1f s\n%!" u.Sysc_ir.uname verdict (Unix.gettimeofday () -. t0)
          end)
        checked.Listing_report.lasc;
      Printf.printf "C6 dependences (partial: %s): %d orderings proved, %d not compared, %d violated\n" l
        rep.Scope_order.ordered rep.Scope_order.not_compared
        (List.length rep.Scope_order.c6_open);
      List.iteri
        (fun i m -> if i < 3 then print_endline ("C6 VIOLATED: " ^ m))
        (List.rev rep.Scope_order.c6_open);
      exit 3
  | None -> ());
  (* SYSC_REPLAY_TRIPS=1 (every unit), a,b (these units; `program` for the program) or -a,b (every
     unit, the program included, but these): the
     cross-trip dependence check (F32), open items in full.  As in the compile, the span check
     of the same units runs first: it is what proves a declared-step loop's trips serial. *)
  (* under the physical fold cache, as the compile runs C6 (without it a replay of a
     sum-heavy unit took minutes where the compile took seconds) *)
  if Sys.getenv_opt "SYSC_REPLAY_TRIPS" <> None then
    Gexpr.with_physical_fold_cache (fun () ->
        let sel = Option.get (Sys.getenv_opt "SYSC_REPLAY_TRIPS") in
        let only =
          if sel = "1" then None
          else if sel.[0] = '-' then
            let skip = String.split_on_char ',' (String.sub sel 1 (String.length sel - 1)) in
            Some
              (List.filter
                 (fun n -> not (List.mem n skip))
                 ("program" :: List.map (fun (g : Sys_ast.gadget) -> g.Sys_ast.gname) file.Sys_ast.gadgets))
          else Some (String.split_on_char ',' sel)
        in
        let chosen n = match only with None -> true | Some l -> List.mem n l in
        let dur = Scope_order.durations_of checked.Listing_report.lmachine in
        (let sr = { Declared_spans.span_proved = 0; span_not_compared = 0; span_open = [] } in
         let t0 = Unix.gettimeofday () in
         (match only with
         | None -> Declared_spans.c6_spans ~dur ~program:file.Sys_ast.body sr file.Sys_ast.gadgets
         | Some l ->
             Declared_spans.c6_spans ~dur ~only:l
               ?program:(if List.mem "program" l then Some file.Sys_ast.body else None)
               sr file.Sys_ast.gadgets);
         Printf.printf "C6 spans (before trips): %d proved, %d not compared, %d not proved, %.1f s\n%!"
           sr.Declared_spans.span_proved sr.Declared_spans.span_not_compared
           (List.length sr.Declared_spans.span_open)
           (Unix.gettimeofday () -. t0);
         if !Allocation_overlap.c6_point_proved > 0 then
           Printf.printf "C6 spans at the parameter point: %d of those\n%!"
             !Allocation_overlap.c6_point_proved);
        Scope_order.c6_gadgets := file.Sys_ast.gadgets;
        Hashtbl.reset Scope_order.c6_footprints;
        let tr = { Trip_order.trip_pairs = 0; trip_not_compared = 0; trip_open = []; trip_unverified = [] } in
        (* SYSC_TRIPS_MUTATE=1: a control, every literal loop period of 2 or more halved (trips
       overlap that did not): the check must refuse wherever a conflict is then early *)
        let rec halve (p : Sys_ast.prog) : Sys_ast.prog =
          match p with
          | Sys_ast.ForRange (v, lo, hi, per, b) ->
              let per = match Gexpr.fold per with Gexpr.Lit k when k >= 2 -> Gexpr.Lit (k / 2) | e -> e in
              Sys_ast.ForRange (v, lo, hi, per, halve b)
          | Sys_ast.Seq (a, b) -> Sys_ast.Seq (halve a, halve b)
          | Sys_ast.Guard (g, b) -> Sys_ast.Guard (g, halve b)
          | Sys_ast.Case (s, arms) -> Sys_ast.Case (s, List.map (fun (j, b) -> (j, halve b)) arms)
          | p -> p
        in
        let mutate = Sys.getenv_opt "SYSC_TRIPS_MUTATE" = Some "1" in
        let file =
          if not mutate then file
          else
            {
              file with
              Sys_ast.body = halve file.Sys_ast.body;
              gadgets =
                List.map
                  (fun (g : Sys_ast.gadget) -> { g with Sys_ast.gbody = halve g.Sys_ast.gbody })
                  file.Sys_ast.gadgets;
            }
        in
        let t0 = Unix.gettimeofday () in
        List.iter
          (fun (g : Sys_ast.gadget) ->
            if chosen g.Sys_ast.gname then Trip_order.c6_trips ~dur tr g.Sys_ast.gname g.Sys_ast.gbody)
          file.Sys_ast.gadgets;
        if chosen "program" then Trip_order.c6_trips ~dur tr "program" file.Sys_ast.body;
        Printf.printf
          "C6 trips: %d conflicting trip pairs compared, %d loops not compared, %d not proved, %d \
           unverified, %.1f s\n"
          tr.Trip_order.trip_pairs tr.Trip_order.trip_not_compared
          (List.length tr.Trip_order.trip_open)
          (List.length tr.Trip_order.trip_unverified)
          (Unix.gettimeofday () -. t0);
        List.iter
          (fun m -> print_endline ("C6 TRIP UNVERIFIED: " ^ m))
          (List.rev tr.Trip_order.trip_unverified);
        List.iteri
          (fun i m ->
            if i < match Sys.getenv_opt "SYSC_TRIPS_SHOW" with Some n -> int_of_string n | None -> 40 then
              print_endline ("C6 TRIP OPEN: " ^ m))
          (List.rev tr.Trip_order.trip_open);
        exit 3);
  (* SYSC_REPLAY_L1 / _L2 / _L3 = a,b: that listing check on these units only (partial: exit 3).
     `program` selects the program unit, which L1's fan callers' rule checks too.  Before
     754c50b5 (F61) the callers' rule skipped the program under any selection, `*` included:
     a '*' replay by an older binary did not check the program's fan calls. *)
  (* `*`: every unit of the listing, the program included *)
  let all_units = "program" :: List.map (fun (g : Sys_ast.gadget) -> g.Sys_ast.gname) file.Sys_ast.gadgets in
  let units v =
    Option.map (fun l -> if l = "*" then all_units else String.split_on_char ',' l) (Sys.getenv_opt v)
  in
  let partial = ref false in
  let part name only (run : unit -> string list) =
    partial := true;
    let t0 = Unix.gettimeofday () in
    let lines = try Gexpr.with_physical_fold_cache run with Listing_walk.Refusal m -> [ "REFUSED: " ^ m ] in
    List.iter (fun l -> Printf.printf "%s: %s\n" name l) lines;
    (* the units of the selection the listing has: an empty selection must not read as a pass *)
    let found = List.filter (fun u -> List.mem u all_units) only in
    if found = [] then (
      Printf.printf "%s: NO UNIT SELECTED (none of %s is in the listing)\n%!" name (String.concat "," only);
      exit 2);
    Printf.printf "%s (partial: %d units of %d: %s): %.1f s\n%!" name (List.length found)
      (List.length all_units)
      (if List.length found > 8 then "..." else String.concat "," found)
      (Unix.gettimeofday () -. t0)
  in
  (match units "SYSC_REPLAY_L1" with
  | Some only ->
      part "L1" only (fun () ->
          let l =
            Helper_check.templates ~only ~local_rounds:checked.Listing_report.llocal_rounds
              ~machine:checked.Listing_report.lmachine ~code:checked.Listing_report.lcode file
          in
          [
            Printf.sprintf "%d round-helper checks, %d representative alternatives"
              l.Helper_check.round_checks l.Helper_check.alternatives;
          ])
  | None -> ());
  (* SYSC_REPLAY_L2_EACH=1: L2 one unit at a time, each named on stdout before it runs (the
     profile names a unit only when it ends: a unit that does not end shows here as the last).
     SYSC_REPLAY_L2_BUDGET=s: each unit within s processor seconds (`Sysc_prove.deadline`); a unit
     over it is reported not checked, with no verdict *)
  let l2 only =
    let d =
      Work_demand.demand ~only ~code:checked.Listing_report.lcode ~data_family:checked.Listing_report.lfamily
        ~extent:checked.Listing_report.lextent checked.Listing_report.lqec file
    in
    let line (u, k, h, w) = Printf.sprintf "`%s` %s: the listing has %s, the .qec demands %s" u k h w in
    Printf.sprintf
      "%d units; %d entries equal the demand, %d exceed it (%d at the parameter point only), %d not proved, \
       %d units without a demand"
      d.Work_demand.units d.Work_demand.exact (List.length d.Work_demand.more) d.Work_demand.at_point
      (List.length d.Work_demand.unproved)
      (List.length d.Work_demand.unchecked)
    :: List.map (fun x -> "NOT PROVED: " ^ line x) d.Work_demand.unproved
  in
  (match units "SYSC_REPLAY_L2" with
  | Some only when Sys.getenv_opt "SYSC_REPLAY_L2_EACH" = Some "1" ->
      let budget = Option.map float_of_string (Sys.getenv_opt "SYSC_REPLAY_L2_BUDGET") in
      part "L2" only (fun () ->
          List.concat_map
            (fun u ->
              Printf.printf "L2 unit %s: started\n%!" u;
              let t0 = Unix.gettimeofday () in
              Sysc_prove.deadline := Option.map (fun b -> Sys.time () +. b) budget;
              let r =
                try l2 [ u ]
                with Sysc_prove.Deadline ->
                  [
                    Printf.sprintf "NOT CHECKED: over the budget of %.0f processor seconds"
                      (Option.get budget);
                  ]
              in
              Sysc_prove.deadline := None;
              Printf.printf "L2 unit %s: %.1f s\n%!" u (Unix.gettimeofday () -. t0);
              List.map (fun l -> u ^ ": " ^ l) r)
            (List.filter (fun u -> List.mem u all_units) only))
  | Some only -> part "L2" only (fun () -> l2 only)
  | None -> ());
  (* SYSC_REPLAY_L2B=a,b: the round-block check (L2b) on these units only.  SYSC_L2B_ALL=1 prints
     every call that is not proved, SYSC_L2B_TRACE=1 the operation it is not proved apart from *)
  (match units "SYSC_REPLAY_L2B" with
  | Some only ->
      part "L2b" only (fun () ->
          let b =
            Round_blocks.round_blocks ~only ~machine:checked.Listing_report.lmachine
              ~code:checked.Listing_report.lcode checked.Listing_report.lqec file
          in
          Printf.sprintf
            "%d data calls inside a family's extent, %d aligned only, %d logical-ancilla calls on a held \
             block, %d calls of routed helpers, %d helpers with a call not proved"
            b.Round_blocks.rb_data_extent b.Round_blocks.rb_data_aligned b.Round_blocks.rb_held
            b.Round_blocks.rb_routed
            (List.length b.Round_blocks.rb_unproved)
          :: List.map (fun (h, m) -> Printf.sprintf "NOT PROVED: `%s`: %s" h m) b.Round_blocks.rb_unproved)
  | None -> ());
  (* SYSC_L3_MUTATE=unit[,k] (control for L3's indicator case split): the k-th decode (default
     the first) inside a loop whose bound reads a 0/1 indicator `1 - y` reads its band one bit
     later; L3 must refuse the unit *)
  let file =
    match Sys.getenv_opt "SYSC_L3_MUTATE" with
    | None -> file
    | Some spec ->
        let target, k =
          match String.split_on_char ',' spec with
          | [ u ] -> (u, 0)
          | [ u; k ] -> (u, int_of_string k)
          | _ -> failwith "SYSC_L3_MUTATE=unit[,k]"
        in
        let seen = ref 0 in
        let rec has_ind (e : Gexpr.expr) =
          match e with
          | Gexpr.Sub (Gexpr.Lit 1, y) -> ( match y with Gexpr.Lit _ -> false | _ -> true)
          | Gexpr.Add (a, b) | Gexpr.Sub (a, b) | Gexpr.Mul (a, b) -> has_ind a || has_ind b
          | _ -> false
        in
        let rec mut inside (p : Sys_ast.prog) : Sys_ast.prog =
          match p with
          | Sys_ast.Seq (a, b) ->
              let a = mut inside a in
              Sys_ast.Seq (a, mut inside b)
          | Sys_ast.ForRange (v, lo, hi, per, b) ->
              Sys_ast.ForRange (v, lo, hi, per, mut (inside || has_ind (Gexpr.fold hi)) b)
          | Sys_ast.Guard (bs, b) -> Sys_ast.Guard (bs, mut inside b)
          | Sys_ast.Case (sel, arms) -> Sys_ast.Case (sel, List.map (fun (j, b) -> (j, mut inside b)) arms)
          | Sys_ast.Op o
            when inside
                 &&
                 match o.Sys_ast.kind with
                 | Sys_ast.DecodeSyndrome _ | Sys_ast.DecodeSyndromeInput _ -> true
                 | _ -> false ->
              let n = !seen in
              incr seen;
              if n <> k then p
              else begin
                Printf.eprintf "[l3 mutate] %s: decode %d reads one bit later%s%!" target k
                  (String.make 1 (Char.chr 10));
                Sys_ast.Op
                  {
                    o with
                    Sys_ast.reads =
                      List.map
                        (fun (bd : Sys_ast.rec_band) ->
                          { bd with Sys_ast.rbase = Gexpr.Add (bd.Sys_ast.rbase, Gexpr.Lit 1) })
                        o.Sys_ast.reads;
                  }
              end
          | p -> p
        in
        {
          file with
          Sys_ast.gadgets =
            List.map
              (fun (g : Sys_ast.gadget) ->
                if g.Sys_ast.gname = target then { g with Sys_ast.gbody = mut false g.Sys_ast.gbody } else g)
              file.Sys_ast.gadgets;
        }
  in
  (match units "SYSC_REPLAY_L3" with
  | Some only ->
      part "L3" only (fun () ->
          let r = Record_discipline.records ~only ~machine:checked.Listing_report.lmachine file in
          (* the units left open: their unmatched writes and decode reads (sizes, then text) *)
          List.iter
            (fun m ->
              Printf.eprintf "[l3 open] %d chars: %s%s%!" (String.length m)
                (if String.length m > 600 then String.sub m 0 600 ^ " ..." else m)
                (String.make 1 (Char.chr 10)))
            r.Record_discipline.open_units;
          (Printf.sprintf
             "%d decode bands tiled; order: %d proved, %d open; %d not tiled, %d not decoded, %d open units"
             r.Record_discipline.tiled r.Record_discipline.order_proved
             (List.length r.Record_discipline.order_open)
             (List.length r.Record_discipline.untiled)
             (List.length r.Record_discipline.undecoded)
             (List.length r.Record_discipline.open_units)
          ^ Printf.sprintf ", %d unmatched units" (List.length r.Record_discipline.unmatched_units))
          :: List.map (fun x -> "order open: " ^ x) r.Record_discipline.order_open
          @ List.map (fun x -> "NOT TILED: " ^ x) r.Record_discipline.untiled
          @ List.map (fun x -> "NOT DECODED: " ^ x) r.Record_discipline.undecoded)
  | None -> ());
  if !partial then exit 3;
  let t0 = Unix.gettimeofday () in
  match Gexpr.with_physical_fold_cache (fun () -> Listing_report.listing_report checked file) with
  | lines ->
      List.iter print_endline lines;
      (* the spans' open obligations in full (the report shows the first 12) *)
      if Sys.getenv_opt "SYSC_SPAN_DETAIL" = Some "1" then begin
        let sr = { Declared_spans.span_proved = 0; span_not_compared = 0; span_open = [] } in
        Declared_spans.c6_spans
          ~dur:(Scope_order.durations_of checked.Listing_report.lmachine)
          ~program:file.Sys_ast.body sr file.Sys_ast.gadgets;
        List.iter (fun m -> print_endline ("C6 SPAN DETAIL: " ^ m)) (List.rev sr.Declared_spans.span_open)
      end;
      let r = Kept_schedule.c6_report in
      List.iteri
        (fun i m -> if i < 20 then print_endline ("C6 VIOLATED: " ^ m))
        (List.rev r.Scope_order.c6_open);
      Printf.printf "accepted in %.1f s (%d case splits, %d prover control evaluations)\n"
        (Unix.gettimeofday () -. t0)
        !Sysc_prove.splits !Sysc_prove.controls;
      Printf.printf "simplex certificates: %d re-checked with integers, %d withdrawn\n"
        !Farkas_certificates.leaves_checked !Farkas_certificates.leaves_rejected
  | exception Sysc_ir.Refused m ->
      Printf.printf "refused in %.1f s: %s\n" (Unix.gettimeofday () -. t0) m;
      exit 1
