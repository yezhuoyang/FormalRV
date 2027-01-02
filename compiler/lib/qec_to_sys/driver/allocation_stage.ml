(* P5 and its checks: K5 (the operations are kept) and C5 (no two ancilla allocations overlap). *)

open Gexpr
open Sysc_ir
open Stage_trace
open Compile_job

let allocate ({ maintain; _ } : t) (records : Frame_facts.records) (vsc : unit_ list) : Sysc_alloc.result =
  let qec_syn, qec_rec = Frame_facts.program_extents records in
  timed "P5 allocate" (fun () -> Sysc_alloc.file ~maintain ~qec_syn ~qec_rec vsc)

let check_kept ~keep (checkpoints : Checkpoints.t) (vsc : unit_ list) (al : Sysc_alloc.result) : unit =
  timed "K5 allocation keeps" (fun () ->
      List.iter
        (fun (b : unit_) ->
          match List.find_opt (fun (a : unit_) -> a.uname = b.uname) vsc with
          | Some _ when (Checkpoints.read checkpoints b.uname ".k5" : bool option) = Some true ->
              incr checkpoints.Checkpoints.restored
          | Some a ->
              let accepted = ref false in
              let t0 = Unix.gettimeofday () in
              keep "K5 (the allocator keeps the operations)" (fun () ->
                  Kept_addresses.k5 a b;
                  accepted := true);
              if Sysc_alloc.p5_stats then
                Printf.eprintf "[k5 unit] %s: %.1f s, heap %d MB\n%!" b.uname
                  (Unix.gettimeofday () -. t0)
                  ((Gc.quick_stat ()).Gc.heap_words * 8 / 1048576);
              if !accepted then Checkpoints.write checkpoints b.uname ".k5" true
          | None ->
              refuse
                "K5 (the allocator keeps the operations) refused: the allocator returned a unit `%s` that it \
                 was not given"
                b.uname)
        al.Sysc_alloc.aunits)

(* What C5 reads of P5's output (dumped by SYSC_C5_DUMP for a replay). *)
type c5_inputs = {
  c5_helper_width : int;
  c5_widths : (string * idx) list;
  c5_framed : string list;
  c5_requires : (string * Requires.t) list;
  c5_units : unit_ list;
}

(* with the listing tables, and whether the maintenance is explicit *)
type c5_dump = c5_inputs * (string * int array) list * bool

(* The units that C5 checks: every one, or those of SYSC_C5_UNITS=a,b (development). *)
let checked (units : unit_ list) : unit_ list =
  match Sys.getenv_opt "SYSC_C5_UNITS" with
  | Some names -> List.filter (fun u -> List.mem u.uname (String.split_on_char ',' names)) units
  | None -> units

(* C5 on every unit; the time of each under SYSC_PROFILE.  SYSC_C5=off (a long paper compile): not run, and
   reported as such. *)
let run (i : c5_inputs) : Allocation_overlap.report =
  if Sys.getenv_opt "SYSC_C5" = Some "off" then
    { Allocation_overlap.separations = 0; unproved = [ "C5 was not run (SYSC_C5=off)" ] }
  else begin
    let report = { Allocation_overlap.separations = 0; unproved = [] } in
    let profiling = Sys.getenv_opt "SYSC_PROFILE" = Some "1" in
    List.iter
      (fun (u : unit_) ->
        let t0 = Unix.gettimeofday () in
        Allocation_overlap.check ~helper_width:i.c5_helper_width
          ~width_of:(fun n -> List.assoc_opt n i.c5_widths)
          ~formals_of:(fun n ->
            match List.find_opt (fun (x : unit_) -> x.uname = n) i.c5_units with
            | Some x -> x.uformals
            | None -> [])
          ~framed:(fun n -> List.mem n i.c5_framed)
          ?requires:(List.assoc_opt u.uname i.c5_requires)
          report u;
        let dt = Unix.gettimeofday () -. t0 in
        if profiling && dt >= 1.0 then Printf.eprintf "[sysc]   C5 %-22s %8.2f s\n%!" u.uname dt)
      (checked i.c5_units);
    report
  end

let check ({ code; opts; _ } as job : t) (al : Sysc_alloc.result) : Allocation_overlap.report =
  let c5_in =
    {
      c5_helper_width = Code.check_count code;
      c5_widths = List.map (fun (n, w) -> (n, w.Sysc_alloc.w_anc)) al.Sysc_alloc.unit_widths;
      c5_framed =
        List.filter_map
          (fun (x : unit_) ->
            if x.uname <> "program" && (not (Expand_env.is_local_helper x.uname)) && not x.uprogram then
              Some x.uname
            else None)
          al.Sysc_alloc.aunits;
      c5_requires = Hashtbl.fold (fun k v acc -> (k, v) :: acc) Expand_env.unit_requires [];
      c5_units = al.Sysc_alloc.aunits;
    }
  in
  (* SYSC_C5_DUMP=path: what C5 reads, for `sysc_listing_replay` with SYSC_REPLAY_C5 *)
  dump "SYSC_C5_DUMP" (fun () : c5_dump ->
      (c5_in, listing_tables (), !Expand_maintenance.explicit_maintenance));
  (* `point-checks`: C5's open obligations are decided at the parameter
     point, each unit at its formals over the instances called there (Sysc_box, as C1.2 below) *)
  if List.mem "point-checks" opts then begin
    let pt =
      match !Parameter_point.point with
      | Some p -> p
      | None ->
          refuse "`point-checks` decides open obligations at one parameter point: give the point (--point)"
    in
    let b =
      timed "C5 point boxes" (fun () ->
          Sysc_box.compute ~params:pt ~roots:(maintenance_roots job) al.Sysc_alloc.aunits)
    in
    (Known_facts.point_env := fun n -> Some (Sysc_box.env_of b n));
    Point_instances.environments := Sysc_box.envs_of b;
    (* and L2's open entries, under each instance's environment *)
    Work_demand.l2_point_envs := Some (Sysc_box.envs_of b)
  end;
  let c5 = timed "C5 allocation" (fun () -> Sysc_prove.in_checks (fun () -> run c5_in)) in
  if Sys.getenv_opt "SYSC_KEEP_REPORT" = Some "1" then
    List.iter (fun m -> Printf.eprintf "[c5] %s\n%!" m) (List.rev c5.Allocation_overlap.unproved);
  c5
