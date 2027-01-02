(* The longest path of a whole stage, composed unit by unit without barriers.

   A layer's audited runtime is the most expensive path through the stage's
   dependency graph, with the layer's primitive durations as assumptions (Lean:
   FormalRV.Resource.Runtime.longestPath, attained by the earliest-start
   schedule `asap`). The stage is too large to list, so its plan (units: macro
   calls and runs of statements; loops; shared calls) is walked with a frontier:
   the tick at which each program wire is free. A unit's events start as early
   as their dependencies allow, from the frontier on its wires; independent
   units overlap.

   Records. The layer names each record a unit accesses: local to the unit (no
   other unit accesses it), a record of the program, the Pauli frame record of
   a program wire (moved with the wire by a translation), a record of the call
   frame of a gadget walked through its body, or a run of consecutive records
   of such a frame taken as one; a frame's records are fresh at each call of
   its gadget (every walked call is a shared plan, and entering one starts its
   gadget's frame afresh; a plan in which a call a gadget makes of itself
   would so drop a dependency of the outer call's frame is refused before the
   walk, [check_frames]). Records named alike only add dependencies (Lean:
   valid_of_rename). The frontier holds two marks per record: the latest finish
   of a write of it and of any access to it in earlier units. An event that
   reads a record no earlier event of its unit wrote waits for that record's
   write mark; one that writes such a record waits for its access mark. An
   access to a record an earlier event of the unit wrote follows that writer,
   which waited for the access mark. Every cross-unit conflict is therefore
   ordered (Lean: depsOK_append_frontier, marks per record). A band (bits of a
   QEC outcome register, each write a fresh value) has write marks only: a band
   write waits for nothing, a read of bits its unit did not write waits for
   every earlier write of them. Raising a ready tick or a mark only adds
   dependencies, so the result is a valid certificate (DepsOK) whose makespan
   bounds the longest path from above.

   Wires a unit does not share with the program (fresh ancillas, frame-local
   wires) and its local records are ready at tick 0. Once every program wire of
   a unit is free at or after the unit's own alone length a, they are ready at
   the smallest entry minus a instead, and every mark below that is raised to
   it: chains from them then finish by that entry and bind nothing, and the
   unit's result depends only on its frontier relative to its smallest entry
   (its wires, and the marks of its records above that floor). Results are
   memoized by that relative frontier, and repeated loop bodies are skipped
   whole cycles at a time when their relative frontier recurs (keyed after
   raising lagging wires and old marks, against D_max, the longest any unit
   takes alone).

   Source cells of a relocated loop (Layer_walk: a loop the placement of whose
   source cells moves with its trips by fixed slopes, planned once or trip by
   trip). Its plan opens each trip with a charge, and the cells that move are
   records of the loop's own frame ([loop_scope]), named by the cell of the
   first trip and fresh at each trip, so the records of a stage do not grow
   with the trips. That is exact when no cell of another trip is a cell
   anything else names, which the layer checks before the walk
   (Source_cells.verify_cells); a loop that fails is planned as any other,
   every cell named by its own index.

   Guards. A unit cut out from under a runtime guard waits for the guard's
   records ([Guards_around]).

   Generation and checking are separate: the generator records each unit's
   earliest starts under its relative entry; the checker reads them and checks
   every dependency (entry frontier, record marks, the unit's own order) before
   it composes the finishes. A generator asked to be checked beside ([beside],
   FORMALRV_HRS_CHECK_BESIDE=1 for `--hrs both`) runs the checker in a second
   domain over the same plan, which takes each certificate as the generator
   stores it and checks it the same way. FORMALRV_HRS_PLAN_ONLY=1 stops after
   planning with the plan's record statistics. *)

open Gap_floor
open Unit_forms

(* A gadget that calls itself must lose no dependency of its frame ([Frame_checks]). *)
let check_frames lp plan : unit =
  let calls, gadgets = Frame_checks.check_frames lp plan in
  if calls > 0 then
    Printf.eprintf
      "longest path: %d calls of %s hold a call of the gadget itself; no record of the frame is used on both \
       sides of one\n\
       %!"
      calls (String.concat ", " gadgets)

let check_guards lp plan : unit =
  if lp.guard_writes then
    match Guard_writes.find lp plan with
    | [] -> Printf.eprintf "longest path: no unit under a guard writes a record the guard reads\n%!"
    | hits -> fail ("a unit under a guard writes a record the guard reads: " ^ Guard_writes.text lp hits)

let print_statistics lp : unit =
  let slots =
    Hashtbl.fold (fun _ (i : instance) a -> a + (Hashtbl.find lp.forms i.form).nrecords) lp.instances 0
  in
  let named =
    Hashtbl.fold (fun _ (i : instance) a -> a + Array.length i.records + Array.length i.runs) lp.instances 0
  in
  let kinds = Array.make 4 0 in
  Hashtbl.iter
    (fun k _ ->
      let j = match k with K_program _ -> 0 | K_wire _ -> 1 | K_frame _ | K_run _ -> 2 | _ -> 3 in
      kinds.(j) <- kinds.(j) + 1)
    lp.record_index;
  Printf.eprintf
    "PLAN STATS: %d records in instances, %d identities named in them; identities: %d program, %d wire \
     frames, %d frame records and runs, %d bands; heap %d MB\n\
     %!"
    slots named kinds.(0) kinds.(1) kinds.(2) kinds.(3)
    ((Gc.quick_stat ()).heap_words / 131072)

(* The check beside the generation: a second domain walks the same plan with a checker that takes each unit's
   certificate from the generator as it is stored (waiting for it when the checker is ahead) and checks it as a stored
   one is checked.  The checker has its own copies of the tables a walk writes (translations and the record identities
   they intern); the forms and the plan are only read.  The generation goes on whether or not the check fails;
   [beside_check] holds the check's outcome for the caller, who compares the certificates it took with the stored ones. *)
let walk_checked_beside lp plan =
  let feed = { lock = Mutex.create (); made = Condition.create (); table = lp.certificates; over = false } in
  let checker =
    {
      (Frame_checks.checker_of lp) with
      instances = Hashtbl.copy lp.instances;
      scopes = Hashtbl.copy lp.scopes;
      record_key = Array.copy lp.record_key;
      record_scope = Array.copy lp.record_scope;
      record_kind = Array.copy lp.record_kind;
      feed = Some feed;
    }
  in
  lp.feed <- Some feed;
  let check = Domain.spawn (fun () -> Plan_walk.walk checker plan) in
  let generated = try Ok (Plan_walk.walk lp plan) with e -> Error e in
  Mutex.protect feed.lock (fun () ->
      feed.over <- true;
      Condition.broadcast feed.made);
  let checked = try Ok (Domain.join check) with e -> Error e in
  lp.feed <- None;
  checker.feed <- None;
  lp.beside_check <- Some (checker, checked);
  match generated with Ok r -> r | Error e -> raise e

(* Run a plan: drop the records that order nothing, refuse it when its walk could lose a dependency (generation and
   check both come through here), then walk it; a generator asked to be checked beside ([beside]) is checked as it
   walks. *)
let run lp (plan : Walk_costs.execution_plan) =
  Printf.eprintf "longest path: plan ready after %.0f cpu-s: %d forms, %d instances, %d records\n%!"
    (Sys.time ()) (Hashtbl.length lp.forms) (Hashtbl.length lp.instances) (Hashtbl.length lp.record_index);
  let plan_only = Sys.getenv_opt "FORMALRV_HRS_PLAN_ONLY" = Some "1" in
  if plan_only then print_statistics lp;
  let unwritten, bands = Plan_records.drop_inert lp in
  if not plan_only then
    Printf.eprintf "longest path: dropped %d records no unit writes and %d bands that order nothing\n%!"
      unwritten bands;
  Plan_records.compact lp;
  check_frames lp plan;
  check_guards lp plan;
  if plan_only then exit 0;
  Hashtbl.iter (fun id _ -> lp.d_max <- imax lp.d_max (Unit_schedule.alone lp id)) lp.forms;
  if lp.beside && lp.mode = `Generate then walk_checked_beside lp plan else Plan_walk.walk lp plan

let save lp path = Runtime_store.save lp.certificates path

(* The units a plan refers to, for a plan cache: forms, instances, their
   translations and the record identities they name. *)
type snapshot = {
  s_forms : (int, form) Hashtbl.t;
  s_instances : (int, instance) Hashtbl.t;
  s_digests : (string, int list) Hashtbl.t;
  s_translations : (int * int, int) Hashtbl.t;
  s_record_index : (record_key, int) Hashtbl.t;
  s_record_key : record_key array;
  s_record_scope : int array;
  s_record_kind : int array;
  s_scopes : (string, int) Hashtbl.t;
}

let snapshot lp =
  {
    s_forms = lp.forms;
    s_instances = lp.instances;
    s_digests = lp.digests;
    s_translations = lp.translations;
    s_record_index = lp.record_index;
    s_record_key = lp.record_key;
    s_record_scope = lp.record_scope;
    s_record_kind = lp.record_kind;
    s_scopes = lp.scopes;
  }

let restore lp s =
  if Hashtbl.length lp.forms > 0 || Hashtbl.length lp.instances > 0 || Hashtbl.length lp.record_index > 0 then
    fail "restore into a used walker";
  Hashtbl.iter (Hashtbl.replace lp.forms) s.s_forms;
  Hashtbl.iter (Hashtbl.replace lp.instances) s.s_instances;
  Hashtbl.iter (Hashtbl.replace lp.digests) s.s_digests;
  Hashtbl.iter (Hashtbl.replace lp.translations) s.s_translations;
  Hashtbl.iter (Hashtbl.replace lp.record_index) s.s_record_index;
  Hashtbl.iter (Hashtbl.replace lp.scopes) s.s_scopes;
  Hashtbl.iter
    (fun name scope -> if String.starts_with ~prefix:"loop:" name then Hashtbl.replace lp.loops scope ())
    s.s_scopes;
  lp.record_key <- s.s_record_key;
  lp.record_scope <- s.s_record_scope;
  lp.record_kind <- s.s_record_kind;
  lp.program_all <- Option.value ~default:(-1) (Hashtbl.find_opt lp.record_index K_program_all)

let load lp path = Hashtbl.iter (fun k v -> Hashtbl.replace lp.certificates k v) (Runtime_store.load path)
