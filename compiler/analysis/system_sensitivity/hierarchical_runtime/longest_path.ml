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
   (Layer_runtime.verify_cells); a loop that fails is planned as any other,
   every cell named by its own index.

   Guards. A unit cut out from under a runtime guard is under the guard's
   records in the plan (an envelope whose first part is a [guard_tag] charge
   naming a unit whose records are the guard's). Every event of such a unit
   reads those records, as it does when the guarded statements are one run:
   it starts no earlier than their latest write (the floor of the unit: its
   wires, its fresh wires and its events on no wire are ready no earlier), and
   the records' access marks are raised to the latest finish under the guard.
   A unit that writes a record of a guard it is under is refused: its later
   events would have to wait for that write.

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
open Unit_schedule
open Plan_records
open Frame_checks

(* Walk a prepared plan from the empty state: its longest path and the
   service counts. A shared call's result is reused for every entry with the
   same relative frontier on its wires and records; a repeated body skips
   whole cycles once its relative frontier recurs. *)
let walk lp (plan : Layer_walk.execution_plan) =
  let st =
    {
      frontier = Array.make 4096 0;
      wmark = Array.make 4096 0;
      amark = Array.make 4096 0;
      epoch_of = Array.make 4096 0;
      epochs = Array.make 16 0;
      ranges = Hashtbl.create 64;
      makespan = 0;
      counts = Hashtbl.create 16;
    }
  in
  let shared = new_contents_cache () and nodes = Node_key.create 256 in
  (* The records of the guards around what is being walked, innermost first,
     and the latest write of any of them: the floor of every unit under them. *)
  let guards = ref [] in
  let guard_floor () =
    List.fold_left
      (fun m gs -> Array.fold_left (fun m id -> imax m (fst (marks_of lp st id))) m gs)
      min_int !guards
  in
  let guard_records cs =
    Array.of_list
      (List.concat_map
         (fun (tag, n) ->
           if tag <> guard_tag then []
           else
             let l = ref [] in
             iter_ids
               (fun id -> if lp.record_kind.(id) <> k_dropped then l := id :: !l)
               (Hashtbl.find lp.instances (Z.to_int n));
             !l)
         cs)
  in
  let enter_loop id =
    match Hashtbl.find_opt lp.scopes (loop_scope id) with Some s -> enter_scope st s | None -> ()
  in
  (* The loops whose trip a plan opens first. *)
  let opened (p : Layer_walk.execution_plan) =
    match p with
    | Plan_charges cs | Plan_seq (Plan_charges cs, _) ->
        List.filter_map (fun (tag, n) -> if tag = Layer_walk.trip_tag then Some (Z.to_int n) else None) cs
    | _ -> []
  in
  (* The wires and records of a shared call or a loop body, once per node.
     These tables are a cache: past [contents_budget] words in all
     (FORMALRV_HRS_CONTENTS_INTS) both start again, and a node's contents are
     computed afresh, the same. A stage whose shared calls are many and found
     again rarely keeps every call's contents otherwise (Jacinto2026's PPM
     stage: about 6 KB per unit applied, 17 GB after 16 minutes). *)
  let contents_budget =
    match Sys.getenv_opt "FORMALRV_HRS_CONTENTS_INTS" with Some v -> int_of_string v | None -> 200_000_000
  in
  let contents (p : Layer_walk.execution_plan) =
    let c =
      match p with
      | Plan_shared (id, b) -> shared_contents lp shared id b
      | _ -> (
          match Node_key.find_opt nodes p with
          | Some c -> c
          | None ->
              let ((w, r) as c) = plan_contents lp shared p in
              Node_key.add nodes p c;
              shared.ints <- shared.ints + Array.length w + Array.length r;
              c)
    in
    if shared.ints > contents_budget then begin
      Hashtbl.reset shared.calls;
      Node_key.reset nodes;
      shared.ints <- 0
    end;
    c
  in
  let scoped = Hashtbl.length lp.scopes > 0 in
  let inst_scopes = Hashtbl.create 1024 and call_scopes = Hashtbl.create 1024 in
  let opens id b =
    if not scoped then []
    else
      match Hashtbl.find_opt call_scopes id with
      | Some l -> l
      | None ->
          let l = body_scopes lp inst_scopes b in
          Hashtbl.add call_scopes id l;
          l
  in
  (* Memory: a shared plan is memoized from its second visit on, in a table of
     its own that restarts once it holds [shared_cap] entries; a loop keeps one
     key for its recurrence. All the shared tables together hold at most [shared_budget]
     key and result entries (FORMALRV_HRS_SHARED_MEMO_INTS) and restart past
     it: calls whose frontier is as wide as a lookup's (thousands of wires and
     records) otherwise keep a few entries each for every call of the walk,
     below [shared_cap], and grow without bound (Jacinto2026's PPM stage: 5,829
     calls, 4.7e8 key entries after 1.7e5 units). None of this changes a
     result. Past the budget the tables of the deepest calls go first, down to
     half of it: the textbook program's multiplications (4,096 calls of one
     gadget) make 10^4 distinct inner calls each, keyed by 6·10^4 entries, and
     restarting every table would lose the multiplication's own entry before its
     next call, so that no call would ever be found again. *)
  let shared_cap = 32 in
  let shared_budget =
    match Sys.getenv_opt "FORMALRV_HRS_SHARED_MEMO_INTS" with
    | Some v -> int_of_string v
    | None -> 100_000_000
  in
  let shared_size = ref 0 in
  let shared_memo = Hashtbl.create 256 and shared_visits = Hashtbl.create 4096 in
  (* each table's entries in key and result words, and the depth of its calls *)
  let table_size = Hashtbl.create 256 and table_depth = Hashtbl.create 256 and depth = ref 0 in
  let drop id =
    shared_size := !shared_size - Option.value ~default:0 (Hashtbl.find_opt table_size id);
    Hashtbl.remove shared_memo id;
    Hashtbl.remove table_size id;
    Hashtbl.remove table_depth id
  in
  let evict () =
    let by_depth =
      List.sort
        (fun (a, _) (b, _) -> Int.compare b a)
        (Hashtbl.fold (fun id d acc -> (d, id) :: acc) table_depth [])
    in
    List.iter (fun (_, id) -> if !shared_size > shared_budget / 2 then drop id) by_depth
  in
  let memo_of id =
    match Hashtbl.find_opt shared_memo id with
    | Some t -> t
    | None ->
        let t = Unit_memo.create 8 in
        Hashtbl.add shared_memo id t;
        t
  in
  (* Before keying a loop body or shared call: a wire lagging the body's latest
     wire by more than [lag] is raised to that distance, and every mark of its
     records to D_max below the smallest wire. Raising ready ticks and marks
     only delays (the result stays a valid certificate); it makes the relative
     frontier periodic for bodies whose wires advance at different rates. *)
  let lag = (4 * lp.d_max) + 1 in
  (* The key: the wires relative to the base, then (record, write mark, access
     mark) for each record marked above the floor. It is computed in buffers
     4 and 5 (the records' marks) and compared in place; [key] builds it, for
     a table that stores it. Returns the base, the key's hash, its equality
     with a stored key, and [key]; the last two read the current state and
     buffers, so they are used before the walk goes on. *)
  let key_of wires recs =
    let nw = Array.length wires and nr = Array.length recs in
    (* Under guards every wire of the body is ready no earlier than their
       latest write: each is first used by an event that waits for it. *)
    let gf = guard_floor () in
    if gf > min_int then
      for i = 0 to nw - 1 do
        let w = wires.(i) in
        if ready st w < gf then set_ready st w gf
      done;
    let top = ref min_int in
    for i = 0 to nw - 1 do
      top := imax !top (ready st wires.(i))
    done;
    (* `walk marks`: the latest mark of the body's records counts as its latest tick *)
    if lp.marks_key && !top > min_int then
      for i = 0 to nr - 1 do
        let w, x = marks_of lp st recs.(i) in
        top := imax !top (imax w x)
      done;
    let top = !top in
    if top > min_int then
      for i = 0 to nw - 1 do
        let w = wires.(i) in
        if ready st w < top - lag then set_ready st w (top - lag)
      done;
    let base = ref max_int in
    for i = 0 to nw - 1 do
      base := imin !base (ready st wires.(i))
    done;
    let base =
      if !base <> max_int then !base
      else begin
        let b = ref 0 in
        for i = 0 to nr - 1 do
          b := imax !b (snd (marks_of lp st recs.(i)))
        done;
        !b
      end
    in
    let floor = base - lp.d_max - 1 in
    for i = 0 to nr - 1 do
      let id = recs.(i) in
      match lp.record_kind.(id) with
      | 0 -> raise_marks lp st id floor floor
      | 1 | 3 -> range_raise lp st id floor floor
      | _ -> ()
    done;
    let mw = buffer 4 nr and mx = buffer 5 nr in
    let marked = ref 0 in
    for i = 0 to nr - 1 do
      let id = recs.(i) in
      (if lp.record_kind.(id) = k_marks then (
         mw.(i) <- wmark_of lp st id;
         mx.(i) <- amark_of lp st id)
       else
         let w, x = marks_of lp st id in
         mw.(i) <- w;
         mx.(i) <- x);
      (* Program_all keys by the later of its marks, as in a unit's key ([apply]) *)
      if id = lp.program_all then mx.(i) <- imax mx.(i) mw.(i);
      if mx.(i) > floor then incr marked
    done;
    (* A guard written above the floor can bind a fresh wire of a unit inside
       (ready no earlier than its unit's first wire less its alone length):
       it keys the body, after its records. *)
    let guarded = gf > floor in
    let klen = nw + (3 * !marked) + if guarded then 1 else 0 in
    let hash =
      let h = ref 17 in
      let mix v = h := !h * 1000003 lxor v in
      for i = 0 to nw - 1 do
        mix (ready st wires.(i) - base)
      done;
      for i = 0 to nr - 1 do
        if mx.(i) > floor then begin
          mix i;
          mix (mw.(i) - base);
          mix (mx.(i) - base)
        end
      done;
      if guarded then mix (gf - base);
      !h land max_int
    in
    let equal (k : int array) =
      Array.length k = klen
      && begin
           let ok = ref true and i = ref 0 in
           while !ok && !i < nw do
             if k.(!i) <> ready st wires.(!i) - base then ok := false;
             incr i
           done;
           let j = ref nw and r = ref 0 in
           while !ok && !r < nr do
             let x = mx.(!r) in
             if x > floor then begin
               let jj = !j in
               if k.(jj) <> !r || k.(jj + 1) <> mw.(!r) - base || k.(jj + 2) <> x - base then ok := false;
               j := jj + 3
             end;
             incr r
           done;
           !ok && ((not guarded) || k.(klen - 1) = gf - base)
         end
    in
    let key () =
      fresh klen (fun k ->
          for i = 0 to nw - 1 do
            k.(i) <- ready st wires.(i) - base
          done;
          let j = ref nw in
          for i = 0 to nr - 1 do
            if mx.(i) > floor then begin
              let jj = !j in
              k.(jj) <- i;
              k.(jj + 1) <- mw.(i) - base;
              k.(jj + 2) <- mx.(i) - base;
              j := jj + 3
            end
          done;
          if guarded then k.(klen - 1) <- gf - base)
    in
    (base, hash, equal, key)
  in
  (* Every mark of the records a body touches moves by [d], each range once. *)
  let shift_marks recs d =
    let ranges = Hashtbl.create 8 in
    Array.iter
      (fun id ->
        match lp.record_kind.(id) with
        | 0 ->
            st.wmark.(id) <- st.wmark.(id) + d;
            st.amark.(id) <- st.amark.(id) + d
        | _ ->
            let key, lo, hi = range_of lp id in
            Hashtbl.replace ranges key ((lo, hi) :: Option.value ~default:[] (Hashtbl.find_opt ranges key)))
      recs;
    Hashtbl.iter
      (fun key l ->
        let m = range_map st key in
        let merged =
          List.fold_left
            (fun acc (lo, hi) ->
              match acc with (a, b) :: rest when lo <= b -> (a, imax b hi) :: rest | _ -> (lo, hi) :: acc)
            [] (List.sort compare l)
        in
        List.iter (fun (lo, hi) -> range_remap m lo hi (Option.map (fun (w, x) -> (w + d, x + d)))) merged)
      ranges
  in
  let restore base wires recs (rel_exit, rel_w, rel_a, rel_make, delta) =
    Array.iteri (fun k w -> set_ready st w (rel_exit.(k) + base)) wires;
    Array.iteri (fun i id -> raise_marks lp st id (rel_w.(i) + base) (rel_a.(i) + base)) recs;
    st.makespan <- imax st.makespan (rel_make + base);
    add_zcounts st delta
  in
  let rec go (p : Layer_walk.execution_plan) =
    match p with
    | Plan_empty -> ()
    | Plan_charges cs ->
        List.iter
          (fun (tag, n) ->
            if tag = Unit_keys.id_tag then begin
              let floor = guard_floor () in
              apply ~floor lp st (Z.to_int n);
              written_under floor
            end
            else if tag = Layer_walk.trip_tag then enter_loop (Z.to_int n))
          cs
    | Plan_seq (a, b) ->
        go a;
        go b
    (* What is under a guard: every event reads the guard's records. *)
    | Plan_envelope (Plan_charges cs, b) when List.exists (fun (tag, _) -> tag = guard_tag) cs ->
        let gs = guard_records cs in
        let outer = st.makespan in
        st.makespan <- 0;
        guards := gs :: !guards;
        go b;
        guards := List.tl !guards;
        let finish = st.makespan in
        if finish > 0 then
          Array.iter
            (fun id ->
              match lp.record_kind.(id) with
              | 0 -> raise_marks lp st id 0 finish
              | 3 -> range_raise lp st id 0 finish
              | _ -> ())
            gs;
        st.makespan <- imax outer finish
    (* Both alternatives are reserved: removing events never lengthens a path. *)
    | Plan_envelope (a, b) ->
        go a;
        go b
    | Plan_shared (id, b) when not (Hashtbl.mem shared_visits id) ->
        Hashtbl.add shared_visits id ();
        call id b
    | Plan_shared (id, b) -> (
        let wires, recs = contents p in
        let base, h, equal, key = key_of wires recs in
        if base < lp.d_max then call id b
        else
          let memo = memo_of id in
          match Unit_memo.find memo h 0 equal with
          | Some r ->
              lp.memo_hits <- lp.memo_hits + 1;
              lp.shared_hits <- lp.shared_hits + 1;
              if lp.shared_hits land 1023 = 0 then progress lp;
              let floor = guard_floor () in
              restore base wires recs r;
              written_under floor
          | None ->
              (* the key of the entry, built before the call moves the frontier *)
              let key = key () in
              let before_make = st.makespan and before_counts = snapshot st in
              st.makespan <- 0;
              call id b;
              let exit =
                fresh (Array.length wires) (fun a ->
                    Array.iteri (fun i w -> a.(i) <- ready st w - base) wires)
              in
              let rel_w =
                fresh (Array.length recs) (fun a ->
                    Array.iteri (fun i id -> a.(i) <- st.wmark.(id) - base) recs)
              in
              let rel_a =
                fresh (Array.length recs) (fun a ->
                    Array.iteri (fun i id -> a.(i) <- st.amark.(id) - base) recs)
              in
              let r = (exit, rel_w, rel_a, st.makespan - base, counts_since st before_counts) in
              st.makespan <- imax st.makespan before_make;
              (* the call may have dropped this table: take it afresh *)
              let memo = memo_of id in
              if Unit_memo.length memo >= shared_cap then begin
                Unit_memo.reset memo;
                shared_size := !shared_size - Option.value ~default:0 (Hashtbl.find_opt table_size id);
                Hashtbl.replace table_size id 0
              end;
              Unit_memo.add memo h 0 key r;
              let size = Array.length key + Array.length exit + (2 * Array.length recs) in
              shared_size := !shared_size + size;
              Hashtbl.replace table_size id (size + Option.value ~default:0 (Hashtbl.find_opt table_size id));
              Hashtbl.replace table_depth id !depth;
              if !shared_size > shared_budget then evict ())
    | Plan_repeat (n, b) ->
        let wires, recs = contents b in
        (* The recurrence by Brent's method: one stored key, of iteration [j],
           which every later iteration's key is compared with in place; the
           key is stored anew [span] iterations after [j], [span] doubling.
           Any period is found, once [span] reaches it and [j] is past the
           loop's start, and a key (as wide as the body's wires and records)
           is built a logarithmic number of times, not once an iteration.
           Skipping whole periods from any recurrence is exact, so where it is
           found changes no result. *)
        let saved = ref None and span = ref Z.one in
        (* Finishes inside the loop are tracked apart, so a skipped cycle
           shifts only them. *)
        let outer = st.makespan in
        st.makespan <- 0;
        (* a relocated loop's cells are fresh at each trip, before its key *)
        let trip = opened b in
        let i = ref Z.zero in
        while Z.lt !i n do
          List.iter enter_loop trip;
          let base, h, equal, key = key_of wires recs in
          let recurrence =
            if base < lp.d_max then None
            else
              match !saved with
              | Some (j, h', k, old_base, old_counts) when h' = h && equal k -> Some (j, old_base, old_counts)
              | _ -> None
          in
          match recurrence with
          | Some (j, old_base, old_counts) ->
              let period = Z.sub !i j in
              let cycles = Z.div (Z.sub n !i) period in
              if Z.sign cycles > 0 then begin
                let shift = Z.mul cycles (Z.of_int (base - old_base)) in
                if not (Z.fits_int shift) then fail "time beyond machine integers";
                let shift = Z.to_int shift in
                Array.iter (fun w -> set_ready st w (ready st w + shift)) wires;
                shift_marks recs shift;
                st.makespan <- st.makespan + shift;
                add_zcounts st ~times:cycles (counts_since st old_counts);
                i := Z.add !i (Z.mul cycles period);
                saved := None;
                span := Z.one
              end;
              if Z.lt !i n then (
                go b;
                i := Z.succ !i)
          | None ->
              if base >= lp.d_max then begin
                let store () = saved := Some (!i, h, key (), base, snapshot st) in
                match !saved with
                | None -> store ()
                | Some (j, _, _, _, _) ->
                    if Z.geq (Z.sub !i j) !span then (
                      span := Z.add !span !span;
                      store ())
              end;
              go b;
              i := Z.succ !i
        done;
        st.makespan <- imax outer st.makespan
    | Plan_parallel _ | Plan_parallel_repeat _ ->
        fail "parallel plans are composed by their dependencies, not declared"
  (* A call starts its gadget's frame afresh. *)
  and call id b =
    List.iter (enter_scope st) (opens id b);
    incr depth;
    go b;
    decr depth
  (* What ran under guards whose latest write was [floor] wrote none of their records. *)
  and written_under floor =
    if !guards <> [] && guard_floor () > floor then
      fail "a unit under a guard writes a record the guard reads"
  in
  go plan;
  let final = Array.fold_left imax st.makespan st.frontier in
  (Array.fold_left imax final st.amark, snapshot st)

(* The units of [plan] under a guard that write a record the guard reads:
   (record written, unit label) for each, once per unit form and record. A
   record the guard reads is one of its own, a run or band of the same frame
   register over a range that meets one of its own (an outcome guard over a
   run of its frame), every program record when it reads Program_all, and
   Program_all when it reads a program cell. A shared call's body is looked
   through once for each set of guard records around it; a loop's body once,
   at any of its trips (a frame record of a relocated loop stands for the
   cell of every trip, so a write of it at another trip is refused too). *)
let guard_writes lp (plan : Layer_walk.execution_plan) =
  let form_writes = Hashtbl.create 64 and written = Hashtbl.create 1024 in
  let writes_of_form fid =
    match Hashtbl.find_opt form_writes fid with
    | Some w -> w
    | None ->
        let f = Hashtbl.find lp.forms fid in
        let w = Array.make f.nrecords false in
        Array.iter (fun (e : Prog_events.event) -> Array.iter (fun x -> w.(x) <- true) e.writes) f.events;
        Hashtbl.add form_writes fid w;
        w
  in
  let ids_written iid =
    match Hashtbl.find_opt written iid with
    | Some l -> l
    | None ->
        let (i : instance) = Hashtbl.find lp.instances iid in
        let f = Hashtbl.find lp.forms i.form and w = writes_of_form i.form in
        let l = ref [] in
        Array.iteri (fun k id -> if w.(f.named.(k)) then l := id :: !l) i.records;
        Array.iteri (fun g id -> if Array.exists (fun c -> w.(c)) f.runs.(g) then l := id :: !l) i.runs;
        Hashtbl.add written iid !l;
        !l
  in
  let guard_ids cs =
    List.concat_map
      (fun (tag, n) ->
        if tag <> guard_tag then []
        else
          let l = ref [] in
          iter_ids (fun id -> l := id :: !l) (Hashtbl.find lp.instances (Z.to_int n));
          !l)
      cs
    |> List.sort_uniq compare
  in
  let is_run id = match lp.record_key.(id) with K_run _ -> true | _ -> false in
  let is_band id = match lp.record_key.(id) with K_band_read _ | K_band_write _ -> true | _ -> false in
  let reads_of gs =
    let ranges =
      List.filter_map (fun id -> if is_run id || is_band id then Some (range_of lp id) else None) gs
    in
    let meets id =
      let key, lo, hi = range_of lp id in
      List.exists (fun (key', lo', hi') -> key = key' && lo < hi' && lo' < hi) ranges
    in
    let all = lp.program_all >= 0 && List.mem lp.program_all gs and cell = List.exists (program_cell lp) gs in
    fun id ->
      List.mem id gs
      || (is_run id && meets id)
      || (is_band id && meets id)
      || (all && program_cell lp id)
      || (cell && id = lp.program_all)
  in
  let hits = Hashtbl.create 16 and looked = Hashtbl.create 64 and scanned = Hashtbl.create 64 in
  let rec under ((gs, reads) as g) (p : Layer_walk.execution_plan) =
    match p with
    | Plan_empty -> ()
    | Plan_charges cs ->
        List.iter
          (fun (tag, n) ->
            if tag = Unit_keys.id_tag || tag = guard_tag then begin
              let iid = Z.to_int n in
              List.iter
                (fun id ->
                  if reads id then
                    Hashtbl.replace hits
                      (id, (Hashtbl.find lp.forms (Hashtbl.find lp.instances iid).form).label)
                      ())
                (ids_written iid)
            end)
          cs
    | Plan_seq (a, b) | Plan_envelope (a, b) | Plan_parallel (a, b) ->
        under g a;
        under g b
    | Plan_repeat (_, b) | Plan_parallel_repeat (_, b) -> under g b
    | Plan_shared (id, b) ->
        if not (Hashtbl.mem looked (id, gs)) then (
          Hashtbl.add looked (id, gs) ();
          under g b)
  in
  let rec scan (p : Layer_walk.execution_plan) =
    match p with
    | Plan_envelope (Plan_charges cs, b) when List.exists (fun (tag, _) -> tag = guard_tag) cs ->
        let gs = guard_ids cs in
        if gs <> [] then under (gs, reads_of gs) b;
        scan b
    | Plan_seq (a, b) | Plan_envelope (a, b) | Plan_parallel (a, b) ->
        scan a;
        scan b
    | Plan_repeat (_, b) | Plan_parallel_repeat (_, b) -> scan b
    | Plan_shared (id, b) ->
        if not (Hashtbl.mem scanned id) then (
          Hashtbl.add scanned id ();
          scan b)
    | Plan_empty | Plan_charges _ -> ()
  in
  scan plan;
  List.sort compare (Hashtbl.fold (fun k () acc -> k :: acc) hits [])

let guard_writes_text lp hits =
  String.concat "; "
    (List.map
       (fun (id, label) ->
         Printf.sprintf "%s writes %s" label
           (match lp.record_key.(id) with
           | K_program c -> Printf.sprintf "program record %d" c
           | K_wire w -> Printf.sprintf "the frame record of wire %d" w
           | K_frame (s, k) -> Printf.sprintf "frame record %d of scope %d" k s
           | K_run (o, r, lo, hi) -> Printf.sprintf "run [%d, %d) of register %d of scope %d" lo hi r o
           | K_band_read (o, r, lo, hi) ->
               Printf.sprintf "band read [%d, %d) of register %d of scope %d" lo hi r o
           | K_band_write (o, r, lo, hi) ->
               Printf.sprintf "band [%d, %d) of register %d of scope %d" lo hi r o
           | K_program_all -> "every program record"))
       hits)

(* Run a plan: drop the records that order nothing, refuse it when a gadget
   that calls itself would lose a dependency of its frame ([check_frames];
   generation and check both come through here), then walk it; a generator
   asked to be checked beside ([beside]) is checked as it walks. *)
let run lp (plan : Layer_walk.execution_plan) =
  let guards () =
    if lp.guard_writes then
      match guard_writes lp plan with
      | [] -> Printf.eprintf "longest path: no unit under a guard writes a record the guard reads\n%!"
      | hits -> fail ("a unit under a guard writes a record the guard reads: " ^ guard_writes_text lp hits)
  in
  let frames () =
    let calls, gadgets = check_frames lp plan in
    if calls > 0 then
      Printf.eprintf
        "longest path: %d calls of %s hold a call of the gadget itself; no record of the frame is used on \
         both sides of one\n\
         %!"
        calls (String.concat ", " gadgets)
  in
  Printf.eprintf "longest path: plan ready after %.0f cpu-s: %d forms, %d instances, %d records\n%!"
    (Sys.time ()) (Hashtbl.length lp.forms) (Hashtbl.length lp.instances) (Hashtbl.length lp.record_index);
  if Sys.getenv_opt "FORMALRV_HRS_PLAN_ONLY" = Some "1" then begin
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
      ((Gc.quick_stat ()).heap_words / 131072);
    (* the plan is refused here as it is before a walk *)
    ignore (drop_inert lp);
    compact lp;
    frames ();
    guards ();
    exit 0
  end;
  let unwritten, bands = drop_inert lp in
  Printf.eprintf "longest path: dropped %d records no unit writes and %d bands that order nothing\n%!"
    unwritten bands;
  compact lp;
  frames ();
  guards ();
  Hashtbl.iter (fun id _ -> lp.d_max <- imax lp.d_max (alone lp id)) lp.forms;
  if not (lp.beside && lp.mode = `Generate) then walk lp plan
  else begin
    (* The check beside the generation: a second domain walks the same plan
       with a checker that takes each unit's certificate from the generator
       as it is stored (waiting for it when the checker is ahead) and checks
       it as a stored one is checked. The checker has its own copies of the
       tables a walk writes (translations and the record identities they
       intern); the forms and the plan are only read. The generation goes on
       whether or not the check fails; [beside_check] holds the check's
       outcome for the caller, who compares the certificates it took with
       the stored ones. *)
    let feed =
      { lock = Mutex.create (); made = Condition.create (); table = lp.certificates; over = false }
    in
    let checker =
      {
        (checker_of lp) with
        instances = Hashtbl.copy lp.instances;
        scopes = Hashtbl.copy lp.scopes;
        record_key = Array.copy lp.record_key;
        record_scope = Array.copy lp.record_scope;
        record_kind = Array.copy lp.record_kind;
        feed = Some feed;
      }
    in
    lp.feed <- Some feed;
    let d = Domain.spawn (fun () -> walk checker plan) in
    let generated = try Ok (walk lp plan) with e -> Error e in
    Mutex.protect feed.lock (fun () ->
        feed.over <- true;
        Condition.broadcast feed.made);
    let checked = try Ok (Domain.join d) with e -> Error e in
    lp.feed <- None;
    checker.feed <- None;
    lp.beside_check <- Some (checker, checked);
    match generated with Ok r -> r | Error e -> raise e
  end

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
