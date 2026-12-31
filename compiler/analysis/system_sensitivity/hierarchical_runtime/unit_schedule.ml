(* The longest path, one unit: its earliest starts, and its effect on the state. *)

open Gap_floor
open Unit_forms

(* Earliest starts of a form from entry ready ticks of its globals, the ready
   tick [local] of its other wires and every event, and the entry marks of each
   record ([seed_w] write, [seed_a] access), and the check of given starts.
   Returns starts, the finish on each global, each record's latest write and
   access finish in the unit (min_int when none), and the latest finish. *)
let schedule ?(local = 0) f ~entry ~(seed_w : int array) ~(seed_a : int array) ~(given : int array option) =
  let n = Array.length f.events in
  let wire = Hashtbl.create 64 in
  Array.iteri (fun k c -> Hashtbl.replace wire c entry.(k)) f.globals;
  (* The first start on each wire private to the unit. *)
  let first = Hashtbl.create 16 in
  let written = Array.copy seed_w and read = Array.copy seed_a in
  let wfin = Array.make f.nrecords min_int and afin = Array.make f.nrecords min_int in
  (* A wire private to the unit (a fresh ancilla) is ready at [local]. *)
  let clock_wire q = Option.value ~default:local (Hashtbl.find_opt wire q) in
  let starts = Array.make n 0 and latest = ref 0 in
  Array.iteri
    (fun i (e : Prog_events.event) ->
      let r = ref local in
      Array.iter (fun q -> r := imax !r (clock_wire q)) e.quantum;
      Array.iter (fun x -> r := imax !r written.(x)) e.reads;
      Array.iter (fun x -> r := imax !r (imax written.(x) read.(x))) e.writes;
      let s =
        match given with
        | None -> !r
        | Some g ->
            if g.(i) < !r then
              fail
                (Printf.sprintf "%s: event %d (%s) starts at %d before its dependencies allow (%d)" f.label i
                   e.gate g.(i) !r);
            g.(i)
      in
      starts.(i) <- s;
      Array.iter
        (fun q -> if (not (Hashtbl.mem first q)) && not (Hashtbl.mem wire q) then Hashtbl.add first q s)
        e.quantum;
      let fin = s + f.dur.(i) in
      latest := imax !latest fin;
      Array.iter (fun q -> Hashtbl.replace wire q fin) e.quantum;
      Array.iter
        (fun x ->
          read.(x) <- imax read.(x) fin;
          afin.(x) <- imax afin.(x) fin)
        e.reads;
      Array.iter
        (fun x ->
          written.(x) <- fin;
          read.(x) <- fin;
          wfin.(x) <- imax wfin.(x) fin;
          afin.(x) <- imax afin.(x) fin)
        e.writes)
    f.events;
  let life = Hashtbl.fold (fun q s acc -> acc + (Hashtbl.find wire q - s)) first 0 in
  (starts, Array.map clock_wire f.globals, wfin, afin, !latest, life)

let alone lp id =
  let f = Hashtbl.find lp.forms id in
  if f.alone < 0 then begin
    let z = Array.make f.nrecords 0 in
    let _, _, _, _, latest, _ =
      schedule f ~entry:(Array.make (Array.length f.globals) 0) ~seed_w:z ~seed_a:z ~given:None
    in
    f.alone <- latest
  end;
  f.alone

(* Content-addressed: an edited stage, input or duration misses its certificate. *)
let cert_key (f : form) rel = Digest.to_hex (Digest.string (Marshal.to_string (f.digest, rel) []))
let shift_finishes d a = Array.map (fun t -> if t = min_int then min_int else t + d) a

(* Scratch buffers of [apply] and of the walk's keys, grown as needed (a
   caller uses a prefix of buffer [k]); one set per domain, since a check can
   run beside its generation. *)
let buffers = Domain.DLS.new_key (fun () -> Array.make 7 [||])

let buffer k n =
  let b = Domain.DLS.get buffers in
  if Array.length b.(k) < n then b.(k) <- Array.make (imax n (2 * Array.length b.(k))) 0;
  b.(k)

(* A fresh array of [n] ints written by [fill] into buffer 6 and copied out:
   on OCaml 5 every OCaml array store carries a barrier, which on a fresh
   array of thousands of entries (as wide as a lookup's frontier) stalls on
   each store; the copy is one runtime call. *)
let fresh n (fill : int array -> unit) =
  let b = buffer 6 n in
  fill b;
  Array.sub b 0 n

(* Apply one instance to the state. *)
let next_report = Domain.DLS.new_key (fun () -> ref 30.)
let memo_cap = 250_000

(* A progress line every 30 cpu-seconds, from unit applications and from reused
   shared calls alike (a walk that only reuses prints too). *)
let progress lp =
  if Sys.time () > !(Domain.DLS.get next_report) then begin
    Domain.DLS.get next_report := Sys.time () +. 30.;
    Printf.eprintf
      "%s: %.0f cpu-s, %d units applied, %d memo hits (%d of shared calls), %d unit memo entries, %d forms, \
       %d instances, %d records, %d certificates, heap %d MB\n\
       %!"
      (if Option.is_some lp.feed && lp.mode = `Check then "check beside" else "longest path")
      (Sys.time ()) lp.applied lp.memo_hits lp.shared_hits (Unit_memo.length lp.memo)
      (Hashtbl.length lp.forms) (Hashtbl.length lp.instances) (Hashtbl.length lp.record_index)
      (Hashtbl.length lp.certificates)
      ((Gc.quick_stat ()).heap_words / 131072)
  end

(* [floor]: the latest write of the records of the guards the unit is under
   (min_int under none): no event of the unit starts before it. *)
let apply ?(floor = min_int) lp (st : state) iid =
  lp.applied <- lp.applied + 1;
  if lp.applied land 63 = 0 then progress lp;
  let inst = match Hashtbl.find_opt lp.instances iid with Some i -> i | None -> fail "unknown instance" in
  let f = Hashtbl.find lp.forms inst.form in
  add_counts st f.service_counts;
  let a = alone lp inst.form in
  (* Lagging wires: when the entries split around a gap wider than a, the wires
     below the highest such gap start at the lowest entry above it minus a.
     Their chains then finish by that entry and bind no event on the other
     wires; a later start only delays. A window's idle zone register thus joins
     its unit's relative frontier. The lagging wire leaves the unit later than
     its events need, so a later unit on that wire alone can be delayed: an
     over-approximation, which depends on how the stage is cut into units
     (a unit's length is the gap that counts). *)
  (* The marks the unit's named records and runs see, filled in place. *)
  let nn = Array.length inst.records and ng = Array.length inst.runs in
  let records = inst.records and runs = inst.runs and wires = inst.wires in
  let nw = Array.length wires in
  (* The marks of the unit's records and runs, read once into scratch buffers
     reused by every unit (their first [nn], [ng] cells). Everything else of
     the hit path (the entry frontier after the lagging-wire rule, the raised
     marks and the memo key) is computed where it is used, not stored: a unit
     of a table write has thousands of wires and records, fresh arrays of that
     size go to the major heap, and on OCaml 5 every array store carries a
     barrier, which together dominated the walk. A memo miss, which schedules
     the unit and stores its key, takes exact arrays. *)
  let ow = buffer 0 nn and oa = buffer 1 nn and gw = buffer 2 ng and ga = buffer 3 ng in
  (* [amark_of] with Program_all's access mark read once for the unit *)
  let pa = if lp.program_all < 0 then min_int else own_amark lp st lp.program_all in
  let read ws xs i id =
    match lp.record_kind.(id) with
    | 0 ->
        if live lp st id then begin
          ws.(i) <- st.wmark.(id);
          let x = st.amark.(id) in
          xs.(i) <- (if pa = min_int then x else if program_cell lp id then imax x pa else x)
        end
        else begin
          (* a cell of a frame not yet entered has no marks of its own, but a
             program cell's write still waits for Program_all's accesses ([amark_of]) *)
          ws.(i) <- 0;
          xs.(i) <- (if pa <> min_int && program_cell lp id then imax 0 pa else 0)
        end
    | 1 ->
        let key, lo, hi = range_of lp id in
        let w, _ = range_max (range_map st key) lo hi in
        ws.(i) <- w;
        xs.(i) <- w
    | 3 ->
        let key, lo, hi = range_of lp id in
        let w, x = range_max (range_map st key) lo hi in
        ws.(i) <- w;
        xs.(i) <- x
    | _ ->
        ws.(i) <- 0;
        xs.(i) <- 0
  in
  for i = 0 to nn - 1 do
    read ow oa i records.(i)
  done;
  for i = 0 to ng - 1 do
    read gw ga i runs.(i)
  done;
  (* The marks that key the unit. A program cell's write raises Program_all's
     write mark alone (its access mark is the wide parities'), so Program_all
     keys the unit by the later of its two marks; every other record's write
     mark is at most its access mark. Only the key reads [kx]. *)
  let pai =
    if lp.program_all < 0 then -1
    else begin
      let k = ref (-1) in
      Array.iteri (fun i id -> if id = lp.program_all then k := i) records;
      !k
    end
  in
  let kx i = if i = pai then imax oa.(i) ow.(i) else oa.(i) in
  let frontier = st.frontier in
  let nf = Array.length frontier in
  let ready_at i =
    let w = wires.(i) in
    let t = if w < nf then frontier.(w) else 0 in
    if t < floor then floor else t
  in
  (* The lagging-wire rule over the wires (and with `walk marks` the record
     marks too, which are reference points as wires are): [fl] is the floor
     every entry is raised to, [min_int] when no gap is wider than [a]. *)
  let fl =
    let marks = lp.marks_key && nw > 0 in
    let lo = ref max_int and hi = ref min_int in
    let see t =
      if t < !lo then lo := t;
      if t > !hi then hi := t
    in
    for i = 0 to nw - 1 do
      see (ready_at i)
    done;
    if marks then begin
      for i = 0 to nn - 1 do
        see ow.(i);
        see oa.(i)
      done;
      for i = 0 to ng - 1 do
        see gw.(i);
        see ga.(i)
      done
    end;
    let n = if marks then nw + (2 * nn) + (2 * ng) else nw in
    match
      gap_floor_of ~n ~lo:!lo ~hi:!hi a (fun see ->
          for i = 0 to nw - 1 do
            see (ready_at i)
          done;
          if marks then begin
            for i = 0 to nn - 1 do
              see ow.(i);
              see oa.(i)
            done;
            for i = 0 to ng - 1 do
              see gw.(i);
              see ga.(i)
            done
          end)
    with
    | None -> min_int
    | Some f -> f
  in
  let entry_at i = imax (ready_at i) fl in
  let base =
    let b = ref max_int in
    for i = 0 to nw - 1 do
      let t = entry_at i in
      if t < !b then b := t
    done;
    !b
  in
  (* A unit on no program wire is placed by its records' latest access. *)
  let base =
    if base <> max_int then base
    else begin
      let b = ref 0 in
      for i = 0 to nn - 1 do
        if oa.(i) > !b then b := oa.(i)
      done;
      for i = 0 to ng - 1 do
        if ga.(i) > !b then b := ga.(i)
      done;
      imax !b floor
    end
  in
  (* Once every program wire is ready at or after the unit's own alone length
     [a], its fresh ancillas and local records are ready at base - a and every
     mark below that is raised to it: their chains finish by base and bind
     nothing they would not bind from tick 0 (a later start only delays), and
     the schedule is the translate of the one at the relative entry. The
     raised marks are [imax w local] and, for an access mark at or below
     [local], [local]; a mark above it is "marked" and keys the unit. *)
  let translatable = base >= a in
  let local = if translatable then base - a else 0 in
  (* Under a guard written later than that, the fresh wires and the events on
     no wire wait for the guard: the floor then keys the unit, after its
     records. *)
  let floored = floor > local in
  let local = if floored then floor else local in
  let marked = ref 0 in
  for i = 0 to nn - 1 do
    if kx i > local then incr marked
  done;
  for i = 0 to ng - 1 do
    if ga.(i) > local then incr marked
  done;
  let klen = nw + (3 * !marked) + if floored then 1 else 0 in
  (* The key, as [rel] would hold it: wires relative to base, then (named
     record or run, write mark, access mark) for each marked above the floor;
     its hash is [hash_ints form rel]. *)
  let key_hash () =
    let h = ref inst.form in
    let mix v = h := !h * 1000003 lxor v in
    for i = 0 to nw - 1 do
      mix (entry_at i - base)
    done;
    for i = 0 to nn - 1 do
      let x = kx i in
      if x > local then begin
        mix i;
        mix (imax ow.(i) local - base);
        mix (x - base)
      end
    done;
    for i = 0 to ng - 1 do
      let x = ga.(i) in
      if x > local then begin
        mix (nn + i);
        mix (imax gw.(i) local - base);
        mix (x - base)
      end
    done;
    if floored then mix (local - base);
    !h land max_int
  in
  let key_equal (k : int array) =
    Array.length k = klen
    && begin
         let ok = ref true and i = ref 0 in
         while !ok && !i < nw do
           if k.(!i) <> entry_at !i - base then ok := false;
           incr i
         done;
         let j = ref nw in
         let r = ref 0 in
         while !ok && !r < nn do
           let x = kx !r in
           if x > local then begin
             let jj = !j in
             if k.(jj) <> !r || k.(jj + 1) <> imax ow.(!r) local - base || k.(jj + 2) <> x - base then
               ok := false;
             j := jj + 3
           end;
           incr r
         done;
         r := 0;
         while !ok && !r < ng do
           let x = ga.(!r) in
           if x > local then begin
             let jj = !j in
             if k.(jj) <> nn + !r || k.(jj + 1) <> imax gw.(!r) local - base || k.(jj + 2) <> x - base then
               ok := false;
             j := jj + 3
           end;
           incr r
         done;
         !ok && ((not floored) || k.(klen - 1) = local - base)
       end
  in
  (* The unit's finishes, [d] after the stored ones; [record_finish] with the
     writes of Program_all (one per program record written) raised once, to
     their latest. *)
  let finish d (exit, wf, af, rw, ra, latest, life) =
    let up t = if t = min_int then min_int else t + d in
    if life > 0 then add_counts st [ (local_wire_key, life) ];
    for k = 0 to nw - 1 do
      set_ready st wires.(k) (exit.(k) + d)
    done;
    let pw = ref min_int in
    for i = 0 to nn - 1 do
      let x = af.(i) in
      if x <> min_int then begin
        let id = records.(i) and w = up wf.(i) in
        if lp.record_kind.(id) = k_marks then begin
          raise_marks lp st id w (x + d);
          if lp.program_all >= 0 && w > !pw && program_cell lp id then pw := w
        end
        else record_finish lp st id w (x + d)
      end
    done;
    if !pw <> min_int then raise_marks lp st lp.program_all !pw 0;
    for s = 0 to ng - 1 do
      if ra.(s) <> min_int then record_finish lp st runs.(s) (up rw.(s)) (ra.(s) + d)
    done;
    st.makespan <- imax st.makespan (latest + d)
  in
  let shift d (exit, wf, af, rw, ra, latest, life) =
    ( Array.map (fun t -> t + d) exit,
      shift_finishes d wf,
      shift_finishes d af,
      shift_finishes d rw,
      shift_finishes d ra,
      latest + d,
      life )
  in
  let h = if translatable then key_hash () else 0 in
  match if translatable then Unit_memo.find lp.memo h inst.form key_equal else None with
  | Some r ->
      lp.memo_hits <- lp.memo_hits + 1;
      finish base r
  | None ->
      (* exact arrays: the entry, the raised marks and the key *)
      let entry = Array.init nw entry_at in
      let ow' = Array.init nn (fun i -> imax ow.(i) local)
      and oa' = Array.init nn (fun i -> imax oa.(i) local) in
      let gw' = Array.init ng (fun i -> imax gw.(i) local)
      and ga' = Array.init ng (fun i -> imax ga.(i) local) in
      let rel =
        let r = Array.make klen 0 in
        for i = 0 to nw - 1 do
          r.(i) <- entry.(i) - base
        done;
        let j = ref nw in
        for i = 0 to nn - 1 do
          if kx i > local then begin
            let jj = !j in
            r.(jj) <- i;
            r.(jj + 1) <- ow'.(i) - base;
            r.(jj + 2) <- kx i - base;
            j := jj + 3
          end
        done;
        for i = 0 to ng - 1 do
          if ga.(i) > local then begin
            let jj = !j in
            r.(jj) <- nn + i;
            r.(jj + 1) <- gw'.(i) - base;
            r.(jj + 2) <- ga.(i) - base;
            j := jj + 3
          end
        done;
        if floored then r.(klen - 1) <- local - base;
        r
      in
      let seed_w = Array.make f.nrecords local and seed_a = Array.make f.nrecords local in
      Array.iteri
        (fun i c ->
          seed_w.(c) <- ow'.(i);
          seed_a.(c) <- oa'.(i))
        f.named;
      Array.iteri
        (fun s cs ->
          Array.iter
            (fun c ->
              seed_w.(c) <- gw'.(s);
              seed_a.(c) <- ga'.(s))
            cs)
        f.runs;
      let k =
        if translatable then cert_key f rel else cert_key f (Array.concat [ entry; seed_w; seed_a; [| -1 |] ])
      in
      let offset = if translatable then base else 0 in
      let given =
        match lp.mode with
        | `Generate -> None
        | `Check -> (
            (* beside a generation: the generator's certificate, waited for
               until it is stored or the generation is over; kept as taken *)
            let fed f =
              let g =
                Mutex.protect f.lock (fun () ->
                    let rec wait () =
                      match Hashtbl.find_opt f.table k with
                      | Some g -> Some g
                      | None ->
                          if f.over then None
                          else (
                            Condition.wait f.made f.lock;
                            wait ())
                    in
                    wait ())
              in
              Option.iter (Hashtbl.replace lp.certificates k) g;
              g
            in
            let g =
              match (Hashtbl.find_opt lp.certificates k, lp.feed) with
              | Some g, _ -> Some g
              | None, Some f -> fed f
              | None, None -> None
            in
            match g with
            | Some g ->
                lp.checked <- lp.checked + 1;
                Some (Array.map (fun t -> t + offset) (Runtime_store.decode g))
            | None ->
                fail
                  ("no certificate for a unit of " ^ f.label
                 ^ " (stale certificate or edited stage, inputs or services)"))
      in
      let starts, exit, wfin, afin, latest, life = schedule ~local f ~entry ~seed_w ~seed_a ~given in
      if lp.mode = `Generate then begin
        let c = Runtime_store.encode (Array.map (fun t -> t - offset) starts) in
        match lp.feed with
        | Some f ->
            Mutex.protect f.lock (fun () ->
                Hashtbl.replace lp.certificates k c;
                Condition.broadcast f.made)
        | None -> Hashtbl.replace lp.certificates k c
      end;
      let over fin cs = Array.fold_left (fun m c -> imax m fin.(c)) min_int cs in
      let r =
        ( exit,
          Array.map (fun c -> wfin.(c)) f.named,
          Array.map (fun c -> afin.(c)) f.named,
          Array.map (over wfin) f.runs,
          Array.map (over afin) f.runs,
          latest,
          life )
      in
      (* The memo is a cache: past [memo_cap] entries it starts again. *)
      if Unit_memo.length lp.memo >= memo_cap then Unit_memo.reset lp.memo;
      if translatable then Unit_memo.add lp.memo h inst.form rel (shift (-base) r);
      finish 0 r
