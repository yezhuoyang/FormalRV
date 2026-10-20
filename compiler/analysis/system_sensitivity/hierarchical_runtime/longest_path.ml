(* The longest path of a whole stage, composed unit by unit without barriers.

   A layer's audited runtime is the most expensive path through the stage's
   dependency graph, with the layer's primitive durations as assumptions (Lean:
   FormalRV.Resource.Runtime.longestPath, attained by the earliest-start
   schedule `asap`). The stage is too large to list, so its plan (units: macro
   calls and runs of statements; loops; shared calls) is walked with a frontier:
   the tick at which each program wire is free. A unit's events start as early
   as their dependencies allow, from the frontier on its wires; independent
   units overlap.

   Records. An event that reads a record no earlier event of its unit wrote
   waits for the write mark (the latest finish of a record write in earlier
   units); an event that writes such a record waits for the access mark (the
   latest finish of any record access in earlier units, never below the write
   mark). An access to a record an earlier event of the unit wrote follows that
   writer, which waited for the access mark. Every cross-unit conflict is
   therefore ordered (Lean: depsOK_append_frontier). This adds dependencies,
   never removes one, so the result is a valid certificate (DepsOK) whose
   makespan bounds the longest path from above, equal when no mark binds.

   Wires a unit does not share with the program (fresh ancillas, frame-local
   wires) start at tick 0. Once every program wire of a unit is free at or
   after the unit's own alone length a, they start at the smallest entry minus
   a instead: such local chains then finish by that entry and bind nothing,
   and the unit's result depends only on its frontier relative to its smallest
   entry. Results are memoized by that relative frontier, and repeated loop
   bodies are skipped whole cycles at a time when their relative frontier
   recurs (keyed after raising lagging wires, against D_max, the longest any
   unit takes alone).

   Generation and checking are separate: the generator records each unit's
   earliest starts under its relative entry; the checker reads them and checks
   every dependency (entry frontier, watermark, the unit's own order) before it
   composes the finishes. *)

let fail s = invalid_arg ("longest path: "^s)
let imax (a : int) b = if a >= b then a else b
let imin (a : int) b = if a <= b then a else b

(* Memo keys are relative frontiers: hash every element (the polymorphic hash
   reads only the first few, and frontiers often agree there). *)
let hash_ints h a = Array.fold_left (fun h v -> (h * 1000003) lxor v) h a land max_int
(* Keys are compared and sorted as machine integers (a unit of a table write's
   row has thousands of program wires; polymorphic comparison would dominate). *)
let ints_equal (x : int array) (y : int array) =
  let n=Array.length x in
  n=Array.length y && (let rec go i = i<0 || (Int.equal x.(i) y.(i) && go (i-1)) in go (n-1))
module Form_key = Hashtbl.Make (struct
  type t = int * int array
  let equal ((a:int),x) (b,y) = a=b && ints_equal x y
  let hash (a,x) = hash_ints a x
end)
module Ints_key = Hashtbl.Make (struct
  type t = int array
  let equal = ints_equal
  let hash = hash_ints 17
end)

(* A unit form: canonical events with their durations; [global.(k)] is the
   canonical wire of its k-th program wire; [external_read] / [external_write]
   events access a record no earlier event of the unit wrote. *)
type form = {
  label : string;
  events : Source_events.event array;
  dur : int array;
  globals : int array;
  external_read : bool array;
  external_write : bool array;
  touches_records : bool;
  service_counts : (int * int) list;
  digest : string;
  mutable alone : int;
}

(* An instance: its form and the program wire of each of the form's globals. *)
type instance = { form : int; wires : int array }

type state = {
  mutable frontier : int array;  (* ready tick of each program wire, 0 beyond *)
  mutable watermark : int;
  mutable access : int;
  mutable makespan : int;
  counts : (int, Z.t) Hashtbl.t;
}

let add_counts st ?(times=Z.one) cs =
  List.iter (fun (k,n) -> Hashtbl.replace st.counts k
    (Z.add (Z.mul times (Z.of_int n)) (Option.value ~default:Z.zero (Hashtbl.find_opt st.counts k)))) cs

let snapshot st = Hashtbl.fold (fun k v acc -> (k,v)::acc) st.counts []

(* counts now minus counts at a snapshot *)
let counts_since st before =
  Hashtbl.fold (fun k v acc ->
    let d=Z.sub v (Option.value ~default:Z.zero (List.assoc_opt k before)) in
    if Z.sign d=0 then acc else (k,d)::acc) st.counts []

let add_zcounts st ?(times=Z.one) cs =
  List.iter (fun (k,n) -> Hashtbl.replace st.counts k
    (Z.add (Z.mul times n) (Option.value ~default:Z.zero (Hashtbl.find_opt st.counts k)))) cs

let ready st w = if w < Array.length st.frontier then st.frontier.(w) else 0

let set_ready st w t =
  if w < 0 then fail "a negative wire";
  if w >= Array.length st.frontier then begin
    if w > 200_000_000 then fail "a wire beyond the frontier's range";
    let a=Array.make (imax (w+1) (2*Array.length st.frontier)) 0 in
    Array.blit st.frontier 0 a 0 (Array.length st.frontier);
    st.frontier<-a
  end;
  st.frontier.(w)<-t

type t = {
  forms : (int, form) Hashtbl.t;
  instances : (int, instance) Hashtbl.t;
  digests : (string, int list) Hashtbl.t;
  mutable d_max : int;
  translations : (int * int, int) Hashtbl.t;
  memo : (int array * (int * int) * int) Form_key.t;
  certificates : (string, string) Hashtbl.t;  (* Runtime_store.encode of the starts *)
  mutable mode : [ `Generate | `Check ];
  mutable applied : int;
  mutable memo_hits : int;
  mutable shared_hits : int;
  mutable checked : int;
}

let create mode = { forms=Hashtbl.create 64; instances=Hashtbl.create 1024; digests=Hashtbl.create 64;
  d_max=0; translations=Hashtbl.create 1024; memo=Form_key.create 4096; certificates=Hashtbl.create 4096; mode;
  applied=0; memo_hits=0; shared_hits=0; checked=0 }

(* Canonical events are shared: equal events of every form are one value (a
   table write's frames repeat the same event thousands of times). Sharing
   changes no event, only how many copies the walker holds. *)
module Event_key = Hashtbl.Make (struct
  type t = Source_events.event
  let equal (a : t) (b : t) = a.service=b.service && String.equal a.gate b.gate
    && ints_equal a.quantum b.quantum && ints_equal a.reads b.reads && ints_equal a.writes b.writes
  let hash (e : t) = hash_ints (hash_ints (hash_ints (Hashtbl.hash (e.gate,e.service)) e.quantum) e.reads) e.writes
end)
let shared_events : Source_events.event Event_key.t = Event_key.create 4096
let share (e : Source_events.event) = match Event_key.find_opt shared_events e with
  | Some x -> x
  | None -> Event_key.add shared_events e e; e

(* FORMALRV_HRS_TRACE=1: a line per new unit form. *)
let trace_forms = Sys.getenv_opt "FORMALRV_HRS_TRACE" = Some "1"

(* Register an instance from its extracted events (actual wires), classified
   services and the layer's durations. [is_local] marks wires private to the
   unit. Returns the instance id. *)
let register lp ~label ~(durations:int array) ~is_local (events:Source_events.event array) =
  if Array.length durations<>Array.length events then fail ("durations do not cover "^label);
  if Array.exists (fun d -> d<0) durations then fail ("negative duration in "^label);
  let canon,pairs=Logical_schedule.canonical_events_with_wires events in
  let canon=Array.map share canon in
  let pairs=List.sort compare (List.filter (fun (_,q) -> not (is_local q)) pairs) in
  let globals=Array.of_list (List.map fst pairs) and wires=Array.of_list (List.map snd pairs) in
  let digest=Digest.string (Marshal.to_string (label,canon,globals) []) in
  let same=Option.value ~default:[] (Hashtbl.find_opt lp.digests digest) in
  let form=match List.find_opt (fun id -> let f=Hashtbl.find lp.forms id in
      f.label=label && f.events=canon && f.globals=globals && f.dur=durations) same with
    | Some id -> id
    | None ->
        let written=Hashtbl.create 16 in
        let unwritten r = not (Hashtbl.mem written r) in
        let external_read=Array.make (Array.length canon) false
        and external_write=Array.make (Array.length canon) false in
        Array.iteri (fun i (e:Source_events.event) ->
          external_read.(i)<-Array.exists unwritten e.reads;
          external_write.(i)<-Array.exists unwritten e.writes;
          Array.iter (fun r -> Hashtbl.replace written r ()) e.writes) canon;
        let id=Hashtbl.length lp.forms+1 in
        Hashtbl.add lp.forms id {label;events=canon;dur=durations;globals;external_read;external_write;
          touches_records=Array.exists (fun (e:Source_events.event) -> e.reads<>[||] || e.writes<>[||]) canon;
          service_counts=(let h=Hashtbl.create 8 in
            Array.iter (fun (e:Source_events.event) ->
              Hashtbl.replace h e.service (1+Option.value ~default:0 (Hashtbl.find_opt h e.service))) canon;
            Hashtbl.fold (fun k v acc -> (k,v)::acc) h []);
          digest=Digest.to_hex (Digest.string (Marshal.to_string (label,canon,globals,durations) []));
          alone=(-1)};
        Hashtbl.replace lp.digests digest (id::same);
        if trace_forms then Printf.eprintf "form %d (%s): %d events, %d program wires, %d shared events in all\n%!"
          id label (Array.length canon) (Array.length globals) (Event_key.length shared_events);
        id in
  let iid=Hashtbl.length lp.instances+1 in
  Hashtbl.add lp.instances iid {form;wires};
  iid

(* The instance [iid] with every program wire moved by [d]: a unit placed by a
   translation is extracted once and moved (Lean: depsOK_shift, valid_relabel). *)
let translate lp iid d =
  if d=0 then iid else
  match Hashtbl.find_opt lp.translations (iid,d) with
  | Some j -> j
  | None ->
      let i=Hashtbl.find lp.instances iid in
      if Array.exists (fun w -> w+d < 0) i.wires then fail "a translation below wire 0";
      let j=Hashtbl.length lp.instances+1 in
      Hashtbl.add lp.instances j {i with wires=Array.map (fun w -> w+d) i.wires};
      Hashtbl.add lp.translations (iid,d) j;
      j

(* Earliest starts of a form from entry ready ticks of its globals and the
   watermark, and the check of given starts. Returns starts, the finish on each
   global, the latest record-access finish and the latest finish. *)
let schedule ?(local=0) f ~entry ~watermark ~access ~(given:int array option) =
  let n=Array.length f.events in
  let wire=Hashtbl.create 64 in
  Array.iteri (fun k c -> Hashtbl.replace wire c entry.(k)) f.globals;
  let written=Hashtbl.create 64 and read=Hashtbl.create 64 in
  let clock t k = Option.value ~default:0 (Hashtbl.find_opt t k) in
  (* A wire private to the unit (a fresh ancilla) is ready at [local]. *)
  let clock_wire q = Option.value ~default:local (Hashtbl.find_opt wire q) in
  let starts=Array.make n 0 and write_finish=ref min_int and access_finish=ref min_int and latest=ref 0 in
  Array.iteri (fun i (e:Source_events.event) ->
    let r=ref 0 in
    Array.iter (fun q -> r:=imax !r (clock_wire q)) e.quantum;
    Array.iter (fun x -> r:=imax !r (clock written x)) e.reads;
    Array.iter (fun x -> r:=imax !r (imax (clock written x) (clock read x))) e.writes;
    if f.external_read.(i) then r:=imax !r watermark;
    if f.external_write.(i) then r:=imax !r access;
    let s=match given with
      | None -> !r
      | Some g -> if g.(i) < !r then fail (Printf.sprintf "%s: event %d (%s) starts at %d before its dependencies allow (%d)"
          f.label i e.gate g.(i) !r); g.(i) in
    starts.(i)<-s;
    let fin=s+f.dur.(i) in
    latest:=imax !latest fin;
    Array.iter (fun q -> Hashtbl.replace wire q fin) e.quantum;
    Array.iter (fun x -> Hashtbl.replace read x (imax fin (clock read x))) e.reads;
    Array.iter (fun x -> Hashtbl.replace written x fin; Hashtbl.remove read x) e.writes;
    if e.writes<>[||] then write_finish:=imax !write_finish fin;
    if e.reads<>[||] || e.writes<>[||] then access_finish:=imax !access_finish fin) f.events;
  starts,Array.map (fun c -> clock wire c) f.globals,(!write_finish,!access_finish),!latest

let alone lp id =
  let f=Hashtbl.find lp.forms id in
  if f.alone<0 then begin
    let _,_,_,latest=schedule f ~entry:(Array.make (Array.length f.globals) 0) ~watermark:0 ~access:0 ~given:None in
    f.alone<-latest
  end;
  f.alone

(* Content-addressed: an edited stage, input or duration misses its certificate. *)
let cert_key (f : form) rel = Digest.to_hex (Digest.string (Marshal.to_string (f.digest,rel) []))

(* Apply one instance to the state. *)
let next_report = ref 30.
let memo_cap = 250_000
let apply lp (st : state) iid =
  lp.applied<-lp.applied+1;
  if lp.applied land 63 = 0 && Sys.time () > !next_report then begin
    next_report:=Sys.time ()+.30.;
    Printf.eprintf "longest path: %.0f cpu-s, %d units applied, %d memo hits (%d of shared calls), %d unit memo entries, %d forms, %d instances, %d certificates, heap %d MB\n%!"
      (Sys.time ()) lp.applied lp.memo_hits lp.shared_hits (Form_key.length lp.memo) (Hashtbl.length lp.forms) (Hashtbl.length lp.instances)
      (Hashtbl.length lp.certificates) ((Gc.quick_stat ()).heap_words / 131072)
  end;
  let inst=match Hashtbl.find_opt lp.instances iid with Some i -> i | None -> fail "unknown instance" in
  let f=Hashtbl.find lp.forms inst.form in
  add_counts st f.service_counts;
  let a=alone lp inst.form in
  (* Lagging wires: when the entries split around a gap wider than a, the wires
     below the highest such gap start at the lowest entry above it minus a.
     Their chains then finish by that entry and bind no event on the other
     wires; a later start only delays. A window's idle zone register thus joins
     its unit's relative frontier. *)
  let entry=
    let entry=Array.map (ready st) inst.wires in
    let lo=Array.fold_left imin max_int entry and hi=Array.fold_left imax min_int entry in
    if Array.length entry < 2 || hi-lo <= a then entry else
    let sorted=Array.copy entry in
    Array.sort Int.compare sorted;
    let cut=ref (-1) in
    for i=Array.length sorted-1 downto 1 do
      if !cut < 0 && sorted.(i)-sorted.(i-1) > a then cut:=i
    done;
    if !cut < 0 then entry else
      let floor=sorted.(!cut)-a in
      Array.map (fun t -> imax t floor) entry in
  let base=Array.fold_left imin max_int entry in
  let base=if base=max_int then st.watermark else base in
  (* Once every program wire is ready at or after the unit's own alone length
     [a], its fresh ancillas start at base - a: their chains finish by base and
     bind nothing they would not bind from tick 0 (a later start only delays),
     and the schedule is the translate of the one at the relative entry. A mark
     below base - a binds no event, so the key holds it clamped there. *)
  let translatable=base >= a in
  let local=if translatable then base-a else 0 in
  let clamp m = imax (m-base) (-a-1) in
  let key_marks=if f.touches_records then [|clamp st.watermark;clamp st.access|] else [|0;0|] in
  let rel=Array.append (Array.map (fun t -> t-base) entry) key_marks in
  let finish (exit,(wf,af),latest) =
    Array.iteri (fun k w -> set_ready st w exit.(k)) inst.wires;
    if wf<>min_int then st.watermark<-imax st.watermark wf;
    if af<>min_int then st.access<-imax st.access af;
    st.makespan<-imax st.makespan latest in
  let shift_marks d (wf,af) = ((if wf=min_int then min_int else wf+d),(if af=min_int then min_int else af+d)) in
  match (if translatable then Form_key.find_opt lp.memo (inst.form,rel) else None) with
  | Some (exit,marks,latest) ->
      lp.memo_hits<-lp.memo_hits+1;
      finish (Array.map (fun t -> t+base) exit,shift_marks base marks,latest+base)
  | None ->
      let k=if translatable then cert_key f rel
        else cert_key f (Array.append entry [|st.watermark;st.access;-1|]) in
      let offset=if translatable then base else 0 in
      let given=match lp.mode with
        | `Generate -> None
        | `Check -> (match Hashtbl.find_opt lp.certificates k with
            | Some g -> lp.checked<-lp.checked+1; Some (Array.map (fun t -> t+offset) (Runtime_store.decode g))
            | None -> fail ("no certificate for a unit of "^f.label^" (stale certificate or edited stage, inputs or services)")) in
      let starts,exit,marks,latest=schedule ~local f ~entry ~watermark:st.watermark ~access:st.access ~given in
      if lp.mode=`Generate then Hashtbl.replace lp.certificates k (Runtime_store.encode (Array.map (fun t -> t-offset) starts));
      (* The memo is a cache: past [memo_cap] entries it starts again. *)
      if Form_key.length lp.memo >= memo_cap then Form_key.reset lp.memo;
      if translatable then
        Form_key.replace lp.memo (inst.form,rel)
          (Array.map (fun t -> t-base) exit,shift_marks (-base) marks,latest-base);
      finish (exit,marks,latest)

module IS = Set.Make(Int)

(* Program wires an instance or plan touches. *)
let rec plan_wires lp shared (p:Layer_walk.execution_plan) =
  match p with
  | Plan_empty -> IS.empty
  | Plan_charges cs -> List.fold_left (fun acc (tag,n) ->
      if tag=Logical_schedule.id_tag then
        let inst=Hashtbl.find lp.instances (Z.to_int n) in
        Array.fold_left (fun a w -> IS.add w a) acc inst.wires
      else acc) IS.empty cs
  | Plan_seq (a,b) | Plan_envelope (a,b) -> IS.union (plan_wires lp shared a) (plan_wires lp shared b)
  | Plan_repeat (_,b) -> plan_wires lp shared b
  | Plan_shared (id,b) -> (match Hashtbl.find_opt shared id with
      | Some s -> s
      | None -> let s=plan_wires lp shared b in Hashtbl.add shared id s; s)
  | Plan_parallel _ | Plan_parallel_repeat _ -> fail "parallel plans are composed by their dependencies, not declared"

let relative st wires =
  let entry=Array.map (ready st) wires in
  let base=Array.fold_left imin max_int entry in
  let base=if base=max_int then st.watermark else base in
  base,Array.map (fun t -> t-base) entry

(* The wires of a plan node, computed once per node (plans are immutable). *)
module Node_wires = Hashtbl.Make (struct
  type t = Layer_walk.execution_plan
  let equal = (==)
  let hash = Hashtbl.hash
end)

(* Run a plan on the state. A shared call's result is reused for every entry
   with the same relative frontier on its wires; a repeated body skips whole
   cycles once its relative frontier recurs. *)
let run lp (plan:Layer_walk.execution_plan) =
  Printf.eprintf "longest path: plan ready after %.0f cpu-s: %d forms, %d instances\n%!"
    (Sys.time ()) (Hashtbl.length lp.forms) (Hashtbl.length lp.instances);
  Hashtbl.iter (fun id _ -> lp.d_max<-imax lp.d_max (alone lp id)) lp.forms;
  let st={frontier=Array.make 4096 0;watermark=0;access=0;makespan=0;counts=Hashtbl.create 16} in
  let shared_wires=Hashtbl.create 256 in
  let node_wires=Node_wires.create 256 in
  let wires_of p = match Node_wires.find_opt node_wires p with
    | Some w -> w
    | None -> let w=Array.of_list (IS.elements (plan_wires lp shared_wires p)) in Node_wires.add node_wires p w; w in
  (* Memory: a shared plan is memoized from its second visit on, in a table of
     its own that restarts once it holds [shared_cap] entries; a loop's
     recurrence table restarts after [seen_cap] iterations without a
     recurrence. None of this changes a result. *)
  let shared_cap=32 and seen_cap=256 in
  let shared_memo=Hashtbl.create 256 and shared_visits=Hashtbl.create 4096 in
  let memo_of id = match Hashtbl.find_opt shared_memo id with
    | Some t -> t
    | None -> let t=Ints_key.create 8 in Hashtbl.add shared_memo id t; t in
  (* Before keying a loop body or shared call: a wire lagging the body's latest
     wire by more than [lag] is raised to that distance, and the watermark to
     D_max below the smallest wire. Raising ready ticks only delays (the result
     stays a valid certificate); it makes the relative frontier periodic for
     bodies whose wires advance at different rates. *)
  let lag=4*lp.d_max+1 in
  let key_of wires =
    let top=Array.fold_left (fun m w -> imax m (ready st w)) min_int wires in
    if top > min_int then
      Array.iter (fun w -> if ready st w < top-lag then set_ready st w (top-lag)) wires;
    let base,rel=relative st wires in
    if st.watermark < base-lp.d_max-1 then st.watermark<-base-lp.d_max-1;
    if st.access < base-lp.d_max-1 then st.access<-base-lp.d_max-1;
    base,Array.append rel [|st.watermark-base;st.access-base|] in
  let restore base wires (rel_exit,(rel_w,rel_a),rel_make,delta) =
    Array.iteri (fun k w -> set_ready st w (rel_exit.(k)+base)) wires;
    st.watermark<-imax st.watermark (rel_w+base);
    st.access<-imax st.access (rel_a+base);
    st.makespan<-imax st.makespan (rel_make+base);
    add_zcounts st delta in
  let rec go (p:Layer_walk.execution_plan) =
    match p with
    | Plan_empty -> ()
    | Plan_charges cs ->
        List.iter (fun (tag,n) -> if tag=Logical_schedule.id_tag then apply lp st (Z.to_int n)) cs
    | Plan_seq (a,b) -> go a; go b
    (* Both alternatives are reserved: removing events never lengthens a path. *)
    | Plan_envelope (a,b) -> go a; go b
    | Plan_shared (id,b) when not (Hashtbl.mem shared_visits id) ->
        Hashtbl.add shared_visits id (); go b
    | Plan_shared (id,b) ->
        let wires=wires_of p in
        let base,key=key_of wires in
        if base < lp.d_max then go b else
        let memo=memo_of id in
        (match Ints_key.find_opt memo key with
        | Some r -> lp.memo_hits<-lp.memo_hits+1; lp.shared_hits<-lp.shared_hits+1; restore base wires r
        | None ->
            let before_make=st.makespan and before_counts=snapshot st in
            st.makespan<-0;
            go b;
            let exit=Array.map (fun w -> ready st w - base) wires in
            let r=(exit,(st.watermark-base,st.access-base),st.makespan-base,counts_since st before_counts) in
            st.makespan<-imax st.makespan before_make;
            if Ints_key.length memo >= shared_cap then Ints_key.reset memo;
            Ints_key.add memo key r)
    | Plan_repeat (n,b) ->
        let wires=wires_of b in
        let seen=Ints_key.create 16 in
        (* Finishes inside the loop are tracked apart, so a skipped cycle
           shifts only them. *)
        let outer=st.makespan in
        st.makespan<-0;
        let i=ref Z.zero in
        while Z.lt !i n do
          let base,key=key_of wires in
          (match (if base >= lp.d_max then Ints_key.find_opt seen key else None) with
          | Some (j,old_base,old_counts) ->
              let period=Z.sub !i j in
              let cycles=Z.div (Z.sub n !i) period in
              if Z.sign cycles > 0 then begin
                let shift=Z.mul cycles (Z.of_int (base-old_base)) in
                if not (Z.fits_int shift) then fail "time beyond machine integers";
                let shift=Z.to_int shift in
                Array.iter (fun w -> set_ready st w (ready st w + shift)) wires;
                st.watermark<-st.watermark+shift;
                st.access<-st.access+shift;
                st.makespan<-st.makespan+shift;
                add_zcounts st ~times:cycles (counts_since st old_counts);
                i:=Z.add !i (Z.mul cycles period);
                Ints_key.reset seen
              end;
              if Z.lt !i n then (go b; i:=Z.succ !i)
          | None ->
              if Ints_key.length seen >= seen_cap then Ints_key.reset seen;
              if base >= lp.d_max then Ints_key.replace seen key (!i,base,snapshot st);
              go b; i:=Z.succ !i)
        done;
        st.makespan<-imax outer st.makespan
    | Plan_parallel _ | Plan_parallel_repeat _ -> fail "parallel plans are composed by their dependencies, not declared" in
  go plan;
  let final=Array.fold_left imax st.makespan st.frontier in
  imax final st.access,snapshot st

let save lp path = Runtime_store.save lp.certificates path

(* The units a plan refers to, for a plan cache: forms, instances and their
   translations. *)
type snapshot = { s_forms : (int, form) Hashtbl.t; s_instances : (int, instance) Hashtbl.t;
  s_digests : (string, int list) Hashtbl.t; s_translations : (int * int, int) Hashtbl.t }
let snapshot lp = { s_forms=lp.forms; s_instances=lp.instances; s_digests=lp.digests; s_translations=lp.translations }
let restore lp s =
  if Hashtbl.length lp.forms>0 || Hashtbl.length lp.instances>0 then fail "restore into a used walker";
  Hashtbl.iter (Hashtbl.replace lp.forms) s.s_forms;
  Hashtbl.iter (Hashtbl.replace lp.instances) s.s_instances;
  Hashtbl.iter (Hashtbl.replace lp.digests) s.s_digests;
  Hashtbl.iter (Hashtbl.replace lp.translations) s.s_translations

(* A checker over the same forms and instances (the same plan), with its own
   memo and no certificates until they are loaded. *)
let checker_of lp = { lp with mode=`Check; memo=Form_key.create 4096; certificates=Hashtbl.create 4096;
  translations=Hashtbl.copy lp.translations; applied=0; memo_hits=0; shared_hits=0; checked=0 }

let load lp path =
  Hashtbl.iter (fun k v -> Hashtbl.replace lp.certificates k v) (Runtime_store.load path)
