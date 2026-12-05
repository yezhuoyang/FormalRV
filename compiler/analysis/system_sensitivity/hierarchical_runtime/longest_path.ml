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

let fail s = invalid_arg ("longest path: "^s)
(* The charge whose count is the instance of a guard's records. *)
let guard_tag = Unit_keys.guard_tag
(* The frame of the cells that move with the trips of relocated loop [id]. *)
let loop_scope id = Printf.sprintf "loop:%d" id
(* Two records of a placed instance are one program record. *)
exception Named_alike of string
let imax (a : int) b = if a >= b then a else b
let imin (a : int) b = if a <= b then a else b

(* The floor of the lagging-wire rule over reference points [refs] (whose
   least and greatest values are [lo] and [hi]), for a unit of alone length
   [a]: with [refs] sorted, the lowest value above the highest gap wider than
   [a], less [a]; [None] when no gap is wider than [a]. Linear, with no sort:
   below [hi] the values fall in buckets of width [a]; consecutive values in
   one bucket are less than [a] apart, and an empty bucket between two values
   puts them more than [a] apart, so the values above the highest gap are a run
   of non-empty buckets from bucket 0, each within [a] of the next. Such a run
   holds at most [n] buckets, so buckets past [n] are not kept. The buckets
   are scratch arrays reused across calls (one set per domain: a check can
   run beside its generation), told apart by a stamp. The values are given by
   an iterator ([iter see] calls [see] on each of the [n] values), so that no
   array of them is built. *)
type gap_scratch = { mutable bmin : int array; mutable bmax : int array; mutable stamp : int array; mutable s : int }
let gap_scratch = Domain.DLS.new_key (fun () -> { bmin=[||]; bmax=[||]; stamp=[||]; s=0 })
let gap_floor_of ~n ~lo ~hi a (iter : (int -> unit) -> unit) =
  if n < 2 || hi-lo <= a then None
  else if a <= 0 then Some hi
  else begin
    let nb=imin (n+1) ((hi-lo)/a+1) in
    let g=Domain.DLS.get gap_scratch in
    if Array.length g.stamp < nb then begin
      let c=imax nb (2*Array.length g.stamp) in
      g.bmin<-Array.make c 0; g.bmax<-Array.make c 0; g.stamp<-Array.make c 0
    end;
    let bmin=g.bmin and bmax=g.bmax and stamp=g.stamp in
    g.s<-g.s+1;
    let s=g.s in
    iter (fun t ->
      let b=(hi-t)/a in
      if b < nb then
        if stamp.(b) <> s then begin stamp.(b)<-s; bmin.(b)<-t; bmax.(b)<-t end
        else begin
          if t < bmin.(b) then bmin.(b)<-t;
          if t > bmax.(b) then bmax.(b)<-t
        end);
    let k=ref 0 in
    while !k+1 < nb && stamp.(!k+1) = s && bmin.(!k)-bmax.(!k+1) <= a do incr k done;
    let m=bmin.(!k) in
    if m = lo then None else Some (m-a)
  end

(* [gap_floor_of] over the first [n] values of an array (all by default). *)
let gap_floor ?n (refs : int array) ~lo ~hi a =
  let n=match n with Some n -> n | None -> Array.length refs in
  gap_floor_of ~n ~lo ~hi a (fun see -> for i=0 to n-1 do see refs.(i) done)

(* The same floor by sorting, the rule's definition (kept for the regression cases). *)
let gap_floor_sorted (refs : int array) a =
  let lo=Array.fold_left imin max_int refs and hi=Array.fold_left imax min_int refs in
  if Array.length refs < 2 || hi-lo <= a then None else
  let sorted=Array.copy refs in
  Array.sort Int.compare sorted;
  let cut=ref (-1) in
  for i=Array.length sorted-1 downto 1 do
    if !cut < 0 && sorted.(i)-sorted.(i-1) > a then cut:=i
  done;
  if !cut < 0 then None else Some (sorted.(!cut)-a)

(* Events are hashed over every element (the polymorphic hash reads only the
   first few, and a table write's events often agree there). *)
let hash_ints h a = Array.fold_left (fun h v -> (h * 1000003) lxor v) h a land max_int
(* Compared as machine integers (polymorphic comparison would dominate). *)
let ints_equal (x : int array) (y : int array) =
  let n=Array.length x in
  n=Array.length y && (let rec go i = i<0 || (Int.equal x.(i) y.(i) && go (i-1)) in go (n-1))
(* The unit memo: entries of a key's hash, each a form, its key and its
   result. A lookup compares a candidate's key with the unit's key computed in
   place ([apply]), so a hit builds no key array. *)
module Int_tbl = Hashtbl.Make (struct type t = int let equal = Int.equal let hash x = x land max_int end)
module Unit_memo = struct
  type 'v entry = { form : int; key : int array; value : 'v }
  type 'v t = { tbl : 'v entry list Int_tbl.t; mutable size : int }
  let create n = { tbl = Int_tbl.create n; size = 0 }
  let length m = m.size
  let reset m = Int_tbl.reset m.tbl; m.size <- 0
  let find m h form equal = match Int_tbl.find_opt m.tbl h with
    | None -> None
    | Some l -> (match List.find_opt (fun e -> e.form = form && equal e.key) l with
        | Some e -> Some e.value | None -> None)
  let add m h form key value =
    Int_tbl.replace m.tbl h ({ form; key; value } :: Option.value ~default:[] (Int_tbl.find_opt m.tbl h));
    m.size <- m.size + 1
end

(* What a record is in the program, as the layer names it. *)
type record_id =
  | Local                      (* accessed by no other unit *)
  | Program of int             (* one record of the program *)
  | Wire_frame of int          (* the Pauli frame record of a program wire *)
  | Frame of string * int      (* a record of a walked gadget's call frame *)
  | Run of string * int * int * int         (* records [lo, hi) of register r of such a frame, as one *)
  | Band_read of string * int * int * int   (* gadget, register, lo, hi *)
  | Band_write of string * int * int * int
  (* every program record at once (`walk wide-parities`): its write mark is the
     latest write of any program record, and every program record's write
     waits for its accesses *)
  | Program_all

type record_key =
  | K_program of int | K_wire of int | K_frame of int * int | K_run of int * int * int * int
  | K_band_read of int * int * int * int | K_band_write of int * int * int * int
  | K_program_all

(* Record kinds: marks per identity, band read, band write, run, and a record
   that orders nothing (one no unit writes; a band no band of the other
   direction overlaps). *)
let k_marks = 0 and k_band_read = 1 and k_band_write = 2 and k_run = 3 and k_dropped = 4

(* A unit form: canonical events with their durations; [global.(k)] is the
   canonical wire of its k-th program wire; records are 0 .. nrecords-1, of
   which [named] (ascending) are named one by one and each of [runs] is named
   as one; the others are local to the unit. *)
type form = {
  label : string;
  events : Source_events.event array;
  dur : int array;
  globals : int array;
  nrecords : int;
  named : int array;
  runs : int array array;
  service_counts : (int * int) list;
  digest : string;
  mutable alone : int;
}

(* An instance: its form, the program wire of each of the form's globals, and
   the identity of each named record and of each run of its form. *)
type instance = { form : int; wires : int array; records : int array; runs : int array }

module IM = Map.Make(Int)

(* Marks over ranges of a frame's register: pieces lo -> (hi, write, access),
   disjoint; [repoch] is the call they belong to. *)
type range_map = { mutable repoch : int; mutable pieces : (int * int * int) IM.t }

type state = {
  mutable frontier : int array;  (* ready tick of each program wire, 0 beyond *)
  mutable wmark : int array;     (* per record identity: latest write finish *)
  mutable amark : int array;     (* per record identity: latest access finish *)
  mutable epoch_of : int array;  (* the call of its frame the marks belong to *)
  mutable epochs : int array;    (* per walked gadget: the current call *)
  ranges : (int * int * int, range_map) Hashtbl.t;  (* (band or run, gadget, register) *)
  mutable makespan : int;
  counts : (int, Z.t) Hashtbl.t;
}

let add_counts st ?(times=Z.one) cs =
  List.iter (fun (k,n) -> Hashtbl.replace st.counts k
    (Z.add (Z.mul times (Z.of_int n)) (Option.value ~default:Z.zero (Hashtbl.find_opt st.counts k)))) cs

let snapshot st = Hashtbl.fold (fun k v acc -> (k,v)::acc) st.counts []

(* The count under this key is the summed lifetime, in ticks, of the wires
   private to their unit (fresh ancillas): from the first start of an event on
   the wire to the last finish, in the certified schedule. It is carried like
   the service counts, so shared calls and skipped cycles add it too. *)
let local_wire_key = -1

(* Service counts, and the local-wire lifetime apart. *)
let split_local counts =
  List.remove_assoc local_wire_key counts,
  Option.value ~default:Z.zero (List.assoc_opt local_wire_key counts)

(* counts now minus counts at a snapshot *)
let counts_since st before =
  Hashtbl.fold (fun k v acc ->
    let d=Z.sub v (Option.value ~default:Z.zero (List.assoc_opt k before)) in
    if Z.sign d=0 then acc else (k,d)::acc) st.counts []

let add_zcounts st ?(times=Z.one) cs =
  List.iter (fun (k,n) -> Hashtbl.replace st.counts k
    (Z.add (Z.mul times n) (Option.value ~default:Z.zero (Hashtbl.find_opt st.counts k)))) cs

let grow a n fill =
  if n <= Array.length a then a else begin
    let b=Array.make (imax n (2*Array.length a)) fill in
    Array.blit a 0 b 0 (Array.length a); b
  end

let ready st w = if w < Array.length st.frontier then st.frontier.(w) else 0

let set_ready st w t =
  if w < 0 then fail "a negative wire";
  if w >= Array.length st.frontier then begin
    if w > 200_000_000 then fail "a wire beyond the frontier's range";
    st.frontier<-grow st.frontier (w+1) 0
  end;
  st.frontier.(w)<-t

(* A check beside its generation takes each unit's certificate from the
   generator's table as the generator stores it: [table] is that table, read
   and written under [lock]; [made] is signalled at each new certificate and
   when the generation is [over]. *)
type feed = { lock : Mutex.t; made : Condition.t; table : (string, string) Hashtbl.t; mutable over : bool }

type t = {
  forms : (int, form) Hashtbl.t;
  instances : (int, instance) Hashtbl.t;
  digests : (string, int list) Hashtbl.t;
  mutable d_max : int;
  translations : (int * int, int) Hashtbl.t;
  (* relative exits, write and access finishes of the named records and of the
     runs, latest finish, local-wire lifetime *)
  memo : (int array * int array * int array * int array * int array * int * int) Unit_memo.t;
  certificates : (string, string) Hashtbl.t;  (* Runtime_store.encode of the starts *)
  (* Record identities -> dense ids. *)
  record_index : (record_key, int) Hashtbl.t;
  mutable record_key : record_key array;
  mutable record_scope : int array;  (* the gadget whose frame holds it, or -1 *)
  mutable record_kind : int array;
  scopes : (string, int) Hashtbl.t;
  loops : (int, unit) Hashtbl.t;   (* the scopes that are frames of relocated loops *)
  mutable mode : [ `Generate | `Check ];
  mutable applied : int;
  mutable memo_hits : int;
  mutable shared_hits : int;
  mutable checked : int;
  (* `walk marks` (opt-in per runtime spec): a unit's record marks join its
     wires as the reference of the lagging-wire rule, so that a stage whose
     record chains run ahead of its wires (a frame-limited one) recurs. Off,
     the walk is the one before the option. *)
  mutable marks_key : bool;
  (* A unit under a guard that writes a record the guard reads is refused
     before the walk, by the records it names ([guard_writes]): the walk reads
     the guard once, at its latest write, and the write marks it compares
     after a unit miss a write at that same mark (a zero-duration parity
     raised onto it). On in every walk; a regression turns it off to show
     the hole it closes. *)
  mutable guard_writes : bool;
  (* the identity of Program_all once a unit names it, else -1 *)
  mutable program_all : int;
  (* A generator asked to be checked beside it ([run]); the feed a generator
     publishes to and its checker reads from; the checker's walk once both are
     done. *)
  mutable beside : bool;
  mutable feed : feed option;
  mutable beside_check : (t * (int * (int * Z.t) list, exn) result) option;
}

let create mode = { forms=Hashtbl.create 64; instances=Hashtbl.create 1024; digests=Hashtbl.create 64;
  d_max=0; translations=Hashtbl.create 1024; memo=Unit_memo.create 4096; certificates=Hashtbl.create 4096;
  record_index=Hashtbl.create 4096; record_key=[||]; record_scope=[||]; record_kind=[||]; scopes=Hashtbl.create 16;
  loops=Hashtbl.create 16; mode;
  applied=0; memo_hits=0; shared_hits=0; checked=0; marks_key=false; guard_writes=true; program_all= -1;
  beside=false; feed=None; beside_check=None }

let intern_key lp key scope kind =
  match Hashtbl.find_opt lp.record_index key with
  | Some i -> i
  | None ->
      let i=Hashtbl.length lp.record_index in
      Hashtbl.add lp.record_index key i;
      lp.record_key<-grow lp.record_key (i+1) (K_program 0);
      lp.record_scope<-grow lp.record_scope (i+1) (-1);
      lp.record_kind<-grow lp.record_kind (i+1) 0;
      lp.record_key.(i)<-key; lp.record_scope.(i)<-scope; lp.record_kind.(i)<-kind;
      i

let intern lp r =
  let scope gadget = match Hashtbl.find_opt lp.scopes gadget with
    | Some s -> s
    | None ->
        let s=Hashtbl.length lp.scopes in
        Hashtbl.add lp.scopes gadget s;
        if String.starts_with ~prefix:"loop:" gadget then Hashtbl.replace lp.loops s ();
        s in
  let range f gadget reg lo hi kind =
    if hi <= lo then fail "an empty range of records";
    let s=scope gadget in intern_key lp (f (s,reg,lo,hi)) s kind in
  match r with
  | Local -> -1
  | Program k -> intern_key lp (K_program k) (-1) k_marks
  | Wire_frame w -> intern_key lp (K_wire w) (-1) k_marks
  | Frame (gadget,k) -> let s=scope gadget in intern_key lp (K_frame (s,k)) s k_marks
  | Run (gadget,reg,lo,hi) -> range (fun (s,r,l,h) -> K_run (s,r,l,h)) gadget reg lo hi k_run
  | Band_read (gadget,reg,lo,hi) -> range (fun (s,r,l,h) -> K_band_read (s,r,l,h)) gadget reg lo hi k_band_read
  | Band_write (gadget,reg,lo,hi) -> range (fun (s,r,l,h) -> K_band_write (s,r,l,h)) gadget reg lo hi k_band_write
  | Program_all -> let i=intern_key lp K_program_all (-1) k_marks in lp.program_all<-i; i

(* The marks of a record: those of its frame's current call, 0 for an earlier call. *)
let epoch st s = if s < Array.length st.epochs then st.epochs.(s) else 0
let live lp st id =
  id < Array.length st.wmark && (let s=lp.record_scope.(id) in s < 0 || st.epoch_of.(id)=epoch st s)
let wmark_of lp st id = if live lp st id then st.wmark.(id) else 0
let own_amark lp st id = if live lp st id then st.amark.(id) else 0
(* A program cell: a record of the program, or a cell of a relocated loop's
   frame (Layer_runtime.cell_record), which stands for the program cell of its
   trip. Program_all reads every program cell, so its marks join those of both:
   a relocated loop then needs no walking trip by trip to be exact under a wide
   parity (`walk wide-parities`). *)
let program_cell lp id = match lp.record_key.(id) with
  | K_program _ -> true
  | K_frame (s,_) -> Hashtbl.mem lp.loops s
  | _ -> false

(* A program cell's write also waits for every access of Program_all. *)
let amark_of lp st id =
  let a=own_amark lp st id in
  if lp.program_all < 0 then a else
  if program_cell lp id then imax a (own_amark lp st lp.program_all) else a

(* Raise a record's marks to at least [w] (write) and [a] (access). *)
let raise_marks lp st id w a =
  if id >= Array.length st.wmark then begin
    st.wmark<-grow st.wmark (id+1) 0; st.amark<-grow st.amark (id+1) 0; st.epoch_of<-grow st.epoch_of (id+1) 0
  end;
  let s=lp.record_scope.(id) in
  if s >= 0 && st.epoch_of.(id)<>epoch st s then begin
    st.wmark.(id)<-0; st.amark.(id)<-0; st.epoch_of.(id)<-epoch st s
  end;
  if w > st.wmark.(id) then st.wmark.(id)<-w;
  if a > st.amark.(id) then st.amark.(id)<-a

(* A call of a walked gadget starts its frame afresh. *)
let enter_scope st s =
  st.epochs<-grow st.epochs (s+1) 0;
  st.epochs.(s)<-st.epochs.(s)+1

(* Ranges: the bands and runs of a frame's register. *)
let range_of lp id = match lp.record_key.(id) with
  | K_band_read (s,reg,lo,hi) | K_band_write (s,reg,lo,hi) -> (0,s,reg),lo,hi
  | K_run (s,reg,lo,hi) -> (1,s,reg),lo,hi
  | _ -> fail "not a range"

let range_map st ((_,s,_) as key) =
  let e=epoch st s in
  match Hashtbl.find_opt st.ranges key with
  | Some m -> if m.repoch<>e then (m.repoch<-e; m.pieces<-IM.empty); m
  | None -> let m={repoch=e;pieces=IM.empty} in Hashtbl.add st.ranges key m; m

let overlapping m lo hi =
  let first=match IM.find_last_opt (fun k -> k <= lo) m.pieces with Some (k,_) -> k | None -> lo in
  List.of_seq (Seq.filter (fun (_,(h,_,_)) -> h > lo)
    (Seq.take_while (fun (k,_) -> k < hi) (IM.to_seq_from first m.pieces)))

(* The latest write and access finishes over [lo, hi), 0 where none was. *)
let range_max m lo hi =
  List.fold_left (fun (w,a) (_,(_,v,x)) -> imax w v,imax a x) (0,0) (overlapping m lo hi)

(* Rewrite [lo, hi): [g (Some marks)] for a marked piece, [g None] for an
   unmarked gap (None leaves it unmarked). *)
let range_remap m lo hi (g : (int * int) option -> (int * int) option) =
  let old=overlapping m lo hi in
  let p=List.fold_left (fun p (k,_) -> IM.remove k p) m.pieces old in
  let p=List.fold_left (fun p (k,(h,v,x)) ->
    let p=if k < lo then IM.add k (lo,v,x) p else p in
    if h > hi then IM.add hi (h,v,x) p else p) p old in
  let put p a b v = match v with Some (v,x) when a < b -> IM.add a (b,v,x) p | _ -> p in
  let p,cursor=List.fold_left (fun (p,cursor) (k,(h,v,x)) ->
    let a=imax k lo and b=imin h hi in
    let p=put p cursor a (g None) in
    put p a b (g (Some (v,x))),b) (p,lo) old in
  m.pieces<-put p cursor hi (g None)

let range_raise lp st id w a =
  let key,lo,hi=range_of lp id in
  range_remap (range_map st key) lo hi (fun v ->
    let v,x=Option.value ~default:(0,0) v in Some (imax v w,imax x a))

(* A record's marks as a unit entering now sees them: a band read sees the
   latest write of its bits, a band write nothing. *)
let marks_of lp st id =
  match lp.record_kind.(id) with
  | 0 -> wmark_of lp st id,amark_of lp st id
  | 1 -> let key,lo,hi=range_of lp id in let w,_=range_max (range_map st key) lo hi in w,w
  | 3 -> let key,lo,hi=range_of lp id in range_max (range_map st key) lo hi
  | _ -> 0,0

(* A unit's finishes on a record: a band write marks its bits, a run all of its
   records, a record its own marks; a band read leaves nothing. *)
let record_finish lp st id w a =
  match lp.record_kind.(id) with
  | 0 ->
      raise_marks lp st id w a;
      (* a program cell's write is a write of Program_all *)
      if lp.program_all >= 0 && w<>min_int && program_cell lp id then raise_marks lp st lp.program_all w 0
  | 2 -> if w<>min_int then range_raise lp st id w w
  | 3 -> range_raise lp st id w a
  | _ -> ()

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

(* The events of a unit with wires renamed in order of first use (data and
   ancilla wires keep their parity) and records renamed likewise. The
   scheduler and the checker compare wires and records only for equality and
   classify a wire by its parity, so two units with equal forms have equal
   schedules from every entry state. *)
(* Also returns the wires and the records of the unit: (canonical, original)
   pairs; canonical records are 0, 1, ... in order of first use. *)
let canonical_events_with_names (events:Source_events.event array) =
  let wires=Hashtbl.create 256 and records=Hashtbl.create 256 and next=[|0;1|] in
  let wire q = match Hashtbl.find_opt wires q with Some c -> c | None ->
    let k=q land 1 in let c=next.(k) in next.(k)<-c+2; Hashtbl.add wires q c; c in
  let record r = match Hashtbl.find_opt records r with Some c -> c | None ->
    let c=Hashtbl.length records in Hashtbl.add records r c; c in
  let canon=Array.map (fun (e:Source_events.event) ->
    let quantum=Array.map wire e.quantum in
    let reads=Array.map record e.reads in
    let writes=Array.map record e.writes in
    {e with quantum;reads;writes}) events in
  canon,Hashtbl.fold (fun q c acc -> (c,q)::acc) wires [],Hashtbl.fold (fun r c acc -> (c,r)::acc) records []

(* Register an instance from its extracted events (actual wires and records),
   classified services and the layer's durations. [is_local] marks wires
   private to the unit; [record_id] names each record (by default every record
   is a program record). Which records are named, and how they group into
   runs, is part of the form. Returns the instance id. *)
(* [positions] receives, for each record of the events that is named one by
   one, its place among the instance's records ([with_records]). *)
let register ?(record_id=fun r -> Program r) ?positions lp ~label ~(durations:int array) ~is_local (events:Source_events.event array) =
  if Array.length durations<>Array.length events then fail ("durations do not cover "^label);
  if Array.exists (fun d -> d<0) durations then fail ("negative duration in "^label);
  let canon,pairs,record_pairs=canonical_events_with_names events in
  let canon=Array.map share canon in
  let pairs=List.sort compare (List.filter (fun (_,q) -> not (is_local q)) pairs) in
  let globals=Array.of_list (List.map fst pairs) and wires=Array.of_list (List.map snd pairs) in
  let nrecords=List.length record_pairs in
  let one=ref [] and groups=Hashtbl.create 8 in
  List.iter (fun (c,r) -> match record_id r with
    | Local -> ()
    | Run _ as x ->
        let id=intern lp x in
        Hashtbl.replace groups id (c::Option.value ~default:[] (Hashtbl.find_opt groups id))
    | x -> one:=(c,intern lp x) :: !one) record_pairs;
  let one=List.sort compare !one in
  let named=Array.of_list (List.map fst one) and records=Array.of_list (List.map snd one) in
  (match positions with
   | None -> ()
   | Some t ->
       let place=Hashtbl.create (Array.length named) in
       Array.iteri (fun i c -> Hashtbl.replace place c i) named;
       List.iter (fun (c,r) -> match Hashtbl.find_opt place c with
         | Some i -> Hashtbl.replace t r i | None -> ()) record_pairs);
  let groups=List.sort compare (Hashtbl.fold (fun id cs acc ->
    let cs=List.sort Int.compare cs in (List.hd cs,id,Array.of_list cs)::acc) groups []) in
  let runs=Array.of_list (List.map (fun (_,_,cs) -> cs) groups)
  and run_ids=Array.of_list (List.map (fun (_,id,_) -> id) groups) in
  (* Two records of one unit never share an identity: their order inside the
     unit would go unseen. (A band may be named by several: its writes wait
     for nothing, and its reads for the earlier units only.) *)
  let single=Array.of_list (List.filter (fun i -> lp.record_kind.(i)=k_marks) (Array.to_list records)) in
  Array.sort Int.compare single;
  for i=1 to Array.length single-1 do
    if single.(i)=single.(i-1) then fail ("two records of a unit of "^label^" are named alike")
  done;
  let digest=Digest.string (Marshal.to_string (label,canon,globals,named,runs) []) in
  let same=Option.value ~default:[] (Hashtbl.find_opt lp.digests digest) in
  let form=match List.find_opt (fun id -> let f=Hashtbl.find lp.forms id in
      f.label=label && f.events=canon && f.globals=globals && f.dur=durations && f.named=named && f.runs=runs) same with
    | Some id -> id
    | None ->
        let id=Hashtbl.length lp.forms+1 in
        Hashtbl.add lp.forms id {label;events=canon;dur=durations;globals;nrecords;named;runs;
          service_counts=(let h=Hashtbl.create 8 in
            Array.iter (fun (e:Source_events.event) ->
              Hashtbl.replace h e.service (1+Option.value ~default:0 (Hashtbl.find_opt h e.service))) canon;
            Hashtbl.fold (fun k v acc -> (k,v)::acc) h []);
          digest=Digest.to_hex (Digest.string (Marshal.to_string (label,canon,globals,durations,named,runs) []));
          alone=(-1)};
        Hashtbl.replace lp.digests digest (id::same);
        if trace_forms then Printf.eprintf "form %d (%s): %d events, %d program wires, %d records (%d named, %d runs), %d shared events in all\n%!"
          id label (Array.length canon) (Array.length globals) nrecords (Array.length named) (Array.length runs)
          (Event_key.length shared_events);
        id in
  let iid=Hashtbl.length lp.instances+1 in
  Hashtbl.add lp.instances iid {form;wires;records;runs=run_ids};
  iid

(* The instance [iid] with every program wire moved by [d], and the frame
   records of its wires with them: a unit placed by a translation is extracted
   once and moved (Lean: depsOK_shift, valid_relabel). *)
let translate lp iid d =
  if d=0 then iid else
  match Hashtbl.find_opt lp.translations (iid,d) with
  | Some j -> j
  | None ->
      let i=Hashtbl.find lp.instances iid in
      if Array.exists (fun w -> w+d < 0) i.wires then fail "a translation below wire 0";
      let records=Array.map (fun id -> match lp.record_key.(id) with
        | K_wire w -> if w+d < 0 then fail "a translation below wire 0"; intern lp (Wire_frame (w+d))
        | _ -> id) i.records in
      let j=Hashtbl.length lp.instances+1 in
      Hashtbl.add lp.instances j {i with wires=Array.map (fun w -> w+d) i.wires;records};
      Hashtbl.add lp.translations (iid,d) j;
      j

(* The instance [iid] with every program wire renamed by the injective [f], and
   the frame records of its wires with them: a QEC run extracted once is placed
   on the blocks of another (Lean: valid_relabel). *)
let relabel lp iid f =
  let i=Hashtbl.find lp.instances iid in
  let wires=Array.map f i.wires in
  let sorted=Array.copy wires in
  Array.sort Int.compare sorted;
  for k=1 to Array.length sorted-1 do
    if sorted.(k)=sorted.(k-1) then fail "a relabelling that merges two wires"
  done;
  let records=Array.map (fun id -> match lp.record_key.(id) with
    | K_wire w -> intern lp (Wire_frame (f w))
    | _ -> id) i.records in
  let j=Hashtbl.length lp.instances+1 in
  Hashtbl.add lp.instances j {i with wires;records};
  j

(* The instance [iid] with the records at the given places named anew: a unit
   extracted once is placed on the source cells of another call. Two records
   of the instance must not become one: their order inside the unit is not in
   its events. *)
let with_records lp iid (changes : (int * record_id) list) =
  let i=Hashtbl.find lp.instances iid in
  let records=Array.copy i.records in
  List.iter (fun (place,x) -> records.(place)<-intern lp x) changes;
  let single=Array.of_list (List.filter (fun r -> lp.record_kind.(r)=k_marks) (Array.to_list records)) in
  Array.sort Int.compare single;
  for k=1 to Array.length single-1 do
    if single.(k)=single.(k-1) then raise (Named_alike (Hashtbl.find lp.forms i.form).label)
  done;
  let j=Hashtbl.length lp.instances+1 in
  Hashtbl.add lp.instances j {i with records};
  j

(* Earliest starts of a form from entry ready ticks of its globals, the ready
   tick [local] of its other wires and every event, and the entry marks of each
   record ([seed_w] write, [seed_a] access), and the check of given starts.
   Returns starts, the finish on each global, each record's latest write and
   access finish in the unit (min_int when none), and the latest finish. *)
let schedule ?(local=0) f ~entry ~(seed_w:int array) ~(seed_a:int array) ~(given:int array option) =
  let n=Array.length f.events in
  let wire=Hashtbl.create 64 in
  Array.iteri (fun k c -> Hashtbl.replace wire c entry.(k)) f.globals;
  (* The first start on each wire private to the unit. *)
  let first=Hashtbl.create 16 in
  let written=Array.copy seed_w and read=Array.copy seed_a in
  let wfin=Array.make f.nrecords min_int and afin=Array.make f.nrecords min_int in
  (* A wire private to the unit (a fresh ancilla) is ready at [local]. *)
  let clock_wire q = Option.value ~default:local (Hashtbl.find_opt wire q) in
  let starts=Array.make n 0 and latest=ref 0 in
  Array.iteri (fun i (e:Source_events.event) ->
    let r=ref local in
    Array.iter (fun q -> r:=imax !r (clock_wire q)) e.quantum;
    Array.iter (fun x -> r:=imax !r written.(x)) e.reads;
    Array.iter (fun x -> r:=imax !r (imax written.(x) read.(x))) e.writes;
    let s=match given with
      | None -> !r
      | Some g -> if g.(i) < !r then fail (Printf.sprintf "%s: event %d (%s) starts at %d before its dependencies allow (%d)"
          f.label i e.gate g.(i) !r); g.(i) in
    starts.(i)<-s;
    Array.iter (fun q -> if not (Hashtbl.mem first q) && not (Hashtbl.mem wire q) then Hashtbl.add first q s) e.quantum;
    let fin=s+f.dur.(i) in
    latest:=imax !latest fin;
    Array.iter (fun q -> Hashtbl.replace wire q fin) e.quantum;
    Array.iter (fun x -> read.(x)<-imax read.(x) fin; afin.(x)<-imax afin.(x) fin) e.reads;
    Array.iter (fun x -> written.(x)<-fin; read.(x)<-fin;
      wfin.(x)<-imax wfin.(x) fin; afin.(x)<-imax afin.(x) fin) e.writes) f.events;
  let life=Hashtbl.fold (fun q s acc -> acc+(Hashtbl.find wire q-s)) first 0 in
  starts,Array.map clock_wire f.globals,wfin,afin,!latest,life

let alone lp id =
  let f=Hashtbl.find lp.forms id in
  if f.alone<0 then begin
    let z=Array.make f.nrecords 0 in
    let _,_,_,_,latest,_=schedule f ~entry:(Array.make (Array.length f.globals) 0) ~seed_w:z ~seed_a:z ~given:None in
    f.alone<-latest
  end;
  f.alone

(* Content-addressed: an edited stage, input or duration misses its certificate. *)
let cert_key (f : form) rel = Digest.to_hex (Digest.string (Marshal.to_string (f.digest,rel) []))

let shift_finishes d a = Array.map (fun t -> if t=min_int then min_int else t+d) a

(* Scratch buffers of [apply] and of the walk's keys, grown as needed (a
   caller uses a prefix of buffer [k]); one set per domain, since a check can
   run beside its generation. *)
let buffers = Domain.DLS.new_key (fun () -> Array.make 7 [||])
let buffer k n =
  let b=Domain.DLS.get buffers in
  if Array.length b.(k) < n then b.(k)<-Array.make (imax n (2*Array.length b.(k))) 0;
  b.(k)
(* A fresh array of [n] ints written by [fill] into buffer 6 and copied out:
   on OCaml 5 every OCaml array store carries a barrier, which on a fresh
   array of thousands of entries (as wide as a lookup's frontier) stalls on
   each store; the copy is one runtime call. *)
let fresh n (fill : int array -> unit) =
  let b=buffer 6 n in
  fill b;
  Array.sub b 0 n

(* Apply one instance to the state. *)
let next_report = Domain.DLS.new_key (fun () -> ref 30.)
let memo_cap = 250_000
(* A progress line every 30 cpu-seconds, from unit applications and from reused
   shared calls alike (a walk that only reuses prints too). *)
let progress lp =
  if Sys.time () > !(Domain.DLS.get next_report) then begin
    Domain.DLS.get next_report:=Sys.time ()+.30.;
    Printf.eprintf "%s: %.0f cpu-s, %d units applied, %d memo hits (%d of shared calls), %d unit memo entries, %d forms, %d instances, %d records, %d certificates, heap %d MB\n%!"
      (if Option.is_some lp.feed && lp.mode=`Check then "check beside" else "longest path") (Sys.time ()) lp.applied lp.memo_hits lp.shared_hits (Unit_memo.length lp.memo) (Hashtbl.length lp.forms) (Hashtbl.length lp.instances)
      (Hashtbl.length lp.record_index) (Hashtbl.length lp.certificates) ((Gc.quick_stat ()).heap_words / 131072)
  end

(* [floor]: the latest write of the records of the guards the unit is under
   (min_int under none): no event of the unit starts before it. *)
let apply ?(floor=min_int) lp (st : state) iid =
  lp.applied<-lp.applied+1;
  if lp.applied land 63 = 0 then progress lp;
  let inst=match Hashtbl.find_opt lp.instances iid with Some i -> i | None -> fail "unknown instance" in
  let f=Hashtbl.find lp.forms inst.form in
  add_counts st f.service_counts;
  let a=alone lp inst.form in
  (* Lagging wires: when the entries split around a gap wider than a, the wires
     below the highest such gap start at the lowest entry above it minus a.
     Their chains then finish by that entry and bind no event on the other
     wires; a later start only delays. A window's idle zone register thus joins
     its unit's relative frontier. The lagging wire leaves the unit later than
     its events need, so a later unit on that wire alone can be delayed: an
     over-approximation, which depends on how the stage is cut into units
     (a unit's length is the gap that counts). *)
  (* The marks the unit's named records and runs see, filled in place. *)
  let nn=Array.length inst.records and ng=Array.length inst.runs in
  let records=inst.records and runs=inst.runs and wires=inst.wires in
  let nw=Array.length wires in
  (* The marks of the unit's records and runs, read once into scratch buffers
     reused by every unit (their first [nn], [ng] cells). Everything else of
     the hit path (the entry frontier after the lagging-wire rule, the raised
     marks and the memo key) is computed where it is used, not stored: a unit
     of a table write has thousands of wires and records, fresh arrays of that
     size go to the major heap, and on OCaml 5 every array store carries a
     barrier, which together dominated the walk. A memo miss, which schedules
     the unit and stores its key, takes exact arrays. *)
  let ow=buffer 0 nn and oa=buffer 1 nn and gw=buffer 2 ng and ga=buffer 3 ng in
  (* [amark_of] with Program_all's access mark read once for the unit *)
  let pa=if lp.program_all < 0 then min_int else own_amark lp st lp.program_all in
  let read ws xs i id = match lp.record_kind.(id) with
    | 0 -> if live lp st id then begin
          ws.(i)<-st.wmark.(id);
          let x=st.amark.(id) in
          xs.(i)<-(if pa=min_int then x else if program_cell lp id then imax x pa else x)
        end else begin
          (* a cell of a frame not yet entered has no marks of its own, but a
             program cell's write still waits for Program_all's accesses ([amark_of]) *)
          ws.(i)<-0; xs.(i)<-(if pa<>min_int && program_cell lp id then imax 0 pa else 0)
        end
    | 1 -> let key,lo,hi=range_of lp id in let w,_=range_max (range_map st key) lo hi in ws.(i)<-w; xs.(i)<-w
    | 3 -> let key,lo,hi=range_of lp id in let w,x=range_max (range_map st key) lo hi in ws.(i)<-w; xs.(i)<-x
    | _ -> ws.(i)<-0; xs.(i)<-0 in
  for i=0 to nn-1 do read ow oa i records.(i) done;
  for i=0 to ng-1 do read gw ga i runs.(i) done;
  (* The marks that key the unit. A program cell's write raises Program_all's
     write mark alone (its access mark is the wide parities'), so Program_all
     keys the unit by the later of its two marks; every other record's write
     mark is at most its access mark. Only the key reads [kx]. *)
  let pai=if lp.program_all < 0 then -1 else begin
      let k=ref (-1) in Array.iteri (fun i id -> if id=lp.program_all then k:=i) records; !k end in
  let kx i = if i=pai then imax oa.(i) ow.(i) else oa.(i) in
  let frontier=st.frontier in
  let nf=Array.length frontier in
  let ready_at i = let w=wires.(i) in let t=if w < nf then frontier.(w) else 0 in if t < floor then floor else t in
  (* The lagging-wire rule over the wires (and with `walk marks` the record
     marks too, which are reference points as wires are): [fl] is the floor
     every entry is raised to, [min_int] when no gap is wider than [a]. *)
  let fl=
    let marks=lp.marks_key && nw > 0 in
    let lo=ref max_int and hi=ref min_int in
    let see t = if t < !lo then lo:=t; if t > !hi then hi:=t in
    for i=0 to nw-1 do see (ready_at i) done;
    if marks then begin
      for i=0 to nn-1 do see ow.(i); see oa.(i) done;
      for i=0 to ng-1 do see gw.(i); see ga.(i) done
    end;
    let n=if marks then nw+2*nn+2*ng else nw in
    match gap_floor_of ~n ~lo:!lo ~hi:!hi a (fun see ->
      for i=0 to nw-1 do see (ready_at i) done;
      if marks then begin
        for i=0 to nn-1 do see ow.(i); see oa.(i) done;
        for i=0 to ng-1 do see gw.(i); see ga.(i) done
      end) with
    | None -> min_int
    | Some f -> f in
  let entry_at i = imax (ready_at i) fl in
  let base=
    let b=ref max_int in
    for i=0 to nw-1 do let t=entry_at i in if t < !b then b:=t done;
    !b in
  (* A unit on no program wire is placed by its records' latest access. *)
  let base=if base<>max_int then base else begin
      let b=ref 0 in
      for i=0 to nn-1 do if oa.(i) > !b then b:=oa.(i) done;
      for i=0 to ng-1 do if ga.(i) > !b then b:=ga.(i) done;
      imax !b floor
    end in
  (* Once every program wire is ready at or after the unit's own alone length
     [a], its fresh ancillas and local records are ready at base - a and every
     mark below that is raised to it: their chains finish by base and bind
     nothing they would not bind from tick 0 (a later start only delays), and
     the schedule is the translate of the one at the relative entry. The
     raised marks are [imax w local] and, for an access mark at or below
     [local], [local]; a mark above it is "marked" and keys the unit. *)
  let translatable=base >= a in
  let local=if translatable then base-a else 0 in
  (* Under a guard written later than that, the fresh wires and the events on
     no wire wait for the guard: the floor then keys the unit, after its
     records. *)
  let floored=floor > local in
  let local=if floored then floor else local in
  let marked=ref 0 in
  for i=0 to nn-1 do if kx i > local then incr marked done;
  for i=0 to ng-1 do if ga.(i) > local then incr marked done;
  let klen=nw+3 * !marked+(if floored then 1 else 0) in
  (* The key, as [rel] would hold it: wires relative to base, then (named
     record or run, write mark, access mark) for each marked above the floor;
     its hash is [hash_ints form rel]. *)
  let key_hash ()=
    let h=ref inst.form in
    let mix v = h:=(!h * 1000003) lxor v in
    for i=0 to nw-1 do mix (entry_at i-base) done;
    for i=0 to nn-1 do let x=kx i in if x > local then begin mix i; mix (imax ow.(i) local-base); mix (x-base) end done;
    for i=0 to ng-1 do let x=ga.(i) in if x > local then begin mix (nn+i); mix (imax gw.(i) local-base); mix (x-base) end done;
    if floored then mix (local-base);
    !h land max_int in
  let key_equal (k : int array) =
    Array.length k = klen && begin
      let ok=ref true and i=ref 0 in
      while !ok && !i < nw do (if k.(!i) <> entry_at !i-base then ok:=false); incr i done;
      let j=ref nw in
      let r=ref 0 in
      while !ok && !r < nn do
        let x=kx !r in
        if x > local then begin
          let jj= !j in
          if k.(jj) <> !r || k.(jj+1) <> imax ow.(!r) local-base || k.(jj+2) <> x-base then ok:=false;
          j:=jj+3
        end;
        incr r
      done;
      r:=0;
      while !ok && !r < ng do
        let x=ga.(!r) in
        if x > local then begin
          let jj= !j in
          if k.(jj) <> nn+ !r || k.(jj+1) <> imax gw.(!r) local-base || k.(jj+2) <> x-base then ok:=false;
          j:=jj+3
        end;
        incr r
      done;
      !ok && (not floored || k.(klen-1)=local-base)
    end in
  (* The unit's finishes, [d] after the stored ones; [record_finish] with the
     writes of Program_all (one per program record written) raised once, to
     their latest. *)
  let finish d (exit,wf,af,rw,ra,latest,life) =
    let up t = if t=min_int then min_int else t+d in
    if life > 0 then add_counts st [local_wire_key,life];
    for k=0 to nw-1 do set_ready st wires.(k) (exit.(k)+d) done;
    let pw=ref min_int in
    for i=0 to nn-1 do
      let x=af.(i) in
      if x<>min_int then begin
        let id=records.(i) and w=up wf.(i) in
        if lp.record_kind.(id)=k_marks then begin
          raise_marks lp st id w (x+d);
          if lp.program_all >= 0 && w > !pw && program_cell lp id then pw:=w
        end else record_finish lp st id w (x+d)
      end
    done;
    if !pw<>min_int then raise_marks lp st lp.program_all !pw 0;
    for s=0 to ng-1 do if ra.(s)<>min_int then record_finish lp st runs.(s) (up rw.(s)) (ra.(s)+d) done;
    st.makespan<-imax st.makespan (latest+d) in
  let shift d (exit,wf,af,rw,ra,latest,life) =
    Array.map (fun t -> t+d) exit,shift_finishes d wf,shift_finishes d af,shift_finishes d rw,shift_finishes d ra,latest+d,life in
  let h=if translatable then key_hash () else 0 in
  match (if translatable then Unit_memo.find lp.memo h inst.form key_equal else None) with
  | Some r ->
      lp.memo_hits<-lp.memo_hits+1;
      finish base r
  | None ->
      (* exact arrays: the entry, the raised marks and the key *)
      let entry=Array.init nw entry_at in
      let ow'=Array.init nn (fun i -> imax ow.(i) local) and oa'=Array.init nn (fun i -> imax oa.(i) local) in
      let gw'=Array.init ng (fun i -> imax gw.(i) local) and ga'=Array.init ng (fun i -> imax ga.(i) local) in
      let rel=
        let r=Array.make klen 0 in
        for i=0 to nw-1 do r.(i)<-entry.(i)-base done;
        let j=ref nw in
        for i=0 to nn-1 do
          if kx i > local then begin let jj= !j in r.(jj)<-i; r.(jj+1)<-ow'.(i)-base; r.(jj+2)<-kx i-base; j:=jj+3 end
        done;
        for i=0 to ng-1 do
          if ga.(i) > local then begin let jj= !j in r.(jj)<-nn+i; r.(jj+1)<-gw'.(i)-base; r.(jj+2)<-ga.(i)-base; j:=jj+3 end
        done;
        if floored then r.(klen-1)<-local-base;
        r in
      let seed_w=Array.make f.nrecords local and seed_a=Array.make f.nrecords local in
      Array.iteri (fun i c -> seed_w.(c)<-ow'.(i); seed_a.(c)<-oa'.(i)) f.named;
      Array.iteri (fun s cs -> Array.iter (fun c -> seed_w.(c)<-gw'.(s); seed_a.(c)<-ga'.(s)) cs) f.runs;
      let k=if translatable then cert_key f rel
        else cert_key f (Array.concat [entry;seed_w;seed_a;[|-1|]]) in
      let offset=if translatable then base else 0 in
      let given=match lp.mode with
        | `Generate -> None
        | `Check ->
            (* beside a generation: the generator's certificate, waited for
               until it is stored or the generation is over; kept as taken *)
            let fed f =
              let g=Mutex.protect f.lock (fun () ->
                let rec wait () = match Hashtbl.find_opt f.table k with
                  | Some g -> Some g
                  | None -> if f.over then None else (Condition.wait f.made f.lock; wait ()) in
                wait ()) in
              Option.iter (Hashtbl.replace lp.certificates k) g; g in
            let g=match Hashtbl.find_opt lp.certificates k,lp.feed with
              | Some g,_ -> Some g
              | None,Some f -> fed f
              | None,None -> None in
            (match g with
            | Some g -> lp.checked<-lp.checked+1; Some (Array.map (fun t -> t+offset) (Runtime_store.decode g))
            | None -> fail ("no certificate for a unit of "^f.label^" (stale certificate or edited stage, inputs or services)")) in
      let starts,exit,wfin,afin,latest,life=schedule ~local f ~entry ~seed_w ~seed_a ~given in
      if lp.mode=`Generate then begin
        let c=Runtime_store.encode (Array.map (fun t -> t-offset) starts) in
        match lp.feed with
        | Some f -> Mutex.protect f.lock (fun () -> Hashtbl.replace lp.certificates k c; Condition.broadcast f.made)
        | None -> Hashtbl.replace lp.certificates k c
      end;
      let over fin cs = Array.fold_left (fun m c -> imax m fin.(c)) min_int cs in
      let r=(exit,Array.map (fun c -> wfin.(c)) f.named,Array.map (fun c -> afin.(c)) f.named,
        Array.map (over wfin) f.runs,Array.map (over afin) f.runs,latest,life) in
      (* The memo is a cache: past [memo_cap] entries it starts again. *)
      if Unit_memo.length lp.memo >= memo_cap then Unit_memo.reset lp.memo;
      if translatable then Unit_memo.add lp.memo h inst.form rel (shift (-base) r);
      finish 0 r

(* Plans are DAGs: a node is identified physically. *)
module Node_key = Hashtbl.Make (struct
  type t = Layer_walk.execution_plan
  let equal = (==)
  let hash = Hashtbl.hash
end)

let iter_ids f (i : instance) = Array.iter f i.records; Array.iter f i.runs

(* Records that order nothing are dropped: a single record no unit writes
   (two accesses conflict only when one writes; a run may be written through
   an overlapping run, so runs stay), a band write no band read of its
   call's register overlaps (no later unit reads it), and a band read no write
   overlaps (no earlier unit wrote those bits). *)
let drop_inert lp =
  let written=Array.make (Hashtbl.length lp.record_index) false in
  let form_writes=Hashtbl.create 64 in
  Hashtbl.iter (fun _ (i:instance) ->
    let f=Hashtbl.find lp.forms i.form in
    let w=match Hashtbl.find_opt form_writes i.form with
      | Some w -> w
      | None ->
          let w=Array.make f.nrecords false in
          Array.iter (fun (e:Source_events.event) -> Array.iter (fun x -> w.(x)<-true) e.writes) f.events;
          Hashtbl.add form_writes i.form w; w in
    Array.iteri (fun k id -> if w.(f.named.(k)) then written.(id)<-true) i.records) lp.instances;
  (* Program_all is written by every program cell's write *)
  if lp.program_all >= 0 then
    Hashtbl.iter (fun _ id -> if written.(id) && program_cell lp id then written.(lp.program_all)<-true) lp.record_index;
  let unwritten=ref 0 in
  Hashtbl.iter (fun _ id ->
    let k=lp.record_kind.(id) in
    if k=k_marks && not written.(id) then (lp.record_kind.(id)<-k_dropped; incr unwritten)) lp.record_index;
  let ranges=Hashtbl.create 16 in
  let add dir s reg lo hi =
    Hashtbl.replace ranges (dir,s,reg) ((lo,hi)::Option.value ~default:[] (Hashtbl.find_opt ranges (dir,s,reg))) in
  Hashtbl.iter (fun key _ -> match key with
    | K_band_read (s,reg,lo,hi) -> add 0 s reg lo hi
    | K_band_write (s,reg,lo,hi) -> add 1 s reg lo hi
    | _ -> ()) lp.record_index;
  (* per direction and register: ranges sorted by lower end, with the largest
     upper end so far *)
  let sorted=Hashtbl.create 16 in
  Hashtbl.iter (fun k l ->
    let a=Array.of_list l in
    Array.sort compare a;
    let top=Array.make (Array.length a) min_int in
    Array.iteri (fun i (_,hi) -> top.(i)<-imax hi (if i=0 then min_int else top.(i-1))) a;
    Hashtbl.replace sorted k (a,top)) ranges;
  let overlaps dir s reg lo hi = match Hashtbl.find_opt sorted (dir,s,reg) with
    | None -> false
    | Some (a,top) ->
        (* the last range starting below hi *)
        let rec last l r = if l >= r then l-1 else
          let m=(l+r)/2 in if fst a.(m) < hi then last (m+1) r else last l m in
        let i=last 0 (Array.length a) in
        i >= 0 && top.(i) > lo in
  let dropped=ref 0 in
  Hashtbl.iter (fun key id -> match key with
    | K_band_read (s,reg,lo,hi) when not (overlaps 1 s reg lo hi) -> lp.record_kind.(id)<-k_dropped; incr dropped
    | K_band_write (s,reg,lo,hi) when not (overlaps 0 s reg lo hi) -> lp.record_kind.(id)<-k_dropped; incr dropped
    | _ -> ()) lp.record_index;
  !unwritten,!dropped

(* A form's named records dropped in every instance of it leave the form, so
   no application reads them; the others stay (an instance's dropped record
   is read and finished as nothing). *)
let compact lp =
  let keep=Hashtbl.create 64 in
  Hashtbl.iter (fun _ (i:instance) ->
    let k=match Hashtbl.find_opt keep i.form with
      | Some k -> k
      | None -> let k=Array.make (Array.length i.records) false in Hashtbl.add keep i.form k; k in
    Array.iteri (fun p id -> if lp.record_kind.(id)<>k_dropped then k.(p)<-true) i.records) lp.instances;
  let pick k a = Array.of_list (List.filteri (fun p _ -> k.(p)) (Array.to_list a)) in
  Hashtbl.iter (fun id k -> if Array.exists not k then begin
      let f=Hashtbl.find lp.forms id in
      Hashtbl.replace lp.forms id {f with named=pick k f.named}
    end) keep;
  Hashtbl.filter_map_inplace (fun _ (i:instance) -> match Hashtbl.find_opt keep i.form with
    | Some k when Array.exists not k -> Some {i with records=pick k i.records}
    | _ -> Some i) lp.instances

(* The program wires and the records a plan touches, sorted, each instance
   and each shared call read once (only shared calls are shared nodes). A
   shared call contributes the records that outlive it: a record of the frame
   of a gadget called inside dies with that call. [shared] holds, per shared
   call, its wires and the records that outlive it, and [ints] counts the
   entries' words, so that the walk can drop the table (a cache) past a budget. *)
type contents_cache = { calls : (int, int array * int array) Hashtbl.t; mutable ints : int }
let new_contents_cache () = { calls=Hashtbl.create 256; ints=0 }
let rec plan_contents lp shared (p:Layer_walk.execution_plan) =
  let wires=Hashtbl.create 64 and recs=Hashtbl.create 64 in
  let seen_inst=Hashtbl.create 64 and seen_shared=Hashtbl.create 16 in
  let rec go (p:Layer_walk.execution_plan) =
    match p with
    | Plan_empty -> ()
    | Plan_charges cs -> List.iter (fun (tag,n) ->
        let iid=Z.to_int n in
        if tag=Unit_keys.id_tag && not (Hashtbl.mem seen_inst iid) then begin
          Hashtbl.add seen_inst iid ();
          let inst=Hashtbl.find lp.instances iid in
          Array.iter (fun w -> Hashtbl.replace wires w ()) inst.wires;
          iter_ids (fun id -> if lp.record_kind.(id)<>k_dropped then Hashtbl.replace recs id ()) inst
        end
        (* the records of a guard are read by everything under it *)
        else if tag=guard_tag then
          iter_ids (fun id -> if lp.record_kind.(id)<>k_dropped then Hashtbl.replace recs id ()) (Hashtbl.find lp.instances iid)) cs
    | Plan_seq (a,b) | Plan_envelope (a,b) -> go a; go b
    | Plan_repeat (_,b) -> go b
    | Plan_shared (id,b) when not (Hashtbl.mem seen_shared id) ->
        Hashtbl.add seen_shared id ();
        let w,r=shared_contents lp shared id b in
        Array.iter (fun x -> Hashtbl.replace wires x ()) w;
        Array.iter (fun x -> Hashtbl.replace recs x ()) r
    | Plan_shared _ -> ()
    | Plan_parallel _ | Plan_parallel_repeat _ -> fail "parallel plans are composed by their dependencies, not declared" in
  go p;
  (* A body that touches a program cell moves Program_all's marks (its writes
     raise them, its writes wait for them): Program_all is one of its records,
     so a skipped cycle shifts it and a memoized result restores it. *)
  if lp.program_all >= 0 && lp.record_kind.(lp.program_all)<>k_dropped
     && Hashtbl.fold (fun id () b -> b || program_cell lp id) recs false then
    Hashtbl.replace recs lp.program_all ();
  let sorted t = let a=Array.of_seq (Hashtbl.to_seq_keys t) in Array.sort Int.compare a; a in
  sorted wires,sorted recs
and shared_contents lp shared id b =
  match Hashtbl.find_opt shared.calls id with
  | Some s -> s
  | None ->
      let w,r=plan_contents lp shared b in
      (* a cell of a relocated loop's frame lives to the end of its trip, past the call *)
      let outlive=List.filter (fun x -> let s=lp.record_scope.(x) in s < 0 || Hashtbl.mem lp.loops s) (Array.to_list r) in
      if List.exists (fun x -> lp.record_kind.(x)<>k_marks) outlive then fail "a range outside a gadget's frame";
      let s=(w,Array.of_list outlive) in
      Hashtbl.add shared.calls id s;
      shared.ints<-shared.ints+Array.length w+Array.length (snd s); s

(* The frames a call opens: those of the records its body's own units touch
   (a record of a gadget's frame is touched only by units of its calls). *)
let body_scopes lp inst_scopes (p:Layer_walk.execution_plan) =
  let of_inst iid = match Hashtbl.find_opt inst_scopes iid with
    | Some l -> l
    | None ->
        let l=ref [] in
        iter_ids (fun id -> let s=lp.record_scope.(id) in
          if s >= 0 && not (Hashtbl.mem lp.loops s) && not (List.mem s !l) then l:=s :: !l) (Hashtbl.find lp.instances iid);
        Hashtbl.add inst_scopes iid !l; !l in
  let rec go acc (p:Layer_walk.execution_plan) = match p with
    | Plan_empty | Plan_shared _ -> acc
    | Plan_charges cs -> List.fold_left (fun acc (tag,n) ->
        if tag<>Unit_keys.id_tag && tag<>guard_tag then acc else
        List.fold_left (fun acc s -> if List.mem s acc then acc else s::acc) acc (of_inst (Z.to_int n))) acc cs
    | Plan_seq (a,b) | Plan_envelope (a,b) -> go (go acc a) b
    | Plan_repeat (_,b) -> go acc b
    | Plan_parallel _ | Plan_parallel_repeat _ -> fail "parallel plans are composed by their dependencies, not declared" in
  let l=go [] p in
  if List.length l > 1 then fail "a call's body touches the frames of two gadgets";
  l

(* ------------------------------------------------------------------------ *)
(* A gadget that calls itself, walked through its calls.

   A call starts its gadget's frame afresh ([enter_scope]), also a call the
   gadget makes of itself, at any depth below it: the marks the outer call's
   units left on the frame's records are gone once that call is walked (a
   call found again in the memo leaves the frame as it is; which calls are
   found again is not known before the walk). A unit of the outer call that
   comes after such a call and takes a mark of a record from a unit of the
   outer call that came before it would not wait for that unit: a dependency
   of one run of the gadget's statements would be dropped.

   [check_frames] refuses a plan in which that can happen. For every call C
   of the plan whose own units use records of a frame F and which holds, at
   any depth, a call that starts F afresh, it follows C's plan in the order
   of the walk and shows:
     no two uses by C's own units of one record of F (one identity, or two
     runs of one register that meet), of which at least one writes it, lie
     on the two sides of a call that starts F afresh; no read of the bits of
     a band lies after such a call with a write of them before it; and no
     guard of C on a record of F that C wrote has such a call under it or
     between that write and itself.
   Nothing else of a frame makes a unit wait: a read waits for the record's
   write mark, a write for its access mark, a read of a band for the writes
   of its bits, and a unit under a guard for the write marks of the guard's
   records (the marks the lagging-wire rule reads beside them only delay).
   So every mark a unit of C waits for on account of an earlier unit of C
   was raised after the last fresh start before that unit and is there when
   the unit is walked: C's own uses are ordered as with a frame kept over
   the calls inside. What else the frame holds after such a call, that
   call's records of the same names, only adds dependencies (Lean:
   valid_of_rename).

   A use is what the walker's marks make of it: a run of records is written
   when any record of it is, and two runs meet when their ranges do, so a
   plan can be refused for two records that the walker names as one run. A
   call inside counts as starting the frame afresh whether or not the walk
   would find it again in the memo. A loop's body is followed three times (a
   use in one trip, a call in a later one, the other use after that). Records
   that order nothing ([drop_inert]) are no uses: no unit writes a dropped
   record, no read meets a dropped band write and no write a dropped band
   read. *)

(* A unit's use of a record: the unit's label, the first event of it that
   writes the record (or reads it, when none writes it) by its place and its
   kind, and whether the unit writes the record. *)
type frame_use = { unit_label : string; event : int; gate : string; write : bool }
(* The two uses a call of [gadget] by itself lies between, with the record
   each names (one identity, or two ranges of one register that meet). *)
type crossing = { gadget : string; first : frame_use; first_record : record_key;
  second : frame_use; second_record : record_key }
exception Frame_crossed of crossing

(* What a refusal says. [record] names a record in the layer's words and
   [statements] gives the statements of a unit, where the layer has them. Two
   runs that meet are named by the records they share; a unit that writes any
   record of a run writes the run, which is all the walk knows of it. *)
let crossing_text ?record ?(statements=fun (_:string) -> ([] : string list)) (c : crossing) =
  let record k = match Option.bind record (fun f -> f k) with
    | Some s -> s
    | None -> (match k with
        | K_run (_,reg,lo,hi) -> Printf.sprintf "records [%d,%d) of register %d" lo hi reg
        | K_band_read (_,reg,lo,hi) | K_band_write (_,reg,lo,hi) -> Printf.sprintf "bits [%d,%d) of register %d" lo hi reg
        | K_frame (_,k) -> Printf.sprintf "record %d" k
        | _ -> "a record") in
  let shared a b = match a,b with
    | K_run (s,reg,lo,hi),K_run (_,_,lo',hi') -> K_run (s,reg,imax lo lo',imin hi hi')
    | (K_band_read (s,reg,lo,hi) | K_band_write (s,reg,lo,hi)),(K_band_read (_,_,lo',hi') | K_band_write (_,_,lo',hi')) ->
        K_band_read (s,reg,imax lo lo',imin hi hi')
    | _ -> a in
  let named=record (shared c.first_record c.second_record) in
  (* a guard's use is the read of its record by what comes under it *)
  let guard (u : frame_use) = u.gate="guard" && not u.write in
  let use (u : frame_use) k =
    if guard u then Printf.sprintf "read by what is under the guard %s" u.unit_label else
    Printf.sprintf "%s by %s (event %d of the unit, %s)"
      (match k,u.write with
       | K_run _,true -> "in a run of records written"
       | _,true -> "written"
       | _,false -> "read")
      u.unit_label u.event u.gate in
  let listing side (u : frame_use) = match statements u.unit_label with
    | [] -> ""
    | lines ->
        let shown=List.filteri (fun i _ -> i < 12) lines in
        Printf.sprintf "\n  %s, %s:\n%s%s" (if guard u then "the guard" else side^" the call") u.unit_label
          (String.concat "\n" (List.map (fun l -> "    "^l) shown))
          (if List.length lines > 12 then Printf.sprintf "\n    (and %d more lines)" (List.length lines-12) else "") in
  Printf.sprintf
    "%s is walked through its calls and calls itself between two uses of a record of its frame: %s, %s before the call and %s after it. \
     The call starts the frame of %s afresh, so the second use would not wait for the first. \
     Keep %s as one unit (it is walked through its calls when `decompose` names it or when it is larger than one unit), \
     or change the stage so that no record of %s is used on both sides of a call of %s.%s%s"
    c.gadget named (use c.first c.first_record) (use c.second c.second_record) c.gadget c.gadget c.gadget c.gadget
    (listing "before" c.first) (listing "after" c.second)

(* The calls checked and the gadgets they are calls of; Frame_crossed for a
   plan that is refused. *)
let check_frames lp (plan:Layer_walk.execution_plan) =
  let checked=ref 0 and gadgets=ref [] in
  if Hashtbl.length lp.scopes > 0 then begin
    let name_of=Hashtbl.create 16 in
    Hashtbl.iter (fun name s -> Hashtbl.replace name_of s name) lp.scopes;
    let inst_scopes=Hashtbl.create 1024 in
    (* per form: for each of its records, its first event and its first write, -1 where none *)
    let form_events=Hashtbl.create 64 in
    let events_of id = match Hashtbl.find_opt form_events id with
      | Some x -> x
      | None ->
          let f=Hashtbl.find lp.forms id in
          let first=Array.make f.nrecords (-1) and write=Array.make f.nrecords (-1) in
          Array.iteri (fun e (ev:Source_events.event) ->
            Array.iter (fun x -> if first.(x) < 0 then first.(x)<-e) ev.reads;
            Array.iter (fun x -> if first.(x) < 0 then first.(x)<-e; if write.(x) < 0 then write.(x)<-e) ev.writes) f.events;
          Hashtbl.add form_events id (f,first,write); (f,first,write) in
    (* per instance: its uses of the records of gadgets' frames *)
    let inst_uses=Hashtbl.create 1024 in
    let uses s iid =
      let all=match Hashtbl.find_opt inst_uses iid with
        | Some l -> l
        | None ->
            let (i:instance)=Hashtbl.find lp.instances iid in
            let f,first,write=events_of i.form in
            let l=ref [] in
            let add id cs =
              let scope=lp.record_scope.(id) and kind=lp.record_kind.(id) in
              if scope >= 0 && not (Hashtbl.mem lp.loops scope) && kind<>k_dropped then begin
                let least a = Array.fold_left (fun m c -> if a.(c) >= 0 && (m < 0 || a.(c) < m) then a.(c) else m) (-1) cs in
                let w=least write and r=least first in
                (* a band is written or read as it is named *)
                let writes=if kind=k_band_write then true else if kind=k_band_read then false else w >= 0 in
                let e=if writes && w >= 0 then w else r in
                if e >= 0 then l:=(scope,id,{unit_label=f.label;event=e;gate=f.events.(e).gate;write=writes}) :: !l
              end in
            Array.iteri (fun k id -> add id [|f.named.(k)|]) i.records;
            Array.iteri (fun g id -> add id f.runs.(g)) i.runs;
            Hashtbl.add inst_uses iid !l; !l in
      List.filter_map (fun (scope,id,u) -> if scope=s then Some (id,u) else None) all in
    let union a b = List.fold_left (fun acc s -> if List.mem s acc then acc else s::acc) a b in
    (* per call: the frame it starts afresh, and the frames started afresh inside it *)
    let known=Hashtbl.create 1024 in
    let rec inside (p:Layer_walk.execution_plan) = match p with
      | Plan_empty | Plan_charges _ -> []
      | Plan_seq (a,b) | Plan_envelope (a,b) -> union (inside a) (inside b)
      | Plan_repeat (_,b) -> inside b
      | Plan_shared (id,b) -> let own,below=call id b in union own below
      | Plan_parallel _ | Plan_parallel_repeat _ -> fail "parallel plans are composed by their dependencies, not declared"
    and call id b = match Hashtbl.find_opt known id with
      | Some r -> r
      | None ->
          let own=body_scopes lp inst_scopes b and below=inside b in
          Hashtbl.add known id (own,below);
          List.iter (fun s -> if List.mem s below then begin
            incr checked;
            let name=Hashtbl.find name_of s in
            if not (List.mem name !gadgets) then gadgets:=name :: !gadgets;
            follow s name b
          end) own;
          own,below
    (* the plan [b] of a call that uses the frame [s] and holds calls that start it afresh *)
    and follow s name b =
      (* the uses before the last fresh start (a record's writing use, if it has one), the
         runs and bands among them by register, and the uses since *)
      let before=Hashtbl.create 16 and ranges=Hashtbl.create 4 and since=ref [] and guards=ref [] in
      let earlier id (u:frame_use) = match lp.record_kind.(id) with
        | 0 -> (match Hashtbl.find_opt before id with Some (e:frame_use) when e.write || u.write -> Some (id,e) | _ -> None)
        | (1 | 3) as kind ->
            let key,lo,hi=range_of lp id in
            List.find_map (fun j ->
              let _,l,h=range_of lp j and (e:frame_use)=Hashtbl.find before j in
              if l < hi && lo < h && (e.write || (kind=3 && u.write)) then Some (j,e) else None)
              (Option.value ~default:[] (Hashtbl.find_opt ranges key))
        | _ -> None in
      let use (id,(u:frame_use)) =
        (match earlier id u with
         | Some (j,e) -> raise (Frame_crossed {gadget=name;first=e;first_record=lp.record_key.(j);
             second=u;second_record=lp.record_key.(id)})
         | None -> ());
        since:=(id,u) :: !since in
      let fresh () =
        List.iter (fun (id,(u:frame_use)) ->
          let kind=lp.record_kind.(id) in
          (* a read of a band orders nothing that comes after it *)
          if kind<>k_band_read then match Hashtbl.find_opt before id with
            | Some (e:frame_use) -> if u.write && not e.write then Hashtbl.replace before id u
            | None ->
                Hashtbl.add before id u;
                if kind<>k_marks then begin
                  let key,_,_=range_of lp id in
                  Hashtbl.replace ranges key (id::Option.value ~default:[] (Hashtbl.find_opt ranges key))
                end) !since;
        since:=[];
        (* what comes under a guard after the fresh start reads the guard's records *)
        List.iter (List.iter use) !guards in
      let rec go (p:Layer_walk.execution_plan) = match p with
        | Plan_empty -> ()
        | Plan_charges cs -> List.iter (fun (tag,n) ->
            if tag=Unit_keys.id_tag then List.iter use (uses s (Z.to_int n))) cs
        | Plan_seq (a,b) -> go a; go b
        | Plan_envelope (Plan_charges cs,b) when List.exists (fun (tag,_) -> tag=guard_tag) cs ->
            let gs=List.concat_map (fun (tag,n) -> if tag<>guard_tag then [] else
              List.map (fun (id,(u:frame_use)) -> id,{u with gate="guard";write=false}) (uses s (Z.to_int n))) cs in
            List.iter use gs;
            guards:=gs :: !guards;
            go b;
            guards:=List.tl !guards;
            List.iter use gs
        | Plan_envelope (a,b) -> go a; go b
        | Plan_repeat (n,b) -> for _=1 to (if Z.geq n (Z.of_int 3) then 3 else Z.to_int n) do go b done
        | Plan_shared (id,b) -> let own,below=call id b in if List.mem s own || List.mem s below then fresh ()
        | Plan_parallel _ | Plan_parallel_repeat _ -> fail "parallel plans are composed by their dependencies, not declared" in
      go b in
    ignore (inside plan)
  end;
  !checked,List.rev !gadgets

(* A checker over the same forms and instances (the same plan), with its own
   memo and no certificates until they are loaded. *)
let checker_of lp = { lp with mode=`Check; memo=Unit_memo.create 4096; certificates=Hashtbl.create 4096;
  translations=Hashtbl.copy lp.translations; record_index=Hashtbl.copy lp.record_index;
  applied=0; memo_hits=0; shared_hits=0; checked=0; beside=false; feed=None; beside_check=None }

(* Walk a prepared plan from the empty state: its longest path and the
   service counts. A shared call's result is reused for every entry with the
   same relative frontier on its wires and records; a repeated body skips
   whole cycles once its relative frontier recurs. *)
let walk lp (plan:Layer_walk.execution_plan) =
  let st={frontier=Array.make 4096 0;wmark=Array.make 4096 0;amark=Array.make 4096 0;epoch_of=Array.make 4096 0;
    epochs=Array.make 16 0;ranges=Hashtbl.create 64;makespan=0;counts=Hashtbl.create 16} in
  let shared=new_contents_cache () and nodes=Node_key.create 256 in
  (* The records of the guards around what is being walked, innermost first,
     and the latest write of any of them: the floor of every unit under them. *)
  let guards=ref [] in
  let guard_floor () = List.fold_left (fun m gs ->
    Array.fold_left (fun m id -> imax m (fst (marks_of lp st id))) m gs) min_int !guards in
  let guard_records cs = Array.of_list (List.concat_map (fun (tag,n) ->
    if tag<>guard_tag then [] else
    let l=ref [] in
    iter_ids (fun id -> if lp.record_kind.(id)<>k_dropped then l:=id :: !l) (Hashtbl.find lp.instances (Z.to_int n));
    !l) cs) in
  let enter_loop id = match Hashtbl.find_opt lp.scopes (loop_scope id) with
    | Some s -> enter_scope st s | None -> () in
  (* The loops whose trip a plan opens first. *)
  let opened (p:Layer_walk.execution_plan) = match p with
    | Plan_charges cs | Plan_seq (Plan_charges cs,_) ->
        List.filter_map (fun (tag,n) -> if tag=Layer_walk.trip_tag then Some (Z.to_int n) else None) cs
    | _ -> [] in
  (* The wires and records of a shared call or a loop body, once per node.
     These tables are a cache: past [contents_budget] words in all
     (FORMALRV_HRS_CONTENTS_INTS) both start again, and a node's contents are
     computed afresh, the same. A stage whose shared calls are many and found
     again rarely kept every call's contents otherwise (Jacinto2026's PPM
     stage after the planner fix of 17 November 2026: about 6 KB per unit
     applied, 17 GB after 16 minutes). *)
  let contents_budget=match Sys.getenv_opt "FORMALRV_HRS_CONTENTS_INTS" with
    | Some v -> int_of_string v | None -> 200_000_000 in
  let contents (p:Layer_walk.execution_plan) =
    let c=match p with
      | Plan_shared (id,b) -> shared_contents lp shared id b
      | _ -> (match Node_key.find_opt nodes p with
          | Some c -> c
          | None -> let (w,r) as c=plan_contents lp shared p in Node_key.add nodes p c;
              shared.ints<-shared.ints+Array.length w+Array.length r; c) in
    if shared.ints > contents_budget then begin
      Hashtbl.reset shared.calls; Node_key.reset nodes; shared.ints<-0
    end;
    c in
  let scoped=Hashtbl.length lp.scopes > 0 in
  let inst_scopes=Hashtbl.create 1024 and call_scopes=Hashtbl.create 1024 in
  let opens id b = if not scoped then [] else match Hashtbl.find_opt call_scopes id with
    | Some l -> l
    | None -> let l=body_scopes lp inst_scopes b in Hashtbl.add call_scopes id l; l in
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
     restarting every table lost the multiplication's own entry before its
     next call, so no call was ever found again (2026-10-23). *)
  let shared_cap=32 in
  let shared_budget=match Sys.getenv_opt "FORMALRV_HRS_SHARED_MEMO_INTS" with
    | Some v -> int_of_string v | None -> 100_000_000 in
  let shared_size=ref 0 in
  let shared_memo=Hashtbl.create 256 and shared_visits=Hashtbl.create 4096 in
  (* each table's entries in key and result words, and the depth of its calls *)
  let table_size=Hashtbl.create 256 and table_depth=Hashtbl.create 256 and depth=ref 0 in
  let drop id =
    shared_size:= !shared_size - Option.value ~default:0 (Hashtbl.find_opt table_size id);
    Hashtbl.remove shared_memo id; Hashtbl.remove table_size id; Hashtbl.remove table_depth id in
  let evict () =
    let by_depth=List.sort (fun (a,_) (b,_) -> Int.compare b a)
      (Hashtbl.fold (fun id d acc -> (d,id)::acc) table_depth []) in
    List.iter (fun (_,id) -> if !shared_size > shared_budget/2 then drop id) by_depth in
  let memo_of id = match Hashtbl.find_opt shared_memo id with
    | Some t -> t
    | None -> let t=Unit_memo.create 8 in Hashtbl.add shared_memo id t; t in
  (* Before keying a loop body or shared call: a wire lagging the body's latest
     wire by more than [lag] is raised to that distance, and every mark of its
     records to D_max below the smallest wire. Raising ready ticks and marks
     only delays (the result stays a valid certificate); it makes the relative
     frontier periodic for bodies whose wires advance at different rates. *)
  let lag=4*lp.d_max+1 in
  (* The key: the wires relative to the base, then (record, write mark, access
     mark) for each record marked above the floor. It is computed in buffers
     4 and 5 (the records' marks) and compared in place; [key] builds it, for
     a table that stores it. Returns the base, the key's hash, its equality
     with a stored key, and [key]; the last two read the current state and
     buffers, so they are used before the walk goes on. *)
  let key_of wires recs =
    let nw=Array.length wires and nr=Array.length recs in
    (* Under guards every wire of the body is ready no earlier than their
       latest write: each is first used by an event that waits for it. *)
    let gf=guard_floor () in
    if gf > min_int then
      for i=0 to nw-1 do let w=wires.(i) in if ready st w < gf then set_ready st w gf done;
    let top=ref min_int in
    for i=0 to nw-1 do top:=imax !top (ready st wires.(i)) done;
    (* `walk marks`: the latest mark of the body's records counts as its latest tick *)
    if lp.marks_key && !top > min_int then
      for i=0 to nr-1 do let w,x=marks_of lp st recs.(i) in top:=imax !top (imax w x) done;
    let top= !top in
    if top > min_int then
      for i=0 to nw-1 do let w=wires.(i) in if ready st w < top-lag then set_ready st w (top-lag) done;
    let base=ref max_int in
    for i=0 to nw-1 do base:=imin !base (ready st wires.(i)) done;
    let base=if !base<>max_int then !base else begin
        let b=ref 0 in
        for i=0 to nr-1 do b:=imax !b (snd (marks_of lp st recs.(i))) done;
        !b
      end in
    let floor=base-lp.d_max-1 in
    for i=0 to nr-1 do
      let id=recs.(i) in
      match lp.record_kind.(id) with
      | 0 -> raise_marks lp st id floor floor
      | 1 | 3 -> range_raise lp st id floor floor
      | _ -> ()
    done;
    let mw=buffer 4 nr and mx=buffer 5 nr in
    let marked=ref 0 in
    for i=0 to nr-1 do
      let id=recs.(i) in
      (if lp.record_kind.(id)=k_marks then (mw.(i)<-wmark_of lp st id; mx.(i)<-amark_of lp st id)
       else let w,x=marks_of lp st id in mw.(i)<-w; mx.(i)<-x);
      (* Program_all keys by the later of its marks, as in a unit's key ([apply]) *)
      if id=lp.program_all then mx.(i)<-imax mx.(i) mw.(i);
      if mx.(i) > floor then incr marked
    done;
    (* A guard written above the floor can bind a fresh wire of a unit inside
       (ready no earlier than its unit's first wire less its alone length):
       it keys the body, after its records. *)
    let guarded=gf > floor in
    let klen=nw+3 * !marked+(if guarded then 1 else 0) in
    let hash=
      let h=ref 17 in
      let mix v = h:=(!h * 1000003) lxor v in
      for i=0 to nw-1 do mix (ready st wires.(i)-base) done;
      for i=0 to nr-1 do if mx.(i) > floor then begin mix i; mix (mw.(i)-base); mix (mx.(i)-base) end done;
      if guarded then mix (gf-base);
      !h land max_int in
    let equal (k : int array) =
      Array.length k = klen && begin
        let ok=ref true and i=ref 0 in
        while !ok && !i < nw do (if k.(!i) <> ready st wires.(!i)-base then ok:=false); incr i done;
        let j=ref nw and r=ref 0 in
        while !ok && !r < nr do
          let x=mx.(!r) in
          if x > floor then begin
            let jj= !j in
            if k.(jj) <> !r || k.(jj+1) <> mw.(!r)-base || k.(jj+2) <> x-base then ok:=false;
            j:=jj+3
          end;
          incr r
        done;
        !ok && (not guarded || k.(klen-1)=gf-base)
      end in
    let key () = fresh klen (fun k ->
      for i=0 to nw-1 do k.(i)<-ready st wires.(i)-base done;
      let j=ref nw in
      for i=0 to nr-1 do if mx.(i) > floor then begin
        let jj= !j in k.(jj)<-i; k.(jj+1)<-mw.(i)-base; k.(jj+2)<-mx.(i)-base; j:=jj+3 end done;
      if guarded then k.(klen-1)<-gf-base) in
    base,hash,equal,key in
  (* Every mark of the records a body touches moves by [d], each range once. *)
  let shift_marks recs d =
    let ranges=Hashtbl.create 8 in
    Array.iter (fun id -> match lp.record_kind.(id) with
      | 0 -> st.wmark.(id)<-st.wmark.(id)+d; st.amark.(id)<-st.amark.(id)+d
      | _ -> let key,lo,hi=range_of lp id in
          Hashtbl.replace ranges key ((lo,hi)::Option.value ~default:[] (Hashtbl.find_opt ranges key))) recs;
    Hashtbl.iter (fun key l ->
      let m=range_map st key in
      let merged=List.fold_left (fun acc (lo,hi) -> match acc with
        | (a,b)::rest when lo <= b -> (a,imax b hi)::rest
        | _ -> (lo,hi)::acc) [] (List.sort compare l) in
      List.iter (fun (lo,hi) -> range_remap m lo hi (Option.map (fun (w,x) -> w+d,x+d))) merged) ranges in
  let restore base wires recs (rel_exit,rel_w,rel_a,rel_make,delta) =
    Array.iteri (fun k w -> set_ready st w (rel_exit.(k)+base)) wires;
    Array.iteri (fun i id -> raise_marks lp st id (rel_w.(i)+base) (rel_a.(i)+base)) recs;
    st.makespan<-imax st.makespan (rel_make+base);
    add_zcounts st delta in
  let rec go (p:Layer_walk.execution_plan) =
    match p with
    | Plan_empty -> ()
    | Plan_charges cs ->
        List.iter (fun (tag,n) ->
          if tag=Unit_keys.id_tag then begin
            let floor=guard_floor () in
            apply ~floor lp st (Z.to_int n);
            written_under floor
          end else if tag=Layer_walk.trip_tag then enter_loop (Z.to_int n)) cs
    | Plan_seq (a,b) -> go a; go b
    (* What is under a guard: every event reads the guard's records. *)
    | Plan_envelope (Plan_charges cs,b) when List.exists (fun (tag,_) -> tag=guard_tag) cs ->
        let gs=guard_records cs in
        let outer=st.makespan in
        st.makespan<-0;
        guards:=gs :: !guards;
        go b;
        guards:=List.tl !guards;
        let finish=st.makespan in
        if finish > 0 then Array.iter (fun id -> match lp.record_kind.(id) with
          | 0 -> raise_marks lp st id 0 finish
          | 3 -> range_raise lp st id 0 finish
          | _ -> ()) gs;
        st.makespan<-imax outer finish
    (* Both alternatives are reserved: removing events never lengthens a path. *)
    | Plan_envelope (a,b) -> go a; go b
    | Plan_shared (id,b) when not (Hashtbl.mem shared_visits id) ->
        Hashtbl.add shared_visits id (); call id b
    | Plan_shared (id,b) ->
        let wires,recs=contents p in
        let base,h,equal,key=key_of wires recs in
        if base < lp.d_max then call id b else
        let memo=memo_of id in
        (match Unit_memo.find memo h 0 equal with
        | Some r -> lp.memo_hits<-lp.memo_hits+1; lp.shared_hits<-lp.shared_hits+1;
            if lp.shared_hits land 1023 = 0 then progress lp;
            let floor=guard_floor () in
            restore base wires recs r;
            written_under floor
        | None ->
            (* the key of the entry, built before the call moves the frontier *)
            let key=key () in
            let before_make=st.makespan and before_counts=snapshot st in
            st.makespan<-0;
            call id b;
            let exit=fresh (Array.length wires) (fun a -> Array.iteri (fun i w -> a.(i)<-ready st w - base) wires) in
            let rel_w=fresh (Array.length recs) (fun a -> Array.iteri (fun i id -> a.(i)<-st.wmark.(id)-base) recs) in
            let rel_a=fresh (Array.length recs) (fun a -> Array.iteri (fun i id -> a.(i)<-st.amark.(id)-base) recs) in
            let r=(exit,rel_w,rel_a,st.makespan-base,counts_since st before_counts) in
            st.makespan<-imax st.makespan before_make;
            (* the call may have dropped this table: take it afresh *)
            let memo=memo_of id in
            if Unit_memo.length memo >= shared_cap then begin
              Unit_memo.reset memo;
              shared_size:= !shared_size - Option.value ~default:0 (Hashtbl.find_opt table_size id);
              Hashtbl.replace table_size id 0
            end;
            Unit_memo.add memo h 0 key r;
            let size=Array.length key + Array.length exit + 2*Array.length recs in
            shared_size:= !shared_size + size;
            Hashtbl.replace table_size id (size + Option.value ~default:0 (Hashtbl.find_opt table_size id));
            Hashtbl.replace table_depth id !depth;
            if !shared_size > shared_budget then evict ())
    | Plan_repeat (n,b) ->
        let wires,recs=contents b in
        (* The recurrence by Brent's method: one stored key, of iteration [j],
           which every later iteration's key is compared with in place; the
           key is stored anew [span] iterations after [j], [span] doubling.
           Any period is found, once [span] reaches it and [j] is past the
           loop's start, and a key (as wide as the body's wires and records)
           is built a logarithmic number of times, not once an iteration.
           Skipping whole periods from any recurrence is exact, so where it is
           found changes no result. *)
        let saved=ref None and span=ref Z.one in
        (* Finishes inside the loop are tracked apart, so a skipped cycle
           shifts only them. *)
        let outer=st.makespan in
        st.makespan<-0;
        (* a relocated loop's cells are fresh at each trip, before its key *)
        let trip=opened b in
        let i=ref Z.zero in
        while Z.lt !i n do
          List.iter enter_loop trip;
          let base,h,equal,key=key_of wires recs in
          let recurrence=if base < lp.d_max then None else match !saved with
            | Some (j,h',k,old_base,old_counts) when h'=h && equal k -> Some (j,old_base,old_counts)
            | _ -> None in
          (match recurrence with
          | Some (j,old_base,old_counts) ->
              let period=Z.sub !i j in
              let cycles=Z.div (Z.sub n !i) period in
              if Z.sign cycles > 0 then begin
                let shift=Z.mul cycles (Z.of_int (base-old_base)) in
                if not (Z.fits_int shift) then fail "time beyond machine integers";
                let shift=Z.to_int shift in
                Array.iter (fun w -> set_ready st w (ready st w + shift)) wires;
                shift_marks recs shift;
                st.makespan<-st.makespan+shift;
                add_zcounts st ~times:cycles (counts_since st old_counts);
                i:=Z.add !i (Z.mul cycles period);
                saved:=None; span:=Z.one
              end;
              if Z.lt !i n then (go b; i:=Z.succ !i)
          | None ->
              if base >= lp.d_max then begin
                let store () = saved:=Some (!i,h,key (),base,snapshot st) in
                match !saved with
                | None -> store ()
                | Some (j,_,_,_,_) -> if Z.geq (Z.sub !i j) !span then (span:=Z.add !span !span; store ())
              end;
              go b; i:=Z.succ !i)
        done;
        st.makespan<-imax outer st.makespan
    | Plan_parallel _ | Plan_parallel_repeat _ -> fail "parallel plans are composed by their dependencies, not declared"
  (* A call starts its gadget's frame afresh. *)
  and call id b = List.iter (enter_scope st) (opens id b); incr depth; go b; decr depth
  (* What ran under guards whose latest write was [floor] wrote none of their records. *)
  and written_under floor =
    if !guards<>[] && guard_floor () > floor then
      fail "a unit under a guard writes a record the guard reads" in
  go plan;
  let final=Array.fold_left imax st.makespan st.frontier in
  Array.fold_left imax final st.amark,snapshot st

(* The units of [plan] under a guard that write a record the guard reads:
   (record written, unit label) for each, once per unit form and record. A
   record the guard reads is one of its own, a run or band of the same frame
   register over a range that meets one of its own (an outcome guard over a
   run of its frame), every program record when it reads Program_all, and
   Program_all when it reads a program cell. A shared call's body is looked
   through once for each set of guard records around it; a loop's body once,
   at any of its trips (a frame record of a relocated loop stands for the
   cell of every trip, so a write of it at another trip is refused too). *)
let guard_writes lp (plan:Layer_walk.execution_plan) =
  let form_writes=Hashtbl.create 64 and written=Hashtbl.create 1024 in
  let writes_of_form fid = match Hashtbl.find_opt form_writes fid with
    | Some w -> w
    | None ->
        let f=Hashtbl.find lp.forms fid in
        let w=Array.make f.nrecords false in
        Array.iter (fun (e:Source_events.event) -> Array.iter (fun x -> w.(x)<-true) e.writes) f.events;
        Hashtbl.add form_writes fid w; w in
  let ids_written iid = match Hashtbl.find_opt written iid with
    | Some l -> l
    | None ->
        let (i:instance)=Hashtbl.find lp.instances iid in
        let f=Hashtbl.find lp.forms i.form and w=writes_of_form i.form in
        let l=ref [] in
        Array.iteri (fun k id -> if w.(f.named.(k)) then l:=id :: !l) i.records;
        Array.iteri (fun g id -> if Array.exists (fun c -> w.(c)) f.runs.(g) then l:=id :: !l) i.runs;
        Hashtbl.add written iid !l; !l in
  let guard_ids cs = List.concat_map (fun (tag,n) ->
    if tag<>guard_tag then [] else
    let l=ref [] in iter_ids (fun id -> l:=id :: !l) (Hashtbl.find lp.instances (Z.to_int n)); !l) cs
    |> List.sort_uniq compare in
  let is_run id = match lp.record_key.(id) with K_run _ -> true | _ -> false in
  let is_band id = match lp.record_key.(id) with K_band_read _ | K_band_write _ -> true | _ -> false in
  let reads_of gs =
    let ranges=List.filter_map (fun id -> if is_run id || is_band id then Some (range_of lp id) else None) gs in
    let meets id = let key,lo,hi=range_of lp id in
      List.exists (fun (key',lo',hi') -> key=key' && lo < hi' && lo' < hi) ranges in
    let all=lp.program_all >= 0 && List.mem lp.program_all gs and cell=List.exists (program_cell lp) gs in
    fun id -> List.mem id gs
      || (is_run id && meets id)
      || (is_band id && meets id)
      || (all && program_cell lp id)
      || (cell && id=lp.program_all) in
  let hits=Hashtbl.create 16 and looked=Hashtbl.create 64 and scanned=Hashtbl.create 64 in
  let rec under ((gs,reads) as g) (p:Layer_walk.execution_plan) = match p with
    | Plan_empty -> ()
    | Plan_charges cs -> List.iter (fun (tag,n) -> if tag=Unit_keys.id_tag || tag=guard_tag then begin
        let iid=Z.to_int n in
        List.iter (fun id -> if reads id then
          Hashtbl.replace hits (id,(Hashtbl.find lp.forms (Hashtbl.find lp.instances iid).form).label) ()) (ids_written iid) end) cs
    | Plan_seq (a,b) | Plan_envelope (a,b) | Plan_parallel (a,b) -> under g a; under g b
    | Plan_repeat (_,b) | Plan_parallel_repeat (_,b) -> under g b
    | Plan_shared (id,b) -> if not (Hashtbl.mem looked (id,gs)) then (Hashtbl.add looked (id,gs) (); under g b) in
  let rec scan (p:Layer_walk.execution_plan) = match p with
    | Plan_envelope (Plan_charges cs,b) when List.exists (fun (tag,_) -> tag=guard_tag) cs ->
        let gs=guard_ids cs in
        if gs<>[] then under (gs,reads_of gs) b;
        scan b
    | Plan_seq (a,b) | Plan_envelope (a,b) | Plan_parallel (a,b) -> scan a; scan b
    | Plan_repeat (_,b) | Plan_parallel_repeat (_,b) -> scan b
    | Plan_shared (id,b) -> if not (Hashtbl.mem scanned id) then (Hashtbl.add scanned id (); scan b)
    | Plan_empty | Plan_charges _ -> () in
  scan plan;
  List.sort compare (Hashtbl.fold (fun k () acc -> k::acc) hits [])

let guard_writes_text lp hits =
  String.concat "; " (List.map (fun (id,label) -> Printf.sprintf "%s writes %s" label (match lp.record_key.(id) with
    | K_program c -> Printf.sprintf "program record %d" c
    | K_wire w -> Printf.sprintf "the frame record of wire %d" w
    | K_frame (s,k) -> Printf.sprintf "frame record %d of scope %d" k s
    | K_run (o,r,lo,hi) -> Printf.sprintf "run [%d, %d) of register %d of scope %d" lo hi r o
    | K_band_read (o,r,lo,hi) -> Printf.sprintf "band read [%d, %d) of register %d of scope %d" lo hi r o
    | K_band_write (o,r,lo,hi) -> Printf.sprintf "band [%d, %d) of register %d of scope %d" lo hi r o
    | K_program_all -> "every program record")) hits)

(* Run a plan: drop the records that order nothing, refuse it when a gadget
   that calls itself would lose a dependency of its frame ([check_frames];
   generation and check both come through here), then walk it; a generator
   asked to be checked beside ([beside]) is checked as it walks. *)
let run lp (plan:Layer_walk.execution_plan) =
  let guards () = if lp.guard_writes then match guard_writes lp plan with
    | [] -> Printf.eprintf "longest path: no unit under a guard writes a record the guard reads\n%!"
    | hits -> fail ("a unit under a guard writes a record the guard reads: "^guard_writes_text lp hits) in
  let frames () =
    let calls,gadgets=check_frames lp plan in
    if calls > 0 then Printf.eprintf
      "longest path: %d calls of %s hold a call of the gadget itself; no record of the frame is used on both sides of one\n%!"
      calls (String.concat ", " gadgets) in
  Printf.eprintf "longest path: plan ready after %.0f cpu-s: %d forms, %d instances, %d records\n%!"
    (Sys.time ()) (Hashtbl.length lp.forms) (Hashtbl.length lp.instances) (Hashtbl.length lp.record_index);
  if Sys.getenv_opt "FORMALRV_HRS_PLAN_ONLY" = Some "1" then begin
    let slots=Hashtbl.fold (fun _ (i:instance) a -> a+(Hashtbl.find lp.forms i.form).nrecords) lp.instances 0 in
    let named=Hashtbl.fold (fun _ (i:instance) a -> a+Array.length i.records+Array.length i.runs) lp.instances 0 in
    let kinds=Array.make 4 0 in
    Hashtbl.iter (fun k _ -> let j=match k with K_program _ -> 0 | K_wire _ -> 1 | K_frame _ | K_run _ -> 2 | _ -> 3 in
      kinds.(j)<-kinds.(j)+1) lp.record_index;
    Printf.eprintf "PLAN STATS: %d records in instances, %d identities named in them; identities: %d program, %d wire frames, %d frame records and runs, %d bands; heap %d MB\n%!"
      slots named kinds.(0) kinds.(1) kinds.(2) kinds.(3) ((Gc.quick_stat ()).heap_words / 131072);
    (* the plan is refused here as it is before a walk *)
    ignore (drop_inert lp); compact lp; frames (); guards ();
    exit 0
  end;
  let unwritten,bands=drop_inert lp in
  Printf.eprintf "longest path: dropped %d records no unit writes and %d bands that order nothing\n%!" unwritten bands;
  compact lp;
  frames ();
  guards ();
  Hashtbl.iter (fun id _ -> lp.d_max<-imax lp.d_max (alone lp id)) lp.forms;
  if not (lp.beside && lp.mode=`Generate) then walk lp plan else begin
    (* The check beside the generation: a second domain walks the same plan
       with a checker that takes each unit's certificate from the generator
       as it is stored (waiting for it when the checker is ahead) and checks
       it as a stored one is checked. The checker has its own copies of the
       tables a walk writes (translations and the record identities they
       intern); the forms and the plan are only read. The generation goes on
       whether or not the check fails; [beside_check] holds the check's
       outcome for the caller, who compares the certificates it took with
       the stored ones. *)
    let feed={lock=Mutex.create ();made=Condition.create ();table=lp.certificates;over=false} in
    let checker={(checker_of lp) with instances=Hashtbl.copy lp.instances;scopes=Hashtbl.copy lp.scopes;
      record_key=Array.copy lp.record_key;record_scope=Array.copy lp.record_scope;record_kind=Array.copy lp.record_kind;
      feed=Some feed} in
    lp.feed<-Some feed;
    let d=Domain.spawn (fun () -> walk checker plan) in
    let generated=try Ok (walk lp plan) with e -> Error e in
    Mutex.protect feed.lock (fun () -> feed.over<-true; Condition.broadcast feed.made);
    let checked=try Ok (Domain.join d) with e -> Error e in
    lp.feed<-None;
    checker.feed<-None;
    lp.beside_check<-Some (checker,checked);
    match generated with Ok r -> r | Error e -> raise e
  end

let save lp path = Runtime_store.save lp.certificates path

(* The units a plan refers to, for a plan cache: forms, instances, their
   translations and the record identities they name. *)
type snapshot = { s_forms : (int, form) Hashtbl.t; s_instances : (int, instance) Hashtbl.t;
  s_digests : (string, int list) Hashtbl.t; s_translations : (int * int, int) Hashtbl.t;
  s_record_index : (record_key, int) Hashtbl.t; s_record_key : record_key array;
  s_record_scope : int array; s_record_kind : int array; s_scopes : (string, int) Hashtbl.t }
let snapshot lp = { s_forms=lp.forms; s_instances=lp.instances; s_digests=lp.digests; s_translations=lp.translations;
  s_record_index=lp.record_index; s_record_key=lp.record_key; s_record_scope=lp.record_scope;
  s_record_kind=lp.record_kind; s_scopes=lp.scopes }
let restore lp s =
  if Hashtbl.length lp.forms>0 || Hashtbl.length lp.instances>0 || Hashtbl.length lp.record_index>0 then
    fail "restore into a used walker";
  Hashtbl.iter (Hashtbl.replace lp.forms) s.s_forms;
  Hashtbl.iter (Hashtbl.replace lp.instances) s.s_instances;
  Hashtbl.iter (Hashtbl.replace lp.digests) s.s_digests;
  Hashtbl.iter (Hashtbl.replace lp.translations) s.s_translations;
  Hashtbl.iter (Hashtbl.replace lp.record_index) s.s_record_index;
  Hashtbl.iter (Hashtbl.replace lp.scopes) s.s_scopes;
  Hashtbl.iter (fun name scope -> if String.starts_with ~prefix:"loop:" name then Hashtbl.replace lp.loops scope ()) s.s_scopes;
  lp.record_key<-s.s_record_key; lp.record_scope<-s.s_record_scope; lp.record_kind<-s.s_record_kind;
  lp.program_all<-Option.value ~default:(-1) (Hashtbl.find_opt lp.record_index K_program_all)


let load lp path =
  Hashtbl.iter (fun k v -> Hashtbl.replace lp.certificates k v) (Runtime_store.load path)
