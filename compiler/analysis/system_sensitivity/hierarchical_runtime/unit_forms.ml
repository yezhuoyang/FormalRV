(* The longest path, unit forms: canonical events, their instances, and the marks of records. *)

open Gap_floor

(* Events are hashed over every element (the polymorphic hash reads only the
   first few, and a table write's events often agree there). *)
let hash_ints h a = Array.fold_left (fun h v -> h * 1000003 lxor v) h a land max_int

(* Compared as machine integers (polymorphic comparison would dominate). *)
let ints_equal (x : int array) (y : int array) =
  let n = Array.length x in
  n = Array.length y
  &&
  let rec go i = i < 0 || (Int.equal x.(i) y.(i) && go (i - 1)) in
  go (n - 1)

(* The unit memo: entries of a key's hash, each a form, its key and its
   result. A lookup compares a candidate's key with the unit's key computed in
   place ([apply]), so a hit builds no key array. *)
module Int_tbl = Hashtbl.Make (struct
  type t = int

  let equal = Int.equal
  let hash x = x land max_int
end)

module Unit_memo = struct
  type 'v entry = { form : int; key : int array; value : 'v }
  type 'v t = { tbl : 'v entry list Int_tbl.t; mutable size : int }

  let create n = { tbl = Int_tbl.create n; size = 0 }
  let length m = m.size

  let reset m =
    Int_tbl.reset m.tbl;
    m.size <- 0

  let find m h form equal =
    match Int_tbl.find_opt m.tbl h with
    | None -> None
    | Some l -> (
        match List.find_opt (fun e -> e.form = form && equal e.key) l with
        | Some e -> Some e.value
        | None -> None)

  let add m h form key value =
    Int_tbl.replace m.tbl h ({ form; key; value } :: Option.value ~default:[] (Int_tbl.find_opt m.tbl h));
    m.size <- m.size + 1
end

(* What a record is in the program, as the layer names it. *)
type record_id =
  | Local (* accessed by no other unit *)
  | Program of int (* one record of the program *)
  | Wire_frame of int (* the Pauli frame record of a program wire *)
  | Frame of string * int (* a record of a walked gadget's call frame *)
  | Run of string * int * int * int (* records [lo, hi) of register r of such a frame, as one *)
  | Band_read of string * int * int * int (* gadget, register, lo, hi *)
  | Band_write of string * int * int * int
  (* every program record at once (`walk wide-parities`): its write mark is the
     latest write of any program record, and every program record's write
     waits for its accesses *)
  | Program_all

type record_key =
  | K_program of int
  | K_wire of int
  | K_frame of int * int
  | K_run of int * int * int * int
  | K_band_read of int * int * int * int
  | K_band_write of int * int * int * int
  | K_program_all

(* Record kinds: marks per identity, band read, band write, run, and a record
   that orders nothing (one no unit writes; a band no band of the other
   direction overlaps). *)
let k_marks = 0
and k_band_read = 1
and k_band_write = 2
and k_run = 3
and k_dropped = 4

(* A unit form: canonical events with their durations; [global.(k)] is the
   canonical wire of its k-th program wire; records are 0 .. nrecords-1, of
   which [named] (ascending) are named one by one and each of [runs] is named
   as one; the others are local to the unit. *)
type form = {
  label : string;
  events : Prog_events.event array;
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

(* What a unit leaves: the finish on each of its wires, the latest write and
   access finish of each of its named records and runs (min_int when it has
   none), its latest finish, and the summed lifetime of its local wires. *)
type finishes = {
  exits : int array;
  record_writes : int array;
  record_accesses : int array;
  run_writes : int array;
  run_accesses : int array;
  latest : int;
  lifetime : int;
}

module IM = Map.Make (Int)

(* Marks over ranges of a frame's register: pieces lo -> (hi, write, access),
   disjoint; [repoch] is the call they belong to. *)
type range_map = { mutable repoch : int; mutable pieces : (int * int * int) IM.t }

type state = {
  mutable frontier : int array; (* ready tick of each program wire, 0 beyond *)
  mutable wmark : int array; (* per record identity: latest write finish *)
  mutable amark : int array; (* per record identity: latest access finish *)
  mutable epoch_of : int array; (* the call of its frame the marks belong to *)
  mutable epochs : int array; (* per walked gadget: the current call *)
  ranges : (int * int * int, range_map) Hashtbl.t; (* (band or run, gadget, register) *)
  mutable makespan : int;
  counts : (int, Z.t) Hashtbl.t;
}

let add_counts st ?(times = Z.one) cs =
  List.iter
    (fun (k, n) ->
      Hashtbl.replace st.counts k
        (Z.add (Z.mul times (Z.of_int n)) (Option.value ~default:Z.zero (Hashtbl.find_opt st.counts k))))
    cs

let snapshot st = Hashtbl.fold (fun k v acc -> (k, v) :: acc) st.counts []

(* The count under this key is the summed lifetime, in ticks, of the wires
   private to their unit (fresh ancillas): from the first start of an event on
   the wire to the last finish, in the certified schedule. It is carried like
   the service counts, so shared calls and skipped cycles add it too. *)
let local_wire_key = -1

(* Service counts, and the local-wire lifetime apart. *)
let split_local counts =
  ( List.remove_assoc local_wire_key counts,
    Option.value ~default:Z.zero (List.assoc_opt local_wire_key counts) )

(* counts now minus counts at a snapshot *)
let counts_since st before =
  Hashtbl.fold
    (fun k v acc ->
      let d = Z.sub v (Option.value ~default:Z.zero (List.assoc_opt k before)) in
      if Z.sign d = 0 then acc else (k, d) :: acc)
    st.counts []

let add_zcounts st ?(times = Z.one) cs =
  List.iter
    (fun (k, n) ->
      Hashtbl.replace st.counts k
        (Z.add (Z.mul times n) (Option.value ~default:Z.zero (Hashtbl.find_opt st.counts k))))
    cs

let grow a n fill =
  if n <= Array.length a then a
  else begin
    let b = Array.make (imax n (2 * Array.length a)) fill in
    Array.blit a 0 b 0 (Array.length a);
    b
  end

let ready st w = if w < Array.length st.frontier then st.frontier.(w) else 0

let set_ready st w t =
  if w < 0 then fail "a negative wire";
  if w >= Array.length st.frontier then begin
    if w > 200_000_000 then fail "a wire beyond the frontier's range";
    st.frontier <- grow st.frontier (w + 1) 0
  end;
  st.frontier.(w) <- t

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
  memo : finishes Unit_memo.t; (* relative to the unit's base *)
  certificates : (string, string) Hashtbl.t; (* Runtime_store.encode of the starts *)
  (* Record identities -> dense ids. *)
  record_index : (record_key, int) Hashtbl.t;
  mutable record_key : record_key array;
  mutable record_scope : int array; (* the gadget whose frame holds it, or -1 *)
  mutable record_kind : int array;
  scopes : (string, int) Hashtbl.t;
  loops : (int, unit) Hashtbl.t; (* the scopes that are frames of relocated loops *)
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

let create mode =
  {
    forms = Hashtbl.create 64;
    instances = Hashtbl.create 1024;
    digests = Hashtbl.create 64;
    d_max = 0;
    translations = Hashtbl.create 1024;
    memo = Unit_memo.create 4096;
    certificates = Hashtbl.create 4096;
    record_index = Hashtbl.create 4096;
    record_key = [||];
    record_scope = [||];
    record_kind = [||];
    scopes = Hashtbl.create 16;
    loops = Hashtbl.create 16;
    mode;
    applied = 0;
    memo_hits = 0;
    shared_hits = 0;
    checked = 0;
    marks_key = false;
    guard_writes = true;
    program_all = -1;
    beside = false;
    feed = None;
    beside_check = None;
  }

let intern_key lp key scope kind =
  match Hashtbl.find_opt lp.record_index key with
  | Some i -> i
  | None ->
      let i = Hashtbl.length lp.record_index in
      Hashtbl.add lp.record_index key i;
      lp.record_key <- grow lp.record_key (i + 1) (K_program 0);
      lp.record_scope <- grow lp.record_scope (i + 1) (-1);
      lp.record_kind <- grow lp.record_kind (i + 1) 0;
      lp.record_key.(i) <- key;
      lp.record_scope.(i) <- scope;
      lp.record_kind.(i) <- kind;
      i

let intern lp r =
  let scope gadget =
    match Hashtbl.find_opt lp.scopes gadget with
    | Some s -> s
    | None ->
        let s = Hashtbl.length lp.scopes in
        Hashtbl.add lp.scopes gadget s;
        if String.starts_with ~prefix:"loop:" gadget then Hashtbl.replace lp.loops s ();
        s
  in
  let range f gadget reg lo hi kind =
    if hi <= lo then fail "an empty range of records";
    let s = scope gadget in
    intern_key lp (f (s, reg, lo, hi)) s kind
  in
  match r with
  | Local -> -1
  | Program k -> intern_key lp (K_program k) (-1) k_marks
  | Wire_frame w -> intern_key lp (K_wire w) (-1) k_marks
  | Frame (gadget, k) ->
      let s = scope gadget in
      intern_key lp (K_frame (s, k)) s k_marks
  | Run (gadget, reg, lo, hi) -> range (fun (s, r, l, h) -> K_run (s, r, l, h)) gadget reg lo hi k_run
  | Band_read (gadget, reg, lo, hi) ->
      range (fun (s, r, l, h) -> K_band_read (s, r, l, h)) gadget reg lo hi k_band_read
  | Band_write (gadget, reg, lo, hi) ->
      range (fun (s, r, l, h) -> K_band_write (s, r, l, h)) gadget reg lo hi k_band_write
  | Program_all ->
      let i = intern_key lp K_program_all (-1) k_marks in
      lp.program_all <- i;
      i

(* The marks of a record: those of its frame's current call, 0 for an earlier call. *)
let epoch st s = if s < Array.length st.epochs then st.epochs.(s) else 0

let live lp st id =
  id < Array.length st.wmark
  &&
  let s = lp.record_scope.(id) in
  s < 0 || st.epoch_of.(id) = epoch st s

let wmark_of lp st id = if live lp st id then st.wmark.(id) else 0
let own_amark lp st id = if live lp st id then st.amark.(id) else 0

(* A program cell: a record of the program, or a cell of a relocated loop's
   frame (Source_cells.cell_record), which stands for the program cell of its
   trip. Program_all reads every program cell, so its marks join those of both:
   a relocated loop then needs no walking trip by trip to be exact under a wide
   parity (`walk wide-parities`). *)
let program_cell lp id =
  match lp.record_key.(id) with K_program _ -> true | K_frame (s, _) -> Hashtbl.mem lp.loops s | _ -> false

(* A program cell's write also waits for every access of Program_all. *)
let amark_of lp st id =
  let a = own_amark lp st id in
  if lp.program_all < 0 then a else if program_cell lp id then imax a (own_amark lp st lp.program_all) else a

(* Raise a record's marks to at least [w] (write) and [a] (access). *)
let raise_marks lp st id w a =
  if id >= Array.length st.wmark then begin
    st.wmark <- grow st.wmark (id + 1) 0;
    st.amark <- grow st.amark (id + 1) 0;
    st.epoch_of <- grow st.epoch_of (id + 1) 0
  end;
  let s = lp.record_scope.(id) in
  if s >= 0 && st.epoch_of.(id) <> epoch st s then begin
    st.wmark.(id) <- 0;
    st.amark.(id) <- 0;
    st.epoch_of.(id) <- epoch st s
  end;
  if w > st.wmark.(id) then st.wmark.(id) <- w;
  if a > st.amark.(id) then st.amark.(id) <- a

(* A call of a walked gadget starts its frame afresh. *)
let enter_scope st s =
  st.epochs <- grow st.epochs (s + 1) 0;
  st.epochs.(s) <- st.epochs.(s) + 1

(* Ranges: the bands and runs of a frame's register. *)
let range_of lp id =
  match lp.record_key.(id) with
  | K_band_read (s, reg, lo, hi) | K_band_write (s, reg, lo, hi) -> ((0, s, reg), lo, hi)
  | K_run (s, reg, lo, hi) -> ((1, s, reg), lo, hi)
  | _ -> fail "not a range"

let range_map st ((_, s, _) as key) =
  let e = epoch st s in
  match Hashtbl.find_opt st.ranges key with
  | Some m ->
      if m.repoch <> e then (
        m.repoch <- e;
        m.pieces <- IM.empty);
      m
  | None ->
      let m = { repoch = e; pieces = IM.empty } in
      Hashtbl.add st.ranges key m;
      m

let overlapping m lo hi =
  let first = match IM.find_last_opt (fun k -> k <= lo) m.pieces with Some (k, _) -> k | None -> lo in
  List.of_seq
    (Seq.filter
       (fun (_, (h, _, _)) -> h > lo)
       (Seq.take_while (fun (k, _) -> k < hi) (IM.to_seq_from first m.pieces)))

(* The latest write and access finishes over [lo, hi), 0 where none was. *)
let range_max m lo hi =
  List.fold_left (fun (w, a) (_, (_, v, x)) -> (imax w v, imax a x)) (0, 0) (overlapping m lo hi)

(* Rewrite [lo, hi): [g (Some marks)] for a marked piece, [g None] for an
   unmarked gap (None leaves it unmarked). *)
let range_remap m lo hi (g : (int * int) option -> (int * int) option) =
  let old = overlapping m lo hi in
  let p = List.fold_left (fun p (k, _) -> IM.remove k p) m.pieces old in
  let p =
    List.fold_left
      (fun p (k, (h, v, x)) ->
        let p = if k < lo then IM.add k (lo, v, x) p else p in
        if h > hi then IM.add hi (h, v, x) p else p)
      p old
  in
  let put p a b v = match v with Some (v, x) when a < b -> IM.add a (b, v, x) p | _ -> p in
  let p, cursor =
    List.fold_left
      (fun (p, cursor) (k, (h, v, x)) ->
        let a = imax k lo and b = imin h hi in
        let p = put p cursor a (g None) in
        (put p a b (g (Some (v, x))), b))
      (p, lo) old
  in
  m.pieces <- put p cursor hi (g None)

let range_raise lp st id w a =
  let key, lo, hi = range_of lp id in
  range_remap (range_map st key) lo hi (fun v ->
      let v, x = Option.value ~default:(0, 0) v in
      Some (imax v w, imax x a))

(* A record's marks as a unit entering now sees them: a band read sees the
   latest write of its bits, a band write nothing. *)
let marks_of lp st id =
  match lp.record_kind.(id) with
  | 0 -> (wmark_of lp st id, amark_of lp st id)
  | 1 ->
      let key, lo, hi = range_of lp id in
      let w, _ = range_max (range_map st key) lo hi in
      (w, w)
  | 3 ->
      let key, lo, hi = range_of lp id in
      range_max (range_map st key) lo hi
  | _ -> (0, 0)

(* A unit's finishes on a record: a band write marks its bits, a run all of its
   records, a record its own marks; a band read leaves nothing. *)
let record_finish lp st id w a =
  match lp.record_kind.(id) with
  | 0 ->
      raise_marks lp st id w a;
      (* a program cell's write is a write of Program_all *)
      if lp.program_all >= 0 && w <> min_int && program_cell lp id then raise_marks lp st lp.program_all w 0
  | 2 -> if w <> min_int then range_raise lp st id w w
  | 3 -> range_raise lp st id w a
  | _ -> ()

(* Canonical events are shared: equal events of every form are one value (a
   table write's frames repeat the same event thousands of times). Sharing
   changes no event, only how many copies the walker holds. *)
module Event_key = Hashtbl.Make (struct
  type t = Prog_events.event

  let equal (a : t) (b : t) =
    a.service = b.service && String.equal a.gate b.gate && ints_equal a.quantum b.quantum
    && ints_equal a.reads b.reads && ints_equal a.writes b.writes

  let hash (e : t) =
    hash_ints (hash_ints (hash_ints (Hashtbl.hash (e.gate, e.service)) e.quantum) e.reads) e.writes
end)

let shared_events : Prog_events.event Event_key.t = Event_key.create 4096

let share (e : Prog_events.event) =
  match Event_key.find_opt shared_events e with
  | Some x -> x
  | None ->
      Event_key.add shared_events e e;
      e

(* FORMALRV_HRS_TRACE=1: a line per new unit form. *)
let trace_forms = Sys.getenv_opt "FORMALRV_HRS_TRACE" = Some "1"

(* The events of a unit with wires renamed in order of first use (data and
   ancilla wires keep their parity) and records renamed likewise. The
   scheduler and the checker compare wires and records only for equality and
   classify a wire by its parity, so two units with equal forms have equal
   schedules from every entry state. *)
(* Also returns the wires and the records of the unit: (canonical, original)
   pairs; canonical records are 0, 1, ... in order of first use. *)
let canonical_events_with_names (events : Prog_events.event array) =
  let wires = Hashtbl.create 256 and records = Hashtbl.create 256 and next = [| 0; 1 |] in
  let wire q =
    match Hashtbl.find_opt wires q with
    | Some c -> c
    | None ->
        let k = q land 1 in
        let c = next.(k) in
        next.(k) <- c + 2;
        Hashtbl.add wires q c;
        c
  in
  let record r =
    match Hashtbl.find_opt records r with
    | Some c -> c
    | None ->
        let c = Hashtbl.length records in
        Hashtbl.add records r c;
        c
  in
  let canon =
    Array.map
      (fun (e : Prog_events.event) ->
        let quantum = Array.map wire e.quantum in
        let reads = Array.map record e.reads in
        let writes = Array.map record e.writes in
        { e with quantum; reads; writes })
      events
  in
  ( canon,
    Hashtbl.fold (fun q c acc -> (c, q) :: acc) wires [],
    Hashtbl.fold (fun r c acc -> (c, r) :: acc) records [] )

(* Register an instance from its extracted events (actual wires and records),
   classified services and the layer's durations. [is_local] marks wires
   private to the unit; [record_id] names each record (by default every record
   is a program record). Which records are named, and how they group into
   runs, is part of the form. Returns the instance id. *)
(* [positions] receives, for each record of the events that is named one by
   one, its place among the instance's records ([with_records]). *)
let register ?(record_id = fun r -> Program r) ?positions lp ~label ~(durations : int array) ~is_local
    (events : Prog_events.event array) =
  if Array.length durations <> Array.length events then fail ("durations do not cover " ^ label);
  if Array.exists (fun d -> d < 0) durations then fail ("negative duration in " ^ label);
  let canon, pairs, record_pairs = canonical_events_with_names events in
  let canon = Array.map share canon in
  let pairs = List.sort compare (List.filter (fun (_, q) -> not (is_local q)) pairs) in
  let globals = Array.of_list (List.map fst pairs) and wires = Array.of_list (List.map snd pairs) in
  let nrecords = List.length record_pairs in
  let one = ref [] and groups = Hashtbl.create 8 in
  List.iter
    (fun (c, r) ->
      match record_id r with
      | Local -> ()
      | Run _ as x ->
          let id = intern lp x in
          Hashtbl.replace groups id (c :: Option.value ~default:[] (Hashtbl.find_opt groups id))
      | x -> one := (c, intern lp x) :: !one)
    record_pairs;
  let one = List.sort compare !one in
  let named = Array.of_list (List.map fst one) and records = Array.of_list (List.map snd one) in
  (match positions with
  | None -> ()
  | Some t ->
      let place = Hashtbl.create (Array.length named) in
      Array.iteri (fun i c -> Hashtbl.replace place c i) named;
      List.iter
        (fun (c, r) -> match Hashtbl.find_opt place c with Some i -> Hashtbl.replace t r i | None -> ())
        record_pairs);
  let groups =
    List.sort compare
      (Hashtbl.fold
         (fun id cs acc ->
           let cs = List.sort Int.compare cs in
           (List.hd cs, id, Array.of_list cs) :: acc)
         groups [])
  in
  let runs = Array.of_list (List.map (fun (_, _, cs) -> cs) groups)
  and run_ids = Array.of_list (List.map (fun (_, id, _) -> id) groups) in
  (* Two records of one unit never share an identity: their order inside the
     unit would go unseen. (A band may be named by several: its writes wait
     for nothing, and its reads for the earlier units only.) *)
  let single = Array.of_list (List.filter (fun i -> lp.record_kind.(i) = k_marks) (Array.to_list records)) in
  Array.sort Int.compare single;
  for i = 1 to Array.length single - 1 do
    if single.(i) = single.(i - 1) then fail ("two records of a unit of " ^ label ^ " are named alike")
  done;
  let digest = Digest.string (Marshal.to_string (label, canon, globals, named, runs) []) in
  let same = Option.value ~default:[] (Hashtbl.find_opt lp.digests digest) in
  let form =
    match
      List.find_opt
        (fun id ->
          let f = Hashtbl.find lp.forms id in
          f.label = label && f.events = canon && f.globals = globals && f.dur = durations && f.named = named
          && f.runs = runs)
        same
    with
    | Some id -> id
    | None ->
        let id = Hashtbl.length lp.forms + 1 in
        Hashtbl.add lp.forms id
          {
            label;
            events = canon;
            dur = durations;
            globals;
            nrecords;
            named;
            runs;
            service_counts =
              (let h = Hashtbl.create 8 in
               Array.iter
                 (fun (e : Prog_events.event) ->
                   Hashtbl.replace h e.service (1 + Option.value ~default:0 (Hashtbl.find_opt h e.service)))
                 canon;
               Hashtbl.fold (fun k v acc -> (k, v) :: acc) h []);
            digest =
              Digest.to_hex
                (Digest.string (Marshal.to_string (label, canon, globals, durations, named, runs) []));
            alone = -1;
          };
        Hashtbl.replace lp.digests digest (id :: same);
        if trace_forms then
          Printf.eprintf
            "form %d (%s): %d events, %d program wires, %d records (%d named, %d runs), %d shared events in \
             all\n\
             %!"
            id label (Array.length canon) (Array.length globals) nrecords (Array.length named)
            (Array.length runs) (Event_key.length shared_events);
        id
  in
  let iid = Hashtbl.length lp.instances + 1 in
  Hashtbl.add lp.instances iid { form; wires; records; runs = run_ids };
  iid

(* The instance [iid] with every program wire moved by [d], and the frame
   records of its wires with them: a unit placed by a translation is extracted
   once and moved (Lean: depsOK_shift, valid_relabel). *)
let translate lp iid d =
  if d = 0 then iid
  else
    match Hashtbl.find_opt lp.translations (iid, d) with
    | Some j -> j
    | None ->
        let i = Hashtbl.find lp.instances iid in
        if Array.exists (fun w -> w + d < 0) i.wires then fail "a translation below wire 0";
        let records =
          Array.map
            (fun id ->
              match lp.record_key.(id) with
              | K_wire w ->
                  if w + d < 0 then fail "a translation below wire 0";
                  intern lp (Wire_frame (w + d))
              | _ -> id)
            i.records
        in
        let j = Hashtbl.length lp.instances + 1 in
        Hashtbl.add lp.instances j { i with wires = Array.map (fun w -> w + d) i.wires; records };
        Hashtbl.add lp.translations (iid, d) j;
        j

(* The instance [iid] with every program wire renamed by the injective [f], and
   the frame records of its wires with them: a QEC run extracted once is placed
   on the blocks of another (Lean: valid_relabel). *)
let relabel lp iid f =
  let i = Hashtbl.find lp.instances iid in
  let wires = Array.map f i.wires in
  let sorted = Array.copy wires in
  Array.sort Int.compare sorted;
  for k = 1 to Array.length sorted - 1 do
    if sorted.(k) = sorted.(k - 1) then fail "a relabelling that merges two wires"
  done;
  let records =
    Array.map
      (fun id -> match lp.record_key.(id) with K_wire w -> intern lp (Wire_frame (f w)) | _ -> id)
      i.records
  in
  let j = Hashtbl.length lp.instances + 1 in
  Hashtbl.add lp.instances j { i with wires; records };
  j

(* The instance [iid] with the records at the given places named anew: a unit
   extracted once is placed on the source cells of another call. Two records
   of the instance must not become one: their order inside the unit is not in
   its events. *)
let with_records lp iid (changes : (int * record_id) list) =
  let i = Hashtbl.find lp.instances iid in
  let records = Array.copy i.records in
  List.iter (fun (place, x) -> records.(place) <- intern lp x) changes;
  let single = Array.of_list (List.filter (fun r -> lp.record_kind.(r) = k_marks) (Array.to_list records)) in
  Array.sort Int.compare single;
  for k = 1 to Array.length single - 1 do
    if single.(k) = single.(k - 1) then raise (Named_alike (Hashtbl.find lp.forms i.form).label)
  done;
  let j = Hashtbl.length lp.instances + 1 in
  Hashtbl.add lp.instances j { i with records };
  j
