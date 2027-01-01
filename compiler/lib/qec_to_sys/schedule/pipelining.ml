(* P6 schedule, the pitch at which the trips of a loop overlap. *)

open Gexpr
open Sysc_ir
module S = Sys_ast
module M = Sysc_machine
open Service_demand
open Dependences
open Service_load
open Schedule_profile
open Span_bounds
open Footprints
open Packed_items
open Loop_windows
open Conflicts

(* `memory-tails`: the tail of one trip of a placed segment: its items' changes of live ancillas,
   a call that opens ancillas by its callee's tail (`call_events`) instead of its box. *)
let trip_tail (seg : placed list) : (int * int) list =
  tail_of_events
    (List.concat_map
       (fun x ->
         match x.p_item with
         | SCall pk when x.p_dl > 0 && x.p_dur > 0 -> call_events pk.pname x.p_t pk.pspan x.p_dl
         | SCall _ when x.p_dl < 0 && x.p_dur = 0 -> []
         | _ -> if x.p_dl <> 0 then [ (x.p_t, x.p_dl) ] else [])
       seg)

(* `memory-tails`: the tail of a scheduled unit, read from its listing: a request, a release and a
   factory's workspace at its time, a call as `call_events`, a loop of a literal count and period
   as its trips, a guard's body as taken.  None when a statement that holds ancillas has a time,
   a count or a span that is not a number, when a `case` arm holds ancillas, or when a loop's
   trips are too many to write out. *)
let unit_tail ctx (body : S.prog) : (int * int) list option =
  let exception Unknown in
  let sites (ss : S.site list) : int =
    List.fold_left
      (fun acc (s : S.site) ->
        match s.S.shi with
        | None -> acc + 1
        | Some h -> (
            match lit (fold (Sub (h, s.S.sidx))) with Some d -> acc + d + 1 | None -> raise Unknown))
      0 ss
  in
  let rec go acc : S.prog list -> (int * int) list = function
    | [] -> acc
    | S.Skip :: rest -> go acc rest
    | S.Seq (a, b) :: rest -> go acc (a :: b :: rest)
    | S.Op o :: rest ->
        let at () = match lit o.S.at with Some t -> t | None -> raise Unknown in
        let ev =
          match o.S.kind with
          | S.RequestAncilla n -> ( match lit n with Some k -> [ (at (), k) ] | None -> raise Unknown)
          | S.ReleaseAncilla n -> ( match lit n with Some k -> [ (at (), -k) ] | None -> raise Unknown)
          | S.RequestMagic _ ->
              let w = sites o.S.work in
              if w = 0 then [] else [ (at (), w) ]
          | _ -> []
        in
        go (ev @ acc) rest
    | S.Call (name, _, at) :: rest -> (
        let n = match Hashtbl.find_opt live_peaks name with Some (Some pk) -> pk | _ -> raise Unknown in
        if n = 0 then go acc rest
        else
          match (lit at, Option.bind (Hashtbl.find_opt ctx.spans name) lit) with
          | Some t, Some span -> go (call_events name t span n @ acc) rest
          | _ -> raise Unknown)
    | S.ForRange (_, lo, hi, per, b) :: rest -> (
        let one = go [] [ b ] in
        if one = [] then go acc rest
        else
          match (lit (fold (Sub (hi, lo))), lit per) with
          | Some n, Some p when n >= 0 && n * List.length one <= 4096 ->
              go
                (List.concat (List.init n (fun j -> List.map (fun (t, d) -> (t + (j * p), d)) one)) @ acc)
                rest
          | _ -> raise Unknown)
    | (S.Guard (_, b) | S.GuardNot (_, b)) :: rest -> go (go [] [ b ] @ acc) rest
    | S.Case (_, arms) :: rest ->
        if List.for_all (fun (_, b) -> go [] [ b ] = []) arms then go acc rest else raise Unknown
  in
  match go [] [ body ] with ev -> Some (tail_of_events ev) | exception Unknown -> None

(* `reserve-maintenance`: the maintenance the VM charges the `patch` requests of a segment of
   [span] ns whose items start at the given times, as timed loads (start, duration, services, 0):
   a request's blocks of [block] qubits at [load] each, from the request to the first later
   release of its base (to [span] when there is none).  With whether a request's size is not a
   number (it is left out) and the blocks still held at [span]. *)
(* The times of the `patch` releases (or, [requests], requests) of each base among [xs], the base
   folded once, each list in the order of [xs] *)
let release_times ?(requests = false) (xs : (item * int) list) : (idx, int list) Hashtbl.t =
  let h = Hashtbl.create 16 in
  List.iter
    (fun (it, u) ->
      match it with
      | SOp (RelA (b, _, true), _) when not requests ->
          let k = fold b in
          Hashtbl.replace h k (u :: Option.value ~default:[] (Hashtbl.find_opt h k))
      | SOp (ReqA (b, _, true), _) when requests ->
          let k = fold b in
          Hashtbl.replace h k (u :: Option.value ~default:[] (Hashtbl.find_opt h k))
      | _ -> ())
    (List.rev xs);
  h

let request_holds ~(block : int) ~(load : int array) (span : int) (xs : (item * int) list) :
    (int * int * int array * int) list * bool * int =
  let symbolic = ref false and open_blocks = ref 0 in
  (* each release's base folded once: the times of the releases of each base, in the order of
     [xs] (a scan of [xs] per request, folding at every comparison, is quadratic per segment) *)
  let releases = release_times xs in
  let held =
    List.filter_map
      (fun (it, t) ->
        match it with
        | SOp (ReqA (base, n, true), _) -> (
            match lit n with
            | Some k ->
                let blocks = (k + block - 1) / block in
                let until =
                  match
                    List.find_opt
                      (fun u -> u >= t)
                      (Option.value ~default:[] (Hashtbl.find_opt releases (fold base)))
                  with
                  | Some u -> u
                  | None ->
                      open_blocks := !open_blocks + blocks;
                      span
                in
                if until > t then Some (t, until - t, Array.map (fun v -> v * blocks) load, 0) else None
            | None ->
                symbolic := true;
                None)
        | _ -> None)
      xs
  in
  (held, !symbolic, !open_blocks)

(* Do the superposed trips (starts 0, P, 2P, ...) fit every service and the budget? *)
let superposed ?(count : int option) (seg : placed list) (p : int) (span : int) :
    (int * int * int array * int) list =
  (* a trip's decoders from its windows (`fits_lead`), which may open before the trip; and no more
     trips than the loop has (its literal [count]), as the VM counts them.  One trip's peaks are
     read with [count] 1: trips one span apart overlap through their windows, and
     superposed they would make one cell decode's peak ten decoders (Gidney2025's `gLoop1`: its
     289 cell decodes 2,197 ns apart instead of 22) *)
  let lead = seg_lead seg in
  let trips = ((span + lead + p - 1) / p) + 1 in
  let trips = match count with Some c when c >= 1 -> min c trips | _ -> trips in
  (* `reserve-maintenance`: the maintenance of each patch the trip holds, while it holds it *)
  let patches =
    match !patch_maintenance with
    | None -> []
    | Some (block, load) ->
        let held, _, _ = request_holds ~block ~load span (List.map (fun x -> (x.p_item, x.p_t)) seg) in
        held
  in
  List.concat
    (List.init trips (fun k ->
         List.concat_map
           (fun x ->
             let l = if x.p_d.(2) > 0 then item_lead x.p_item else 0 in
             if l = 0 then [ (x.p_t + (k * p), x.p_dur, x.p_d, x.p_dl) ]
             else
               let dec, rest = decoder_part x.p_d in
               [ (x.p_t - l + (k * p), x.p_dur + l, dec, 0); (x.p_t + (k * p), x.p_dur, rest, x.p_dl) ])
           seg
         @ List.map (fun (t, dur, d, dl) -> (t + (k * p), dur, d, dl)) patches))

(* One trip's peak of every service (the trips placed from 0, `superposed ~count:1 seg span span`). *)
let trip_peaks (one : (int * int * int array * int) list) : int array =
  Array.init M.n_services (fun i ->
      let ev =
        List.concat_map
          (fun (t, dur, d, _) -> if dur > 0 && d.(i) > 0 then [ (t, d.(i)); (t + dur, -d.(i)) ] else [])
          one
      in
      let ev = List.sort (fun (t, a) (u, b) -> if t <> u then compare t u else compare a b) ev in
      snd
        (List.fold_left
           (fun (l, m) (_, x) ->
             let l = l + x in
             (l, max m l))
           (0, 0) ev))

let loads_fit (cap : int array) ~(budget : int option) (timed : (int * int * int array * int) list) : bool =
  let ok = ref true in
  for i = 0 to M.n_services - 1 do
    let ev =
      List.concat_map
        (fun (t, dur, d, _) -> if dur > 0 && d.(i) > 0 then [ (t, d.(i)); (t + dur, -d.(i)) ] else [])
        timed
    in
    (* ends before starts at one instant *)
    let ev = List.sort (fun (t, a) (u, b) -> if t <> u then compare t u else compare a b) ev in
    ignore
      (List.fold_left
         (fun l (_, x) ->
           let l = l + x in
           if l > cap.(i) then ok := false;
           l)
         0 ev)
  done;
  (match budget with
  | None -> ()
  | Some b ->
      let ev =
        List.sort compare
          (List.filter_map (fun (t, _, _, dl) -> if dl <> 0 then Some (t, dl) else None) timed)
      in
      ignore
        (List.fold_left
           (fun l (_, x) ->
             let l = l + x in
             if l > b then ok := false;
             l)
           0 ev));
  !ok

(* Each unit's frame facts (set by the driver from P5's record extents): its invented syndrome
   and record frames lie above its `.qec` frames' extents (Sysc_alloc places the program's
   invented frames after the `.qec` extents, and every call passes a callee frames inside its
   caller's), so an invented band never meets a `.qec` band. *)
let frame_facts : (string, (string * string * idx) list) Hashtbl.t = Hashtbl.create 64

(* The frame facts of the unit being scheduled, as expressions: re-derived whenever more facts
   come into force (a loop's range, a pipelined trip's existence), since a monus in an extent,
   `78624 * (n - 1)`, is linear only once the facts show that it does not truncate. *)
let current_frames : (string * string * idx) list ref = ref []

let frames_now () : Linear_facts.form list =
  List.map
    (fun (inv, qec, ext) ->
      Linear_facts.fsub (Linear_bounds.form_of (Var inv))
        (Linear_facts.fadd (Linear_bounds.form_of (Var qec)) (Linear_bounds.form_of ext)))
    !current_frames

(* The loop indices in scope (the terms a quantified clause is instantiated at). *)
let binders_in_scope : idx list ref = ref []

(* facts, then the frame facts re-derived under them, then the unit's quantified clauses
   instantiated at the indices in scope *)
(* `reuse-instances` (off unless named): an instance of a quantified or conditional clause is
   derived once on the way in, in the outermost scope where its bounds and premise are proved; the
   scopes inside keep its facts (they are in force there) and do not derive it again under their
   richer facts.  Sound (each fact is the clause at a valid assignment); a form it would linearize
   further inside stays the outer one.  Without it Pinnacle's pnReverseStep (74 clauses) derives
   every instance again at every nested scope: most of its 3 hours of P6. *)
let reuse_instances = ref false
let instantiated : (int * idx list, unit) Hashtbl.t = Hashtbl.create 64

let with_more_facts ?(frames = true) ?(terms = []) (ge : Linear_facts.form list) (k : unit -> 'a) : 'a =
  let saved = !binders_in_scope and added = ref [] in
  binders_in_scope := terms @ saved;
  Fun.protect ~finally:(fun () ->
      binders_in_scope := saved;
      List.iter (Hashtbl.remove instantiated) !added)
  @@ fun () ->
  Linear_bounds.with_facts ~ge (fun () ->
      Linear_bounds.with_facts
        ~ge:(if frames then frames_now () else [])
        (fun () ->
          let qg, qn =
            if !Conditional_facts.quantified = [] then ([], [])
            else if !reuse_instances then
              Conditional_facts.instances ~seen:(Hashtbl.mem instantiated)
                ~note:(fun key ->
                  if not (Hashtbl.mem instantiated key) then begin
                    Hashtbl.replace instantiated key ();
                    added := key :: !added
                  end)
                !binders_in_scope
            else Conditional_facts.instances !binders_in_scope
          in
          Linear_bounds.with_facts ~ge:qg ~ne:qn k))

(* What the pipeliner found: the pitch, whether no two trips conflict at any distance, and the
   most trips whose peaks fit every service and the budget together (max_int: no bound). *)
type piped = { pitch : int; free : bool; most : int }

(* The most items of a loop's body the pipeliner takes.  It compares the items of two trips pair by
   pair, so its work grows with the square of this number; a body above it keeps one trip after
   another.  Optimization `wide-loops` (off unless named) raises it from 256 to 1,024: the AND of
   Gidney2025's power product is 496 items (a magic state, three merges with their rounds and
   decodes, the corrections), and its trips, which wait 150 us each for a state of their own,
   otherwise run one after another. *)
let wide_loops = ref false
let pipeline_items () = if !wide_loops then 1024 else 256

let pipeline ctx ~(budget : int option) (v : string) (lo : idx) (hi : idx) (seg : placed list) (span : int) :
    piped option =
  let arr = Array.of_list seg in
  let n = Array.length arr in
  let ptrace =
    match Sys.getenv_opt "SYSC_PIPE_TRACE" with
    | Some n -> List.mem !current_unit (String.split_on_char '+' n)
    | None -> false
  in
  if ptrace then
    Printf.eprintf "[pipe] %s: loop %s: %d items, span %d, dl %d\n%!" !current_unit v n span
      (List.fold_left (fun a x -> a + x.p_dl) 0 seg);
  if n = 0 || n > pipeline_items () || span <= 1 || List.fold_left (fun a x -> a + x.p_dl) 0 seg <> 0 then
    None
  else begin
    (* trips compared in the offset w = v - lo >= 0: an address `c*(v - lo)` is a
       truncated subtraction, opaque to the linear forms until v is written lo + w *)
    let w = Var "rv_pipetrip" in
    let at d = [ (v, fold (Add (Add (lo, w), Lit d))) ] in
    (* the trips compared both exist: lo + w + d < hi (w, and a distance's fresh natural, are
       naturals), a fact for the disjointness prover *)
    let exists_at (d : idx) =
      [
        Linear_facts.fsub (Linear_bounds.below_form hi)
          (Linear_facts.fadd (Linear_bounds.form_of (fold (Add (Add (lo, w), d)))) ([], 1));
      ]
      @ Linear_bounds.choice_facts lo @ Linear_bounds.choice_facts hi
    in
    (* the base trip's accesses, taken under the facts of the comparison at hand *)
    let base_accs () = Array.map (fun x -> item_accesses ctx ~shift:(at 0) x.p_item) arr in
    let memo = Hashtbl.create 8 in
    (* In a family loop, a data access that moves with the binder is to the trip's member
       block (the only binder-dependent data a family loop body touches), and members are
       distinct blocks. *)
    let family = Hashtbl.mem Expand_checks.family_binders v in
    let moved =
      if not family then [||]
      else
        Array.map
          (fun x ->
            let a0 = Array.of_list (item_accesses ctx ~shift:(at 0) x.p_item)
            and a1 = Array.of_list (item_accesses ctx ~shift:(at 1) x.p_item) in
            Array.mapi (fun p (y : access) -> y.space = "data" && p < Array.length a1 && a1.(p).sp <> y.sp) a0)
          arr
    in
    let member i p = family && i < Array.length moved && p < Array.length moved.(i) && moved.(i).(p) in
    (* Trips at every distance at once: the index advanced by 1 + e, e a fresh natural.  A
       pair of items proved apart there is apart at every literal distance d >= 1 (the
       instance e = d - 1, whose facts are an instance of these), so `need d` examines only
       the other pairs: one pass over all pairs instead of one per distance (at one per distance
       a fused family loop of 200 items spends hours here, F56). *)
    let book0 x = x.p_dur = 0 && match x.p_item with SCall _ | SLoop _ -> true | _ -> false in
    (* A packed guard is the read of its selector and then its body (`selector_reads`): against
       an earlier trip it starts at its read.  Otherwise a guard that conflicts with the
       earlier trip's guard would follow it at the body's length, its read inside the earlier
       body: trips that overlap by one read, which the trip check then has to compare (F67). *)
    let from =
      let read, _ = selector_reads (Array.map (fun x -> if book0 x then None else Some x.p_item) arr) in
      Array.mapi (fun j y -> if read.(j) >= 0 then min y.p_t arr.(read.(j)).p_t else y.p_t) arr
    in
    let suspect : Bitmat.t Lazy.t =
      lazy
        ( prof "pipeline all_free" @@ fun () ->
          with_more_facts
            ~terms:[ fold (Add (lo, w)); fold (Add (Add (lo, w), Add (Var "rv_pipedist", Lit 1))) ]
            (exists_at (Add (Var "rv_pipedist", Lit 1)))
          @@ fun () ->
          let base_acc = prof "pipeline all_free base" base_accs in
          let at_any = [ (v, fold (Add (Add (lo, w), Add (Var "rv_pipedist", Lit 1)))) ] in
          let sh =
            prof "pipeline all_free shifted" (fun () ->
                Array.map (fun x -> item_accesses ctx ~shift:at_any x.p_item) arr)
          in
          (* every pair at once: `conflict ~member_a:(member i) ~member_b:(member j)` of the base
          trip's item i and the shifted trip's item j, a bookkeeping entry on either side
          meeting nothing (F56/F62: these pairs, each access against each, cost hours) *)
          let skip i = book0 arr.(i) in
          prof "pipeline all_free matrix" @@ fun () ->
          conflict_matrix ~member_a:member ~member_b:member ~skip_a:skip ~skip_b:skip base_acc sh )
    in
    (* the least d*P over every conflicting pair at distance d *)
    let need d =
      match Hashtbl.find_opt memo d with
      | Some r -> r
      | None when !frames_only_loop || Expand_checks.trips_independent v -> 0
      (* no pair that can meet at any distance overlaps in time: nothing to read (F56) *)
      | None
        when let sus = Lazy.force suspect and n = Array.length arr in
             let rec row i = i < n && (col i 0 || row (i + 1))
             and col i j = j < n && ((Bitmat.get sus i j && arr.(i).p_end - from.(j) > 0) || col i (j + 1)) in
             not (row 0) ->
          Hashtbl.replace memo d 0;
          0
      | None ->
          prof "pipeline need" @@ fun () ->
          with_more_facts ~terms:[ fold (Add (lo, w)); fold (Add (Add (lo, w), Lit d)) ] (exists_at (Lit d))
          @@ fun () ->
          (* each item's accesses at the base trip and at trip + d, read only for the items of a
             suspect pair (F56: reading every item at every distance is the cost) *)
          let base_c = Array.make (Array.length arr) None and sh_c = Array.make (Array.length arr) None in
          let lazy_get cache shift i =
            match cache.(i) with
            | Some a -> a
            | None ->
                let a = item_accesses ctx ~shift arr.(i).p_item in
                cache.(i) <- Some a;
                a
          in
          let base_acc = Array.init (Array.length arr) (fun i -> lazy (lazy_get base_c (at 0) i))
          and sh = Array.init (Array.length arr) (fun i -> lazy (lazy_get sh_c (at d) i)) in
          let m = ref 0 in
          (* a packed call's release entry (zero duration) only carries its live count; the
             call's own entry holds its accesses over the whole window *)
          let book x = x.p_dur = 0 && match x.p_item with SCall _ | SLoop _ -> true | _ -> false in
          (* a packed call's access p is used only within its port window; a packed guard's, with
             `guard-windows`, within its window *)
          let win x =
            match x.p_item with
            | SCall pk -> Hashtbl.find_opt windows pk.pname
            | SLoop lp -> lp.lwin
            | SOp _ -> None
          in
          (* pairs in decreasing order of the most they can need, x's end minus y's start (a
             windowed access ends no later and starts no earlier; a guard starts at its read,
             `from`), so that the first pairs that conflict settle m and the rest are skipped
             by the test below: the same m *)
          let visit (i : int) (j : int) =
            let x = arr.(i) and y = arr.(j) in
            if
              (not (book x))
              && (not (book y))
              && x.p_end - from.(j) > !m
              && Bitmat.get (Lazy.force suspect) i j
            then begin
              let wx = win x and wy = win y in
              if wx = None && wy = None then begin
                if
                  conflict ~member_a:(member i) ~member_b:(member j)
                    (Lazy.force base_acc.(i))
                    (Lazy.force sh.(j))
                then begin
                  m := x.p_end - from.(j);
                  if ptrace then begin
                    let show (a : access) =
                      Printf.sprintf "%s%s[%s%+d, len %s]"
                        (if a.write then "w " else "r ")
                        a.space a.sp.Linear_terms.sig_ a.sp.Linear_terms.lo
                        (match a.sp.Linear_terms.len with Some n -> string_of_int n | None -> "?")
                    in
                    let found = ref 0 in
                    List.iter
                      (fun (a : access) ->
                        List.iter
                          (fun (b : access) ->
                            if
                              !found < 3 && a.space = b.space && (a.write || b.write)
                              && Address_separation.may_overlap a.sp b.sp
                            then begin
                              incr found;
                              Printf.eprintf "[pipe] %s: loop %s d=%d: item %d vs %d: %s  ~  %s\n%!"
                                !current_unit v d i j (show a) (show b)
                            end)
                          (Lazy.force sh.(j)))
                      (Lazy.force base_acc.(i))
                  end
                end
              end
              else begin
                (* windowed accesses: the pair's own window bounds first (cheap), the overlap
                   prover only for a pair that could raise m, and stop once m reaches the most
                   this pair of items can give, x's end less y's start (F62: a fan helper's
                   thousands of accesses, every pair through the prover, 1,450 s per loop) *)
                let cap = x.p_end - from.(j) in
                let exception Capped in
                try
                  List.iteri
                    (fun p (a : access) ->
                      List.iteri
                        (fun q (b : access) ->
                          if a.space = b.space && (a.write || b.write) then begin
                            let xe =
                              match wx with
                              | Some w when p < Array.length w -> x.p_t + snd w.(p)
                              | _ -> x.p_end
                            in
                            (* a window that opens with its item opens where the item does: a guard at
                         its read (`from`) *)
                            let ys =
                              match wy with
                              | Some w when q < Array.length w && fst w.(q) > 0 -> y.p_t + fst w.(q)
                              | _ -> from.(j)
                            in
                            if
                              xe - ys > !m
                              && (not (member i p && member j q))
                              && Address_separation.may_overlap a.sp b.sp
                            then begin
                              m := xe - ys;
                              if ptrace then begin
                                let show (a : access) =
                                  Printf.sprintf "%s%s[%s%+d, len %s]"
                                    (if a.write then "w " else "r ")
                                    a.space a.sp.Linear_terms.sig_ a.sp.Linear_terms.lo
                                    (match a.sp.Linear_terms.len with
                                    | Some n -> string_of_int n
                                    | None -> "?")
                                in
                                let kind it =
                                  match it with
                                  | SCall pk -> "call " ^ pk.pname
                                  | SLoop _ -> "loop"
                                  | SOp _ -> "op"
                                in
                                Printf.eprintf
                                  "[pipe] %s: loop %s d=%d: item %d vs %d (windowed, need %d): %s  ~  %s \
                                   [%s, %d accesses, window %s; access %d]\n\
                                   %!"
                                  !current_unit v d i j !m (show a) (show b) (kind x.p_item)
                                  (List.length (Lazy.force base_acc.(i)))
                                  (match wx with Some w -> string_of_int (Array.length w) | None -> "none")
                                  p
                              end;
                              if !m >= cap then raise Capped
                            end
                          end)
                        (Lazy.force sh.(j)))
                    (Lazy.force base_acc.(i))
                with Capped -> ()
              end
            end
          in
          (* The pairs in decreasing order of x's end less y's start, read off the items sorted by
             end and by start through a heap of one entry per item (the list of every pair, sorted,
             is 56 n^2 bytes and its sorted copy as many again: IonQ's loop bodies of thousands of
             items).  A pair's need is at most its value, so m is the most of the needs in any
             order, and once the largest value left is at most m no pair can raise it. *)
          let n = Array.length arr in
          let by_end = Array.init n Fun.id and by_from = Array.init n Fun.id in
          Array.stable_sort (fun a b -> compare arr.(b).p_end arr.(a).p_end) by_end;
          Array.stable_sort (fun a b -> compare from.(a) from.(b)) by_from;
          let hv = Array.make (max n 1) 0 and hr = Array.make (max n 1) 0 and hk = Array.make (max n 1) 0 in
          let size = ref 0 in
          let swap a b =
            let t = hv.(a) in
            hv.(a) <- hv.(b);
            hv.(b) <- t;
            let t = hr.(a) in
            hr.(a) <- hr.(b);
            hr.(b) <- t;
            let t = hk.(a) in
            hk.(a) <- hk.(b);
            hk.(b) <- t
          in
          let push v r k =
            let c = ref !size in
            hv.(!c) <- v;
            hr.(!c) <- r;
            hk.(!c) <- k;
            incr size;
            while !c > 0 && hv.((!c - 1) / 2) < hv.(!c) do
              swap !c ((!c - 1) / 2);
              c := (!c - 1) / 2
            done
          in
          let pop () =
            decr size;
            swap 0 !size;
            let c = ref 0 and go_on = ref true in
            while !go_on do
              let l = (2 * !c) + 1 and r = (2 * !c) + 2 in
              let big = ref !c in
              if l < !size && hv.(l) > hv.(!big) then big := l;
              if r < !size && hv.(r) > hv.(!big) then big := r;
              if !big = !c then go_on := false
              else (
                swap !c !big;
                c := !big)
            done
          in
          let value r k = arr.(by_end.(r)).p_end - from.(by_from.(k)) in
          for r = 0 to n - 1 do
            push (value r 0) r 0
          done;
          while !size > 0 && hv.(0) > !m do
            let r = hr.(0) and k = hk.(0) in
            pop ();
            visit by_end.(r) by_from.(k);
            if k + 1 < n then push (value r (k + 1)) r (k + 1)
          done;
          Hashtbl.replace memo d !m;
          !m
    in
    let ceil_div a b = (a + b - 1) / b in
    (* Trips at every distance at once: the index advanced by 1 + e, e a fresh natural.  When
       no pair conflicts there, no distance does, and only the services bound the period. *)
    let all_free =
      !frames_only_loop || Expand_checks.trips_independent v || not (Bitmat.any (Lazy.force suspect))
    in
    (* otherwise at most 64 distances are examined: a period is never below span/64 *)
    let reach = if n <= 4 then 4096 else 64 in
    (* at most 512 trips superposed when no distance conflicts (the superposition is checked
       copy by copy) *)
    (* at most 512 trips superposed, or up to 8192 / body-size for a tiny body (the
       superposition is checked copy by copy, so its cost is copies times operations) *)
    let cap = max 512 (min 8192 (8192 / max 1 n)) in
    (* `adaptive-pitch`: an `all_free` loop's copies are not superposed one by one (below), so
       its pitch has no copy cap *)
    let uncapped = !adaptive_pitch && all_free in
    let floor_p =
      if uncapped then 1 else if all_free then max 1 (ceil_div span cap) else max 1 (ceil_div span reach)
    in
    let rec settle p =
      if all_free then p
      else
        let reach = ceil_div span p in
        let p' =
          List.fold_left
            (fun p d -> max p (ceil_div (need d) d))
            p
            (List.init (max 0 (reach - 1)) (fun i -> i + 1))
        in
        if p' = p then p else settle p'
    in
    let t_loop = Unix.gettimeofday () in
    let p = settle (max floor_p (if all_free then 1 else need 1)) in
    (* SYSC_PROFILE: a loop whose pitch search took over 10 s: its distances and suspect pairs *)
    (let dt = Unix.gettimeofday () -. t_loop in
     if dt > 10.0 && Sys.getenv_opt "SYSC_PROFILE" = Some "1" then begin
       let sus = if Lazy.is_val suspect then Bitmat.count (Lazy.force suspect) else -1 in
       Printf.eprintf
         "[sysc]     pipeline %s: %d items, span %d, pitch %d, %d distances examined, %d suspect pairs, %.1f s\n\
          %!"
         v n span p (Hashtbl.length memo) sus dt
     end);
    let cap = capacity_of ctx.m in
    (* The VM admits a loop whose trips overlap by charging each of the ceil(S/P)
       overlapping trips its whole peak (services, private qubits) over the whole trip,
       whether or not the uses meet in time: the period also keeps that product within
       the machine and the budget. *)
    let one = superposed ~count:1 seg span span in
    let peaks = trip_peaks one in
    let trip_peak i = peaks.(i) in
    let live_peak =
      List.fold_left
        (fun (l, m) (_, x) ->
          let l = l + x in
          (l, max m l))
        (0, 0)
        (List.sort compare
           (List.filter_map (fun (t, _, _, dl) -> if dl <> 0 then Some (t, dl) else None) one))
      |> snd
    in
    (* `memory-tails`: the trip's tail (not with `adaptive-pitch`, whose trips at once are k peaks) *)
    let tails =
      if !memory_tails && (not !adaptive_pitch) && live_peak > 0 then Some (trip_tail seg) else None
    in
    let tail_fits p =
      match (tails, budget) with Some steps, Some b -> tail_sum steps span p <= b | _ -> true
    in
    let most =
      List.fold_left min max_int
        ((match (budget, tails) with Some b, None when live_peak > 0 -> [ b / live_peak ] | _ -> [])
        @ List.filter_map
            (fun i ->
              let pk = trip_peak i in
              if pk > 0 && cap.(i) < max_int then Some (cap.(i) / pk) else None)
            (List.init M.n_services Fun.id))
    in
    (* `actual-services` changes only what a call is charged (its callee's use, not its
       contract); overlapping trips are charged ceil(S/P) peaks in either mode *)
    (* `adaptive-pitch=K` bounds the trips in flight too: P >= ceil(S/K) (max_int without K) *)
    let most_k = min most !adaptive_cap in
    (* the VM's trip is as wide as from its earliest decode window (`fits_lead`), and it charges
       min(count, ceil(S/P)) trips: a loop of no more trips than fit at once needs no wider pitch *)
    let wide = span + seg_lead seg in
    let count = lit (count_bound lo hi) in
    let p =
      if most_k = max_int then p
      else match count with Some c when c <= most_k -> p | _ -> max p (ceil_div wide (max 1 most_k))
    in
    let step = max 1 (span / 64) in
    (* no more trips than fit at once: at any pitch the superposed load is at most the trips in
       flight times one trip's peak, within every service (and the budget when it is in `most`),
       so the copies need not be superposed (up to 513 copies of the whole trip at the least
       pitch: hours for GE2021) *)
    let all_fit = match count with Some c -> c <= most_k | None -> false in
    let fits_at p =
      prof "pipeline fits" (fun () ->
          (* with a tail the ancillas in flight are bounded by its sum, as the VM charges them; the
         superposed copies count a call as a box at its peak *)
          tail_fits p
          && (all_fit
             || loads_fit cap ~budget:(if tails = None then budget else None) (superposed ?count seg p span)))
    in
    (* the least fitting period: coarse steps, then a bisection between the last period that
       did not fit and the first that did (more overlap only adds load) *)
    let rec bisect lo hi =
      if hi - lo <= 1 then hi
      else
        let mid = settle ((lo + hi) / 2) in
        if mid >= hi then hi else if fits_at mid then bisect lo mid else bisect mid hi
    in
    (* past the trip's whole width no two trips overlap; at that width itself only when the trip
       reaches back (a decode window): a plain loop at the period S would be charged two trips *)
    let beyond p = p > wide || (p = wide && wide = span) in
    let rec fit prev p =
      if beyond p then None
      else if fits_at p then Some (match prev with Some q -> bisect q p | None -> p)
      else fit (Some p) (settle (p + step))
    in
    let found =
      if uncapped then
        (* trips with no conflicts at period P overlap at most ceil(S/P) at any instant, each
           within its peak, and P >= ceil(S/most) keeps that product within every service and
           the budget: the superposed load fits without a copy-by-copy walk *)
        if beyond p then None else Some p
      else fit None p
    in
    if ptrace then
      Printf.eprintf "[pipe] %s: loop %s: period %s (free %b, most %d)\n%!" !current_unit v
        (match found with Some p -> string_of_int p | None -> "none")
        all_free most;
    Option.map (fun p -> { pitch = p; free = all_free; most }) found
  end

(* `derive-contracts`: a placed segment with every call and packed loop at its printed peaks. *)
let printed_seg (seg : placed list) : placed list =
  List.map (fun x -> if x.p_dur = 0 then x else { x with p_d = item_printed x.p_item x.p_d }) seg

(* `derive-contracts`: one trip's peaks with every call and packed loop at its printed peaks.
   The maintenance of the patches a trip holds is not in them (`reserve-maintenance` adds it in
   `superposed` for the scheduler's own check): a printed contract adds the load of the most
   patch blocks the unit holds, once (Sysc, C1 `services`). *)
let printed_trip (seg : placed list) (s : int) : int array =
  let saved = !patch_maintenance in
  patch_maintenance := None;
  Fun.protect
    ~finally:(fun () -> patch_maintenance := saved)
    (fun () -> trip_peaks (superposed ~count:1 (printed_seg seg) s s))

(* The most patch qubits one trip holds at once. *)
let seg_patch_peak (seg : placed list) : int option =
  Option.map fst (patch_sweep (List.map (fun x -> (x.p_item, x.p_t, x.p_dur)) seg))

let reset () =
  wide_loops := false;
  reuse_instances := false;
  Hashtbl.reset instantiated;
  Hashtbl.reset frame_facts;
  current_frames := [];
  binders_in_scope := []
