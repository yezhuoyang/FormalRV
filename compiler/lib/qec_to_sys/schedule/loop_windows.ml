(* P6 schedule, the port windows of calls, loops and guards, and the ranges of loop indices. *)

open Gexpr
open Sysc_ir
module S = Sys_ast
module M = Sysc_machine
open Service_demand
open Dependences
open Derived_contract
open Schedule_profile
open Span_bounds
open Footprints
open Packed_items

(* A self-recursive unit declares its span as a formal its caller passes (`spans
   rv_span ns`), the value being the callee's per-level recurrence bound instantiated at
   the call: the VM then checks each level against a span that is an argument, instead
   of re-deriving a closed form in the rank at every level.  Every call to such a unit,
   its own self calls included, carries the extra argument. *)
let span_formal = "rv_span"

let call_args ctx (name : string) (args : idx list) : idx list =
  if Hashtbl.mem Sysc_alloc.recursions name then args @ [ callee_span ctx name args ] else args

(* A request larger than one preparation window, or of symbolic size, becomes a
   loop of batches that each fit the ancilla bandwidth. *)
let batched_request ctx (base : idx) (n : idx) (at : idx) : S.prog * idx =
  let limit = ctx.batch_limit in
  let jobs = Ancilla_prepare.jobs n limit in
  let binder = fresh ctx "rv_batch" in
  ( Ancilla_prepare.make ~count:n ~base ~at ~limit ~latency_ns:ctx.m.M.reset_ns ~binder,
    fold (Mul (jobs, Lit ctx.m.M.reset_ns)) )

(* `finish - base` where `finish` was built by adding to `base`: the terms of
   base's sum are removed from finish's (a shared term by physical identity, else
   syntactically) and the literal parts subtracted.  When every term of base
   occurs in finish and the literals do not underflow, the result is exactly the
   difference; otherwise the truncated subtraction is kept. *)
let relative_span (finish : idx) (base : idx) : idx =
  prof "relative_span" @@ fun () ->
  let rec spine e acc = match e with Add (a, b) -> spine a (spine b acc) | e -> e :: acc in
  let split es =
    List.fold_left (fun (c, ts) e -> match e with Lit n -> (c + n, ts) | e -> (c, e :: ts)) (0, []) es
  in
  let fc, fts = split (spine (fold finish) []) and bc, bts = split (spine (fold base) []) in
  let rec remove t = function
    | [] -> None
    | x :: rest when x == t || Gexpr.equal_shared x t -> Some rest
    | x :: rest -> Option.map (fun r -> x :: r) (remove t rest)
  in
  let rest =
    List.fold_left (fun acc t -> match acc with None -> None | Some l -> remove t l) (Some fts) bts
  in
  match rest with
  | Some rest when fc >= bc -> clean (List.fold_left (fun a t -> Add (a, t)) (Lit (fc - bc)) rest)
  | _ -> clean (Sub (finish, base))

(* A listing sequence as a balanced tree: `Seq` is associative and the printer flattens
   it, and the shared walkers over a listing (scope, render) recurse on both sides, so a
   unit of millions of operations must not be one left-nested chain. *)
let balanced_seq (ps : S.prog list) : S.prog =
  let a = Array.of_list (List.filter (fun p -> p <> S.Skip) ps) in
  let rec go lo hi =
    if hi - lo = 0 then S.Skip
    else if hi - lo = 1 then a.(lo)
    else
      let mid = (lo + hi) / 2 in
      S.Seq (go lo mid, go mid hi)
  in
  go 0 (Array.length a)

(* A loop whose body is one dispatch on a listing table read at a position that moves
   with the loop, every arm of literal span: its per-trip step is a derived table of the
   arms' spans at the same position (registered as a listing table). *)
let declared_step ctx (v : string) (body : prog) : idx option =
  match List.filter (fun p -> p <> Skip) (items body) with
  | [ Cases (Arr (t, pos), arms) ] when List.mem v (expr_vars pos) && Hashtbl.mem Sys_ast.listing_tables t ->
      let arm_span (_, arm) =
        match List.filter (fun p -> p <> Skip) (items arm) with
        | [ Call (name, args) ] -> (
            match fold (callee_span ctx name args) with Lit k -> Some k | _ -> None)
        | [] -> Some 0
        | _ -> None
      in
      let spans = List.map (fun (c, a) -> (c, arm_span (c, a))) arms in
      if List.exists (fun (_, s) -> s = None) spans then None
      else begin
        let entries = Hashtbl.find Sys_ast.listing_tables t in
        let name = t ^ "Step" in
        if not (Hashtbl.mem Sys_ast.listing_tables name) then
          Sys_ast.register_table name
            (Array.map
               (fun c -> match List.assoc_opt c spans with Some (Some s) -> max s 1 | _ -> 0)
               entries);
        Some (Arr (name, pos))
      end
  | _ -> None

(* Loop pipelining (optimization `pipeline-loops`, design 4.6a)

   Off by default.  By default a loop's period is its body's span, so trips never overlap.
   With this pass, a loop whose body schedules as one segment (no barrier; every time a
   literal offset from the trip's start) may start trip k+1 before trip k ends.  The period
   P is the least one at which

   * every pair of operations x of trip k and y of trip k+d that may touch a common qubit
     or record (one of them writing) stays in program order: d*P + start(y) >= end(x), a
     route counting until the last gate it licenses, so no trip's operation opens, routes
     or releases a qubit while another trip's route over it is in use.  Addresses of trip
     k+d are the body's with the index advanced by d, compared as every address is;
   * the trips that overlap, superposed, keep every service within the machine and the
     live ancillas within the budget (re-checked by C6 on the superposition).

   The loop lasts (n-1)*P + S for n >= 1 trips of span S.  The VM checks overlapping trips
   itself (LOOP_RECORD_NOT_READY, LOOP_BORROW_OVERLAP, LOOP_PRIVATE_ALIAS). *)
(* Call port windows (with `pack-calls` and `pipeline-loops`)

   While a unit is scheduled, every item of its top level is logged with its accesses and
   its interval (segment items at their placed times; a barrier, from the footprint of its
   source statement, over its whole span).  When every logged time is a literal, each entry
   of the unit's footprint gets the hull of the intervals of the logged accesses of its own
   signature that overlap it: the window, relative to the call's start, in which the callee
   touches it through that address.  An access that may alias the entry under another
   signature is another entry with its own window, and the pipeliner checks every pair of
   entries that may overlap, so aliasing is still covered.
   Only the loop pipeliner reads windows: two trips' calls on a shared block may overlap
   where one's window on it ends before the other's begins (the VM times borrowed ports
   the same way). *)
let win_depth = ref 0
let win_item : prog option ref = ref None
let win_log : (access list * idx * idx) list ref = ref []
let win_ok = ref true
let windows : (string, (int * int) array) Hashtbl.t = Hashtbl.create 16

(* The window of each entry of a footprint, from a log of (accesses, start, end): the hull of the
   intervals of the logged accesses of the entry's own signature that overlap it; the whole span
   for an entry that no logged access meets.  An access that may alias the entry under another
   signature has its own entry and window, and the pipeliner checks every pair of entries that may
   overlap.
   That holds for an access whose signature is some entry's.  One that matches no entry of its
   space, or whose length is symbolic, widens every entry of its space: which cells it touches is
   not known here, and a window must fail wide (a parity family's read carries its binder in its
   signature where its entry is the hull over the binder, and matches nothing: unwidened, its
   entry's window would end at the last other access of those records).
   [opens]: accesses that open their entries with the unit and close nothing, a guard's read of its
   selector.  An entry they meet opens at 0 and ends where the log ends it; one that nothing else
   meets keeps the whole span.  The selector is not a logged interval: the listing has no statement
   for it at the guard, the VM reads it where the body's first statement starts, which the late
   pass may have moved after the guard's start, so a window closed at the guard's start would let
   a later trip rewrite the selector before that read. *)
let entry_windows ?(opens : access list = []) (fps : fp list) (span : int)
    (log : (access list * int * int) list) : (int * int) array =
  let entries = Array.of_list (List.map (fun f -> (f, Linear_terms.span_of f.fbase f.flen)) fps) in
  let win = Array.make (Array.length entries) (span, 0) in
  let widen i a b =
    let lo, hi = win.(i) in
    win.(i) <- (min lo a, max hi b)
  in
  (* [meet x k]: k on every entry the access x may touch: those of its signature that overlap it,
     or every entry of its space when none is, or when its length is symbolic *)
  let meet (x : access) (k : int -> unit) =
    let own = ref false in
    Array.iteri
      (fun i ((f : fp), sp) ->
        if
          x.space = f.fspace
          && x.sp.Linear_terms.sig_ = sp.Linear_terms.sig_
          && Address_separation.may_overlap x.sp sp
        then (
          own := true;
          k i))
      entries;
    if (not !own) || x.sp.Linear_terms.len = None then
      Array.iteri (fun i ((f : fp), _) -> if x.space = f.fspace then k i) entries
  in
  List.iter (fun (acc, a, b) -> List.iter (fun x -> meet x (fun i -> widen i a b)) acc) log;
  let win = Array.map (fun (lo, hi) -> if lo > hi then (0, span) else (lo, hi)) win in
  List.iter (fun x -> meet x (fun i -> win.(i) <- (0, snd win.(i)))) opens;
  win

(* Guard windows (`guard-windows`, off unless named; with `pack-loops` and `pipeline-loops`)

   A packed guard is one item of its segment, and without the option the pipeliner takes it as
   touching every entry of its footprint from its start to its end.  Two trips whose guards meet
   on one block then run a whole guard apart, however short the time each spends on that block
   (Gidney2025's power product release: a guarded CZ of 138 us that holds the shared address block for
   its last 65).
   With the option a packed guard gets what a packed call has: while its body is scheduled, the
   items of the body's top level are logged with their accesses and intervals (a barrier from the
   footprint of its source statement, over its whole span), and each entry of the guard's
   footprint gets its window, relative to the guard's start, when every logged time is a literal
   offset from it.  Only the loop pipeliner reads the windows; the order of two trips on a common
   cell is checked on the listing, operation by operation (C6 trips).
   `gwin_depth`: the value of `win_depth` at which the body's items are logged (-1: no guard is
   being packed). *)
let guard_windows = ref false

(* `guard-cuts` (feature closure, C-react): a guard on one record band (the parity of its
   bits) is never packed as a segment item; it is a barrier, so nothing of its unit overlaps it: everything before it has finished
   when it starts and everything after it starts when it has finished.  A reactive run that skips it
   (the VM's `--reactive-uniform`, docs/design/VM_REACTIVE_EXPECTED_TIME.md) then starts what follows
   earlier.  The worst case can only lengthen; off by default. *)
let guard_cuts = ref false
let one_band_guard (bs : band list) = match bs with [ BA _ ] | [ BS _ ] -> true | _ -> false

(* `case-windows`: a `case`, or a presence loop, of a span that is a number is a segment item like a
   packed guard: its footprint the union of its arms', its span the longest arm's, each footprint
   entry used only in the window its arms use it.  Without it a `case` is a barrier, so trips whose
   arms touch different blocks run one after another.  Whether two arms of two trips may overlap
   stays the prover's and the VM's question.  (A span that is not a number: `shape-copies`.) *)
let case_windows = ref false

(* `call-windows`: a packed call's accesses are placed at their windows (`windows`, a callee's
   contract when every time in it is a number), not over the callee's whole span: a later call that
   shares a block with an earlier one starts as soon as the earlier one's last use of that block has
   ended less its own first use, so a node's work overlaps its children and one child the next.
   A caller's own windows read its packed callees' windows.  The order on a shared cell is kept;
   the VM reads every operation. *)
let call_windows = ref false
let gwin_depth = ref (-1)
let gwin_item : prog option ref = ref None
let gwin_log : (access list * idx * idx) list ref = ref []
let gwin_ok = ref true
let pipeline_loops = ref false

(* The variables that the trip counts of the loops pipelined so far in a body read.  The VM
   walks an `every` loop whose count moves with an enclosing step loop's index as `step P`, each
   trip within P, which a pipelined loop's overlapping trips are not; so a loop whose index such
   a count reads is not trip-clocked. *)
let pipelined_inside : string list ref = ref []

(* The same variables, read outside the exponents of powers only.  A count that reads an index
   only in an exponent (`2^l`) cannot be an `every` loop the VM walks as `step P`: the VM does not
   evaluate a power there, and walks the enclosing loop trip by trip instead.  So `dyadic-clocks`
   is vetoed by this list, not by `pipelined_inside`. *)
let pipelined_plain : string list ref = ref []

(* The variables of [e] outside the exponents of its powers. *)
let rec vars_outside_pow (e : idx) : string list =
  match e with
  | Pow (a, _) -> vars_outside_pow a
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) -> vars_outside_pow a @ vars_outside_pow b
  | _ -> expr_vars e

(* [lo, hi) are the bounds of a loop whose trips overlap. *)
let note_pipelined (lo : idx) (hi : idx) : unit =
  pipelined_inside := expr_vars lo @ expr_vars hi @ !pipelined_inside;
  pipelined_plain := vars_outside_pow lo @ vars_outside_pow hi @ !pipelined_plain

(* What [k] gives, with the two lists of the loops that it pipelined *)
let noting_pipelined (k : unit -> 'a) : 'a * string list * string list =
  let outside = !pipelined_inside and plain_outside = !pipelined_plain in
  pipelined_inside := [];
  pipelined_plain := [];
  let result = k () in
  let inside = !pipelined_inside and plain = !pipelined_plain in
  pipelined_inside := inside @ outside;
  pipelined_plain := plain @ plain_outside;
  (result, inside, plain)

(* Optimization `adaptive-pitch` (leaf_artifacts.md Fix A, with its check's corrections).  Off by
   default.  A pipelined loop whose trips conflict at no distance (`all_free`) runs every trip at
   once (`every 0 ns`) when its trip count n is at most B, the most trips whose peaks fit every
   service and the live budget together (`most`, optionally capped by `adaptive-pitch=K`):

   * a literal bound k <= B of n, free of the enclosing loop indices: the period is 0, the
     unit's peaks k times a trip's, and C6 checks k times the trip's profile;
   * a symbolic bound N of n, free of the enclosing indices: the period is
     min(N - B, 1) * P (P the pitch the pipeliner found), 0 where N <= B and P elsewhere; the
     peaks are B times a trip's (the VM charges an `every 0` loop count times its peak, at most
     B of them), and C6 checks B times the trip's profile and the trips at P;
   * otherwise, the loop keeps P.

   With all trips at once the load at every instant is n times one trip's, at most B times its
   peak, which fits every service and the budget by B's definition; trips touch disjoint cells
   by the `all_free` proof (the same proof overlapping trips rest on).  The minimum is
   written `x - (x - 1)` (x = N - B), not as a presence `1 - (1 - x)`, so that a span bound
   keeps it exact instead of bounding it by 1.

   With the option, the copy cap of an `all_free` loop is also lifted: its pitch is the least
   with ceil(S/P) * peak within every service and the budget (the VM's charge), which bounds
   the superposed load at every instant, so no copy-by-copy superposition is needed; C6 then
   re-checks that closed form when the copies would be many. *)
let adaptive_pitch = ref false
let adaptive_cap = ref max_int

(* the loops enclosing the body being scheduled, innermost first: index, bounds *)
let enclosing_loops : (string * idx * idx) list ref = ref []

let with_enclosing (v : string) (lo : idx) (hi : idx) (k : unit -> 'a) : 'a =
  let saved = !enclosing_loops in
  enclosing_loops := (v, lo, hi) :: saved;
  Fun.protect ~finally:(fun () -> enclosing_loops := saved) k

(* `derive-contracts`: the unit's instance box with the ranges of the enclosing loops. *)
let loop_env () : Sysc_box.env =
  List.fold_left
    (fun env (v, lo, hi) ->
      let l, _ = Sysc_box.eval env lo and _, h = Sysc_box.eval env hi in
      (v, (l, Option.map (fun x -> max l (x - 1)) h)) :: env)
    !box_env (List.rev !enclosing_loops)

let () = peak_box := fun e -> Sysc_box.upper (loop_env ()) e

(* `bounded-peaks`: a symbolic size met inside loops, as a term of the unit's peak expression:
   a size that reads an enclosing loop's index is taken at its upper end over the loops' ranges,
   and the term is multiplied by every enclosing loop's trip count (every trip held at once: a
   pipelined or independent loop overlaps them); None when a bound is not a number or an
   expression of the unit's own names *)
let sym_term (n : idx) : idx option =
  let loopvars = List.map (fun (v, _, _) -> v) !enclosing_loops in
  let env = loop_env () in
  let bound e =
    if List.exists (fun v -> List.mem v loopvars) (expr_vars e) then
      Option.map (fun k -> Lit k) (Sysc_box.upper env e)
    else Some e
  in
  List.fold_left
    (fun acc (_, lo, hi) ->
      match acc with
      | None -> None
      | Some a -> Option.map (fun c -> fold (Mul (c, a))) (bound (fold (Sub (hi, lo)))))
    (bound n) !enclosing_loops

(* `derive-contracts` (C1.3): an operation of symbolic demand, placed alone, charged in the printed
   contract at the upper end of its width over the unit's instance box (every demand below is
   monotone in the width).  A width with no bound keeps the machine's capacity and is reported. *)
let printed_symbolic ctx (o : op) =
  if !derive_contracts then begin
    let m = ctx.m in
    let ub e = Sysc_box.upper (loop_env ()) e in
    let d = M.zero_services () in
    let classical what bits dur =
      match ub bits with
      | Some b ->
          d.(3) <- (if b = 0 then 0 else M.rate b dur);
          raise_printed d
      | None -> printed_mark [ 3 ] what
    in
    match o with
    | Frame (bs, _) -> classical "pauli_frame_update" (bits_of bs) m.M.frame_ns
    | Parity (_, _, _, _, _, bits) -> classical "parity_record" (fold (Add (bits, Lit 1))) m.M.frame_ns
    | Meas _ -> classical "measure" (Lit 1) m.M.measure_ns
    | Decode (_, bs, _) ->
        (* one decoder; the plain form's rate at the widest band when that fits the decoder's
           input rate, else the input phase, which is sized to that rate *)
        let cap = decode_cap m in
        d.(2) <- 1;
        d.(3) <-
          (match ub (bits_of bs) with
          | Some 0 -> 0
          (* the latency only grows with the width, so the narrowest band's is the rate's bound *)
          | Some b -> min cap (M.rate b (M.decode_latency m 0))
          | None -> cap);
        raise_printed d
    | ReqA (_, n, _) -> (
        match ub n with
        | Some k ->
            d.(5) <- (if k = 0 then 0 else M.rate k m.M.reset_ns);
            raise_printed d
        | None -> printed_mark [ 5 ] "request_ancilla")
    | _ -> printed_mark [ 0; 1; 2; 3; 4; 5 ] "operation"
  end

(* Optimization `independent-trips` (parallel_pieces.md section 6, with the corrections of its
   check).  Off by default.  A loop whose body is only calls left barriers (a call of symbolic
   span cannot be packed, so `pipeline-loops` never sees it), whose trips are proved to touch
   disjoint cells at every distance, starts up to k trips at once.  Its capacity bound reads
   the callees' contracts, which F33 makes true bounds (a barrier call raises its caller's
   peaks to the callee's contract):

   * independence: every footprint entry of every call of trip lo + w against every entry of
     trip lo + w + 1 + e (e a fresh natural), under the unit's facts, the frame facts and both
     trips' existence, with `Linear_bounds.with_fact_atoms`: disjoint when one interval provably ends
     at or below the other's start (symbolic lengths included).  Every qubit is a write;
   * k = the least of cap_i / d_i over the services (d the largest contract of the body's
     calls, each reserved by the VM over its call's whole window) and (budget - live) / private,
     at least 2, optionally capped by `independent-trips=K`;
   * the period P = min(N - k, 1) * ceil(S / k) (N the trip count, S the body's span), written
     `x - (x - 1)` as `adaptive-pitch` does: 0 when N <= k, else at most ceil(S/P) <= k trips
     overlap.  With a literal bound c <= k of N, P = 0;
   * the unit's peaks k * d (c * d), its live count k * private; C6 re-checks k * d_i <= cap_i
     and the live budget (closed form: every call's contract is reserved over its whole window).

   The span is free of the index, of sums and of the enclosing indices; the body releases what
   it requests.  No listing checker compares two trips of one loop (CHECK_T15 F3), so each such
   loop is reported as a `side condition:` line naming the proof. *)
let independent_trips = ref false
let trips_cap = ref max_int
let trip_conditions : string list ref = ref []

(* Loops inside segments (optimization `pack-loops`, design 4.6a)

   Off by default.  A loop is a barrier unless it can be placed as one segment item, as a
   packed call is: its trip count is a literal, its body is scheduled once from a symbolic
   base (then its span is a literal), and every fact the list scheduler needs is known -

   * its footprint: `summarize` of the loop, every address hulled over the trips, every qubit
     a write over the loop's whole window;
   * its services: the peak of every service over its own schedule (segments and superposed
     trips), reserved over its whole window.  A body with an operation of symbolic demand, or
     with a call left a barrier (whose services the body's segments do not show), stays a
     barrier;
   * its private ancillas: the most it holds live at once, over its whole window; its body
     releases what it requests (a loop that changes the live count stays a barrier).

   Placed at t, its listing is shifted from the symbolic base to the segment's base + t.  C6
   re-checks the segment with the loop's peak demand over its window, an upper bound of its
   actual load at every instant. *)
let pack_loops = ref false
let barrier_calls = ref 0

let reset () =
  guard_windows := false;
  guard_cuts := false;
  case_windows := false;
  call_windows := false;
  gwin_depth := -1;
  gwin_item := None;
  gwin_log := [];
  gwin_ok := true;
  win_depth := 0;
  win_item := None;
  win_log := [];
  win_ok := true;
  Hashtbl.reset windows;
  pipeline_loops := false;
  pipelined_inside := [];
  pipelined_plain := [];
  adaptive_pitch := false;
  adaptive_cap := max_int;
  enclosing_loops := [];
  independent_trips := false;
  trips_cap := max_int;
  trip_conditions := [];
  pack_loops := false;
  barrier_calls := 0
