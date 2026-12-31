(* P6 schedule, calls, loops and guards placed inside a segment. *)

open Gexpr
open Sysc_ir
module S = Sys_ast
module M = Sysc_machine
open Service_demand
open Dependences
open Service_load
open Derived_contract
open Schedule_profile
open Span_bounds
open Footprints

(* A derived helper's services: its measured peaks; a service an operation of symbolic
   demand may use, and every service of a walk (whose callees the VM charges from their
   contracts), at the machine's capacity. *)
let derived_services (m : M.t) ~(walk : bool) (name : string) : int array =
  let cap = M.capacity m in
  let measured = Option.value ~default:(M.zero_services ()) (Hashtbl.find_opt last_peaks name) in
  let symbolic = Option.value ~default:(Array.make M.n_services true) (Hashtbl.find_opt last_symbolic name) in
  Array.mapi
    (fun i c ->
      if i = 6 && m.M.routes = None then 0 else if walk || symbolic.(i) then c else min c measured.(i))
    cap

type packed = {
  pname : string;
  pargs : idx list;
  pspan : int;
  pdemand : int array;
  pacc : access list;
  pslots : int;
}

(* A loop placed inside a segment (optimization `pack-loops`): its listing, scheduled at the
   base `lvar` and shifted when placed; its literal span; its measured peak services; its
   footprint (in the unit's own names, for the pipeliner's shifts) and the accesses at the
   loop; the private ancillas it holds at most. *)
type lpacked = {
  lprog : S.prog;
  lvar : string;
  lspan : int;
  ldemand : int array;
  lfps : fp list;
  lacc : access list;
  lslots : int;
  lsel : band list (* a packed guard: the bands of its selector; [] for a loop *);
  lwin : (int * int) array option (* `guard-windows`: a packed guard's window on each entry of `lfps` *);
  lprinted : int array (* `derive-contracts`: its peaks with callees at their printed contracts *);
  lpatch : int option (* `derive-contracts`: the patch qubits it holds at most *);
  lpatch_tight : bool; (* `patch-loads`: its printed peaks hold them *)
  llead : int; (* how long before its start it holds decoders (`fits_lead`) *)
}

type item = SOp of op * facts | SCall of packed | SLoop of lpacked

(* How long before its start an item holds its decoders (see `fits_lead`); a call's frame holds
   its windows (the VM refuses a window that starts before its frame) *)
let lead_of (f : facts) : int =
  match f.kind with
  | S.DecodeSyndromeStreamed (_, _, w) -> ( match lit w with Some x when x > 0 -> x | _ -> 0)
  | _ -> 0

let item_lead (it : item) : int =
  match it with SOp (_, f) -> lead_of f | SCall _ -> 0 | SLoop lp -> lp.llead

(* `stream-decodes` with `derive-contracts` (QEC_TO_SYS_PASSES.md F82).  A streamed decode holds
   its decoders from its window's start, before the item that issues it (`fits_lead`), and the VM
   charges every hold at once; a unit's printed peaks are otherwise the largest of its statements',
   each scheduled apart, so a window that opens before its statement misses what the statements
   before it still hold (GE2021's `cPrepMasked`: 2,087 cell decodes whose windows open over the
   batch decode before them, 2,088 decoders so printed where the VM measures 2,089).  [holds]: the
   printed decoders of what is placed, over [h_from, h_to) of the unit's time, latest first. *)
type hold = { h_from : idx; h_to : idx; h_dec : int }

let holds : hold list ref = ref []
let tracks_holds () = !stream_decodes && !derive_contracts

(* The holds in [l] placed after [before] (a suffix of [l]). *)
let holds_since (before : hold list) (l : hold list) : hold list =
  let rec go acc l =
    if l == before then List.rev acc else match l with h :: rest -> go (h :: acc) rest | [] -> List.rev acc
  in
  go [] l

let f82_trace = lazy (Sys.getenv_opt "SYSC_F82_TRACE" = Some "1")

(* [e] <= [by] on the naturals, or at every instance of [env] (the unit's instance box) *)
let at_most ~(env : Sysc_box.env) (e : idx) (by : idx) : bool =
  Linear_bounds.provable_ge (Linear_facts.fsub (Linear_bounds.form_of by) (Linear_bounds.form_of e))
  || Sysc_box.upper env (fold (Sub (e, by))) = Some 0

(* [e] - [at] when it is a literal *)
let offset_from (at : idx) : idx -> int option =
  let fa = Linear_bounds.form_of at in
  fun e -> match Linear_facts.fsub (Linear_bounds.form_of e) fa with [], c -> Some c | _ -> None

(* The holds that may overlap the window [at - lead, at), as offsets from [at] within it: a hold
   that ends by the window's start (`at_most`) is passed over; one whose ends are not a literal
   offset from [at] is taken over the whole window. *)
let window_holds ~(env : Sysc_box.env) (at : idx) (lead : int) (hs : hold list) : (int * int * int) list =
  if lead <= 0 || hs = [] then []
  else
    let offset = offset_from at in
    List.filter_map
      (fun h ->
        if h.h_dec = 0 || at_most ~env (fold (Add (h.h_to, Lit lead))) at then None
        else
          let a = match offset h.h_from with Some c -> max c (-lead) | None -> -lead
          and b = match offset h.h_to with Some c -> min c 0 | None -> 0 in
          if b <= a then None
          else begin
            if Lazy.force f82_trace then
              Printf.eprintf "[f82]   hold of %d decoders over [%s, %s) from the window's end (lead %d)\n%!"
                h.h_dec
                (match offset h.h_from with Some c -> string_of_int c | None -> "?")
                (match offset h.h_to with Some c -> string_of_int c | None -> "? " ^ pp (fold h.h_to))
                lead;
            Some (a, b, h.h_dec)
          end)
      hs

(* The largest sum of the intervals' decoders at one instant (half-open: an end sorts first). *)
let peak_of (xs : (int * int * int) list) : int =
  let ev = List.concat_map (fun (a, b, d) -> [ (a, d); (b, -d) ]) xs in
  snd
    (List.fold_left
       (fun (c, m) (_, d) ->
         let c = c + d in
         (c, max m c))
       (0, 0) (List.sort compare ev))

(* The decoders [hs] hold at once, as offsets from [at]; a hold whose ends are not literal offsets
   is taken as overlapping every other. *)
let holds_peak (at : idx) (hs : hold list) : int =
  let offset = offset_from at in
  let fixed, loose =
    List.partition_map
      (fun h ->
        match (offset h.h_from, offset h.h_to) with
        | Some a, Some b -> Left (a, b, h.h_dec)
        | _ -> Right h.h_dec)
      hs
  in
  peak_of fixed + List.fold_left ( + ) 0 loose

(* A packed guard and the read of its selector.  P2 writes, before a guard, the classical read
   that decides it (`Frame (bs, [])`: one frame update's time, no qubit).  The read writes no
   cell, so no access orders the guard after it.  First array, at a packed guard's position:
   the position of its read, the nearest earlier read of the same bands that no guard between
   them took (-1: none among these items; an unpacked guard is a barrier and starts after its
   whole segment).  Second array: the converse.  A `None` is passed over. *)
let selector_reads (items : item option array) : int array * int array =
  let n = Array.length items in
  let read = Array.make n (-1) and guard = Array.make n (-1) in
  let free : (band list * int) list ref = ref [] in
  Array.iteri
    (fun j it ->
      match it with
      | Some (SOp (Frame (bs, []), _)) -> free := (bs, j) :: !free
      | Some (SLoop { lsel = _ :: _ as bs; _ }) -> (
          match List.find_opt (fun (bs', _) -> bs' = bs) !free with
          | Some (_, i) ->
              read.(j) <- i;
              guard.(i) <- j;
              free := List.filter (fun (_, i') -> i' <> i) !free
          | None -> ())
      | _ -> ())
    items;
  (read, guard)

(* `derive-contracts`: what an item is charged in a printed contract ([d]: what the scheduler
   reserved for it) *)
let item_printed (it : item) (d : int array) : int array =
  match it with SOp _ -> d | SCall pk -> printed_of pk.pname d | SLoop lp -> lp.lprinted

(* `derive-contracts`: the patch qubits a placed item opens at its start and gives back at its
   end (a call or packed loop: its own peak, over its whole window), then the peak and the net
   change of a list of items placed at (start, duration).  None: a size that is not a literal. *)
let item_patch (it : item) (dur : int) : (int * int) option =
  match it with
  | SOp (ReqA (_, n, true), _) -> Option.map (fun k -> (k, 0)) (lit n)
  | SOp (RelA (_, n, true), _) -> Option.map (fun k -> (-k, 0)) (lit n)
  | SOp _ -> Some (0, 0)
  | (SCall _ | SLoop _) when dur = 0 -> Some (0, 0)
  | SCall pk -> Option.map (fun k -> (k, -k)) (Option.join (Hashtbl.find_opt printed_patch_peaks pk.pname))
  | SLoop lp -> Option.map (fun k -> (k, -k)) lp.lpatch

let patch_sweep (xs : (item * int * int) list) : (int * int) option =
  let ev =
    List.fold_left
      (fun acc (it, t, dur) ->
        match (acc, item_patch it dur) with
        | Some l, Some (a, b) ->
            Some ((if a <> 0 then [ (t, a) ] else []) @ (if b <> 0 then [ (t + dur, b) ] else []) @ l)
        | _ -> None)
      (Some []) xs
  in
  Option.map
    (fun ev ->
      let l, m =
        List.fold_left
          (fun (l, m) (_, x) ->
            let l = l + x in
            (l, max m l))
          (0, 0) (List.sort compare ev)
      in
      (m, l))
    ev

let yield ctx (items : item list) : item list =
  let cap = (capacity_of ctx.m).(3) in
  let demand = function
    | SOp (Decode _, { kind = S.DecodeSyndrome _; demand = Some _; _ }) -> 0 (* yields in turn *)
    | SOp (_, f) -> ( match f.demand with Some d -> d.(3) | None -> cap)
    | SCall pk -> pk.pdemand.(3)
    | SLoop lp -> lp.ldemand.(3)
  in
  let arr = Array.of_list items in
  let n = Array.length arr in
  (* later.(i): the largest classical demand of the items after i *)
  let later = Array.make (n + 1) 0 in
  for i = n - 1 downto 0 do
    later.(i) <- max later.(i + 1) (demand arr.(i))
  done;
  Array.to_list
    (Array.mapi
       (fun i it ->
         match it with
         | SOp ((Decode (_, bs, _) as o), ({ kind = S.DecodeSyndrome r; demand = Some d; _ } as f)) -> (
             let after = later.(i + 1) in
             let left = cap - after in
             match lit (bits_of bs) with
             | Some b when b > 0 && after > 0 && d.(3) + after > cap && left > 0 ->
                 let input = M.rate b left in
                 let d' = Array.copy d in
                 d'.(3) <- M.rate b input;
                 SOp
                   ( o,
                     {
                       f with
                       kind = S.DecodeSyndromeInput (r, Lit input);
                       dur = Lit (M.decode_latency ctx.m b + input);
                       demand = Some d';
                     } )
             | _ -> it)
         | _ -> it)
       arr)

(* Optimization `memory-tails` (off unless named; the VM's mode `--memory-tails`,
   docs/design/VM_PEAK_STAIRCASE.md section 9).  The VM charges a loop whose trips overlap
   ceil(S/P) times the trip's whole peak, and a call its peak over its whole span, and the
   pipeliner mirrors both (`pipeline`, `most`).  A trip that holds most of its ancillas only at
   its start then never overlaps the next on a machine with room for one: Gidney2025's adder
   cell holds its factory's workspace (24,336 qubits) for the first 150 us of its 439 us.  Under
   the VM's mode a trip in flight is charged what its body still holds at its age, the tail of
   its level, and a call laid at an exact time its decreasing curve.  With this option:
   - a scheduled unit records its tail, read from its own listing (`unit_tail`): its requests,
     releases and factory workspaces at their times, a call as the callee's tail (a box at its
     live peak when it has none), a literal loop as its trips; no tail when a time or a count
     that holds ancillas is not a number;
   - the pipeliner bounds the trips in flight at period P by the sum of the trip's tail at 0, P,
     2P, ... (`tail_sum`) instead of ceil(S/P) peaks, and the loop adds that sum to the unit's
     live peak; a call that is an item of the trip counts by its callee's tail.
   A listing compiled with it is admitted only by a VM run with `--memory-tails`: without the
   mode the VM charges the flat peaks.  The tail here is read from the scheduler's own live
   counts, with a rise taken before a release of the same instant; the VM's is read from its
   frames and cut to eight steps.  The two may differ by a little either way, and the VM is the
   judge: a listing whose trips overlap more than its rule admits is refused there. *)
let memory_tails = ref false

(* a scheduled unit's tail: steps (time, level) from its clock 0, levels decreasing *)
let live_tails : (string, (int * int) list) Hashtbl.t = Hashtbl.create 16

(* The level at time t >= 0: that of the last step at or before t. *)
let tail_at (steps : (int * int) list) (t : int) : int =
  List.fold_left
    (fun u (ti, ui) -> if ti <= t then ui else u)
    (match steps with (_, u) :: _ -> u | [] -> 0)
    steps

(* At most eight steps, by the VM's own rule (`tail_cut` in ftq_vm/ocaml/resource_vm.ml): a long
   list is thinned to the first step at or below each of 63 evenly spaced levels, then the step
   whose merging into the one before it costs least, (the drop into it) x (the time to the next
   step), is merged, the last step never while another is left. *)
let tail_cut (steps : (int * int) list) : (int * int) list =
  let n = List.length steps in
  if n <= 8 then steps
  else begin
    let steps =
      if n <= 64 then steps
      else begin
        let a = Array.of_list steps in
        let top = snd a.(0) and bottom = snd a.(n - 1) in
        let keep = Array.make n false in
        keep.(0) <- true;
        keep.(n - 1) <- true;
        let i = ref 0 in
        for j = 1 to 62 do
          let level = top - ((top - bottom) / 63 * j) in
          while !i < n - 1 && snd a.(!i) > level do
            incr i
          done;
          keep.(!i) <- true
        done;
        List.filteri (fun k _ -> keep.(k)) steps
      end
    in
    let a = ref (Array.of_list steps) in
    while Array.length !a > 8 do
      let x = !a in
      let m = Array.length x in
      let best = ref 1 and best_cost = ref None in
      for i = 1 to m - 2 do
        let cost = (snd x.(i - 1) - snd x.(i)) * (fst x.(i + 1) - fst x.(i)) in
        match !best_cost with
        | Some c when c <= cost -> ()
        | _ ->
            best := i;
            best_cost := Some cost
      done;
      a := Array.append (Array.sub x 0 !best) (Array.sub x (!best + 1) (m - !best - 1))
    done;
    Array.to_list !a
  end

(* The tail of a level given by its changes (time, amount): at time t, the largest level reached
   at or after t.  The changes of one instant are taken rises first; when an instant has a rise,
   its largest value holds at the instant and the level after it from the next nanosecond. *)
let tail_of_events (events : (int * int) list) : (int * int) list =
  let by_time = Hashtbl.create 64 in
  List.iter
    (fun (t, d) ->
      let up, all = Option.value ~default:(0, 0) (Hashtbl.find_opt by_time t) in
      Hashtbl.replace by_time t ((if d > 0 then up + d else up), all + d))
    events;
  let times = List.sort compare (Hashtbl.fold (fun t _ acc -> t :: acc) by_time []) in
  (* entries (time, level held from then on until the next entry), in time order *)
  let _, entries =
    List.fold_left
      (fun (level, acc) t ->
        let up, all = Hashtbl.find by_time t in
        let after = level + all in
        (after, if up = 0 then (t, after) :: acc else (t + 1, after) :: (t, level + up) :: acc))
      (0, []) times
  in
  (* newest first: the largest level at or after each entry, then in time order *)
  let suffix =
    List.fold_left
      (fun acc (t, m) -> match acc with (_, s) :: _ -> (t, max s m) :: acc | [] -> [ (t, max 0 m) ])
      [] entries
  in
  let peak = List.fold_left (fun m (_, s) -> max m s) 0 suffix in
  tail_cut
    (List.rev
       (List.fold_left
          (fun acc (t, u) ->
            match acc with
            | (_, v) :: _ when u >= v -> acc
            | (tv, _) :: _ when t <= tv -> acc
            | _ -> (t, u) :: acc)
          []
          ((0, peak) :: List.filter (fun (t, _) -> t > 0) suffix)))

(* A call's private ancillas over its window, as changes: its callee's tail from [n] down (the
   box's amount: the call's private bound), or the box. *)
let call_events (name : string) (t : int) (span : int) (n : int) : (int * int) list =
  if n = 0 then []
  else
    match Hashtbl.find_opt live_tails name with
    | Some steps when !memory_tails ->
        let ev, last =
          List.fold_left
            (fun (acc, prev) (ti, u) ->
              let u = min n u in
              if ti > 0 && ti < span && u < prev then ((t + ti, u - prev) :: acc, u) else (acc, prev))
            ([ (t, n) ], n)
            steps
        in
        (t + span, -last) :: ev
    | _ -> [ (t, n); (t + span, -n) ]

(* The sum of a trip's tail over the trips in flight at period p: the youngest at its peak, the
   one a period old at the tail's level then, and so on (the VM's charge under `--memory-tails`). *)
let tail_sum (steps : (int * int) list) (span : int) (p : int) : int =
  let o = if p <= 0 then max_int else (span + p - 1) / p in
  let rec go j acc = if j >= o || j * p >= span then acc else go (j + 1) (acc + tail_at steps (j * p)) in
  if p <= 0 then max_int else go 0 0

(* The most private ancillas a call holds at once: the callee's measured peak, or every
   address it may open (instantiated at the call), whichever is smaller; both are upper
   bounds of what the VM reserves for it. *)
(* `bounded-peaks`: a unit's peak expression at a call's arguments, when it is a number there *)
let peak_expr_at ctx (name : string) (args : idx list) : idx option =
  if not !bounded_peaks then None
  else
    match (Hashtbl.find_opt live_peak_exprs name, Hashtbl.find_opt ctx.formals name) with
    | Some e, Some fs when List.length fs = List.length args ->
        Some (fold (subst_idx (List.combine fs args) e))
    | _ -> None

(* the expression's upper end over the enclosing loops' ranges (set below, after `loop_env`) *)
let peak_box : (idx -> int option) ref = ref (fun _ -> None)

(* a closed expression is its value; one reading enclosing loop indices, its upper end over
   their ranges: what one call holds at most *)
let peak_at ctx (name : string) (args : idx list) : int option =
  Option.bind (peak_expr_at ctx name args) (fun e ->
      match Sysc_ir.closed_value e with Some k -> Some k | None -> !peak_box e)

(* the callee's exact peak, or under `bounded-peaks` its peak expression at the arguments *)
let exact_peak_at ctx (name : string) (args : idx list) : int option =
  match exact_peak name with Some k -> Some k | None -> peak_at ctx name args

let private_bound ctx (name : string) (args : idx list) : int option =
  let measured =
    match Option.join (Hashtbl.find_opt live_peaks name) with
    | Some a -> Some a
    | None -> peak_at ctx name args
  in
  let opened =
    match (Hashtbl.find_opt footprints name, Hashtbl.find_opt ctx.formals name) with
    | Some (Some fps), Some fs when List.length fs = List.length args ->
        let sub = List.combine fs args in
        List.fold_left
          (fun acc f ->
            match acc with
            | Some s when f.fopen -> Option.map (fun k -> s + k) (lit (subst_idx sub f.flen))
            | acc -> acc)
          (Some 0) fps
    | _ -> None
  in
  match (measured, opened) with
  | Some a, Some b -> Some (min a b)
  | Some a, None | None, Some a -> Some a
  | None, None -> None

(* `derive-contracts`: a statement no called instance runs (a loop of no trip, a `case` arm its
   selector never takes) is scheduled as always and charged nothing in the printed contract. *)
let printed_unless (dead : bool) (f : unit -> 'a) : 'a =
  if not (dead && !derive_contracts) then f ()
  else begin
    let p = Array.copy unit_printed
    and fb = !unit_fallback
    and pt = !unit_patch_peak
    and flag = !busy_flag
    and hs = !holds
    and sd = !stmt_decoders in
    let r = f () in
    Array.blit p 0 unit_printed 0 (Array.length p);
    unit_fallback := fb;
    unit_patch_peak := pt;
    busy_flag := flag;
    holds := hs;
    stmt_decoders := sd;
    r
  end

(* The call as a segment item, when every fact above is known. *)
let pack ctx ~(room : int option) (name : string) (args : idx list) : packed option =
  prof "pack" @@ fun () ->
  if (not !pack_calls) || ctx.helper then None
  else if
    (* `derive-contracts` (C1.6): a self call stays a barrier, so the recursion's own services
     never lie inside a child's span and its printed peaks are a fixed point *)
    !derive_contracts && name = !current_unit
  then None
  else
    let tr m =
      if Sys.getenv_opt "SYSC_PACK_TRACE" = Some name then
        Printf.eprintf "[pack] %s in %s: %s\n%!" name !current_unit m;
      None
    in
    match (Hashtbl.find_opt footprints name, call_services name) with
    | None, _ | Some None, _ -> tr "no footprint"
    | _, None -> tr "no contract services"
    | Some (Some _), Some d when not (Array.for_all2 ( <= ) d (capacity_of ctx.m)) ->
        tr
          (Printf.sprintf "contract %s above capacity %s"
             (String.concat "," (Array.to_list (Array.map string_of_int d)))
             (String.concat "," (Array.to_list (Array.map string_of_int (capacity_of ctx.m)))))
    | Some (Some fps), Some d when Array.for_all2 ( <= ) d (capacity_of ctx.m) -> (
        match closed_lit (callee_span ctx name args) with
        | None -> tr ("span not closed: " ^ pp (callee_span ctx name args))
        | Some span -> (
            let sub = List.combine (Hashtbl.find ctx.formals name) args in
            let inst f = (fold (subst_idx sub f.fbase), fold (subst_idx sub f.flen)) in
            let slots = private_bound ctx name args in
            match slots with
            | Some s when s = 0 || match room with Some r -> s <= r | None -> false ->
                let pacc =
                  List.map
                    (fun f ->
                      let b, n = inst f in
                      { space = f.fspace; sp = Linear_terms.span_of b n; write = f.fwrite })
                    fps
                in
                Some { pname = name; pargs = args; pspan = span; pdemand = d; pacc; pslots = s }
            | _ ->
                tr
                  (Printf.sprintf "private slots %s, room %s"
                     (match slots with Some s -> string_of_int s | None -> "none")
                     (match room with Some r -> string_of_int r | None -> "none"))))
    | _ -> None

let reset () =
  memory_tails := false;
  Hashtbl.reset live_tails;
  holds := []
