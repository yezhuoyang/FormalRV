(* P6 schedule, a body: its segments and barriers in order. *)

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
open Packed_items
open Loop_windows
open Loop_clocks
open Conflicts
open Pipelining

let rec schedule ctx ~(budget : int option) ~(live0 : int option) (base : idx) (p : prog)
    : S.prog * idx * int option =
  let out = ref [] and base = ref base and (seg : item list ref) = ref [] and live = ref live0 in
  (* The live count is unknown while a request of symbolic size is outstanding.  `shadow`
     counts the literal requests and releases throughout, so when every symbolic request
     has been released (the same number of symbolic releases) the count is known again. *)
  let shadow = ref live0 and sym_open = ref 0 and restore = ref false in
  let request_sym ?(what = "") ?size () =
    if what <> "" && Sys.getenv_opt "SYSC_PEAK_TRACE" <> None then
      Printf.eprintf "[peak] %s: a request of symbolic size %s\n%!" !current_unit what;
    match (match size with Some n when !bounded_peaks -> sym_term n | _ -> None) with
    | Some t -> unit_sym_sizes := t :: !unit_sym_sizes
    | None -> incr sym_open; live := None in
  (* under `bounded-peaks` a symbolic release keeps the literal count: an upper bound *)
  let release_sym () =
    if !bounded_peaks && !sym_open = 0 then ()
    else if !sym_open > 0 then (decr sym_open; if !sym_open = 0 then restore := true)
    else (live := None; shadow := None) in
  (* `derive-contracts`: the patch qubits this scope holds now *)
  let patch = ref (Some 0) in
  (* `reserve-maintenance`: the `patch` blocks this scope holds when a segment starts (None once
     a patch's size is not a number) *)
  let held_patches = ref (Some 0) in
  (* `derive-contracts`: a count that is 0 at every called instance *)
  let never (count : idx) = !derive_contracts && Sysc_box.upper (loop_env ()) (fold count) = Some 0 in
  (* `derive-contracts` (C1.4): a loop as the VM charges it: [k] trips in flight and never more
     than the loop runs at a called instance, each at one trip's printed peaks [d] and its
     patch qubits [pt] *)
  let printed_trips ~(count : idx) (k : int) (d : int array) (pt : int option) =
    if !derive_contracts then begin
      let k = match Sysc_box.upper (loop_env ()) (fold count) with Some c -> min k c | None -> k in
      raise_printed (Array.map (fun x -> k * x) d);
      note_patch (match !patch, pt with Some l, Some x -> Some (l + k * x) | _ -> None)
    end in
  let barriers = ref 0 and segments = ref [] in
  let flush () = prof "segment placement" @@ fun () ->
    let ops = List.rev !seg in
    let ops = if !yield_decodes then yield ctx ops else ops in
    seg := [];
    if ops <> [] then begin
      reset_segment ();
      live_events := [];
      live_profile := IM.empty;
      (* Route validity (F5).  The VM drops a route when an operation that opens,
         routes or releases one of its qubits starts, and a gate needs a route that
         covers it, completed and not dropped, when it starts.  Operations are placed in
         program order but may start earlier in time than earlier-placed ones, so the
         shadow of every route of the segment is kept, dead or alive: each route records
         its qubits once (per space and signature), a gate licensed by route r raises
         r's last gate end, and an invalidating operation (route, request, release,
         magic) starts no earlier than the last gate end of every route it may touch -
         by offset within its signature, and conservatively across signatures, as the
         qubit dependences are.  A gate costs O(1) whatever its route's size. *)
      let route_of : (string, int) Hashtbl.t = Hashtbl.create 64 in      (* live licensing *)
      let route_cells : (string * string, (int, int list) Hashtbl.t) Hashtbl.t = Hashtbl.create 8 in
      let route_sigs : (int, (string * string) list) Hashtbl.t = Hashtbl.create 16 in
      let route_last : (int, int) Hashtbl.t = Hashtbl.create 16 in
      let sig_last : (string * string, int) Hashtbl.t = Hashtbl.create 8 in
      let space_top : (string, (string * int) list) Hashtbl.t = Hashtbl.create 4 in
      let next_route = ref 0 in
      (* per (space, signature): the extent of its routed cells (unbounded when symbolic) *)
      let route_ext : (string * string, int * int * bool) Hashtbl.t = Hashtbl.create 8 in
      let register r (acc : access list) =
        List.iter (fun (x : access) ->
          let key = (x.space, x.sp.Linear_terms.sig_) in
          let lo, hi, unb = Option.value ~default:(max_int, min_int, false) (Hashtbl.find_opt route_ext key) in
          Hashtbl.replace route_ext key (match x.sp.Linear_terms.len with
            | Some n -> (min lo x.sp.Linear_terms.lo, max hi (x.sp.Linear_terms.lo + n), unb)
            | None -> (lo, hi, true));
          let cells = match Hashtbl.find_opt route_cells key with
            | Some c -> c | None -> let c = Hashtbl.create 16 in Hashtbl.replace route_cells key c; c in
          (match x.sp.Linear_terms.len with
           | Some n when n <= 4096 ->
               for o = x.sp.Linear_terms.lo to x.sp.Linear_terms.lo + n - 1 do
                 Hashtbl.replace cells o (r :: Option.value ~default:[] (Hashtbl.find_opt cells o))
               done
           | _ -> Hashtbl.replace cells min_int (r :: Option.value ~default:[] (Hashtbl.find_opt cells min_int)));
          let sigs = Option.value ~default:[] (Hashtbl.find_opt route_sigs r) in
          if not (List.mem key sigs) then Hashtbl.replace route_sigs r (key :: sigs)) acc in
      let credit r fin =
        if fin > Option.value ~default:0 (Hashtbl.find_opt route_last r) then begin
          Hashtbl.replace route_last r fin;
          List.iter (fun ((space, sg) as key) ->
            if fin > Option.value ~default:0 (Hashtbl.find_opt sig_last key) then begin
              Hashtbl.replace sig_last key fin;
              Hashtbl.replace space_top space
                (bump (Option.value ~default:[] (Hashtbl.find_opt space_top space)) sg fin)
            end) (Option.value ~default:[] (Hashtbl.find_opt route_sigs r))
        end in
      (* the latest end of a gate licensed by a route this access may touch *)
      let route_bound (x : access) =
        let space = x.space and sg = x.sp.Linear_terms.sig_ in
        (* with facts, a signature whose routed cells are provably apart from the access is
           skipped; otherwise every other signature of the space counts *)
        let other = match x.sp.Linear_terms.len with
          | Some n when n > 0 && (Linear_bounds.has_facts () || Address_separation.has_apart ()) ->
              let alo = x.sp.Linear_terms.lo in
              Hashtbl.fold (fun (sp', sg') (lo', hi', unb) m ->
                if sp' <> space || sg' = sg then m else
                let e = Option.value ~default:0 (Hashtbl.find_opt sig_last (sp', sg')) in
                if e <= m then m
                else if not unb && lo' < hi'
                        && (Address_separation.declared_apart sg alo (alo + n) sg' lo' hi'
                            || Address_separation.separated sg alo (alo + n) sg' lo' hi') then m
                else e) route_ext 0
          | _ -> other_max (Option.value ~default:[] (Hashtbl.find_opt space_top space)) sg in
        let whole = Option.value ~default:0 (Hashtbl.find_opt sig_last (space, sg)) in
        let same = match Hashtbl.find_opt route_cells (space, sg) with
          | None -> 0
          | Some cells ->
              match x.sp.Linear_terms.len with
              | Some n when n <= 4096 ->
                  let m = ref 0 in
                  let look o = List.iter (fun r ->
                    m := max !m (Option.value ~default:0 (Hashtbl.find_opt route_last r)))
                    (Option.value ~default:[] (Hashtbl.find_opt cells o)) in
                  for o = x.sp.Linear_terms.lo to x.sp.Linear_terms.lo + n - 1 do look o done;
                  look min_int; !m
              | _ -> whole in
        max other same in
      let finish = ref 0 in
      let l0 = !live in
      let timed = ref [] in
      let infos = ref [] in                  (* item, start, duration, route, services, live *)
      let held_at : (idx, int array) Hashtbl.t = Hashtbl.create 8 in
      (* `patch-loads`: the blocks held when the segment starts, as C6 counts them *)
      let carried = ref (match !held_patches, !patch_maintenance with
        | Some h, Some _ when !patch_loads -> h
        | _ -> 0) in
      (match !patch_maintenance with
       | Some (_, load) when !carried > 0 -> open_load (Array.map (fun v -> v * !carried) load) 0 1
       | _ -> ());
      let place_op (o, f) =
        let dur = match lit f.dur with Some d -> d | None -> assert false in
        let acc = accesses ctx o in
        (* the route that licenses a gate; an invalidating operation's route bound *)
        let license = match o with
          | G2 (_, a, b) ->
              (match Hashtbl.find_opt route_of (Sysc_syscall.qubit_key a),
                     Hashtbl.find_opt route_of (Sysc_syscall.qubit_key b) with
               | Some r, Some r' when r = r' -> Some r
               | _ -> None)
          | _ -> None in
        let invalidates = match o with Route _ | ReqA _ | RelA _ | Magic _ -> true | _ -> false in
        let earliest = List.fold_left (fun r a -> max r (ready a)) 0 acc in
        let earliest = if invalidates then List.fold_left (fun r a -> max r (route_bound a)) earliest acc
                       else earliest in
        (* `stream-records`: a band's rounds can run faster than the code's round its window is read at (a cat
           at its own pitch), so the rounds do not place the decode past its window, which the VM asks of a frame *)
        let earliest = if !stream_records then max earliest (item_lead (SOp (o, f))) else earliest in
        (match o with
         | Route qs ->
             let r = !next_route in
             incr next_route;
             register r acc;
             List.iter (fun q -> Hashtbl.replace route_of (Sysc_syscall.qubit_key q) r) qs
         | _ -> ());
        let d = match f.demand with Some d -> d | None -> assert false in
        (* `factory-supply`: one factory slot over [t, t + output_period), which the unit's span holds;
           the output is held for `dur` only *)
        let slot = match o with Magic (k, _, _) -> M.slot_ns ctx.m k | _ -> None in
        let d = if slot = None then d else (let s = Array.copy d in s.(1) <- 1; s) in
        let hold = dur in
        let dur = match slot with Some p -> max p dur | None -> dur in
        let grow = match o with
          | ReqA (_, n, p) -> request_live n p | Magic (_, _, work) -> Some (List.length work) | _ -> Some 0 in
        (* The unit's live-ancilla budget, when one is known. *)
        let held_load = match o, !patch_maintenance with
          | ReqA (_, n, true), Some (block, load) when !patch_loads ->
              Option.map (fun k -> Array.map (fun v -> v * ((k + block - 1) / block)) load) (lit n)
          | _ -> None in
        let earliest = match held_load with
          | Some l -> place_holding ctx d l earliest dur
          | None -> earliest in
        let t = match budget, !live, grow with
          | Some b, Some l0, Some n when n > 0 ->
              if l0 + n > b then
                refuse "a request of %d ancillas exceeds the live-qubit budget %d (%d already live)" n b l0;
              let rec go t =
                let t = place_probe ctx d t dur in
                if live_fits b l0 t n then t
                else match List.filter (fun (u, dl) -> u > t && dl < 0) !live_events with
                  | [] -> refuse "no schedule keeps the live-qubit budget %d" b
                  | l -> go (List.fold_left (fun m (u, _) -> min m u) max_int l) in
              let t = go earliest in
              commit d t dur; t
          | _ -> place_lead ctx d earliest dur (lead_of f) in
        (match o, !patch_maintenance with
         | ReqA (b, _, true), Some _ when !patch_loads ->
             Option.iter (fun l -> open_load l t 1; Hashtbl.replace held_at (fold b) l) held_load
         | RelA (b, n, true), Some _ when !patch_loads ->
             (match Hashtbl.find_opt held_at (fold b) with
              | Some l -> open_load l t (-1); Hashtbl.remove held_at (fold b)
              | None ->
                  (* a block of the segment's start: its load from here on *)
                  (match lit n, !patch_maintenance with
                   | Some k, Some (block, load) when !carried > 0 ->
                       let blocks = min !carried ((k + block - 1) / block) in
                       open_load (Array.map (fun v -> v * blocks) load) t (-1);
                       carried := !carried - blocks
                   | _ -> ()))
         | _ -> ());
        (match o, grow with
         | (ReqA _ | Magic _), Some n when n > 0 -> note_live t n
         | RelA (_, n, p), _ -> (match request_live n p with
             | Some k -> note_live t (- k)
             | None -> release_sym ())
         | ReqA (_, n, _), None -> request_sym ~what:(pp n) ~size:n ()
         | _ -> ());
        List.iter (fun a -> record a (t + hold)) acc;
        (match license with Some r -> credit r (t + hold) | None -> ());
        let dl = (match o, grow with
          | (ReqA _ | Magic _), Some n -> n
          | RelA (_, n, p), _ -> (match request_live n p with Some k -> - k | None -> 0)
          | _ -> 0) in
        timed := (t, dur, d, dl) :: !timed;
        infos := (SOp (o, f), t, dur, (match o with Route _ -> Some (!next_route - 1) | _ -> None), d, dl) :: !infos;
        finish := max !finish (t + dur);
        (t, fun t -> emit o f (fold (Add (!base, Lit t)))) in
      (* A packed call: its footprint as writes over its window, its contract profile
         as demand, its private ancillas live over its window. *)
      let place_call (pk : packed) =
        if exact_peak_at ctx pk.pname pk.pargs = None then begin
          if Sys.getenv_opt "SYSC_PEAK_TRACE" <> None && !unit_peak_exact then
            Printf.eprintf "[peak] %s: inexact at the packed call of %s\n%!" !current_unit pk.pname;
          unit_peak_exact := false end;
        let acc = pk.pacc and dur = pk.pspan and d = pk.pdemand and n = pk.pslots in
        (* `call-windows`: access p is used in [fst w.(p), snd w.(p)) of the call's span *)
        let win = if !call_windows then Hashtbl.find_opt windows pk.pname else None in
        let win = match win with Some w when Array.length w = List.length acc -> Some w | _ -> None in
        let opens p = match win with Some w -> fst w.(p) | None -> 0
        and closes p = match win with Some w -> snd w.(p) | None -> dur in
        let earliest = List.fold_left max 0 (List.mapi (fun p a -> max 0 (max (ready a) (route_bound a) - opens p)) acc) in
        let t = match budget, !live with
          | Some b, Some l0 when n > 0 ->
              if l0 + n > b then
                refuse "a call opening %d ancillas exceeds the live-qubit budget %d (%d already live)" n b l0;
              let rec go t =
                let t = place_probe ctx d t dur in
                if live_fits b l0 t n then t
                else match List.filter (fun (u, dl) -> u > t && dl < 0) !live_events with
                  | [] -> refuse "no schedule keeps the live-qubit budget %d" b
                  | l -> go (List.fold_left (fun m (u, _) -> min m u) max_int l) in
              let t = go earliest in
              commit d t dur; t
          | _ when n > 0 -> refuse "a packed call opening ancillas needs a live budget"
          | _ -> place ctx d earliest dur in
        if n > 0 then (note_live t n; note_live (t + dur) (- n));
        List.iteri (fun p a -> record a (t + closes p)) acc;
        timed := (if n > 0 then [ (t, dur, d, n); (t + dur, 0, M.zero_services (), - n) ]
                  else [ (t, dur, d, 0) ]) @ !timed;
        infos := (if n > 0 then [ (SCall pk, t + dur, 0, None, M.zero_services (), - n) ] else [])
                 @ ((SCall pk, t, dur, None, d, n) :: !infos);
        finish := max !finish (t + dur);
        (t, fun t -> S.Call (pk.pname, call_args ctx pk.pname pk.pargs, fold (Add (!base, Lit t)))) in
      (* A packed loop: as a packed call, its listing shifted to its start. *)
      let place_loop ?(after = 0) (lp : lpacked) =
        let acc = lp.lacc and dur = lp.lspan and d = lp.ldemand and n = lp.lslots in
        let earliest = List.fold_left (fun r a -> max (max r (ready a)) (route_bound a)) after acc in
        let t = match budget, !live with
          | Some b, Some l0 when n > 0 ->
              if l0 + n > b then
                refuse "a loop holding %d ancillas exceeds the live-qubit budget %d (%d already live)" n b l0;
              let rec go t =
                let t = probe_lead ctx d t dur lp.llead in
                if live_fits b l0 t n then t
                else match List.filter (fun (u, dl) -> u > t && dl < 0) !live_events with
                  | [] -> refuse "no schedule keeps the live-qubit budget %d" b
                  | l -> go (List.fold_left (fun m (u, _) -> min m u) max_int l) in
              let t = go earliest in
              commit_lead d t dur lp.llead 1; t
          | _ when n > 0 -> refuse "a packed loop holding ancillas needs a live budget"
          | _ -> place_lead ctx d earliest dur lp.llead in
        if n > 0 then (note_live t n; note_live (t + dur) (- n));
        List.iter (fun a -> record a (t + dur)) acc;
        timed := (if n > 0 then [ (t, dur, d, n); (t + dur, 0, M.zero_services (), - n) ]
                  else [ (t, dur, d, 0) ]) @ !timed;
        infos := (if n > 0 then [ (SLoop lp, t + dur, 0, None, M.zero_services (), - n) ] else [])
                 @ ((SLoop lp, t, dur, None, d, n) :: !infos);
        finish := max !finish (t + dur);
        (t, fun t ->
          let at = fold (Add (!base, Lit t)) in
          S.map_indices (fun e ->
            if occurs lp.lvar e then clean (subst_idx [ (lp.lvar, at) ] e) else e) lp.lprog) in
      let n_timed = ref 0 and n_infos = ref 0 in
      let tpos = ref [] and ipos = ref [] in
      let added before now = let rec go l k = if l == before then k else match l with
        | _ :: r -> go r (k + 1) | [] -> k in go now 0 in
      (* A packed guard starts no earlier than the read of its selector ends (`selector_reads`),
         and the late placement below keeps the read before it.  Without this the body starts
         when the selector's cells are decoded, without the read's time, and the late placement
         moves the read to the segment's end (F67).  Reads of one selector do not wait for one
         another, so guards on one selector still run side by side. *)
      let op_arr = Array.of_list ops in
      let sel_read, sel_guard = selector_reads (Array.map Option.some op_arr) in
      let ends = Array.make (Array.length op_arr) 0 in
      let placed = prof "placement items" (fun () -> Array.mapi (fun j it ->
        let t0 = !timed and i0 = !infos in
        let (t, _) as r = match it with
          | SOp (o, f) -> place_op (o, f) | SCall pk -> place_call pk
          | SLoop lp -> place_loop ?after:(if sel_read.(j) >= 0 then Some ends.(sel_read.(j)) else None) lp in
        ends.(j) <- t + (match it with
          | SOp (_, f) -> (match lit f.dur with Some d -> d | None -> 0)
          | SCall pk -> pk.pspan | SLoop lp -> lp.lspan);
        n_timed := !n_timed + added t0 !timed; n_infos := !n_infos + added i0 !infos;
        tpos := (!n_timed - 1) :: !tpos; ipos := (!n_infos - 1) :: !ipos;
        r) op_arr) in
      let tpos = Array.of_list (List.rev !tpos) and ipos = Array.of_list (List.rev !ipos) in
      (* As late as possible (always on): a classical record operation (a parity or a decode)
         moves to the latest start that delays no later operation it depends with and keeps the
         segment's end and every service within the machine.  A read of records another unit
         or trip writes then waits where it is used, not at the segment's start, so a pipelined
         caller's port windows stay short. *)
      let items = Array.of_list ops in
      let start = Array.map fst placed in
      let n_items = Array.length items in
      let acc_of = Array.map (fun it -> lazy (item_accesses ctx it)) items in
      let dur_of = Array.map (function
        | SOp (_, f) -> (match lit f.dur with Some d -> d | None -> 0)
        | SCall pk -> pk.pspan | SLoop lp -> lp.lspan) items in
      let late = !late_items in
      (* moves keep the unit within its authored contract too; a routes entry of 0 means the
         machine sets no route limit *)
      let move_cap = match !unit_contract with
        | Some c when late ->
            Array.mapi (fun k m -> if k = 6 && c.(k) = 0 then m else min m c.(k)) (capacity_of ctx.m)
        | None when late && !unit_derived ->
            let seg = segment_peaks () in
            Array.mapi (fun k m -> min m (max unit_peaks.(k) seg.(k))) (capacity_of ctx.m)
        | _ -> capacity_of ctx.m in
      (* `late-prep`: the rounds that follow a preparation (`Expand_maintenance.reencode`), on a block that
         is no data block *)
      let private_prep (lp : lpacked) =
        !late_prep
        && (match lp.lprog with
            | S.ForRange (v, _, _, _, _) -> String.starts_with ~prefix:Expand_maintenance.reencode_binder v
            | _ -> false)
        && List.for_all (fun (a : access) -> a.space <> "data") lp.lacc in
      (* `late-requests`: a release of a request's workspace *)
      let workspace_release = lazy (
        let bases = Array.fold_left (fun acc it -> match it with
            | SOp (Magic (_, _, (QA e | QP e) :: _), _) -> fold e :: acc
            | _ -> acc) [] items in
        fun base -> !late_requests && List.mem (fold base) bases) in
      (* `spacelike-trips`: whether some item of the segment reads a record band *)
      let read_bands = lazy (
        let reads = Array.to_list (Array.map (fun a -> List.filter (fun (x : access) -> not x.write) (Lazy.force a)) acc_of) in
        let reads = List.concat reads in
        fun (b : band) ->
          let w = baccess true b in
          List.exists (fun (x : access) -> x.space = w.space && Address_separation.may_overlap x.sp w.sp) reads) in
      let round_unit n = Expand_env.is_round_helper n || Expand_windows.is_window_unit n || Expand_lattice.is_lattice_unit n in
      let movable = function
        (* `call-windows`: an outcome another unit reads is published as soon as it is decoded *)
        | SOp (Parity (_, _, _, _, BS _, _), _) when !call_windows -> false
        (* `spacelike-trips`: in a trip, a parity whose record no item of the segment reads is the carry's frame
           condition for the next trip (the export copy): it is published as soon as it is computed, so the next
           trip may read it then, not at this trip's end *)
        | SOp (Parity (_, _, _, _, dst, _), _) when !spacelike_trips && is_spacelike_trip !current_unit
                                                    && not (Lazy.force read_bands dst) -> false
        | SOp ((Parity _ | Decode _), f) -> f.demand <> None && lit f.dur <> None
        | SOp (Meas _, _) when !early_readouts && not (round_unit !current_unit) -> false
        | SLoop lp when !early_readouts && not (round_unit !current_unit) && measures_only lp.lprog -> false
        | SOp ((Meas _ | Frame _ | G1 _), f) when late -> f.demand <> None && lit f.dur <> None
        | SOp (Magic _, f) when late && !late_requests -> f.demand <> None && lit f.dur <> None
        | SOp (RelA (base, _, _), _) when !prompt_releases && not (Lazy.force workspace_release base) -> false
        (* a later release would hold a patch past the load `patch-loads` gave back *)
        | SOp (RelA (_, _, true), _) when !patch_loads -> false
        | SOp ((ReqA (_, n, _) | RelA (_, n, _)), f) when late ->
            f.demand <> None && lit f.dur <> None && lit n <> None
        | SLoop lp when late -> lp.lslots = 0 || !late_holders || private_prep lp
        | SCall pk when late -> pk.pslots = 0 || !late_holders
        | _ -> false in
      (* the ancillas an item holds over its own window (a packed call or loop) *)
      let slots_of = function SCall pk -> pk.pslots | SLoop lp -> lp.lslots | SOp _ -> 0 in
      let demand_of = function
        | SOp (_, f) -> Option.get f.demand | SCall pk -> pk.pdemand | SLoop lp -> lp.ldemand in
      (* a request opens its ancillas where it starts, a release closes them *)
      let live_delta = function
        | SOp (ReqA (_, n, p), _) -> Option.value ~default:0 (request_live n p)
        | SOp (RelA (_, n, p), _) -> - (Option.value ~default:0 (request_live n p))
        | SOp (Magic (_, _, work), _) when !late_requests -> List.length work
        | _ -> 0 in
      let moved = ref false in
      let tarr = Array.of_list (List.rev !timed) and iarr = Array.of_list (List.rev !infos) in
      prof "placement late" (fun () ->
      (* the items after i with their final starts, indexed: the least start of one that
         conflicts with i, as the scan over every later item found it (`Late_index`) *)
      let passed = Late_index.create () in
      let first_movable = let rec go k = if k >= n_items || movable items.(k) then k else go (k + 1) in go 0 in
      (* the live events by position, and the positions of each (time, delta): a move shifts the
         first entry of the list that matches, the least position of its key (the list is
         rebuilt in its order after the loop) *)
      let lev = Array.of_list !live_events in
      let lev_at : (int * int, IS.t) Hashtbl.t Lazy.t = lazy (
        let h = Hashtbl.create (2 * Array.length lev + 1) in
        Array.iteri (fun p e -> Hashtbl.replace h e (IS.add p (Option.value ~default:IS.empty (Hashtbl.find_opt h e)))) lev;
        h) in
      let lev_moved = ref false in
      for i = n_items - 1 downto 0 do
        if movable items.(i) then begin
          let dur = dur_of.(i) and t = start.(i) in
          let n = slots_of items.(i) in
          let latest = ref (!finish - dur) in
          let used = ref false in
          prof "placement late scan" (fun () ->
            let s = Late_index.query passed (Lazy.force acc_of.(i)) in
            if s < max_int then used := true;
            if s < max_int && s - dur < !latest then latest := s - dur);
          (* an item that holds ancillas moves only toward a later item that uses it *)
          if n > 0 && not !used then latest := t;
          (* a guard's selector read ends by the guard's start (its final one: the guard is a
             later item) *)
          (if sel_guard.(i) >= 0 && start.(sel_guard.(i)) - dur < !latest then
             latest := start.(sel_guard.(i)) - dur);
          if !latest > t then begin
            let d = demand_of items.(i) and dl = live_delta items.(i) in
            (* a release held later keeps its ancillas live meanwhile, within the budget *)
            let live_ok t' =
              if n > 0 then (match budget, l0 with
                (* its ancillas at the new window, the old window given back *)
                | Some b, Some l ->
                    l + max_level_in (add_range !live_profile t (t + dur) (- n)) t' (t' + dur) + n <= b
                | _ -> true)
              else dl >= 0 || (match budget, l0 with
              | Some b, Some l -> l + max_level_in !live_profile t t' - dl <= b
              | _ -> true) in
            let lead = item_lead items.(i) in
            commit_lead d t dur lead (-1);
            let t' = match fits_lead move_cap d !latest dur lead with
              | None when live_ok !latest -> !latest | _ -> t in
            commit_lead d t' dur lead 1;
            if t' <> t then begin
              start.(i) <- t'; moved := true;
              (* the first entry matching (time, delta) moves; equal entries are interchangeable *)
              if dl <> 0 then begin
                (* -dl from t on, then +dl from t' > t on: the levels in [t, t') less dl, with
                   breakpoints at t and t' (the same map, touching only [t, t')) *)
                live_profile := add_range !live_profile t t' (- dl);
                let h = Lazy.force lev_at in
                match Hashtbl.find_opt h (t, dl) with
                | Some ps when not (IS.is_empty ps) ->
                    let p = IS.min_elt ps in
                    Hashtbl.replace h (t, dl) (IS.remove p ps);
                    Hashtbl.replace h (t', dl) (IS.add p (Option.value ~default:IS.empty (Hashtbl.find_opt h (t', dl))));
                    lev.(p) <- (t', dl); lev_moved := true
                | _ -> ()
              end;
              if n > 0 then begin
                (* the window of its own ancillas moves with it: both live events *)
                live_profile := add_range (add_range !live_profile t (t + dur) (- n)) t' (t' + dur) n;
                let h = Lazy.force lev_at in
                let shift key u' = match Hashtbl.find_opt h key with
                  | Some ps when not (IS.is_empty ps) ->
                      let p = IS.min_elt ps in
                      let key' = (u', snd key) in
                      Hashtbl.replace h key (IS.remove p ps);
                      Hashtbl.replace h key' (IS.add p (Option.value ~default:IS.empty (Hashtbl.find_opt h key')));
                      lev.(p) <- key'; lev_moved := true
                  | _ -> () in
                shift (t, n) t'; shift (t + dur, - n) (t' + dur)
              end;
              prof "placement late lists" @@ fun () ->
              (* the item's own entries (one each for a movable item; an item with ancillas of
                 its own has a second one, the end of their window), by position *)
              (let (u, du, dd, dl) = tarr.(tpos.(i)) in
               if u = t && dd == d then tarr.(tpos.(i)) <- (t', du, dd, dl));
              (if n > 0 && tpos.(i) > 0 then
                 let (u, du, dd, dl) = tarr.(tpos.(i) - 1) in
                 if u = t + dur && du = 0 && dl = - n then tarr.(tpos.(i) - 1) <- (t' + dur, du, dd, dl));
              let same it = match it, items.(i) with
                | SOp (_, f1), SOp (_, f2) -> f1 == f2
                | SLoop a, SLoop b -> a == b
                | SCall a, SCall b -> a == b
                | _ -> false in
              let main = if n > 0 then ipos.(i) - 1 else ipos.(i) in
              let (it, u, du, r, dd, dl) = iarr.(main) in
              if same it && u = t && du = dur then iarr.(main) <- (it, t', du, r, dd, dl);
              if n > 0 then begin
                let (it, u, du, r, dd, dl) = iarr.(ipos.(i)) in
                if same it && u = t + dur && du = 0 then iarr.(ipos.(i)) <- (it, t' + dur, du, r, dd, dl)
              end
            end
          end
        end;
        (* i at its final start, for the movable items before it *)
        if i > first_movable then prof "placement late index" (fun () ->
          Late_index.add passed (Lazy.force acc_of.(i)) start.(i))
      done;
      if !lev_moved then live_events := Array.to_list lev);
      timed := List.rev (Array.to_list tarr);
      infos := List.rev (Array.to_list iarr);
      ignore !moved;
      let placed = Array.to_list (Array.mapi (fun i (_, emit_at) -> emit_at start.(i)) placed) in
      Array.iteri (fun i v -> unit_peaks.(i) <- max unit_peaks.(i) v) (segment_peaks ());
      note_peak (Option.map (fun l -> l + IM.fold (fun _ v acc -> max acc v) !live_profile 0) l0);
      if !derive_contracts then begin
        (* the segment as placed, every call and packed loop at its printed peaks (C1.4) *)
        let pd (it, _, dur, _, d, _) = if dur = 0 then d else item_printed it d in
        let item_flag = !busy_flag in
        let sweep = if not (tracks_holds ()) then
            List.rev_map (fun ((_, t, dur, _, _, dl) as x) -> (t, dur, pd x, dl)) !infos
          else begin
            (* F82: each item's decoders from its window's start, and the holds placed before the
               segment under the windows that open before it *)
            let windowed = List.concat_map (fun ((it, t, dur, _, _, dl) as x) ->
                let d = pd x in
                let l = if d.(2) > 0 then item_lead it else 0 in
                if l = 0 then [ (t, dur, d, dl) ]
                else let dec, rest = decoder_part d in [ (t - l, dur + l, dec, 0); (t, dur, rest, dl) ]) !infos in
            let lead = List.fold_left (fun m ((it, t, _, _, _, _) as x) ->
                if (pd x).(2) > 0 then max m (item_lead it - t) else m) 0 !infos in
            let earlier = window_holds ~env:(loop_env ()) !base lead !holds in
            if earlier <> [] && Lazy.force f82_trace then
              Printf.eprintf "[f82] %s: a segment's windows open %d ns before it over %d holds\n%!"
                !current_unit lead (List.length earlier);
            List.map (fun (a, b, n) -> let d = M.zero_services () in d.(2) <- n; (a, b - a, d, 0)) earlier @ windowed
          end in
        segment_sweep := sweep;
        let printed_sweep = trip_peaks sweep in
        raise_printed printed_sweep;
        (* the reserved peaks stay at least the printed ones (a caller reserves a callee's) *)
        if tracks_holds () then unit_peaks.(2) <- max unit_peaks.(2) printed_sweep.(2);
        (* a top-level segment is logged below; a nested one marks its enclosing item *)
        if !win_depth = 1 then busy_flag := item_flag;
        let patch0 = !patch in
        (match !patch, patch_sweep (List.rev_map (fun (it, t, dur, _, _, _) -> (it, t, dur)) !infos) with
         | Some a, Some (pk, fin) -> note_patch (Some (a + pk)); patch := Some (a + fin)
         | _ -> note_patch None; patch := None);
        if !win_depth = 1 then begin
          (* the service window (C1.7): this segment's items that hold a service; a packed loop is a
             statement the VM may time by intervals, as a barrier is *)
          let lo = ref max_int and hi = ref 0 in
          List.iter (fun ((it, t, dur, _, _, _) as x) ->
            if dur > 0 && has_service (pd x) then (lo := min !lo t; hi := max !hi (t + dur));
            match it, lit !base with
            | SLoop _, Some b when dur > 0 ->
                first_block := Some (match !first_block with Some f -> min f (b + t) | None -> b + t)
            | _ -> ()) !infos;
          (* a maintained patch is charged to the unit while it is held, whether or not an
             operation holds a service then: from its request (the segment's start when it
             was held before) to its release (the segment's end when it is still held) *)
          let held = List.filter_map (fun (it, t, _, _, _, _) -> match it with
            | SOp (ReqA (_, _, true), _) -> Some (t, false)
            | SOp (RelA (_, _, true), _) -> Some (t, true)
            | _ -> None) !infos in
          if patch0 <> Some 0 || held <> [] then begin
            let from = if patch0 <> Some 0 then 0 else List.fold_left (fun m (t, _) -> min m t) max_int held in
            let until = if !patch <> Some 0
              then List.fold_left (fun m (_, t, dur, _, _, _) -> max m (t + dur)) 0 !infos
              else List.fold_left (fun m (t, released) -> if released then max m t else m) 0 held in
            if until > from then (lo := min !lo from; hi := max !hi until)
          end;
          if !lo < max_int then
            busy_log := (fold (Add (!base, Lit !lo)), fold (Add (!base, Lit !hi))) :: !busy_log
        end
      end;
      (* `reserve-maintenance`: the VM charges every live `patch` block its maintenance, so C6
         checks the segment with those loads: each request's blocks until its release, and the
         blocks held when the segment starts from its start, until the release of a base no
         request of the segment opened (to the segment's end for the rest) *)
      let held_loads = match !patch_maintenance with
        | None -> []
        | Some (block, load) ->
            let span = List.fold_left (fun m (_, t, dur, _, _, _) -> max m (t + dur)) 0 !infos in
            let xs = List.rev_map (fun (it, t, _, _, _, _) -> (it, t)) !infos in
            let own, symbolic, open_blocks = request_holds ~block ~load span xs in
            let timed t u b = if u > t && b > 0 then [ (t, u - t, Array.map (fun v -> v * b) load, 0) ] else [] in
            let requested = release_times ~requests:true xs in
            let opened base t =
              List.exists (fun u -> u <= t) (Option.value ~default:[] (Hashtbl.find_opt requested (fold base))) in
            let earlier = List.filter_map (fun (it, t) -> match it with
              | SOp (RelA (base, n, true), _) when not (opened base t) ->
                  Some (t, Option.map (fun k -> (k + block - 1) / block) (lit n))
              | _ -> None) xs in
            let early = List.concat_map (fun (t, b) -> match b with Some b -> timed 0 t b | None -> []) earlier in
            (match !held_patches with
             | Some held0 when not symbolic && List.for_all (fun (_, b) -> b <> None) earlier ->
                 let released = List.fold_left (fun a (_, b) -> a + Option.value ~default:0 b) 0 earlier in
                 let rest = max 0 (held0 - released) in
                 held_patches := Some (rest + open_blocks);
                 timed 0 span rest @ early @ own
             | _ -> held_patches := None; early @ own) in
      prof "c6_segment" (fun () -> c6_segment (check_capacity_of ctx.m)
        ~budget:(match budget, l0 with Some b, Some l -> Some (b, l) | _ -> None) (held_loads @ !timed));
      if !patch_loads && !derive_contracts then begin
        if !held_patches = None then patch_tight_ok := false;
        List.iter (fun (it, _, dur, _, _, _) -> match it with
          | SCall pk when dur > 0 ->
              if Option.join (Hashtbl.find_opt printed_patch_peaks pk.pname) <> Some 0
              && not (Hashtbl.mem patches_in_printed pk.pname) then patch_tight_ok := false
          | SLoop lp when dur > 0 -> if lp.lpatch <> Some 0 && not lp.lpatch_tight then patch_tight_ok := false
          | _ -> ()) !infos;
        let extras = List.filter_map (fun (it, t, dur, _, _, _) -> match it with
            | SCall pk when dur > 0 -> (match Hashtbl.find_opt patch_extra pk.pname with
                | Some e when Array.exists (( <> ) 0) e ->
                    let l = if e.(2) > 0 && tracks_holds () then item_lead it else 0 in Some (t - l, dur + l, e, 0)
                | _ -> None)
            | _ -> None) !infos in
        Array.iteri (fun i x -> patch_combined.(i) <- max patch_combined.(i) x)
          (trip_peaks (held_loads @ !segment_sweep @ extras))
      end;
      live := Option.map (fun l -> List.fold_left (fun a (_, d) -> a + d) l !live_events) !live;
      shadow := Option.map (fun l -> List.fold_left (fun a (_, d) -> a + d) l !live_events) !shadow;
      if !restore && !sym_open = 0 then (live := !shadow; restore := false);
      segments := List.rev_map (fun (it, t, dur, route, d, dl) ->
        let e = match route with
          | Some r -> max (t + dur) (Option.value ~default:0 (Hashtbl.find_opt route_last r))
          | None -> t + dur in
        if !win_depth = 1 then begin
          let acc = window_accesses ctx it in
          match it with
          | SCall pk when !call_windows && dur > 0
                          && (match Hashtbl.find_opt windows pk.pname with
                              | Some w -> Array.length w = List.length acc | None -> false) ->
              (* the callee's own windows: its contract exports when it uses each block *)
              let w = Hashtbl.find windows pk.pname in
              List.iteri (fun p a ->
                win_log := ([ a ], fold (Add (!base, Lit (t + fst w.(p)))), fold (Add (!base, Lit (t + snd w.(p))))) :: !win_log) acc
          | _ -> win_log := (acc, fold (Add (!base, Lit t)), fold (Add (!base, Lit e))) :: !win_log
        end;
        if !win_depth = !gwin_depth then begin
          let acc = window_accesses ctx it in
          match it with
          (* `spacelike-trips`: a trip called inside a presence loop or a guard logs its own windows, so the
             loop's window on the carry's records is the trip's (else the loop holds them over the whole trip) *)
          | SCall pk when !spacelike_trips && !call_windows && is_spacelike_trip pk.pname && dur > 0
                          && (match Hashtbl.find_opt windows pk.pname with
                              | Some w -> Array.length w = List.length acc | None -> false) ->
              let w = Hashtbl.find windows pk.pname in
              List.iteri (fun p a ->
                gwin_log := ([ a ], fold (Add (!base, Lit (t + fst w.(p)))), fold (Add (!base, Lit (t + snd w.(p))))) :: !gwin_log) acc
          (* its release entry (zero duration) carries only the live count, as the pipeliner reads it *)
          | SCall pk when !spacelike_trips && !call_windows && is_spacelike_trip pk.pname && dur = 0 -> ()
          | _ -> gwin_log := (acc, fold (Add (!base, Lit t)), fold (Add (!base, Lit e))) :: !gwin_log
        end;
        { p_item = it; p_t = t; p_dur = dur; p_end = e; p_d = d; p_dl = dl }) !infos :: !segments;
      out := List.rev_append placed !out;
      if tracks_holds () then
        List.iter (fun (it, t, dur, _, d, _) ->
          let p = (if dur = 0 then d else item_printed it d).(2) in
          if dur > 0 && p > 0 then begin
            let l = item_lead it in
            let from = if t >= l then fold (Add (!base, Lit (t - l))) else fold (Sub (!base, Lit (l - t))) in
            holds := { h_from = from; h_to = fold (Add (!base, Lit (t + dur))); h_dec = p } :: !holds
          end) !infos;
      base := fold (Add (!base, Lit !finish))
    end;
    stmt_decoders := 0 in
  let barrier ?(what = "") ?(ledger = false) ?(lead = 0) (prog, span) =
    let own = !stmt_decoders in
    flush (); incr barriers; out := prog :: !out;
    let start = !base in
    base := clean (Add (!base, span_bound span));
    (* `software-frames`: a loop, guard or dispatch whose body writes the ledger exports its guards' reads up to
       its end; what follows starts one ns later (`ledger_writers`), and after a loop also its trips' lead
       (`ledger_lead`) *)
    if ledger && !software_frames then base := fold (Add (!base, Lit (1 + lead)));
    (* F82: the statement's decoders over its span (a loop records its own, `loop_at`) *)
    if tracks_holds () && own > 0 then holds := { h_from = start; h_to = !base; h_dec = own } :: !holds;
    if !derive_contracts && !win_depth = 1 then begin
      (match lit start, !first_block with
       | Some b, None -> first_block := Some b
       | Some b, Some f -> first_block := Some (min f b)
       | None, _ -> ());
      (* a statement run while a maintained patch is held is charged that patch's load *)
      if !busy_flag || !patch <> Some 0 then busy_log := (start, !base) :: !busy_log
    end;
    if !win_depth = 1 then begin
      match !win_item with
      | Some src ->
          (match summarize ctx.formals src with
           | Some fps ->
               let acc = List.map (fun f -> { space = f.fspace; sp = Linear_terms.span_of f.fbase f.flen; write = f.fwrite }) fps in
               win_log := (acc, start, !base) :: !win_log
           | None -> win_ok := false)
      | None -> win_ok := false
    end;
    if !win_depth = !gwin_depth then begin
      match Option.bind !gwin_item (summarize ctx.formals) with
      | Some fps ->
          let acc = List.map (fun f -> { space = f.fspace; sp = Linear_terms.span_of f.fbase f.flen; write = f.fwrite }) fps in
          gwin_log := (acc, start, !base) :: !gwin_log
      | None -> gwin_ok := false
    end in
  let inner_budget () = match budget, !live with Some b, Some l -> Some (b - l) | _ -> None in
  let nested ctx ~budget ~live0 base body =
    let saved = !live_offset in
    (match !live with Some l -> live_offset := saved + l | None -> unit_live_peak := None);
    let ptsaved = !patch_offset in
    if !derive_contracts then
      (match !patch with Some l -> patch_offset := ptsaved + l | None -> unit_patch_peak := None);
    let r = schedule ctx ~budget ~live0 base body in
    live_offset := saved; patch_offset := ptsaved; r in
  (* `independent-trips` (see `independent_trips`): the period and the total of a loop whose body
     is only barrier calls with trips proved disjoint, or None (the loop stays serial).  Called
     after the body was scheduled (`last_body` is the body's). *)
  let independent_loop v lo hi (body : prog) (trip : idx) (live_after : int option) : (idx * idx) option =
    (* `closed-spans`: a closed trip span is its value *)
    let trip = match closed_value trip with Some n -> Lit n | None -> trip in
    let trace m = if Sys.getenv_opt "SYSC_TRIPS_TRACE" <> None then
        Printf.eprintf "[independent] %s: loop %s < %s: %s\n%!" !current_unit v (pp (count_bound lo hi)) m in
    let no m = trace m; None in
    let calls = List.filter (fun p -> p <> Skip) (items body) in
    let calls = List.filter_map (function Call (name, args) -> Some (name, args) | _ -> None) calls
                |> fun cs -> if List.length cs = List.length (List.filter (fun p -> p <> Skip) (items body)) then cs else [] in
    let binders = List.map (fun (w, _, _) -> w) !enclosing_loops in
    let count = count_bound lo hi in
    let rec has_sum (e : idx) = match e with
      | Sum _ -> true
      | Lit _ | Var _ -> false
      | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) -> has_sum a || has_sum b
      | Arr (_, a) | TableMax (_, a) -> has_sum a
      | _ -> true in
    if calls = [] then None
    else if fst !last_body <> List.length calls || snd !last_body <> [] then no "the body is not only barrier calls"
    else if List.mem v (expr_vars lo @ expr_vars hi) then no "the bounds read the index"
    else if live_after <> Some 0 then no "the body changes the live count"
    else if List.mem v (expr_vars trip) || has_sum trip then no "the trip span reads the index or a sum"
    else if List.exists (fun w -> List.mem w (expr_vars trip @ expr_vars count)) binders then
      no "the trip span or count reads an enclosing index"
    else
    let cap = capacity_of ctx.m in
    let facts = List.map (fun (name, args) ->
        match Hashtbl.find_opt footprints name, Hashtbl.find_opt ctx.formals name,
              call_services name, private_bound ctx name args with
        | Some (Some fps), Some fs, Some d, Some s
          when List.length fs = List.length args && Array.for_all2 ( <= ) d cap ->
            Some (fps, List.combine fs args, d, s)
        | _ -> None) calls in
    if List.mem None facts then no (String.concat "; " (List.map (fun (name, args) ->
        Printf.sprintf "%s: footprint %s, formals %b, contract %s, private %s" name
          (match Hashtbl.find_opt footprints name with Some (Some _) -> "yes" | Some None -> "none" | None -> "absent")
          (match Hashtbl.find_opt ctx.formals name with Some fs -> List.length fs = List.length args | None -> false)
          (match Hashtbl.find_opt contract_services name with
           | Some d -> if Array.for_all2 ( <= ) d cap then "within" else
               "above machine (" ^ String.concat ", " (List.filter_map (fun i ->
                 if d.(i) > cap.(i) then Some (Printf.sprintf "%s %d > %d" M.service_names.(i) d.(i) cap.(i))
                 else None) (List.init M.n_services Fun.id)) ^ ")"
           | None -> "absent")
          (match private_bound ctx name args with Some s -> string_of_int s | None -> "none")) calls)) else
    let facts = List.filter_map Fun.id facts in
    let d = Array.init M.n_services (fun i -> List.fold_left (fun m (_, _, d, _) -> max m d.(i)) 0 facts) in
    let priv = List.fold_left (fun m (_, _, _, s) -> max m s) 0 facts in
    let room = inner_budget () in
    let k = List.fold_left min !trips_cap
        (List.filter_map (fun i -> if d.(i) > 0 && cap.(i) < max_int then Some (cap.(i) / d.(i)) else None)
           (List.init M.n_services Fun.id)
         @ (if priv = 0 then [] else [ (match room with Some r -> r / priv | None -> 0) ])) in
    if k < 2 then no (Printf.sprintf "at most %d trip at once (%s; private %d, room %s)" k
        (String.concat ", " (List.filter_map (fun i ->
           if d.(i) > 0 && cap.(i) < max_int then
             Some (Printf.sprintf "%s %d/%d" M.service_names.(i) cap.(i) d.(i)) else None)
           (List.init M.n_services Fun.id)))
        priv (match room with Some r -> string_of_int r | None -> "none")) else
    let n_entries = List.fold_left (fun a (fps, _, _, _) -> a + List.length fps) 0 facts in
    if n_entries > 512 then no (Printf.sprintf "%d footprint entries" n_entries) else
    (* the two trips, at the index advanced by 1 + e (e a fresh natural), both existing *)
    let w = Var "rv_pipetrip" and e = Var "rv_pipedist" in
    let dist = Add (e, Lit 1) in
    let at dd = [ (v, fold (Add (Add (lo, w), dd))) ] in
    let exists = [ Linear_facts.fsub (Linear_bounds.below_form hi)
                     (Linear_facts.fadd (Linear_bounds.form_of (fold (Add (Add (lo, w), dist)))) ([], 1)) ]
                 @ Linear_bounds.choice_facts lo @ Linear_bounds.choice_facts hi in
    let entries dd = List.concat_map (fun (fps, sub, _, _) ->
        let sub = List.map (fun (f, a) -> (f, fold (subst_idx dd a))) sub in
        let inst e = fold (subst_idx sub e) in
        List.map (fun f -> (f.fspace, f.fwrite, inst f.fbase, inst f.flen,
                            List.map (fun (h, l) -> (inst h, inst l)) f.fguard)) fps) facts in
    let t0 = Unix.gettimeofday () in
    let free = with_more_facts ~terms:[ fold (Add (lo, w)); fold (Add (Add (lo, w), dist)) ] exists @@ fun () ->
      Linear_bounds.with_fact_atoms @@ fun () ->
      let a = entries (at (Lit 0)) and b = entries (at dist) in
      let ge x y = Linear_bounds.provable_ge (Linear_facts.fsub (Linear_bounds.form_of x) (Linear_bounds.form_of y)) in
      let apart_now (_, _, ba, la, _) (_, _, bb, lb, _) =
        lit la = Some 0 || lit lb = Some 0
        || (match lit la, lit lb with
            | Some x, Some y -> not (Address_separation.may_overlap (Linear_terms.span_of ba (Lit x)) (Linear_terms.span_of bb (Lit y)))
            | _ -> false)
        || ge bb (fold (Add (ba, la))) || ge ba (fold (Add (bb, lb))) in
      (* an entry's accesses happen only where its loops run: hi > lo for each of its guards, read
         as `loop_at` reads a loop's range (a presence `1 - (1 - x)` runs only when x >= 1, and
         `1 - (1 - (1 - y))` only when y = 0; otherwise hi does not truncate there) *)
      let guard_facts (h, l) =
        let below = Linear_facts.fadd (Linear_facts.fsub (Linear_bounds.below_form h) (Linear_bounds.form_of l)) ([], -1) in
        below :: (match fold l, fold h with
          | Lit 0, Sub (Lit 1, Sub (Lit 1, Sub (Lit 1, y))) -> [ Linear_facts.fneg (Linear_bounds.form_of y) ]
          | Lit 0, Sub (Lit 1, Sub (Lit 1, x)) -> [ Linear_facts.fadd (Linear_bounds.form_of x) ([], -1) ]
          | _ -> []) in
      let apart ((_, _, _, _, gx) as x) ((_, _, _, _, gy) as y) =
        apart_now x y
        || ((gx <> [] || gy <> [])
            && Linear_bounds.with_facts ~ge:(List.concat_map guard_facts (gx @ gy))
                 (fun () -> apart_now x y)) in
      let conflicting ((sa, wa, _, _, _) as x) ((sb, wb, _, _, _) as y) =
        not (sa <> sb || not (wa || wb) || apart x y) in
      let report x y =
        trace (Printf.sprintf "not proved apart: %s [%s, +%s) and [%s, +%s)" (let (s, _, _, _, _) = x in s)
                 (pp (let (_, _, b, _, _) = x in b)) (pp (let (_, _, _, l, _) = x in l))
                 (pp (let (_, _, b, _, _) = y in b)) (pp (let (_, _, _, l, _) = y in l)));
        let pg g = String.concat ", " (List.map (fun (h, l) -> pp l ^ " < " ^ pp h) g) in
        trace (Printf.sprintf "  guards [%s] and [%s]" (pg (let (_, _, _, _, g) = x in g)) (pg (let (_, _, _, _, g) = y in g)));
        if Sys.getenv_opt "SYSC_TRIPS_TRACE" = Some "2" then begin
          let pf ((t, c) : Linear_facts.form) =
            String.concat " + " (List.map (fun (a, k) -> Printf.sprintf "%d*%s" k a) t) ^ Printf.sprintf " + %d" c in
          let (_, _, ba, la, _) = x and (_, _, bb, lb, _) = y in
          Printf.eprintf "  goal1: %s >= 0\n  goal2: %s >= 0\n%!"
            (pf (Linear_facts.fsub (Linear_bounds.form_of bb) (Linear_bounds.form_of (fold (Add (ba, la))))))
            (pf (Linear_facts.fsub (Linear_bounds.form_of ba) (Linear_bounds.form_of (fold (Add (bb, lb))))));
          List.iter (fun f -> Printf.eprintf "  fact: %s >= 0\n" (pf f)) !Linear_facts.facts_ge
        end in
      (* the same entry of the two trips first (a shared operand fails there at once), then
         every pair *)
      let diagonal = List.length a = List.length b
                     && List.for_all2 (fun x y -> not (conflicting x y) || (report x y; false)) a b in
      diagonal && List.for_all (fun x -> List.for_all (fun y ->
        not (conflicting x y) || (report x y; false)) b) a in
    trace (Printf.sprintf "independence %s (%d footprint entries, %.1f s)"
             (if free then "proved" else "not proved") n_entries (Unix.gettimeofday () -. t0));
    if not free then None else
    (* a literal bound of the count, when one exists *)
    let c = match lit count with Some c -> Some c | None -> Sysc_ir.upper count in
    let k, period = match c with
      | Some c when c <= k -> (c, Lit 0)
      | _ ->
          let x = fold (Sub (count, Lit k)) in
          (k, fold (Mul (Sub (x, Sub (x, Lit 1)), Div (Add (trip, Lit (k - 1)), Lit k)))) in
    if S.declared_step v period then no "the period would read as a declared step" else begin
      (* C6, closed form: k calls' contracts at once within every service, and k calls' private
         ancillas within the room the enclosing scopes leave *)
      Array.iteri (fun i x ->
        if x > 0 && cap.(i) < max_int && k * x > cap.(i) then
          refuse "C6: %s load %d of %d independent trips exceeds the machine's %d"
            M.service_names.(i) (k * x) k cap.(i)) d;
      (match room with
       | Some r when k * priv > r ->
           refuse "C6: %d private ancillas of %d independent trips exceed the room %d" (k * priv) k r
       | _ -> ());
      incr c6_checked;
      Array.iteri (fun i x -> unit_peaks.(i) <- max unit_peaks.(i) (k * x)) d;
      if priv > 0 then note_peak (Option.map (fun l -> l + k * priv) !live);
      (* k trips at once, each call at its printed peaks *)
      printed_trips ~count k
        (Array.init M.n_services (fun i -> List.fold_left (fun m (name, _) ->
           max m (printed_of name (Option.get (call_services name))).(i)) 0 calls))
        (List.fold_left (fun acc (name, _) ->
           match acc, Option.join (Hashtbl.find_opt printed_patch_peaks name) with
           | Some m, Some x -> Some (max m x) | _ -> None) (Some 0) calls);
      trace (Printf.sprintf "every %s, up to %d trips at once (contract %s, private %d, room %s)" (pp period) k
               (String.concat " " (Array.to_list (Array.mapi (fun i x -> Printf.sprintf "%s=%d/%d" M.service_names.(i) x cap.(i)) d)))
               priv (match room with Some r -> string_of_int r | None -> "none"));
      trip_conditions := Printf.sprintf "%s: the trips of the loop over `%s` (calls %s) touch disjoint cells at every distance, \
                                         proved by P6 (independent-trips); up to %d at once"
          !current_unit v (String.concat ", " (List.sort_uniq compare (List.map fst calls))) k :: !trip_conditions;
      let total = fold (Add (Mul (Sub (count, Lit 1), period), Mul (Sub (Lit 1, Sub (Lit 1, count)), trip))) in
      Some (period, total)
    end in
  (* A loop scheduled from `at`: its listing, its total span, and the live count its body
     leaves (relative to its entry). *)
  let loop_at_body ~(before : hold list) ~(trips : int option ref) ~(trip_span : idx option ref)
      (at : idx) v lo hi body : string * S.prog * idx * int option =
    (* in a unit with facts, the body also knows its binder's range: lo <= v < hi *)
    (* a presence loop (`for v < 1 - (1 - x)`) runs its body only when x >= 1; when x is
       itself `1 - y`, only when y = 0 *)
    let presence = match fold lo, fold hi with
      | Lit 0, Sub (Lit 1, Sub (Lit 1, Sub (Lit 1, y))) -> [ Linear_facts.fneg (Linear_bounds.form_of y) ]
      | Lit 0, Sub (Lit 1, Sub (Lit 1, x)) -> [ Linear_facts.fadd (Linear_bounds.form_of x) ([], -1) ]
      | _ -> [] in
    let range = if not (Linear_bounds.has_facts ()) then [] else
      presence @
      [ Linear_facts.fsub (Linear_bounds.form_of (Var v)) (Linear_bounds.form_of lo)
      ; Linear_facts.fadd (Linear_facts.fsub (Linear_bounds.below_form hi) (Linear_bounds.form_of (Var v))) ([], -1) ]
      @ Linear_bounds.choice_facts lo @ Linear_bounds.choice_facts hi in
    let saved_pipelined = !pipelined_inside and saved_plain = !pipelined_plain in
    pipelined_inside := []; pipelined_plain := [];
    let b, finish, live_after = with_enclosing v lo hi @@ fun () ->
      if range = [] then nested ctx ~budget:(inner_budget ()) ~live0:(Some 0) at body
      else with_more_facts ~frames:false ~terms:[ Var v ] range (fun () ->
        nested ctx ~budget:(inner_budget ()) ~live0:(Some 0) at body) in
    (* k trips of the segment in flight (the body was one segment, [s] its span) *)
    let loop_trips k (seg : placed list) (s : int) =
      if !derive_contracts then begin
        let d = printed_trip seg s in
        printed_trips ~count:(Sub (hi, lo)) k d (seg_patch_peak seg);
        if tracks_holds () then begin
          (* F82: k trips at once, and what was placed before the loop under their windows *)
          let k = match Sysc_box.upper (loop_env ()) (fold (Sub (hi, lo))) with Some c -> min k c | None -> k in
          trips := Some (k * d.(2));
          let prior = peak_of (window_holds ~env:(loop_env ()) at (seg_lead seg) before) in
          if prior > 0 && Lazy.force f82_trace then
            Printf.eprintf "[f82] %s: loop %s, %d trips of %d decoders, %d held before it under its windows\n%!"
              !current_unit v k d.(2) prior;
          if prior > 0 then begin
            let x = M.zero_services () in
            x.(2) <- k * d.(2) + prior;
            raise_printed x;
            unit_peaks.(2) <- max unit_peaks.(2) x.(2)
          end
        end
      end in
    let body_pipelined = !pipelined_inside and body_plain = !pipelined_plain in
    pipelined_inside := body_pipelined @ saved_pipelined;
    pipelined_plain := body_plain @ saved_plain;
    let span = relative_span finish at in
    let trip = Table_numbers.common_trip v lo hi (span_bound span) in
    trip_span := Some trip;
    let clocked = !trip_clocks && List.mem v (expr_vars trip)
                  && clockable v trip
                  && not (List.mem v (expr_vars lo @ expr_vars hi))
                  && not (List.mem v body_pipelined) in
    let period_l = lazy (prof "period bound" (fun () -> Sysc_alloc.bound_over ~v ~lo ~hi trip)) in
    let inner_presence = !last_presence in
    let single = Sysc_ir.at_most_one lo hi in
    frames_only_loop := !frame_layers && only_frames body;
    (match Sys.getenv_opt "SYSC_PIPE_TRACE" with
     | Some n when List.mem !current_unit (String.split_on_char '+' n) ->
         Printf.eprintf "[pipe] %s: loop %s: body %d barriers, %d segments; clocked %b; period %s; inner presence %b\n%!"
           !current_unit v (fst !last_body) (List.length (snd !last_body)) clocked
           (match lit (Lazy.force period_l) with Some s -> string_of_int s | None -> "symbolic") (inner_presence <> None)
     | _ -> ());
    let piped = if (not !pipeline_loops && not (Hashtbl.mem Expand_checks.decode_binders v))
                   || Hashtbl.mem Expand_prog.seam_staggered v then None else begin
      match !last_body, (if clocked then None else lit (Lazy.force period_l)), inner_presence with
      | (0, [ seg ]), Some s, _ | (1, []), Some s, Some seg
        when not (List.mem v (expr_vars lo @ expr_vars hi)) && not single ->
          Option.map (fun p -> (p, s, seg)) (prof "pipeline" (fun () -> pipeline ctx ~budget:(inner_budget ()) v lo hi seg s))
      | _ -> None end in
    last_presence := (match !last_body with
      | (0, [ seg ]) when single -> Some seg
      | _ -> None);
    if piped <> None then begin
      pipelined_inside := expr_vars lo @ expr_vars hi @ !pipelined_inside;
      pipelined_plain := vars_outside_pow lo @ vars_outside_pow hi @ !pipelined_plain end;
    let indep = if !independent_trips && piped = None && not clocked && not single
      then independent_loop v lo hi body (span_bound span) live_after else None in
    match piped with
    | Some (pd, s, seg) when not (!adaptive_pitch && pd.free) ->
        if !adaptive_pitch && Sys.getenv_opt "SYSC_ADAPTIVE_TRACE" = Some "1" then
          Printf.eprintf "[adaptive] loop %s: trips conflict, P=%d kept\n%!" v pd.pitch;
        let p = pd.pitch in
        (* `memory-tails`: the trip's tail, as `pipeline` took it *)
        let tails = if !memory_tails && not !adaptive_pitch then Some (trip_tail seg) else None in
        (* the superposed trips, re-checked; their peaks are the unit's *)
        let count = lit (count_bound lo hi) in
        (* the unit's peaks as the VM charges the loop: ceil(S/P) trips at one trip's peak (S from
           the trip's earliest decode window), at most the loop's trips *)
        let overlap = (s + seg_lead seg + p - 1) / p in
        let overlap = match count with Some c when c >= 1 -> min c overlap | _ -> overlap in
        (* the superposed trips, copy by copy while that is cheap, else the closed form (overlap
           times one trip's peak, an upper bound of the superposed load), as for `adaptive-pitch` *)
        if (overlap + 1) * List.length seg <= 65536 then begin
          let sup = superposed ?count seg p s in
          c6_segment (check_capacity_of ctx.m)
            ~budget:(if tails = None then Option.map (fun b -> (b, 0)) (inner_budget ()) else None) sup;
          reset_segment ();
          List.iter (fun (t, dur, d, _) -> if dur > 0 then commit d t dur) sup;
          Array.iteri (fun i x -> unit_peaks.(i) <- max unit_peaks.(i) x) (segment_peaks ());
          reset_segment ()
        end else begin
          let cap = check_capacity_of ctx.m in
          Array.iteri (fun i x ->
            if overlap * x > cap.(i) then begin
              let msg = Printf.sprintf "C6: %s load %d of %d overlapping trips exceeds the machine's %d"
                  M.service_names.(i) (overlap * x) overlap cap.(i) in
              last_over := Some (i, overlap * x - cap.(i), msg);
              refuse "%s" msg
            end) (trip_peaks (superposed ~count:1 seg s s));
          incr c6_checked
        end;
        Array.iteri (fun i x -> unit_peaks.(i) <- max unit_peaks.(i) (overlap * x))
          (trip_peaks (superposed ~count:1 seg s s));
        loop_trips overlap seg s;
        (* the overlapping trips' private ancillas, all held at once, as in the adaptive branch
           (F59): the body's own segment recorded one trip's, and a caller's packing room
           (`private_bound`) reads this peak *)
        (let live_peak = List.fold_left (fun (l, m) (_, x) -> let l = l + x in (l, max m l)) (0, 0)
             (List.sort compare (List.filter_map (fun (t, _, _, dl) -> if dl <> 0 then Some (t, dl) else None)
                (superposed ~count:1 seg s s))) |> snd in
         if live_peak > 0 then note_peak (Option.map (fun l -> l + (match tails with
           | Some steps -> tail_sum steps s p
           | None -> overlap * live_peak)) !live));
        let n = count_bound lo hi in
        let total = fold (Add (Mul (Sub (n, Lit 1), Lit p), Mul (Sub (Lit 1, Sub (Lit 1, n)), Lit s))) in
        ("pipelined loop " ^ v, S.ForRange (v, lo, hi, Lit p, b), total, live_after)
    | Some (pd, s, seg) ->
        (* `adaptive-pitch` on a loop whose trips conflict at no distance (see `adaptive_pitch`) *)
        let p = pd.pitch in
        let cap = check_capacity_of ctx.m and budget = inner_budget () in
        let one = superposed ~count:1 seg s s in
        let peaks = trip_peaks one in
        let live_peak = List.fold_left (fun (l, m) (_, x) -> let l = l + x in (l, max m l)) (0, 0)
            (List.sort compare (List.filter_map (fun (t, _, _, dl) -> if dl <> 0 then Some (t, dl) else None) one)) |> snd in
        let n = count_bound lo hi in
        (* k trips at once: C6 on k times one trip's profile (O(operations), no copies), and
           the unit's peaks and live count as the VM charges them *)
        let together k =
          c6_segment cap ~budget:(Option.map (fun b -> (b, 0)) budget)
            (List.map (fun (t, dur, d, dl) -> (t, dur, Array.map (fun x -> k * x) d, k * dl)) one);
          Array.iteri (fun i x -> unit_peaks.(i) <- max unit_peaks.(i) (k * x)) peaks;
          loop_trips k seg s;
          if live_peak > 0 then note_peak (Option.map (fun l -> l + k * live_peak) !live) in
        (* trips at pitch p, as the pipeliner placed them: copy by copy while that is cheap,
           else the closed form ceil(S/p) * peak (an upper bound of the superposed load) *)
        let at_pitch () =
          let overlap = (s + seg_lead seg + p - 1) / p in
          let count = lit (count_bound lo hi) in
          let overlap = match count with Some c when c >= 1 -> min c overlap | _ -> overlap in
          if (overlap + 1) * List.length seg <= 65536 then begin
            let sup = superposed ?count seg p s in
            c6_segment cap ~budget:(Option.map (fun b -> (b, 0)) budget) sup;
            reset_segment ();
            List.iter (fun (t, dur, d, _) -> if dur > 0 then commit d t dur) sup;
            Array.iteri (fun i x -> unit_peaks.(i) <- max unit_peaks.(i) x) (segment_peaks ());
            reset_segment ()
          end else begin
            Array.iteri (fun i x ->
              if overlap * x > cap.(i) then begin
                let msg = Printf.sprintf "C6: %s load %d of %d overlapping trips exceeds the machine's %d"
                    M.service_names.(i) (overlap * x) overlap cap.(i) in
                last_over := Some (i, overlap * x - cap.(i), msg);
                refuse "%s" msg
              end) peaks;
            (match budget with
             | Some bd when overlap * live_peak > bd ->
                 refuse "C6: %d live ancillas of %d overlapping trips exceed the budget %d" (overlap * live_peak) overlap bd
             | _ -> ());
            incr c6_checked
          end;
          Array.iteri (fun i x -> unit_peaks.(i) <- max unit_peaks.(i) (overlap * x)) peaks;
          loop_trips overlap seg s;
          (* the overlapping trips' private ancillas, all held at once (CHECK_T15 F2) *)
          if live_peak > 0 then note_peak (Option.map (fun l -> l + overlap * live_peak) !live) in
        let today () =
          at_pitch ();
          let total = fold (Add (Mul (Sub (n, Lit 1), Lit p), Mul (Sub (Lit 1, Sub (Lit 1, n)), Lit s))) in
          ("pipelined loop " ^ v, S.ForRange (v, lo, hi, Lit p, b), total, live_after) in
        let most = min pd.most !adaptive_cap in
        let trace m = if Sys.getenv_opt "SYSC_ADAPTIVE_TRACE" = Some "1" then
            Printf.eprintf "[adaptive] loop %s < %s: S=%d P=%d B=%d: %s\n%!" v (pp n) s p most m in
        let today () = trace "keeps P"; today () in
        if live_peak > 0 && budget = None then today ()
        else if most = max_int then begin
          (* no trip holds a capacity-limited service or a budgeted ancilla: every trip at
             once, at no load of a limited service *)
          trace "no limited service: every trip at once";
          let total = fold (Mul (Sub (Lit 1, Sub (Lit 1, n)), Lit s)) in
          ("pipelined loop " ^ v, S.ForRange (v, lo, hi, Lit 0, b), total, live_after)
        end else begin
          (* a bound of the count free of the enclosing indices (innermost first) *)
          let bound = List.fold_left (fun acc (w, l, h) -> match acc with
              | Some e -> Gexpr.bound_over ~v:w ~lo:l ~hi:h e
              | None -> None) (Some n) !enclosing_loops in
          let bound = Option.map fold bound in
          let binders = v :: List.map (fun (w, _, _) -> w) !enclosing_loops in
          (* a literal bound: presences at most 1, `x % m` at most m - 1, `a - b` at most a *)
          let literal nb = match lit nb with Some k -> Some k | None -> Sysc_ir.upper nb in
          match bound with
          | Some nb when (match literal nb with Some k -> k <= most | None -> false) ->
              let k = Option.get (literal nb) in
              trace (Printf.sprintf "every trip at once (at most %d)" k);
              together k;
              let total = fold (Mul (Sub (Lit 1, Sub (Lit 1, n)), Lit s)) in
              ("pipelined loop " ^ v, S.ForRange (v, lo, hi, Lit 0, b), total, live_after)
          | Some nb when literal nb = None
                         && not (List.exists (fun w -> List.mem w binders) (expr_vars nb)) ->
              (* min(N - B, 1) * p: 0 where N <= B, p elsewhere *)
              let x = fold (Sub (nb, Lit most)) in
              let period = fold (Mul (Sub (x, Sub (x, Lit 1)), Lit p)) in
              if S.declared_step v period then today ()
              else begin
                trace ("period " ^ pp period);
                together most;
                at_pitch ();
                let total = fold (Add (Mul (Sub (n, Lit 1), period), Mul (Sub (Lit 1, Sub (Lit 1, n)), Lit s))) in
                ("pipelined loop " ^ v, S.ForRange (v, lo, hi, period, b), total, live_after)
              end
          | _ -> today ()
        end
    | None when indep <> None ->
        let period, total = Option.get indep in
        pipelined_inside := expr_vars lo @ expr_vars hi @ !pipelined_inside;
        pipelined_plain := vars_outside_pow lo @ vars_outside_pow hi @ !pipelined_plain;
        ("independent loop " ^ v, S.ForRange (v, lo, hi, period, b), total, live_after)
    | None ->
        let trip = span_bound span in
        if clocked && not single then begin
          let w = fresh_sum "rv_trip" in
          let total = Sum (w, count_bound lo hi, fold (subst_idx [ v, Add (lo, Var w) ] trip)) in
          ("clocked loop " ^ v, S.ForRange (v, lo, hi, trip, b), total, live_after)
        end else
        (* `dyadic-clocks`: the fallback's own alternative, before the widest trip *)
        let dyadic = if !dyadic_clocks && not single && List.mem v (expr_vars trip)
                        && not (List.mem v (expr_vars lo @ expr_vars hi))
                        (* `level-clocks` lifts the veto of an inner pipelined count that reads the index (a copy
                           tree's d - 1 - k words per level); the VM's step check decides whether its trips fit *)
                        && (not (List.mem v body_plain) || !level_clocks)
          then dyadic_clock v lo hi trip else None in
        match dyadic with
        | Some (step, total) when S.declared_step v step ->
            ("dyadic-clocked loop " ^ v, S.ForRange (v, lo, hi, step, b), total, live_after)
        | _ ->
        let period = match Table_numbers.longest_trip v lo hi trip with
          | Some longest -> longest
          | None -> Table_numbers.settle (Lazy.force period_l) in
        ("loop " ^ v, S.ForRange (v, lo, hi, period, b), fold (Mul (count_bound lo hi, period)), live_after) in
  (* F82: the loop's holds are its trips' (`loop_trips`: k at once), else its body's; a serial loop
     whose trips issue streamed decodes opens each trip's windows over the trip before *)
  (* `set-bits`: a presence loop on a point table's bit, `for v < T[e]/2^k % 2`, lasts its bound read
     through the bits table, so an enclosing loop's trip span reads its index by a table read *)
  let rec loop_at (at : idx) v lo hi body : string * S.prog * idx * int option =
    let (what, prog, total, live) as r = loop_at_plain at v lo hi body in
    match (if fold lo = Lit 0 then selected_bit ~upper:(fun k -> snd (Sysc_box.eval (loop_env ()) k)) hi else None) with
    | Some b ->
        let target = fold hi in
        let hit = ref false in
        let rec go e = if e = target then (hit := true; b) else match e with
          | Add (x, y) -> Add (go x, go y) | Sub (x, y) -> Sub (go x, go y) | Mul (x, y) -> Mul (go x, go y)
          | Div (x, y) -> Div (go x, go y) | Mod (x, y) -> Mod (go x, go y) | e -> e in
        let total' = go (fold total) in
        if !hit && not (List.mem v (expr_vars total')) then (what, prog, fold total', live) else r
    | None -> r
  and loop_at_plain (at : idx) v lo hi body : string * S.prog * idx * int option =
    if not (tracks_holds ()) then loop_at_body ~before:[] ~trips:(ref None) ~trip_span:(ref None) at v lo hi body
    else begin
      let before = !holds and trips = ref None and trip_span = ref None and streamed0 = !streamed_placed in
      let (_, _, total, _) as r = loop_at_body ~before ~trips ~trip_span at v lo hi body in
      let body = holds_since before !holds in
      let own = match !trips with Some n -> n | None -> holds_peak at body in
      (match !trips, !trip_span with
       | None, Some span when !streamed_placed > streamed0 && not (Sysc_ir.at_most_one lo hi) ->
           (* the trips run one after another, trip v from [at] to [at + span]: the next trip's
              windows that open before it (the body's holds that may start before [at]) overlap
              what this trip may still hold in its last [lead] ns *)
           let env = (match Sysc_box.eval (loop_env ()) lo, Sysc_box.eval (loop_env ()) hi with
             | (l, _), (_, h) -> (v, (l, Option.map (fun x -> max l (x - 1)) h)) :: loop_env ()) in
           let opening = List.filter (fun h -> not (at_most ~env at h.h_from)) body in
           if opening <> [] then begin
             let lead = List.fold_left (fun m h -> match offset_from at h.h_from with
                 | Some c -> max m (- c) | None -> max m !longest_window) 0 opening in
             (* this trip's holds under the next trip's windows, and those windows *)
             let tail = window_holds ~env (fold (Add (at, span))) lead body in
             let two = peak_of (tail @ window_holds ~env at lead opening) in
             if Lazy.force f82_trace then
               Printf.eprintf "[f82] %s: serial loop %s, one trip %d decoders; a trip's windows (%d ns) over the trip \
                               before: %d (%d of its holds)\n%!" !current_unit v own lead two (List.length tail);
             if two > 0 then begin
               let x = M.zero_services () in
               x.(2) <- two;
               raise_printed x;
               unit_peaks.(2) <- max unit_peaks.(2) x.(2)
             end
           end
       | _ -> ());
      holds := { h_from = at; h_to = fold (Add (at, total)); h_dec = own } :: before;
      stmt_decoders := 0;
      r
    end in
  (* Exclusive alternatives: each is scheduled from the same entry; the construct lasts as long as
     the longest. *)
  let case_at (entry : idx) sel alts : string * S.prog * idx * int option =
    (* an arm of a presence selector 1 - (1 - x) runs where x >= 1 (arm 1: 1 - x is 0) or
       x = 0 (arm 0: 1 - x is 1), as the presence loop it replaces knew *)
    let arm_facts j = match fold sel with
      | Sub (Lit 1, Sub (Lit 1, x)) when Linear_bounds.has_facts () ->
          let fx = Linear_bounds.form_of x and f1x = Linear_bounds.form_of (Sub (Lit 1, x)) in
          if j = 1 then [ Linear_facts.fadd fx ([], -1); Linear_facts.fneg f1x ]
          else if j = 0 then [ Linear_facts.fneg fx; Linear_facts.fadd f1x ([], -1) ] else []
      | _ -> [] in
    (* F82: each arm sees the holds before the entry; afterwards the arms' together *)
    let entry_holds = !holds and arm_holds = ref [] and balanced = ref true in
    let arms = List.map (fun (j, b) ->
      holds := entry_holds;
      let run () = prof "case arm" (fun () ->
          printed_unless (!derive_contracts && not (List.mem !current_unit !every_arm)
                          && not (Sysc_box.selects (loop_env ()) sel j))
            (fun () -> nested ctx ~budget:(inner_budget ()) ~live0:(Some 0) entry b)) in
      let body, finish, after = match arm_facts j with
        | [] -> run ()
        | fs -> with_more_facts ~frames:false fs run in
      if after <> Some 0 then balanced := false;
      arm_holds := holds_since entry_holds !holds @ !arm_holds;
      (j, body, prof "case arm span" (fun () -> span_bound (relative_span finish entry)))) alts in
    holds := !arm_holds @ entry_holds;
    let rank = List.exists (fun r -> List.mem r (expr_vars sel)) !exact_ranks in
    let bit = if rank then None else
        selected_bit ~upper:(fun k -> snd (Sysc_box.eval (loop_env ()) k)) sel in
    if !set_bits && Sys.getenv_opt "SYSC_SETBITS_TRACE" <> None then
      Printf.eprintf "[set-bits] case %s: %s, arms %s\n%!" (pp sel) (match bit with Some b -> pp b | None -> "no point bit")
        (String.concat "," (List.map (fun (j, _, sp) -> Printf.sprintf "%d:%s" j (pp sp)) arms));
    let span = match rank, arms with
      | true, [ (1, _, s1); (0, _, s0) ] | true, [ (0, _, s0); (1, _, s1) ] ->
          (* the selector is 0 or 1: the recursion's span stays the selected arm's *)
          fold (Add (Mul (sel, s1), Mul (Sub (Lit 1, sel), s0)))
      (* `set-bits`: the arm a point table's bit selects *)
      | false, ([ (1, _, s1); (0, _, s0) ] | [ (0, _, s0); (1, _, s1) ]) when bit <> None ->
          let b = Option.get bit in fold (Add (Mul (b, s1), Mul (Sub (Lit 1, b), s0)))
      | false, [ (1, _, s1) ] when bit <> None -> fold (Mul (Option.get bit, s1))
      | _ -> prof "case wmax" (fun () -> List.fold_left (fun acc (_, _, sp) -> case_max acc sp) (Lit 0) arms) in
    (* The listing's `case` (docs/design/DECLARED_TRIP_CLOCKS.md): the VM runs the one
       arm whose literal equals the selector, so the arms' services are a maximum, not
       a sum. *)
    ("case", S.Case (sel, List.map (fun (j, body, _) -> (j, body)) arms), span, if !balanced then Some 0 else None) in
  (* `pack-loops`: the loop as a segment item, when its trips are a literal count and its
     footprint, span, services and private ancillas are all known (see `pack_loops`).  The
     body is scheduled once from a fresh symbolic base; a loop that cannot be packed is
     scheduled again as a barrier. *)
  let rec try_pack_loop v lo hi body : lpacked option =
    let presence = !case_windows && Sysc_ir.at_most_one lo hi in
    if not !pack_loops || ctx.helper || (lit (fold (Sub (hi, lo))) = None && not presence)
       || List.mem v (expr_vars lo @ expr_vars hi) then None
    else try_pack (For (v, lo, hi, body)) (fun at -> loop_at at v lo hi body)
  (* A guard is packed the same way: its footprint (the bands it reads and its body's), its
     body's span (an upper bound: a guard not taken takes no time), its body's services. *)
  and try_pack_guard ~neg bs body : lpacked option =
    if not !pack_loops || ctx.helper then None
    else try_pack (if neg then GuardNot (bs, body) else Guard (bs, body)) (fun at ->
      let b, finish, live_after = nested ctx ~budget:(inner_budget ()) ~live0:(Some 0) at body in
      ("guard", sguard neg (List.map rband bs) b, relative_span finish at, live_after))
  (* `case-windows`: a `case` of a selector that reads no record, packed the same way *)
  and try_pack_case sel alts : lpacked option =
    if not !case_windows || not !pack_loops || ctx.helper
       || List.exists (fun r -> List.mem r (expr_vars sel)) !exact_ranks then None
    else try_pack (Cases (sel, alts)) (fun at -> case_at at sel alts)
  and try_pack (src : prog) (sched : idx -> string * S.prog * idx * int option) : lpacked option =
    match Option.bind (summarize ctx.formals src) compress, !live with
    | None, _ | _, None -> None
    | Some fps, Some l ->
        let n = M.n_services in
        let saved_peaks = Array.copy unit_peaks and saved_sym = Array.copy unit_symbolic in
        let saved_live_peak = !unit_live_peak and saved_calls = !barrier_calls in
        let saved_printed = Array.copy unit_printed and saved_fallback = !unit_fallback in
        let saved_flag = !busy_flag in
        let saved_patch = !unit_patch_peak in
        let saved_combined = Array.copy patch_combined and saved_tight = !patch_tight_ok in
        Array.fill patch_combined 0 n 0; patch_tight_ok := true;
        (* F82: the item's windows are charged by the segment that places it (`llead`) *)
        let saved_holds = !holds and saved_stmt = !stmt_decoders in
        holds := []; stmt_decoders := 0;
        Array.fill unit_peaks 0 n 0; Array.fill unit_symbolic 0 n false;
        Array.fill unit_printed 0 n 0; unit_patch_peak := Some 0;
        unit_live_peak := Some 0; barrier_calls := 0;
        let lv = fresh ctx "rv_lb" in
        (* `guard-windows`: the items of a guard's body are logged while it is scheduled (an inner
           guard has its own log) *)
        let logging = match src with
          | Guard _ | GuardNot _ -> !guard_windows
          | Cases _ -> !case_windows
          | For (_, lo, hi, _) -> !case_windows && Sysc_ir.at_most_one lo hi
          | _ -> false in
        let outer_depth = !gwin_depth and outer_item = !gwin_item and outer_log = !gwin_log and outer_ok = !gwin_ok in
        gwin_depth := (if logging then !win_depth + 1 else -1); gwin_item := None; gwin_log := []; gwin_ok := true;
        let result, glog =
          Fun.protect ~finally:(fun () ->
              gwin_depth := outer_depth; gwin_item := outer_item; gwin_log := outer_log; gwin_ok := outer_ok)
            (fun () ->
              let r = try Some (sched (Var lv)) with Refused _ -> None in
              (* the guard's read of its selector: its entries open with the guard (`entry_windows`,
                 [opens]); a selector whose footprint cannot be read leaves the guard without windows *)
              let selector = match src with
                | Guard (bs, _) | GuardNot (bs, _) ->
                    Option.map (List.map (fun f ->
                        { space = f.fspace; sp = Linear_terms.span_of f.fbase f.flen; write = f.fwrite }))
                      (summarize ctx.formals (Guard (bs, Skip)))
                | Cases _ | For _ -> Some []
                | _ -> None in
              (r, if logging && !gwin_ok then Option.map (fun sel -> (sel, !gwin_log)) selector else None)) in
        let peaks = Array.copy unit_peaks and symbolic = Array.exists Fun.id unit_symbolic in
        (* the windows before the loop's start, read on its body's segments: exact for a
           body of one segment, else as if each segment began with the body *)
        let llead = match !last_body with
          | 0, [ seg ] -> seg_lead seg
          | _, segs -> List.fold_left (fun m seg -> max m (seg_lead seg)) 0 segs in
        let live_peak = !unit_live_peak and calls = !barrier_calls in
        let printed = Array.copy unit_printed in
        let lpatch = match !unit_patch_peak, !patch with
          | Some pk, Some l -> Some (max 0 (pk - (!patch_offset + l))) | _ -> None in
        unit_patch_peak := saved_patch;
        (* `patch-loads`: its printed peaks and its demand hold the patches its body holds *)
        let lpatch_tight = !patch_loads && !derive_contracts && !patch_tight_ok in
        if lpatch_tight then
          Array.iteri (fun i x -> printed.(i) <- max printed.(i) x; peaks.(i) <- max peaks.(i) x) patch_combined;
        Array.blit saved_combined 0 patch_combined 0 n; patch_tight_ok := saved_tight;
        Array.blit saved_peaks 0 unit_peaks 0 n; Array.blit saved_sym 0 unit_symbolic 0 n;
        Array.blit saved_printed 0 unit_printed 0 n;
        holds := saved_holds; stmt_decoders := saved_stmt;
        unit_fallback := saved_fallback; busy_flag := saved_flag;
        unit_live_peak := saved_live_peak; barrier_calls := saved_calls + calls;
        match result, live_peak with
        | Some (_, prog, total, Some 0), Some pk when not symbolic && calls = 0 ->
            (match lit total with
             | Some span when span > 0 && Array.for_all2 ( <= ) peaks (capacity_of ctx.m)
                              && (let slots = max 0 (pk - (!live_offset + l)) in
                                  slots = 0 || (match budget with Some b -> l + slots <= b | None -> false)) ->
                 (* a loop holding private ancillas is packed only under a live budget with room
                    (as a packed call); otherwise it stays a barrier *)
                 last_presence := None;
                 let slots = max 0 (pk - (!live_offset + l)) in
                 let lacc = List.map (fun f ->
                   { space = f.fspace; sp = Linear_terms.span_of f.fbase f.flen; write = f.fwrite }) fps in
                 (* the windows, when every logged time is a literal offset from the guard's start *)
                 let lwin = Option.bind glog (fun (opens, glog) ->
                   let rel e = lit (relative_span e (Var lv)) in
                   let log = List.filter_map (fun (acc, a, b) -> match rel a, rel b with
                     | Some a, Some b -> Some (acc, a, b) | _ -> None) glog in
                   if List.length log = List.length glog then Some (entry_windows ~opens fps span log) else None) in
                 Some { lprog = prog; lvar = lv; lspan = span; ldemand = peaks
                      ; lfps = fps; lacc; lslots = slots; lprinted = printed; lpatch; lpatch_tight; lwin; llead
                      ; lsel = (match src with Guard (bs, _) | GuardNot (bs, _) -> bs | _ -> []) }
             | _ -> None)
        | _ -> None in
  incr win_depth;
  Fun.protect ~finally:(fun () -> decr win_depth) @@ fun () ->
  (* An if/else the `.qec` writes as two complementary presence loops, `for v < [X = 0]` then
     `for w < [X >= 1]` (either order), is one choice: a `case` on the presence, both arms from
     the same entry, lasting the longer.  A recursion's rank dispatch is a `case` too (the VM
     then counts one arm's services, not both), lasting exactly its selected arm. *)
  let presence_of e = match fold e with Sub (Lit 1, Sub (Lit 1, x)) -> Some x | _ -> None in
  let rec merge_exclusive = function
    | (For (v1, Lit 0, p1, b1) as a) :: (For (v2, Lit 0, p2, b2) as b) :: rest ->
        let pair x_zero x_pos bz bp vz vp =
          Cases (fold (Sub (Lit 1, Sub (Lit 1, x_pos))),
                 [ (1, Unit_rewrites.subst_prog [ (vp, Lit 0) ] bp); (0, Unit_rewrites.subst_prog [ (vz, Lit 0) ] bz) ]) in
        (match presence_of p1, presence_of p2 with
         | Some x1, Some x2 when fold x1 = fold (Sub (Lit 1, x2)) ->
             pair x1 x2 b1 b2 v1 v2 :: merge_exclusive rest
         | Some x1, Some x2 when fold x2 = fold (Sub (Lit 1, x1)) ->
             pair x2 x1 b2 b1 v2 v1 :: merge_exclusive rest
         | _ -> a :: merge_exclusive (b :: rest))
    | x :: rest -> x :: merge_exclusive rest
    | [] -> [] in
  List.iter (fun it ->
    if !win_depth = 1 then (win_item := Some it; busy_flag := false);
    if !win_depth = !gwin_depth then gwin_item := Some it;
    match it with
    | Op o ->
        let f = prof "op facts" (fun () -> facts ctx o) in
        (* A decode of a band whose width is symbolic runs only when it is nonempty. *)
        let present = match o with
          | Decode (_, bs, _) -> (match lit (bits_of bs) with Some _ -> None
              | None -> Some (fold (Sub (Lit 1, Sub (Lit 1, bits_of bs)))))
          | _ -> None in
        (match present, o with
         | Some pr, Decode (r, bs, _) ->
             (* The plain decode is valid while its input fits the decoder's latency,
                bits <= cap * latency / 1000; a wider band needs the input phase.  The two
                forms are exclusive presences, so the span is exact for every width. *)
             flush ();
             note_symbolic o;
             if not (never pr) then printed_symbolic ctx o;
             let bits = bits_of bs and m = ctx.m in
             (* every width up to t fits the latency of the narrowest band (the latency only grows
                with the width): the plain form there, at the latency of its own width *)
             let t = decode_fit m in
             let pres e = Sub (Lit 1, Sub (Lit 1, e)) in
             let plain = { f with kind = S.DecodeSyndrome r; dur = M.decode_latency_idx m bits } in
             let v = fresh ctx "rv_present" in
             (* a literal upper bound of the width: presences at most 1, `x % m` at most m - 1 *)
             let width_bound = match lit (bound_all_presence bits) with
               | Some hi -> Some hi | None -> upper (fold bits) in
             (match width_bound with
              | Some hi when hi <= t ->
                  (* every width the band can have fits: the plain decode only *)
                  barrier (S.ForRange (v, Lit 0, pr, plain.dur, emit o plain !base), fold (Mul (pr, plain.dur)))
              | _ ->
                  let small = fold (Mul (pr, pres (Sub (Lit (t + 1), bits)))) and big = fold (pres (Sub (bits, Lit t))) in
                  let w = fresh ctx "rv_present" in
                  let input = fold (Sub (f.dur, plain.dur)) in
                  (* exactly one form runs when the band is nonempty: the latency once, the
                     input phase only for the wide form *)
                  barrier (S.Seq (S.ForRange (v, Lit 0, small, plain.dur, emit o plain !base),
                                  S.ForRange (w, Lit 0, big, f.dur, emit o f !base)),
                           fold (Add (Mul (pr, plain.dur), Mul (big, input)))))
         | Some pr, _ ->
             flush ();
             if f.demand = None then note_symbolic o;
             if not (never pr) then
               (match f.demand with Some d -> raise_printed d | None -> printed_symbolic ctx o);
             let v = fresh ctx "rv_present" in
             barrier (S.ForRange (v, Lit 0, pr, f.dur, emit o f !base), fold (Mul (pr, f.dur)))
         | None, _ ->
        match o, f.demand, lit f.dur with
         | ReqA (b, n, false), _, _ when (match lit n with Some k -> k > ctx.batch_limit | None -> true) ->
             flush ();
             (match lit n, !live, budget with
              | Some k, Some l, Some bud when l + k > bud ->
                  refuse "a request of %d ancillas exceeds the live-qubit budget %d (%d already live)" k bud l
              | Some k, Some l, _ -> live := Some (l + k); shadow := Option.map (( + ) k) !shadow
              | Some k, None, _ -> shadow := Option.map (( + ) k) !shadow
              | None, _, _ -> request_sym ~what:(pp n) ~size:n ());
             note_peak !live;
             if !derive_contracts then begin
               (* the batches run one after another, each at most the batch limit *)
               let ub = Sysc_box.upper (loop_env ()) n in
               let d = M.zero_services () in
               d.(5) <- M.rate (match ub with Some k -> min k ctx.batch_limit | None -> ctx.batch_limit) ctx.m.M.reset_ns;
               raise_printed d
             end;
             barrier (batched_request ctx b n !base)
         | _, Some _, Some _ -> seg := SOp (o, f) :: !seg
         | _ ->
             flush ();
             if f.demand = None then note_symbolic o;
             (match f.demand with Some d -> raise_printed d | None -> printed_symbolic ctx o);
             (match o with
              | ReqA (_, _, true) | RelA (_, _, true) when !derive_contracts -> note_patch None; patch := None
              | _ -> ());
             barrier (emit o f !base, f.dur))
    | For (v, lo, hi, body) when declared_step ctx v body <> None ->
        (* A declared-step loop (DECLARED_TRIP_CLOCKS.md): each trip lasts exactly as long
           as the arm its position selects, read from a derived table of arm spans; the
           loop lasts their sum. *)
        flush ();
        let b, _, _ = printed_unless (never (Sub (hi, lo))) (fun () -> with_enclosing v lo hi (fun () ->
            nested ctx ~budget:(inner_budget ()) ~live0:(Some 0) !base body)) in
        let step = Option.get (declared_step ctx v body) in
        let w = fresh_sum "rv_step" in
        let total = Sum (w, count_bound lo hi, fold (subst_idx [ v, Add (lo, Var w) ] step)) in
        barrier ~what:("step " ^ v) ~ledger:(writes_ledger it) ~lead:(ledger_lead body) (S.ForRange (v, lo, hi, step, b), total)
    | For (v, lo, hi, Skip) when !case_windows || !frame_layers ->
        (* an empty presence takes no time and separates nothing: it stays in the listing (K6) but
           is no barrier, so a bit test with an empty else stays one presence to the pipeliner *)
        let presence = !last_presence and body = !last_body in
        let _, prog, _, _ = loop_at !base v lo hi Skip in
        last_presence := presence; last_body := body;
        out := prog :: !out
    | For (v, lo, hi, body) ->
        let dead = never (Sub (hi, lo)) in
        (match printed_unless dead (fun () -> try_pack_loop v lo hi body) with
         | Some lp ->
             seg := SLoop (if dead then { lp with lprinted = M.zero_services (); lpatch = Some 0 }
                           else lp) :: !seg
         | None ->
             flush ();
             let what, prog, total, _ = printed_unless dead (fun () -> loop_at !base v lo hi body) in
             barrier ~what ~ledger:(writes_ledger it) ~lead:(ledger_lead body) (prog, total))
    | Guard (bs, body) | GuardNot (bs, body) ->
        let neg = (match it with GuardNot _ -> true | _ -> false) in
        (match (if !guard_cuts && one_band_guard bs then None else try_pack_guard ~neg bs body) with
         | Some lp -> seg := SLoop lp :: !seg
         | None ->
             flush ();
             let b, finish, _ = nested ctx ~budget:(inner_budget ()) ~live0:(Some 0) !base body in
             barrier ~ledger:(writes_ledger it) (sguard neg (List.map rband bs) b, relative_span finish !base))
    | Cases (sel, alts) ->
        (match try_pack_case sel alts with
         | Some lp -> seg := SLoop lp :: !seg
         | None ->
             flush ();
             let what, prog, span, _ = case_at !base sel alts in
             barrier ~what ~ledger:(writes_ledger it) (prog, span))
    | Call (name, args) ->
        (match pack ctx ~room:(match budget, !live with Some b, Some l -> Some (b - l) | _ -> None) name args with
         | Some pk -> seg := SCall pk :: !seg
         | None ->
             flush ();
             incr barrier_calls;
             let span = callee_span ctx name args in
             (* an unpacked call holds its private ancillas over its window: within the unit's
                live budget like a request (F50).  The callee's measured live peak only: the width of
                the addresses it opens (`private_bound`'s other bound) counts single-assignment
                names, not qubits held at once, and would refuse a correct program (F58).  Not
                compared when the peak or the live count is not a number (a symbolic count, a
                self call). *)
             (* `bounded-peaks`: a callee whose peak expression is not a number at the arguments
                adds it, in the caller's names, to the caller's own expression (outside loops) *)
             let sym = match exact_peak_at ctx name args, peak_expr_at ctx name args with
               | None, Some e when name <> !current_unit -> sym_term e
               | _ -> None in
             if name = !current_unit || (exact_peak_at ctx name args = None && sym = None) then begin
               if Sys.getenv_opt "SYSC_PEAK_TRACE" <> None && !unit_peak_exact then
                 Printf.eprintf "[peak] %s: inexact at the call of %s(%s): expression %s, peak %s\n%!"
                   !current_unit name (String.concat ", " (List.map pp args))
                   (match peak_expr_at ctx name args with Some e -> pp e | None -> "none")
                   (match Option.join (Hashtbl.find_opt live_peaks name) with
                    | Some k -> string_of_int k | None -> "none");
               unit_peak_exact := false end;
             (match budget, !live, (if name = !current_unit then None else exact_peak_at ctx name args) with
              | Some b, Some l, Some k when k > 0 && l + k > b ->
                  refuse "a call of `%s` holding %d ancillas exceeds the live-qubit budget %d (%d already live)" name k b l
              | _ -> ());
             (match sym with Some e -> unit_sym_sizes := e :: !unit_sym_sizes | None -> ());
             note_peak (match !live, private_bound ctx name args, sym with
               | Some l, Some k, _ -> Some (l + k) | Some l, None, Some _ -> Some l | _ -> None);
             if !derive_contracts then begin
               (* the callee at its printed peaks; a self call holds the recursion's own *)
               (* a self call made while this level holds nothing adds nothing to the recursion's
                  own peaks (P = max(own, P)); made while it holds something, no constant bounds it *)
               if name = !current_unit then begin
                 busy_flag := true;
                 if not (!patch = Some 0 && !patch_offset = 0) then note_patch None
               end else begin
                 note_patch (match !patch, Option.join (Hashtbl.find_opt printed_patch_peaks name) with
                   | Some l, Some k -> Some (l + k) | _ -> None);
                 match Hashtbl.find_opt printed_services name with
                 | Some d ->
                     raise_printed d;
                     (* `patch-loads`: the call runs alone, beside the patches this unit holds; the callee at its
                        contract (`patch_extra`).  A callee whose patches its sweep does not hold leaves the unit's
                        sweep without them, as a packed call does *)
                     if !patch_loads && !derive_contracts then
                       (match !patch_maintenance, !patch with
                        | Some (bn, load), Some l ->
                            if Option.join (Hashtbl.find_opt printed_patch_peaks name) <> Some 0
                               && not (Hashtbl.mem patches_in_printed name) then patch_tight_ok := false;
                            let e = Hashtbl.find_opt patch_extra name and held = (l + bn - 1) / bn in
                            Array.iteri (fun i x -> if i < Array.length load then
                              patch_combined.(i) <- max patch_combined.(i)
                                  (x + (match e with Some e -> e.(i) | None -> 0) + held * load.(i))) d
                        | _ -> patch_tight_ok := false)
                 | None -> printed_mark [ 0; 1; 2; 3; 4; 5 ] ("call " ^ name)
               end
             end;
             (* F33: the callee's services are the caller's too,
                while the barrier runs; without this a unit whose body is barrier calls derived
                a zero contract (`actual-services`), and a caller's packing reserved zero for
                it.  The callee's contract when known, else every service symbolic (charged at
                capacity); a self call is the recursion's own peak *)
             if name <> !current_unit then
               (match call_services name with
                | Some d -> Array.iteri (fun i x -> unit_peaks.(i) <- max unit_peaks.(i) x) d
                | None -> Array.fill unit_symbolic 0 (Array.length unit_symbolic) true);
             barrier ~what:("call " ^ name) (S.Call (name, call_args ctx name args, !base), span))
    | Skip -> ()
    | Seq _ | Def _ | IDef _ -> refuse "an unplaced statement reached scheduling") (merge_exclusive (items p));
  flush ();
  last_body := (!barriers, List.rev !segments);
  (balanced_seq (List.rev !out), !base, !live)
