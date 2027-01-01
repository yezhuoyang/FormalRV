(* A loop scheduled from a given start: serial, pipelined, or with independent trips. *)

open Gexpr
open Sysc_ir
module S = Sys_ast
module M = Sysc_machine
open Service_demand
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
open Body_scope
open Independent_loops

(* A loop scheduled from `at`: its listing, its total span, and the live count its body
   leaves (relative to its entry). *)
let loop_at_body ({ ctx; live; _ } as scope : t) ~(before : hold list) ~(trips : int option ref)
    ~(trip_span : idx option ref) (at : idx) v lo hi body : S.prog * idx * int option =
  (* in a unit with facts, the body also knows its binder's range: lo <= v < hi *)
  (* a presence loop (`for v < 1 - (1 - x)`) runs its body only when x >= 1; when x is
     itself `1 - y`, only when y = 0 *)
  let presence =
    match (fold lo, fold hi) with
    | Lit 0, Sub (Lit 1, Sub (Lit 1, Sub (Lit 1, y))) -> [ Linear_facts.fneg (Linear_bounds.form_of y) ]
    | Lit 0, Sub (Lit 1, Sub (Lit 1, x)) -> [ Linear_facts.fadd (Linear_bounds.form_of x) ([], -1) ]
    | _ -> []
  in
  let range =
    if not (Linear_bounds.has_facts ()) then []
    else
      presence
      @ [
          Linear_facts.fsub (Linear_bounds.form_of (Var v)) (Linear_bounds.form_of lo);
          Linear_facts.fadd
            (Linear_facts.fsub (Linear_bounds.below_form hi) (Linear_bounds.form_of (Var v)))
            ([], -1);
        ]
      @ Linear_bounds.choice_facts lo @ Linear_bounds.choice_facts hi
  in
  let saved_pipelined = !pipelined_inside and saved_plain = !pipelined_plain in
  pipelined_inside := [];
  pipelined_plain := [];
  let b, finish, live_after =
    with_enclosing v lo hi @@ fun () ->
    if range = [] then nested scope at body
    else with_more_facts ~frames:false ~terms:[ Var v ] range (fun () -> nested scope at body)
  in
  (* k trips of the segment in flight (the body was one segment, [s] its span) *)
  let loop_trips k (seg : placed list) (s : int) =
    if !derive_contracts then begin
      let d = printed_trip seg s in
      printed_trips scope ~count:(Sub (hi, lo)) k d (seg_patch_peak seg);
      if tracks_holds () then begin
        (* F82: k trips at once, and what was placed before the loop under their windows *)
        let k =
          match Sysc_box.upper (loop_env ()) (fold (Sub (hi, lo))) with Some c -> min k c | None -> k
        in
        trips := Some (k * d.(2));
        let prior = peak_of (window_holds ~env:(loop_env ()) at (seg_lead seg) before) in
        if prior > 0 && Lazy.force f82_trace then
          Printf.eprintf "[f82] %s: loop %s, %d trips of %d decoders, %d held before it under its windows\n%!"
            !current_unit v k d.(2) prior;
        if prior > 0 then begin
          let x = M.zero_services () in
          x.(2) <- (k * d.(2)) + prior;
          raise_printed x;
          unit_peaks.(2) <- max unit_peaks.(2) x.(2)
        end
      end
    end
  in
  let body_pipelined = !pipelined_inside and body_plain = !pipelined_plain in
  pipelined_inside := body_pipelined @ saved_pipelined;
  pipelined_plain := body_plain @ saved_plain;
  let span = relative_span finish at in
  let trip = Table_numbers.common_trip v lo hi (span_bound span) in
  trip_span := Some trip;
  let clocked =
    !trip_clocks
    && List.mem v (expr_vars trip)
    && clockable v trip
    && (not (List.mem v (expr_vars lo @ expr_vars hi)))
    && not (List.mem v body_pipelined)
  in
  let period_l = lazy (prof "period bound" (fun () -> Sysc_alloc.bound_over ~v ~lo ~hi trip)) in
  let inner_presence = !last_presence in
  let single = Sysc_ir.at_most_one lo hi in
  frames_only_loop := !frame_layers && only_frames body;
  (match Sys.getenv_opt "SYSC_PIPE_TRACE" with
  | Some n when List.mem !current_unit (String.split_on_char '+' n) ->
      Printf.eprintf
        "[pipe] %s: loop %s: body %d barriers, %d segments; clocked %b; period %s; inner presence %b\n%!"
        !current_unit v (fst !last_body)
        (List.length (snd !last_body))
        clocked
        (match lit (Lazy.force period_l) with Some s -> string_of_int s | None -> "symbolic")
        (inner_presence <> None)
  | _ -> ());
  let piped =
    if
      ((not !pipeline_loops) && not (Hashtbl.mem Expand_checks.decode_binders v))
      || Hashtbl.mem Expand_prog.seam_staggered v
    then None
    else begin
      match (!last_body, (if clocked then None else lit (Lazy.force period_l)), inner_presence) with
      | ((0, [ seg ]), Some s, _ | (1, []), Some s, Some seg)
        when (not (List.mem v (expr_vars lo @ expr_vars hi))) && not single ->
          Option.map
            (fun p -> (p, s, seg))
            (prof "pipeline" (fun () -> pipeline ctx ~budget:(inner_budget scope) v lo hi seg s))
      | _ -> None
    end
  in
  (last_presence := match !last_body with 0, [ seg ] when single -> Some seg | _ -> None);
  if piped <> None then begin
    pipelined_inside := expr_vars lo @ expr_vars hi @ !pipelined_inside;
    pipelined_plain := vars_outside_pow lo @ vars_outside_pow hi @ !pipelined_plain
  end;
  let indep =
    if !independent_trips && piped = None && (not clocked) && not single then
      independent_loop scope v lo hi body (span_bound span) live_after
    else None
  in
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
          ~budget:(if tails = None then Option.map (fun b -> (b, 0)) (inner_budget scope) else None)
          sup;
        reset_segment ();
        List.iter (fun (t, dur, d, _) -> if dur > 0 then commit d t dur) sup;
        Array.iteri (fun i x -> unit_peaks.(i) <- max unit_peaks.(i) x) (segment_peaks ());
        reset_segment ()
      end
      else begin
        let cap = check_capacity_of ctx.m in
        Array.iteri
          (fun i x ->
            if overlap * x > cap.(i) then begin
              let msg =
                Printf.sprintf "C6: %s load %d of %d overlapping trips exceeds the machine's %d"
                  M.service_names.(i) (overlap * x) overlap cap.(i)
              in
              last_over := Some (i, (overlap * x) - cap.(i), msg);
              refuse "%s" msg
            end)
          (trip_peaks (superposed ~count:1 seg s s));
        incr c6_checked
      end;
      Array.iteri
        (fun i x -> unit_peaks.(i) <- max unit_peaks.(i) (overlap * x))
        (trip_peaks (superposed ~count:1 seg s s));
      loop_trips overlap seg s;
      (* the overlapping trips' private ancillas, all held at once, as in the adaptive branch
         (F59): the body's own segment recorded one trip's, and a caller's packing room
         (`private_bound`) reads this peak *)
      (let live_peak =
         List.fold_left
           (fun (l, m) (_, x) ->
             let l = l + x in
             (l, max m l))
           (0, 0)
           (List.sort compare
              (List.filter_map
                 (fun (t, _, _, dl) -> if dl <> 0 then Some (t, dl) else None)
                 (superposed ~count:1 seg s s)))
         |> snd
       in
       if live_peak > 0 then
         note_peak
           (Option.map
              (fun l -> l + match tails with Some steps -> tail_sum steps s p | None -> overlap * live_peak)
              !live));
      let n = count_bound lo hi in
      let total = fold (Add (Mul (Sub (n, Lit 1), Lit p), Mul (Sub (Lit 1, Sub (Lit 1, n)), Lit s))) in
      (S.ForRange (v, lo, hi, Lit p, b), total, live_after)
  | Some (pd, s, seg) ->
      (* `adaptive-pitch` on a loop whose trips conflict at no distance (see `adaptive_pitch`) *)
      let p = pd.pitch in
      let cap = check_capacity_of ctx.m and budget = inner_budget scope in
      let one = superposed ~count:1 seg s s in
      let peaks = trip_peaks one in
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
      let n = count_bound lo hi in
      (* k trips at once: C6 on k times one trip's profile (O(operations), no copies), and
         the unit's peaks and live count as the VM charges them *)
      let together k =
        c6_segment cap
          ~budget:(Option.map (fun b -> (b, 0)) budget)
          (List.map (fun (t, dur, d, dl) -> (t, dur, Array.map (fun x -> k * x) d, k * dl)) one);
        Array.iteri (fun i x -> unit_peaks.(i) <- max unit_peaks.(i) (k * x)) peaks;
        loop_trips k seg s;
        if live_peak > 0 then note_peak (Option.map (fun l -> l + (k * live_peak)) !live)
      in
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
        end
        else begin
          Array.iteri
            (fun i x ->
              if overlap * x > cap.(i) then begin
                let msg =
                  Printf.sprintf "C6: %s load %d of %d overlapping trips exceeds the machine's %d"
                    M.service_names.(i) (overlap * x) overlap cap.(i)
                in
                last_over := Some (i, (overlap * x) - cap.(i), msg);
                refuse "%s" msg
              end)
            peaks;
          (match budget with
          | Some bd when overlap * live_peak > bd ->
              refuse "C6: %d live ancillas of %d overlapping trips exceed the budget %d" (overlap * live_peak)
                overlap bd
          | _ -> ());
          incr c6_checked
        end;
        Array.iteri (fun i x -> unit_peaks.(i) <- max unit_peaks.(i) (overlap * x)) peaks;
        loop_trips overlap seg s;
        (* the overlapping trips' private ancillas, all held at once (CHECK_T15 F2) *)
        if live_peak > 0 then note_peak (Option.map (fun l -> l + (overlap * live_peak)) !live)
      in
      let today () =
        at_pitch ();
        let total = fold (Add (Mul (Sub (n, Lit 1), Lit p), Mul (Sub (Lit 1, Sub (Lit 1, n)), Lit s))) in
        (S.ForRange (v, lo, hi, Lit p, b), total, live_after)
      in
      let most = min pd.most !adaptive_cap in
      let trace m =
        if Sys.getenv_opt "SYSC_ADAPTIVE_TRACE" = Some "1" then
          Printf.eprintf "[adaptive] loop %s < %s: S=%d P=%d B=%d: %s\n%!" v (pp n) s p most m
      in
      let today () =
        trace "keeps P";
        today ()
      in
      if live_peak > 0 && budget = None then today ()
      else if most = max_int then begin
        (* no trip holds a capacity-limited service or a budgeted ancilla: every trip at
           once, at no load of a limited service *)
        trace "no limited service: every trip at once";
        let total = fold (Mul (Sub (Lit 1, Sub (Lit 1, n)), Lit s)) in
        (S.ForRange (v, lo, hi, Lit 0, b), total, live_after)
      end
      else begin
        (* a bound of the count free of the enclosing indices (innermost first) *)
        let bound =
          List.fold_left
            (fun acc (w, l, h) ->
              match acc with Some e -> Gexpr.bound_over ~v:w ~lo:l ~hi:h e | None -> None)
            (Some n) !enclosing_loops
        in
        let bound = Option.map fold bound in
        let binders = v :: List.map (fun (w, _, _) -> w) !enclosing_loops in
        (* a literal bound: presences at most 1, `x % m` at most m - 1, `a - b` at most a *)
        let literal nb = match lit nb with Some k -> Some k | None -> Sysc_ir.upper nb in
        match bound with
        | Some nb when match literal nb with Some k -> k <= most | None -> false ->
            let k = Option.get (literal nb) in
            trace (Printf.sprintf "every trip at once (at most %d)" k);
            together k;
            let total = fold (Mul (Sub (Lit 1, Sub (Lit 1, n)), Lit s)) in
            (S.ForRange (v, lo, hi, Lit 0, b), total, live_after)
        | Some nb when literal nb = None && not (List.exists (fun w -> List.mem w binders) (expr_vars nb)) ->
            (* min(N - B, 1) * p: 0 where N <= B, p elsewhere *)
            let x = fold (Sub (nb, Lit most)) in
            let period = fold (Mul (Sub (x, Sub (x, Lit 1)), Lit p)) in
            if S.declared_step v period then today ()
            else begin
              trace ("period " ^ pp period);
              together most;
              at_pitch ();
              let total =
                fold (Add (Mul (Sub (n, Lit 1), period), Mul (Sub (Lit 1, Sub (Lit 1, n)), Lit s)))
              in
              (S.ForRange (v, lo, hi, period, b), total, live_after)
            end
        | _ -> today ()
      end
  | None when indep <> None ->
      let period, total = Option.get indep in
      pipelined_inside := expr_vars lo @ expr_vars hi @ !pipelined_inside;
      pipelined_plain := vars_outside_pow lo @ vars_outside_pow hi @ !pipelined_plain;
      (S.ForRange (v, lo, hi, period, b), total, live_after)
  | None -> (
      let trip = span_bound span in
      if clocked && not single then begin
        let w = fresh_sum "rv_trip" in
        let total = Sum (w, count_bound lo hi, fold (subst_idx [ (v, Add (lo, Var w)) ] trip)) in
        (S.ForRange (v, lo, hi, trip, b), total, live_after)
      end
      else
        (* `dyadic-clocks`: the fallback's own alternative, before the widest trip *)
        let dyadic =
          if
            !dyadic_clocks && (not single)
            && List.mem v (expr_vars trip)
            && (not (List.mem v (expr_vars lo @ expr_vars hi)))
            (* `level-clocks` lifts the veto of an inner pipelined count that reads the index (a copy
                         tree's d - 1 - k words per level); the VM's step check decides whether its trips fit *)
            && ((not (List.mem v body_plain)) || !level_clocks)
          then dyadic_clock v lo hi trip
          else None
        in
        match dyadic with
        | Some (step, total) when S.declared_step v step ->
            (S.ForRange (v, lo, hi, step, b), total, live_after)
        | _ ->
            let period =
              match Table_numbers.longest_trip v lo hi trip with
              | Some longest -> longest
              | None -> Table_numbers.settle (Lazy.force period_l)
            in
            (S.ForRange (v, lo, hi, period, b), fold (Mul (count_bound lo hi, period)), live_after))

(* F82: the loop's holds are its trips' (`loop_trips`: k at once), else its body's; a serial loop
   whose trips issue streamed decodes opens each trip's windows over the trip before *)
(* `set-bits`: a presence loop on a point table's bit, `for v < T[e]/2^k % 2`, lasts its bound read
   through the bits table, so an enclosing loop's trip span reads its index by a table read *)
let rec loop_at (scope : t) (at : idx) v lo hi body : S.prog * idx * int option =
  let ((prog, total, live) as r) = loop_at_plain scope at v lo hi body in
  match
    if fold lo = Lit 0 then selected_bit ~upper:(fun k -> snd (Sysc_box.eval (loop_env ()) k)) hi else None
  with
  | Some b ->
      let target = fold hi in
      let hit = ref false in
      let rec go e =
        if e = target then (
          hit := true;
          b)
        else
          match e with
          | Add (x, y) -> Add (go x, go y)
          | Sub (x, y) -> Sub (go x, go y)
          | Mul (x, y) -> Mul (go x, go y)
          | Div (x, y) -> Div (go x, go y)
          | Mod (x, y) -> Mod (go x, go y)
          | e -> e
      in
      let total' = go (fold total) in
      if !hit && not (List.mem v (expr_vars total')) then (prog, fold total', live) else r
  | None -> r

and loop_at_plain (scope : t) (at : idx) v lo hi body : S.prog * idx * int option =
  if not (tracks_holds ()) then
    loop_at_body scope ~before:[] ~trips:(ref None) ~trip_span:(ref None) at v lo hi body
  else begin
    let before = !holds and trips = ref None and trip_span = ref None and streamed0 = !streamed_placed in
    let ((_, total, _) as r) = loop_at_body scope ~before ~trips ~trip_span at v lo hi body in
    let body = holds_since before !holds in
    let own = match !trips with Some n -> n | None -> holds_peak at body in
    (match (!trips, !trip_span) with
    | None, Some span when !streamed_placed > streamed0 && not (Sysc_ir.at_most_one lo hi) ->
        (* the trips run one after another, trip v from [at] to [at + span]: the next trip's
            windows that open before it (the body's holds that may start before [at]) overlap
            what this trip may still hold in its last [lead] ns *)
        let env =
          match (Sysc_box.eval (loop_env ()) lo, Sysc_box.eval (loop_env ()) hi) with
          | (l, _), (_, h) -> (v, (l, Option.map (fun x -> max l (x - 1)) h)) :: loop_env ()
        in
        let opening = List.filter (fun h -> not (at_most ~env at h.h_from)) body in
        if opening <> [] then begin
          let lead =
            List.fold_left
              (fun m h ->
                match offset_from at h.h_from with Some c -> max m (-c) | None -> max m !longest_window)
              0 opening
          in
          (* this trip's holds under the next trip's windows, and those windows *)
          let tail = window_holds ~env (fold (Add (at, span))) lead body in
          let two = peak_of (tail @ window_holds ~env at lead opening) in
          if Lazy.force f82_trace then
            Printf.eprintf
              "[f82] %s: serial loop %s, one trip %d decoders; a trip's windows (%d ns) over the trip \
               before: %d (%d of its holds)\n\
               %!"
              !current_unit v own lead two (List.length tail);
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
  end
