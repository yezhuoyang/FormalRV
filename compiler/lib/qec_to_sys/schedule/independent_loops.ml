(* `independent-trips` (Loop_windows.independent_trips): loops whose trips are proved disjoint. *)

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
open Conflicts
open Pipelining
open Body_scope

(* `independent-trips` (see `independent_trips`): the period and the total of a loop whose body
   is only barrier calls with trips proved disjoint, or None (the loop stays serial).  Called
   after the body was scheduled (`last_body` is the body's). *)
let independent_loop ({ ctx; live; _ } as scope : t) v lo hi (body : prog) (trip : idx)
    (live_after : int option) : (idx * idx) option =
  (* `closed-spans`: a closed trip span is its value *)
  let trip = match closed_value trip with Some n -> Lit n | None -> trip in
  let trace m =
    if Sys.getenv_opt "SYSC_TRIPS_TRACE" <> None then
      Printf.eprintf "[independent] %s: loop %s < %s: %s\n%!" !current_unit v (pp (count_bound lo hi)) m
  in
  let no m =
    trace m;
    None
  in
  let calls = List.filter (fun p -> p <> Skip) (items body) in
  let calls =
    List.filter_map (function Call (name, args) -> Some (name, args) | _ -> None) calls |> fun cs ->
    if List.length cs = List.length (List.filter (fun p -> p <> Skip) (items body)) then cs else []
  in
  let binders = List.map (fun (w, _, _) -> w) !enclosing_loops in
  let count = count_bound lo hi in
  let rec has_sum (e : idx) =
    match e with
    | Sum _ -> true
    | Lit _ | Var _ -> false
    | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) -> has_sum a || has_sum b
    | Arr (_, a) | TableMax (_, a) -> has_sum a
    | _ -> true
  in
  if calls = [] then None
  else if fst !last_body <> List.length calls || snd !last_body <> [] then
    no "the body is not only barrier calls"
  else if List.mem v (expr_vars lo @ expr_vars hi) then no "the bounds read the index"
  else if live_after <> Some 0 then no "the body changes the live count"
  else if List.mem v (expr_vars trip) || has_sum trip then no "the trip span reads the index or a sum"
  else if List.exists (fun w -> List.mem w (expr_vars trip @ expr_vars count)) binders then
    no "the trip span or count reads an enclosing index"
  else
    let cap = capacity_of ctx.m in
    let facts =
      List.map
        (fun (name, args) ->
          match
            ( Hashtbl.find_opt footprints name,
              Hashtbl.find_opt ctx.formals name,
              call_services name,
              private_bound ctx name args )
          with
          | Some (Some fps), Some fs, Some d, Some s
            when List.length fs = List.length args && Array.for_all2 ( <= ) d cap ->
              Some (fps, List.combine fs args, d, s)
          | _ -> None)
        calls
    in
    if List.mem None facts then
      no
        (String.concat "; "
           (List.map
              (fun (name, args) ->
                Printf.sprintf "%s: footprint %s, formals %b, contract %s, private %s" name
                  (match Hashtbl.find_opt footprints name with
                  | Some (Some _) -> "yes"
                  | Some None -> "none"
                  | None -> "absent")
                  (match Hashtbl.find_opt ctx.formals name with
                  | Some fs -> List.length fs = List.length args
                  | None -> false)
                  (match Hashtbl.find_opt contract_services name with
                  | Some d ->
                      if Array.for_all2 ( <= ) d cap then "within"
                      else
                        "above machine ("
                        ^ String.concat ", "
                            (List.filter_map
                               (fun i ->
                                 if d.(i) > cap.(i) then
                                   Some (Printf.sprintf "%s %d > %d" M.service_names.(i) d.(i) cap.(i))
                                 else None)
                               (List.init M.n_services Fun.id))
                        ^ ")"
                  | None -> "absent")
                  (match private_bound ctx name args with Some s -> string_of_int s | None -> "none"))
              calls))
    else
      let facts = List.filter_map Fun.id facts in
      let d = Array.init M.n_services (fun i -> List.fold_left (fun m (_, _, d, _) -> max m d.(i)) 0 facts) in
      let priv = List.fold_left (fun m (_, _, _, s) -> max m s) 0 facts in
      let room = inner_budget scope in
      let k =
        List.fold_left min !trips_cap
          (List.filter_map
             (fun i -> if d.(i) > 0 && cap.(i) < max_int then Some (cap.(i) / d.(i)) else None)
             (List.init M.n_services Fun.id)
          @ if priv = 0 then [] else [ (match room with Some r -> r / priv | None -> 0) ])
      in
      if k < 2 then
        no
          (Printf.sprintf "at most %d trip at once (%s; private %d, room %s)" k
             (String.concat ", "
                (List.filter_map
                   (fun i ->
                     if d.(i) > 0 && cap.(i) < max_int then
                       Some (Printf.sprintf "%s %d/%d" M.service_names.(i) cap.(i) d.(i))
                     else None)
                   (List.init M.n_services Fun.id)))
             priv
             (match room with Some r -> string_of_int r | None -> "none"))
      else
        let n_entries = List.fold_left (fun a (fps, _, _, _) -> a + List.length fps) 0 facts in
        if n_entries > 512 then no (Printf.sprintf "%d footprint entries" n_entries)
        else
          (* the two trips, at the index advanced by 1 + e (e a fresh natural), both existing *)
          let w = Var "rv_pipetrip" and e = Var "rv_pipedist" in
          let dist = Add (e, Lit 1) in
          let at dd = [ (v, fold (Add (Add (lo, w), dd))) ] in
          let exists =
            [
              Linear_facts.fsub (Linear_bounds.below_form hi)
                (Linear_facts.fadd (Linear_bounds.form_of (fold (Add (Add (lo, w), dist)))) ([], 1));
            ]
            @ Linear_bounds.choice_facts lo @ Linear_bounds.choice_facts hi
          in
          let entries dd =
            List.concat_map
              (fun (fps, sub, _, _) ->
                let sub = List.map (fun (f, a) -> (f, fold (subst_idx dd a))) sub in
                let inst e = fold (subst_idx sub e) in
                List.map
                  (fun f ->
                    ( f.fspace,
                      f.fwrite,
                      inst f.fbase,
                      inst f.flen,
                      List.map (fun (h, l) -> (inst h, inst l)) f.fguard ))
                  fps)
              facts
          in
          let t0 = Unix.gettimeofday () in
          let free =
            with_more_facts ~terms:[ fold (Add (lo, w)); fold (Add (Add (lo, w), dist)) ] exists @@ fun () ->
            Linear_bounds.with_fact_atoms @@ fun () ->
            let a = entries (at (Lit 0)) and b = entries (at dist) in
            let ge x y =
              Linear_bounds.provable_ge
                (Linear_facts.fsub (Linear_bounds.form_of x) (Linear_bounds.form_of y))
            in
            let apart_now (_, _, ba, la, _) (_, _, bb, lb, _) =
              lit la = Some 0
              || lit lb = Some 0
              || (match (lit la, lit lb) with
                 | Some x, Some y ->
                     not
                       (Address_separation.may_overlap (Linear_terms.span_of ba (Lit x))
                          (Linear_terms.span_of bb (Lit y)))
                 | _ -> false)
              || ge bb (fold (Add (ba, la)))
              || ge ba (fold (Add (bb, lb)))
            in
            (* an entry's accesses happen only where its loops run: hi > lo for each of its guards, read
       as `loop_at` reads a loop's range (a presence `1 - (1 - x)` runs only when x >= 1, and
       `1 - (1 - (1 - y))` only when y = 0; otherwise hi does not truncate there) *)
            let guard_facts (h, l) =
              let below =
                Linear_facts.fadd
                  (Linear_facts.fsub (Linear_bounds.below_form h) (Linear_bounds.form_of l))
                  ([], -1)
              in
              below
              ::
              (match (fold l, fold h) with
              | Lit 0, Sub (Lit 1, Sub (Lit 1, Sub (Lit 1, y))) ->
                  [ Linear_facts.fneg (Linear_bounds.form_of y) ]
              | Lit 0, Sub (Lit 1, Sub (Lit 1, x)) -> [ Linear_facts.fadd (Linear_bounds.form_of x) ([], -1) ]
              | _ -> [])
            in
            let apart ((_, _, _, _, gx) as x) ((_, _, _, _, gy) as y) =
              apart_now x y
              || (gx <> [] || gy <> [])
                 && Linear_bounds.with_facts
                      ~ge:(List.concat_map guard_facts (gx @ gy))
                      (fun () -> apart_now x y)
            in
            let conflicting ((sa, wa, _, _, _) as x) ((sb, wb, _, _, _) as y) =
              not (sa <> sb || (not (wa || wb)) || apart x y)
            in
            let report x y =
              trace
                (Printf.sprintf "not proved apart: %s [%s, +%s) and [%s, +%s)"
                   (let s, _, _, _, _ = x in
                    s)
                   (pp
                      (let _, _, b, _, _ = x in
                       b))
                   (pp
                      (let _, _, _, l, _ = x in
                       l))
                   (pp
                      (let _, _, b, _, _ = y in
                       b))
                   (pp
                      (let _, _, _, l, _ = y in
                       l)));
              let pg g = String.concat ", " (List.map (fun (h, l) -> pp l ^ " < " ^ pp h) g) in
              trace
                (Printf.sprintf "  guards [%s] and [%s]"
                   (pg
                      (let _, _, _, _, g = x in
                       g))
                   (pg
                      (let _, _, _, _, g = y in
                       g)));
              if Sys.getenv_opt "SYSC_TRIPS_TRACE" = Some "2" then begin
                let pf ((t, c) : Linear_facts.form) =
                  String.concat " + " (List.map (fun (a, k) -> Printf.sprintf "%d*%s" k a) t)
                  ^ Printf.sprintf " + %d" c
                in
                let _, _, ba, la, _ = x and _, _, bb, lb, _ = y in
                Printf.eprintf "  goal1: %s >= 0\n  goal2: %s >= 0\n%!"
                  (pf
                     (Linear_facts.fsub (Linear_bounds.form_of bb)
                        (Linear_bounds.form_of (fold (Add (ba, la))))))
                  (pf
                     (Linear_facts.fsub (Linear_bounds.form_of ba)
                        (Linear_bounds.form_of (fold (Add (bb, lb))))));
                List.iter (fun f -> Printf.eprintf "  fact: %s >= 0\n" (pf f)) !Linear_facts.facts_ge
              end
            in
            (* the same entry of the two trips first (a shared operand fails there at once), then
       every pair *)
            let diagonal =
              List.length a = List.length b
              && List.for_all2
                   (fun x y ->
                     (not (conflicting x y))
                     ||
                     (report x y;
                      false))
                   a b
            in
            diagonal
            && List.for_all
                 (fun x ->
                   List.for_all
                     (fun y ->
                       (not (conflicting x y))
                       ||
                       (report x y;
                        false))
                     b)
                 a
          in
          trace
            (Printf.sprintf "independence %s (%d footprint entries, %.1f s)"
               (if free then "proved" else "not proved")
               n_entries
               (Unix.gettimeofday () -. t0));
          if not free then None
          else
            (* a literal bound of the count, when one exists *)
            let c = match lit count with Some c -> Some c | None -> Sysc_ir.upper count in
            let k, period =
              match c with
              | Some c when c <= k -> (c, Lit 0)
              | _ ->
                  let x = fold (Sub (count, Lit k)) in
                  (k, fold (Mul (Sub (x, Sub (x, Lit 1)), Div (Add (trip, Lit (k - 1)), Lit k))))
            in
            if S.declared_step v period then no "the period would read as a declared step"
            else begin
              (* C6, closed form: k calls' contracts at once within every service, and k calls' private
       ancillas within the room the enclosing scopes leave *)
              Array.iteri
                (fun i x ->
                  if x > 0 && cap.(i) < max_int && k * x > cap.(i) then
                    refuse "C6: %s load %d of %d independent trips exceeds the machine's %d"
                      M.service_names.(i) (k * x) k cap.(i))
                d;
              (match room with
              | Some r when k * priv > r ->
                  refuse "C6: %d private ancillas of %d independent trips exceed the room %d" (k * priv) k r
              | _ -> ());
              incr c6_checked;
              Array.iteri (fun i x -> unit_peaks.(i) <- max unit_peaks.(i) (k * x)) d;
              if priv > 0 then note_peak (Option.map (fun l -> l + (k * priv)) !live);
              (* k trips at once, each call at its printed peaks *)
              printed_trips scope ~count k
                (Array.init M.n_services (fun i ->
                     List.fold_left
                       (fun m (name, _) -> max m (printed_of name (Option.get (call_services name))).(i))
                       0 calls))
                (List.fold_left
                   (fun acc (name, _) ->
                     match (acc, Option.join (Hashtbl.find_opt printed_patch_peaks name)) with
                     | Some m, Some x -> Some (max m x)
                     | _ -> None)
                   (Some 0) calls);
              trace
                (Printf.sprintf "every %s, up to %d trips at once (contract %s, private %d, room %s)"
                   (pp period) k
                   (String.concat " "
                      (Array.to_list
                         (Array.mapi (fun i x -> Printf.sprintf "%s=%d/%d" M.service_names.(i) x cap.(i)) d)))
                   priv
                   (match room with Some r -> string_of_int r | None -> "none"));
              trip_conditions :=
                Printf.sprintf
                  "%s: the trips of the loop over `%s` (calls %s) touch disjoint cells at every distance, \
                   proved by P6 (independent-trips); up to %d at once"
                  !current_unit v
                  (String.concat ", " (List.sort_uniq compare (List.map fst calls)))
                  k
                :: !trip_conditions;
              let total =
                fold (Add (Mul (Sub (count, Lit 1), period), Mul (Sub (Lit 1, Sub (Lit 1, count)), trip)))
              in
              Some (period, total)
            end
