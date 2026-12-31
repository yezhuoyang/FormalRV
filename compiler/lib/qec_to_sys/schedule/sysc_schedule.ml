(* P6 schedule: start times, loop periods and the service model (design 4.6).

   A unit's body is a sequence of segments (maximal runs of operations whose
   duration and service demand are machine literals) and barriers (loops,
   guards, calls, and operations whose duration or demand is symbolic).  A
   barrier starts when everything before it has finished and the next segment
   starts when the barrier has finished, so every time is `base + literal` and
   no symbolic maximum is ever needed.

   Inside a segment a list scheduler places each operation, in program order,
   at the earliest time at which (1) every earlier operation it depends on has
   finished and (2) every service stays within the machine's capacity over its
   whole interval.  Two operations depend on each other when they may touch a
   common qubit, or a common record with at least one write (a decode counts as
   a write of the records it reads, so a later read waits for it).  Symbolic
   addresses are compared through Sysc_lin: only provably disjoint addresses
   are independent.

   A loop's period is a binder-free upper bound of its body's span, so trips
   never overlap.  A call occupies its callee's span. *)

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
open Pipelining
open Schedule_body

let self_span = "rv_selfspan"
let requires_facts = Linear_bounds.facts_of_requires

let rec calls_spacelike_trip (p : prog) =
  match p with
  | Call (n, _) -> is_spacelike_trip n
  | Seq _ -> List.exists calls_spacelike_trip (items p)
  | For (_, _, _, b) | Guard (_, b) | GuardNot (_, b) -> calls_spacelike_trip b
  | Cases (_, arms) -> List.exists (fun (_, b) -> calls_spacelike_trip b) arms
  | _ -> false

let unit_ ctx ~(budget : int option) (u : unit_) : S.prog * idx =
  current_unit := u.uname;
  current_unit_name := u.uname;
  (* `spacelike-trips`: fine footprints in a trip and in a unit that calls one (its loop's entries) *)
  spacelike_fine_now := !spacelike_trips && (is_spacelike_trip u.uname || calls_spacelike_trip u.ubody);
  Hashtbl.reset clean_memo;
  PhysProg.reset summary_memo;
  Exact_forms.reset_memos ();
  let ctx = { ctx with helper = Expand_env.is_round_helper u.uname } in
  Hashtbl.replace ctx.formals u.uname u.uformals;
  let ge, ne =
    match Hashtbl.find_opt Expand_env.unit_requires u.uname with
    | Some r -> requires_facts r
    | None -> ([], [])
  in
  (Conditional_facts.quantified :=
     match Hashtbl.find_opt Expand_env.unit_requires u.uname with
     | Some r -> Conditional_facts.quantified_of r
     | None -> []);
  binders_in_scope := [];
  Hashtbl.reset instantiated;
  (* the frame facts' forms are taken under the precondition, as every address will be *)
  Linear_bounds.with_facts ~ge ~ne @@ fun () ->
  current_frames := Option.value ~default:[] (Hashtbl.find_opt frame_facts u.uname);
  let frames = frames_now () in
  Linear_bounds.with_facts ~ge:frames @@ fun () ->
  (* A self-recursive unit: its span is the stationary per-level recurrence
     S(r) <= levels(r) * L, L the per-level span with self calls free (design 4.6). *)
  unit_contract := if u.uprogram then None else Hashtbl.find_opt contract_services u.uname;
  unit_derived := (not u.uprogram) && !unit_contract = None;
  (round_contract :=
     match !Expand_checks.local_rounds_code with
     | Some code when Expand_checks.patch_local_helper code u.uname -> !unit_contract
     | _ -> None);
  (match Hashtbl.find_opt background_caps u.uname with
  | None -> ()
  | Some cap ->
      round_contract :=
        Some
          (match !round_contract with
          | None -> cap
          | Some k -> Array.mapi (fun i x -> if i < Array.length cap then min x cap.(i) else x) k));
  cap_share :=
    max
      (if u.uprogram then 1
       else match !share_units with Some t when not (Hashtbl.mem t u.uname) -> 1 | _ -> !unit_share)
      (match Hashtbl.find_opt Sysc_alloc.recursions u.uname with
      | Some r when !recursion_share -> max 1 r.Sysc_alloc.children
      | _ -> 1);
  Fun.protect ~finally:(fun () -> cap_share := 1) @@ fun () ->
  (match Hashtbl.find_opt Sysc_alloc.recursions u.uname with
  | None -> ()
  | Some r ->
      Hashtbl.replace ctx.spans u.uname (Var self_span);
      (* the rank's presences exact, so the step and the base case can be told apart *)
      exact_ranks := [ r.Sysc_alloc.rank ];
      let _, f1, _ =
        Fun.protect
          ~finally:(fun () -> exact_ranks := [])
          (fun () -> schedule ctx ~budget ~live0:(Some 0) (Lit 0) u.ubody)
      in
      let rank = r.Sysc_alloc.rank in
      let at k = fold (bound_all_presence (fold (subst_idx [ (self_span, Lit 0); (rank, Lit k) ] f1))) in
      let l = fold (bound_all_presence (fold (subst_idx [ (self_span, Lit 0) ] f1))) in
      if List.mem rank (expr_vars l) then
        refuse "gadget `%s`: its per-level span `%s` depends on the rank" u.uname (pp l);
      (* S(r) = T + k S(r - 1) for r >= 1, S(0) = B: a node at rank >= 1 takes the step T
          (its k self calls are its sequential barriers), a leaf the base case B.  Solved:
          (2^r - 1) T + 2^r B for k = 2, r T + B for k = 1.  The per-level bound (levels
          times T + B, every presence bounded) remains when T depends on the rank. *)
      let b = at 0 and t1 = at 1 and t2 = at 2 in
      let rv = Var rank in
      let span =
        if Polynomial_forms.equal t1 t2 && not (List.mem rank (expr_vars t1 @ expr_vars b)) then
          match r.Sysc_alloc.children with
          | 1 -> fold (Add (Mul (rv, t1), b))
          | _ -> fold (Add (Mul (Sub (Pow (Lit 2, rv), Lit 1), t1), Mul (Pow (Lit 2, rv), b)))
        else
          let levels =
            match r.Sysc_alloc.children with
            | 1 -> fold (Add (rv, Lit 1))
            | _ -> fold (Sub (Pow (Lit 2, Add (rv, Lit 1)), Lit 1))
          in
          fold (Mul (levels, l))
      in
      Hashtbl.replace ctx.spans u.uname span);
  Array.fill unit_peaks 0 (Array.length unit_peaks) 0;
  Array.fill unit_symbolic 0 (Array.length unit_symbolic) false;
  unit_live_peak := Some 0;
  live_offset := 0;
  unit_peak_exact := true;
  unit_sym_sizes := [];
  Array.fill unit_printed 0 (Array.length unit_printed) 0;
  unit_fallback := [];
  holds := [];
  stmt_decoders := 0;
  unit_patch_peak := Some 0;
  patch_offset := 0;
  Array.fill patch_combined 0 (Array.length patch_combined) 0;
  patch_tight_ok := true;
  busy_flag := false;
  busy_log := [];
  first_block := None;
  (exact_ranks :=
     match Hashtbl.find_opt Sysc_alloc.recursions u.uname with Some r -> [ r.Sysc_alloc.rank ] | None -> []);
  win_log := [];
  win_ok := true;
  win_item := None;
  let lead =
    if !software_frames && (not (Hashtbl.mem Sysc_alloc.recursions u.uname)) && starts_with_ledger u.ubody
    then 1
    else 0
  in
  let body, finish, _ =
    Fun.protect
      ~finally:(fun () -> exact_ranks := [])
      (fun () -> schedule ctx ~budget ~live0:(Some 0) (Lit lead) u.ubody)
  in
  Hashtbl.replace live_peaks u.uname !unit_live_peak;
  Hashtbl.replace peak_exact u.uname (!unit_peak_exact && !unit_live_peak <> None);
  (* `bounded-peaks`: with symbolic sizes the literal peak is no bound; the expression is *)
  if !unit_sym_sizes <> [] then begin
    (match !unit_live_peak with
    | Some p when !unit_peak_exact ->
        Hashtbl.replace live_peak_exprs u.uname
          (fold (List.fold_left (fun a n -> Add (a, n)) (Lit p) !unit_sym_sizes))
    | _ -> ());
    Hashtbl.replace live_peaks u.uname None;
    Hashtbl.replace peak_exact u.uname false
  end;
  if Sys.getenv_opt "SYSC_PEAK_TRACE" <> None then
    Printf.eprintf "[peak] %s: live peak %s%s\n%!" u.uname
      (match (Hashtbl.find_opt live_peak_exprs u.uname, !unit_live_peak) with
      | Some e, _ when !unit_sym_sizes <> [] -> pp e
      | _, Some p -> string_of_int p
      | _, None -> "unknown")
      (if !unit_peak_exact then "" else " (inexact)");
  (if !memory_tails then
     match unit_tail ctx body with
     | Some steps -> Hashtbl.replace live_tails u.uname steps
     | None -> Hashtbl.remove live_tails u.uname);
  (* `patch-loads`: the patches swept with the services, for this unit's contract and its callers *)
  if !patch_loads && !derive_contracts && !patch_tight_ok && !patch_maintenance <> None then begin
    Hashtbl.replace patches_in_printed u.uname ();
    Array.iteri
      (fun i x ->
        unit_printed.(i) <- max unit_printed.(i) x;
        unit_peaks.(i) <- max unit_peaks.(i) x)
      patch_combined
  end;
  Hashtbl.replace last_peaks u.uname (Array.copy unit_peaks);
  Hashtbl.replace last_symbolic u.uname (Array.copy unit_symbolic);
  if !derive_contracts then begin
    (* the printed peaks: a service with no literal bound at the machine's capacity (reported) *)
    let cap = M.capacity ctx.m in
    Hashtbl.replace printed_services u.uname
      (Array.mapi
         (fun i x -> if i < 6 && List.exists (fun (j, _) -> j = i) !unit_fallback then cap.(i) else x)
         unit_printed);
    Hashtbl.replace printed_fallbacks u.uname (List.rev !unit_fallback);
    Hashtbl.replace printed_patch_peaks u.uname !unit_patch_peak;
    (match (!patch_maintenance, !unit_patch_peak) with
    | Some (bn, load), Some q when Hashtbl.mem patches_in_printed u.uname ->
        let b = (q + bn - 1) / bn and pr = Hashtbl.find printed_services u.uname in
        let bg i = match !background_reserve with Some r -> r.(i) | None -> 0 in
        Hashtbl.replace patch_extra u.uname
          (Array.mapi
             (fun i x ->
               if i >= Array.length load || List.exists (fun (j, _) -> j = i) !unit_fallback then 0
               else if x + (b * load.(i)) + bg i <= cap.(i) then b * load.(i)
               else 0)
             pr)
    | _ -> Hashtbl.remove patch_extra u.uname);
    (* the service window: from the earliest start of an item that holds a service, but no later
       than the first statement the VM may time by intervals (everything after it is laid at an
       upper bound); the ends are bounded over the instance box by the driver *)
    let starts = List.filter_map (fun (a, _) -> lit a) !busy_log in
    let later =
      List.exists
        (fun (a, _) ->
          match (lit a, !first_block) with
          | Some x, Some f -> x >= f
          | None, _ -> true
          | Some _, None -> false)
        !busy_log
    in
    let starts = match !first_block with Some f when later -> f :: starts | _ -> starts in
    Hashtbl.replace printed_windows u.uname
      ((match starts with [] -> 0 | x :: r -> List.fold_left min x r), List.map snd !busy_log);
    if not !pack_calls then begin
      let fr = if Expand_env.is_round_helper u.uname then round_frame else no_frame in
      Hashtbl.replace contract_footprints u.uname
        (Option.bind (summarize ~fr ~table:contract_footprints ctx.formals u.ubody) compress)
    end
  end;
  if !pack_calls then begin
    let fr = if Expand_env.is_round_helper u.uname then round_frame else no_frame in
    fp_why := None;
    Hashtbl.replace footprints u.uname
      (prof "footprint" (fun () -> Option.bind (summarize ~fr ctx.formals u.ubody) compress));
    (match (Sys.getenv_opt "SYSC_FP_DUMP", Hashtbl.find_opt footprints u.uname) with
    | Some n, Some (Some fps) when List.mem u.uname (String.split_on_char '+' n) ->
        List.iter
          (fun f ->
            Printf.eprintf "[footprint] %s: %s %s[%s, +%s)%s\n%!" u.uname
              (if f.fwrite then "w" else "r")
              f.fspace (pp f.fbase) (pp f.flen)
              (if f.fguard = [] then "" else " guarded"))
          fps
    | _ -> ());
    if Sys.getenv_opt "SYSC_FP_TRACE" = Some "1" && Hashtbl.find_opt footprints u.uname = Some None then
      Printf.eprintf "[footprint] %s: none: %s\n%!" u.uname
        (match !fp_why with
        | Some m -> m
        | None -> "more entries than the limit, or an operation not summarized");
    if !derive_contracts then Hashtbl.replace contract_footprints u.uname (Hashtbl.find footprints u.uname);
    (* port windows: every logged time literal, the frame-local helpers excepted *)
    Hashtbl.remove windows u.uname;
    (match (Hashtbl.find_opt footprints u.uname, lit finish) with
    | Some (Some fps), Some span when !win_ok && fr == no_frame ->
        let log =
          List.filter_map
            (fun (acc, a, b) -> match (lit a, lit b) with Some a, Some b -> Some (acc, a, b) | _ -> None)
            !win_log
        in
        if List.length log = List.length !win_log then
          Hashtbl.replace windows u.uname (entry_windows fps span log)
    | _ -> ());
    (match Sys.getenv_opt "SYSC_PIPE_TRACE" with
    | Some n when List.mem u.uname (String.split_on_char '+' n) ->
        Printf.eprintf "[pipe] %s: port windows %s (win_ok %b, %d logged, literal finish %b)\n%!" u.uname
          (if Hashtbl.mem windows u.uname then "kept" else "none")
          !win_ok (List.length !win_log)
          (lit finish <> None)
    | _ -> ());
    (* a compiler-introduced unit's profile is derived, as its contract is *)
    if
      (!actual_services && not u.uprogram)
      || (not (Hashtbl.mem contract_services u.uname))
         && (Expand_env.is_derived_helper u.uname || Expand_env.is_walk u.uname
           || Expand_env.is_round_helper u.uname)
    then
      Hashtbl.replace contract_services u.uname
        (let reserved = derived_services ctx.m ~walk:(Expand_env.is_walk u.uname) u.uname in
         (* `printed-reservations` (with `derive-contracts`): a service of symbolic demand is
            reserved at its printed peak (bounded over the unit's instance box), not the machine:
            the VM holds the unit to its printed contract *)
         match (!printed_reservations, Hashtbl.find_opt printed_services u.uname) with
         | true, Some p -> Array.mapi (fun i r -> if i < Array.length p then min r p.(i) else r) reserved
         | _ -> reserved)
  end;
  (* `derive-contracts`: no authored profile exists; a call that is not packed charges its
     caller the callee's derived profile too (F33, `independent-trips`) *)
  if !derive_contracts && (not !pack_calls) && not u.uprogram then
    Hashtbl.replace contract_services u.uname
      (derived_services ctx.m ~walk:(Expand_env.is_walk u.uname) u.uname);
  let finish =
    match Hashtbl.find_opt Sysc_alloc.recursions u.uname with
    | Some _ -> Hashtbl.find ctx.spans u.uname (* the declared span is the solved bound *)
    | None when !software_frames && writes_ledger u.ubody ->
        Hashtbl.replace ledger_writers u.uname ();
        let padded = fold (Add (finish, Lit 1)) in
        (* the declared service window keeps the ns: the VM holds a last stepped loop's services to the
           unit's end (its horizon), GidneyEkera2021's `synthRotpZZ`: busy to 128,029,476 ns, declared to
           128,029,475 (GADGET_WINDOW) *)
        (match Hashtbl.find_opt printed_windows u.uname with
        | Some (lo, (_ :: _ as ends)) -> Hashtbl.replace printed_windows u.uname (lo, padded :: ends)
        | _ -> ());
        padded
    | None -> finish
  in
  Hashtbl.replace ctx.spans u.uname finish;
  Hashtbl.replace ctx.formals u.uname u.uformals;
  PhysProg.reset summary_memo;
  prof_report u.uname;
  (body, finish)

(* Every counter, table and memo of this module, as a fresh process has them.  A compile pass starts
   from these (Sysc.compile_once calls every module's `reset`), so a pass's output does not depend
   on a pass before it: the second pass of `local-rounds` is the compile that `keep-routes` names. *)
(* P6 checkpoints (SYSC_P6_CACHE, Sysc.compile_once).
   What scheduling a unit leaves for the units after it and for the later phases: its scheduled
   body and span, its entries in the per-unit tables, the two name counters and the trip
   conditions.  A unit restored from a checkpoint puts them back as scheduling it would have; K6
   is run again on it.  A long compile killed in P6 then loses only the unit it was in. *)
type unit_checkpoint = {
  ck_name : string;
  ck_body : S.prog;
  ck_span : idx;
  ck_spans : idx option;
  ck_formals : string list option;
  ck_live_peaks : int option option;
  ck_peak_exact : bool option;
  ck_live_tails : (int * int) list option;
  ck_last_peaks : int array option;
  ck_last_symbolic : bool array option;
  ck_printed_services : int array option;
  ck_printed_fallbacks : (int * string) list option;
  ck_printed_patch_peaks : int option option;
  ck_printed_windows : (int * idx list) option;
  ck_contract_footprints : fp list option option;
  ck_footprints : fp list option option;
  ck_windows : (int * int) array option;
  ck_contract_services : int array option;
  ck_patches_in_printed : unit option;
  ck_patch_extra : int array option;
  ck_counter : int;
  ck_sum_counter : int;
  ck_trip_conditions : string list;
}

let checkpoint_of ctx (name : string) ((body, span) : S.prog * idx) : unit_checkpoint =
  let f t = Hashtbl.find_opt t name in
  {
    ck_name = name;
    ck_body = body;
    ck_span = span;
    ck_spans = f ctx.spans;
    ck_formals = f ctx.formals;
    ck_live_peaks = f live_peaks;
    ck_peak_exact = f peak_exact;
    ck_live_tails = f live_tails;
    ck_last_peaks = f last_peaks;
    ck_last_symbolic = f last_symbolic;
    ck_printed_services = f printed_services;
    ck_printed_fallbacks = f printed_fallbacks;
    ck_printed_patch_peaks = f printed_patch_peaks;
    ck_printed_windows = f printed_windows;
    ck_contract_footprints = f contract_footprints;
    ck_footprints = f footprints;
    ck_windows = f windows;
    ck_contract_services = f contract_services;
    ck_patches_in_printed = f patches_in_printed;
    ck_patch_extra = f patch_extra;
    ck_counter = ctx.counter;
    ck_sum_counter = !sum_counter;
    ck_trip_conditions = !trip_conditions;
  }

let restore_checkpoint ctx (u : unit_) (c : unit_checkpoint) : S.prog * idx =
  (* the unit's context as `unit_` leaves it for the checks after it (K6 reads the unit's
     quantified clauses and frame facts) *)
  current_unit := u.uname;
  current_unit_name := u.uname;
  spacelike_fine_now := !spacelike_trips && (is_spacelike_trip u.uname || calls_spacelike_trip u.ubody);
  Hashtbl.reset clean_memo;
  PhysProg.reset summary_memo;
  Exact_forms.reset_memos ();
  (Conditional_facts.quantified :=
     match Hashtbl.find_opt Expand_env.unit_requires u.uname with
     | Some r -> Conditional_facts.quantified_of r
     | None -> []);
  binders_in_scope := [];
  Hashtbl.reset instantiated;
  current_frames := Option.value ~default:[] (Hashtbl.find_opt frame_facts u.uname);
  unit_contract := if u.uprogram then None else Hashtbl.find_opt contract_services u.uname;
  unit_derived := (not u.uprogram) && !unit_contract = None;
  let put t v = match v with Some x -> Hashtbl.replace t c.ck_name x | None -> Hashtbl.remove t c.ck_name in
  put ctx.spans c.ck_spans;
  put ctx.formals c.ck_formals;
  put live_peaks c.ck_live_peaks;
  put peak_exact c.ck_peak_exact;
  put live_tails c.ck_live_tails;
  put last_peaks c.ck_last_peaks;
  put last_symbolic c.ck_last_symbolic;
  put printed_services c.ck_printed_services;
  put printed_fallbacks c.ck_printed_fallbacks;
  put printed_patch_peaks c.ck_printed_patch_peaks;
  put printed_windows c.ck_printed_windows;
  put contract_footprints c.ck_contract_footprints;
  put footprints c.ck_footprints;
  put windows c.ck_windows;
  put contract_services c.ck_contract_services;
  put patches_in_printed c.ck_patches_in_printed;
  put patch_extra c.ck_patch_extra;
  ctx.counter <- c.ck_counter;
  sum_counter := c.ck_sum_counter;
  trip_conditions := c.ck_trip_conditions;
  (c.ck_body, c.ck_span)

(* The tables a scheduled body's declared-step loops step by (`declared_step` registers the
   derived ones while P6 schedules the unit). *)
let step_tables (p : S.prog) : string list =
  let rec go acc = function
    | S.ForRange (_, _, _, Arr (t, _), b) -> go (if List.mem t acc then acc else t :: acc) b
    | S.ForRange (_, _, _, _, b) | S.Guard (_, b) | S.GuardNot (_, b) -> go acc b
    | S.Seq (a, b) -> go (go acc a) b
    | S.Case (_, arms) -> List.fold_left (fun acc (_, b) -> go acc b) acc arms
    | S.Skip | S.Op _ | S.Call _ -> acc
  in
  go [] p

(* A checkpoint written without the tables its unit registered (Sysc: `.tables`): the step
   tables its scheduled body reads and no unit has registered are derived again from the unit's
   loops, as P6 derived them (the callees' spans are restored before it).  false: one is still
   missing, and the unit is scheduled again. *)
let rederive_step_tables ctx (u : unit_) (body : S.prog) : bool =
  let needed = List.filter (fun t -> not (Hashtbl.mem Sys_ast.listing_tables t)) (step_tables body) in
  let rec go p =
    match p with
    | For (v, _, _, b) ->
        (match List.filter (fun p -> p <> Skip) (items b) with
        | [ Cases (Arr (t, _), _) ]
          when List.mem (t ^ "Step") needed && not (Hashtbl.mem Sys_ast.listing_tables (t ^ "Step")) ->
            ignore (declared_step ctx v b)
        | _ -> ());
        go b
    | Seq _ -> List.iter go (items p)
    | Guard (_, b) | GuardNot (_, b) -> go b
    | Cases (_, arms) -> List.iter (fun (_, b) -> go b) arms
    | Skip | Op _ | Call _ | Def _ | IDef _ -> ()
  in
  if needed <> [] then go u.ubody;
  List.for_all (Hashtbl.mem Sys_ast.listing_tables) needed

let reset () =
  Conflicts.reset ();
  Dependences.reset ();
  Derived_contract.reset ();
  Footprints.reset ();
  Loop_clocks.reset ();
  Loop_windows.reset ();
  Packed_items.reset ();
  Pipelining.reset ();
  Schedule_profile.reset ();
  Service_demand.reset ();
  Service_load.reset ();
  Span_bounds.reset ()
