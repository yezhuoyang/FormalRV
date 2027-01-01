(* A loop, a guard or a `case` as one item of a segment (`pack-loops`, `case-windows`). *)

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
open Loop_schedule

(* Exclusive alternatives: each is scheduled from the same entry; the construct lasts as long as
   the longest. *)
let case_at (scope : t) (entry : idx) sel alts : S.prog * idx * int option =
  (* an arm of a presence selector 1 - (1 - x) runs where x >= 1 (arm 1: 1 - x is 0) or
     x = 0 (arm 0: 1 - x is 1), as the presence loop it replaces knew *)
  let arm_facts j =
    match fold sel with
    | Sub (Lit 1, Sub (Lit 1, x)) when Linear_bounds.has_facts () ->
        let fx = Linear_bounds.form_of x and f1x = Linear_bounds.form_of (Sub (Lit 1, x)) in
        if j = 1 then [ Linear_facts.fadd fx ([], -1); Linear_facts.fneg f1x ]
        else if j = 0 then [ Linear_facts.fneg fx; Linear_facts.fadd f1x ([], -1) ]
        else []
    | _ -> []
  in
  (* F82: each arm sees the holds before the entry; afterwards the arms' together *)
  let entry_holds = !holds and arm_holds = ref [] and balanced = ref true in
  let arms =
    List.map
      (fun (j, b) ->
        holds := entry_holds;
        let run () =
          prof "case arm" (fun () ->
              printed_unless
                (!derive_contracts
                && (not (List.mem !current_unit !every_arm))
                && not (Sysc_box.selects (loop_env ()) sel j))
                (fun () -> nested scope entry b))
        in
        let body, finish, after =
          match arm_facts j with [] -> run () | fs -> with_more_facts ~frames:false fs run
        in
        if after <> Some 0 then balanced := false;
        arm_holds := holds_since entry_holds !holds @ !arm_holds;
        (j, body, prof "case arm span" (fun () -> span_bound (relative_span finish entry))))
      alts
  in
  holds := !arm_holds @ entry_holds;
  let rank = List.exists (fun r -> List.mem r (expr_vars sel)) !exact_ranks in
  let bit = if rank then None else selected_bit ~upper:(fun k -> snd (Sysc_box.eval (loop_env ()) k)) sel in
  if !set_bits && Sys.getenv_opt "SYSC_SETBITS_TRACE" <> None then
    Printf.eprintf "[set-bits] case %s: %s, arms %s\n%!" (pp sel)
      (match bit with Some b -> pp b | None -> "no point bit")
      (String.concat "," (List.map (fun (j, _, sp) -> Printf.sprintf "%d:%s" j (pp sp)) arms));
  let span =
    match (rank, arms) with
    | true, [ (1, _, s1); (0, _, s0) ] | true, [ (0, _, s0); (1, _, s1) ] ->
        (* the selector is 0 or 1: the recursion's span stays the selected arm's *)
        fold (Add (Mul (sel, s1), Mul (Sub (Lit 1, sel), s0)))
    (* `set-bits`: the arm a point table's bit selects *)
    | false, ([ (1, _, s1); (0, _, s0) ] | [ (0, _, s0); (1, _, s1) ]) when bit <> None ->
        let b = Option.get bit in
        fold (Add (Mul (b, s1), Mul (Sub (Lit 1, b), s0)))
    | false, [ (1, _, s1) ] when bit <> None -> fold (Mul (Option.get bit, s1))
    | _ -> prof "case wmax" (fun () -> List.fold_left (fun acc (_, _, sp) -> case_max acc sp) (Lit 0) arms)
  in
  (* The listing's `case` (docs/design/DECLARED_TRIP_CLOCKS.md): the VM runs the one
     arm whose literal equals the selector, so the arms' services are a maximum, not
     a sum. *)
  (S.Case (sel, List.map (fun (j, body, _) -> (j, body)) arms), span, if !balanced then Some 0 else None)

(* `pack-loops`: the loop as a segment item, when its trips are a literal count and its
   footprint, span, services and private ancillas are all known (see `pack_loops`).  The
   body is scheduled once from a fresh symbolic base; a loop that cannot be packed is
   scheduled again as a barrier. *)
let rec try_pack_loop ({ ctx; _ } as scope : t) v lo hi body : lpacked option =
  let presence = !case_windows && Sysc_ir.at_most_one lo hi in
  if
    (not !pack_loops) || ctx.helper
    || (lit (fold (Sub (hi, lo))) = None && not presence)
    || List.mem v (expr_vars lo @ expr_vars hi)
  then None
  else try_pack scope (For (v, lo, hi, body)) (fun at -> loop_at scope at v lo hi body)

(* A guard is packed the same way: its footprint (the bands it reads and its body's), its
   body's span (an upper bound: a guard not taken takes no time), its body's services. *)
and try_pack_guard ({ ctx; _ } as scope : t) ~neg bs body : lpacked option =
  if (not !pack_loops) || ctx.helper then None
  else
    try_pack scope
      (if neg then GuardNot (bs, body) else Guard (bs, body))
      (fun at ->
        let b, finish, live_after = nested scope at body in
        (sguard neg (List.map rband bs) b, relative_span finish at, live_after))

(* `case-windows`: a `case` of a selector that reads no record, packed the same way *)
and try_pack_case ({ ctx; _ } as scope : t) sel alts : lpacked option =
  if
    (not !case_windows) || (not !pack_loops) || ctx.helper
    || List.exists (fun r -> List.mem r (expr_vars sel)) !exact_ranks
  then None
  else try_pack scope (Cases (sel, alts)) (fun at -> case_at scope at sel alts)

and try_pack ({ ctx; budget; live; patch; _ } : t) (src : prog) (sched : idx -> S.prog * idx * int option) :
    lpacked option =
  match (Option.bind (summarize ctx.formals src) compress, !live) with
  | None, _ | _, None -> None
  | Some fps, Some l -> (
      let n = M.n_services in
      let saved_peaks = Array.copy unit_peaks and saved_sym = Array.copy unit_symbolic in
      let saved_live_peak = !unit_live_peak and saved_calls = !barrier_calls in
      let saved_printed = Array.copy unit_printed and saved_fallback = !unit_fallback in
      let saved_flag = !busy_flag in
      let saved_patch = !unit_patch_peak in
      let saved_combined = Array.copy patch_combined and saved_tight = !patch_tight_ok in
      Array.fill patch_combined 0 n 0;
      patch_tight_ok := true;
      (* F82: the item's windows are charged by the segment that places it (`llead`) *)
      let saved_holds = !holds and saved_stmt = !stmt_decoders in
      holds := [];
      stmt_decoders := 0;
      Array.fill unit_peaks 0 n 0;
      Array.fill unit_symbolic 0 n false;
      Array.fill unit_printed 0 n 0;
      unit_patch_peak := Some 0;
      unit_live_peak := Some 0;
      barrier_calls := 0;
      let lv = fresh ctx "rv_lb" in
      (* `guard-windows`: the items of a guard's body are logged while it is scheduled (an inner
         guard has its own log) *)
      let logging =
        match src with
        | Guard _ | GuardNot _ -> !guard_windows
        | Cases _ -> !case_windows
        | For (_, lo, hi, _) -> !case_windows && Sysc_ir.at_most_one lo hi
        | _ -> false
      in
      let outer_depth = !gwin_depth
      and outer_item = !gwin_item
      and outer_log = !gwin_log
      and outer_ok = !gwin_ok in
      gwin_depth := if logging then !win_depth + 1 else -1;
      gwin_item := None;
      gwin_log := [];
      gwin_ok := true;
      let result, glog =
        Fun.protect
          ~finally:(fun () ->
            gwin_depth := outer_depth;
            gwin_item := outer_item;
            gwin_log := outer_log;
            gwin_ok := outer_ok)
          (fun () ->
            let r = try Some (sched (Var lv)) with Refused _ -> None in
            (* the guard's read of its selector: its entries open with the guard (`entry_windows`,
               [opens]); a selector whose footprint cannot be read leaves the guard without windows *)
            let selector =
              match src with
              | Guard (bs, _) | GuardNot (bs, _) ->
                  Option.map (List.map access_of) (summarize ctx.formals (Guard (bs, Skip)))
              | Cases _ | For _ -> Some []
              | _ -> None
            in
            (r, if logging && !gwin_ok then Option.map (fun sel -> (sel, !gwin_log)) selector else None))
      in
      let peaks = Array.copy unit_peaks and symbolic = Array.exists Fun.id unit_symbolic in
      (* the windows before the loop's start, read on its body's segments: exact for a
         body of one segment, else as if each segment began with the body *)
      let llead =
        match !last_body with
        | 0, [ seg ] -> seg_lead seg
        | _, segs -> List.fold_left (fun m seg -> max m (seg_lead seg)) 0 segs
      in
      let live_peak = !unit_live_peak and calls = !barrier_calls in
      let printed = Array.copy unit_printed in
      let lpatch =
        match (!unit_patch_peak, !patch) with
        | Some pk, Some l -> Some (max 0 (pk - (!patch_offset + l)))
        | _ -> None
      in
      unit_patch_peak := saved_patch;
      (* `patch-loads`: its printed peaks and its demand hold the patches its body holds *)
      let lpatch_tight = !patch_loads && !derive_contracts && !patch_tight_ok in
      if lpatch_tight then
        Array.iteri
          (fun i x ->
            printed.(i) <- max printed.(i) x;
            peaks.(i) <- max peaks.(i) x)
          patch_combined;
      Array.blit saved_combined 0 patch_combined 0 n;
      patch_tight_ok := saved_tight;
      Array.blit saved_peaks 0 unit_peaks 0 n;
      Array.blit saved_sym 0 unit_symbolic 0 n;
      Array.blit saved_printed 0 unit_printed 0 n;
      holds := saved_holds;
      stmt_decoders := saved_stmt;
      unit_fallback := saved_fallback;
      busy_flag := saved_flag;
      unit_live_peak := saved_live_peak;
      barrier_calls := saved_calls + calls;
      match (result, live_peak) with
      | Some (prog, total, Some 0), Some pk when (not symbolic) && calls = 0 -> (
          match lit total with
          | Some span
            when span > 0
                 && Array.for_all2 ( <= ) peaks (capacity_of ctx.m)
                 &&
                 let slots = max 0 (pk - (!live_offset + l)) in
                 slots = 0 || match budget with Some b -> l + slots <= b | None -> false ->
              (* a loop holding private ancillas is packed only under a live budget with room
                  (as a packed call); otherwise it stays a barrier *)
              last_presence := None;
              let slots = max 0 (pk - (!live_offset + l)) in
              let lacc = List.map access_of fps in
              (* the windows, when every logged time is a literal offset from the guard's start *)
              let lwin =
                Option.bind glog (fun (opens, glog) ->
                    let rel e = lit (relative_span e (Var lv)) in
                    let log =
                      List.filter_map
                        (fun (acc, a, b) ->
                          match (rel a, rel b) with Some a, Some b -> Some (acc, a, b) | _ -> None)
                        glog
                    in
                    if List.length log = List.length glog then Some (entry_windows ~opens fps span log)
                    else None)
              in
              Some
                {
                  lprog = prog;
                  lvar = lv;
                  lspan = span;
                  ldemand = peaks;
                  lfps = fps;
                  lacc;
                  lslots = slots;
                  lprinted = printed;
                  lpatch;
                  lpatch_tight;
                  lwin;
                  llead;
                  lsel = (match src with Guard (bs, _) | GuardNot (bs, _) -> bs | _ -> []);
                }
          | _ -> None)
      | _ -> None)
