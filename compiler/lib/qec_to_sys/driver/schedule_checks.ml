(* C6 on the finished schedule: authored runtimes, the cadence of idle maintenance, and covering blocks. *)

open Gexpr
open Sysc_ir
open Stage_trace
open Compile_job

(* C6: a literal span within the authored literal runtime.  The scheduler does not search
   for a schedule under that bound; an overrun is refused here, not left to the VM. *)
let runtimes (job : t) (scheduled : (unit_ * (Sys_ast.prog * idx)) list) : unit =
  List.iter
    (fun ((u : unit_), (_, sp)) ->
      let name = if u.uprogram then "program" else u.uname in
      match (declaration job name, fold sp) with
      | Some d, Lit v -> (
          match List.assoc_opt "runtime" d.System_contracts.fields with
          | Some r when v > r ->
              refuse "the schedule of `%s` spans %d ns, above its authored runtime %d ns" name v r
          | _ -> ())
      | _ -> ())
    scheduled

(* C6, idle cadence (multi-code explicit maintenance).  P2 counted the idle rounds of every
   extraction from the span its slot loops would take, run one after another
   (Expand_maintenance.cadence_certs).  Here the scheduled loops are read back: from the first
   one's start to the last one's end is at most that span, so the idle rounds cover the
   extraction as scheduled.  A loop that is not found, or a time that is not compared,
   refuses: the count is never left below what the wall time requires. *)
let idle_cadence (scheduled : (unit_ * (Sys_ast.prog * idx)) list) : int =
  let cadence_checked = ref 0 in
  List.iter
    (fun (c : Expand_maintenance.cadence_cert) ->
      let refuse fmt = own_check "C6 (idle cadence)" fmt in
      let what = Printf.sprintf "in `%s`" c.Expand_maintenance.cc_unit in
      let body =
        match
          List.find_opt
            (fun ((u : unit_), _) ->
              (if u.uprogram then "program" else u.uname) = c.Expand_maintenance.cc_unit)
            scheduled
        with
        | Some (_, (b, _)) -> b
        | None -> refuse "%s: the unit was not scheduled" what
      in
      let span_of name =
        match List.find_opt (fun ((u : unit_), _) -> u.uname = name && not u.uprogram) scheduled with
        | Some (_, (_, sp)) -> sp
        | None -> refuse "%s: an extraction loop calls `%s`, which was not scheduled" what name
      in
      (* the starts and ends of a scheduled body, in its first trip's times *)
      let rec extent (p : Sys_ast.prog) : idx list * idx list =
        match p with
        | Sys_ast.Skip -> ([], [])
        | Sys_ast.Seq (a, b) ->
            let s, e = extent a and s', e' = extent b in
            (s @ s', e @ e')
        | Sys_ast.Call (n, _, at) -> ([ at ], [ fold (Add (at, span_of n)) ])
        | Sys_ast.ForRange (v, lo, hi, per, b) ->
            if Sys_ast.declared_step v per then refuse "%s: an extraction loop has a declared step" what;
            let s, e = extent b in
            (s, List.map (fun x -> fold (Add (x, Mul (Sub (Sub (hi, lo), Lit 1), per)))) e)
        | Sys_ast.Guard (_, b) | Sys_ast.GuardNot (_, b) -> extent b
        | Sys_ast.Op _ | Sys_ast.Case _ ->
            refuse "%s: an extraction loop holds more than calls of round helpers" what
      in
      (* each slot loop with its presence: the trip count of the 0/1-trip loop around it
       (Expand_operands.when_present), 1 when there is none *)
      let found = ref [] in
      let rec find (present : idx) (p : Sys_ast.prog) =
        match p with
        | Sys_ast.Skip | Sys_ast.Op _ | Sys_ast.Call _ -> ()
        | Sys_ast.Seq (a, b) ->
            find present a;
            find present b
        | Sys_ast.ForRange (v, lo, hi, _, b) ->
            if List.mem v c.Expand_maintenance.cc_loops then found := (v, (extent p, present)) :: !found
            else if Expand_env.has_prefix "rv_case" v && fold lo = Lit 0 then
              find (fold (Mul (present, hi))) b
            else find present b
        | Sys_ast.Guard (_, b) | Sys_ast.GuardNot (_, b) -> find present b
        | Sys_ast.Case (_, arms) -> List.iter (fun (_, b) -> find present b) arms
      in
      find (Lit 1) body;
      List.iter
        (fun v ->
          if not (List.mem_assoc v !found) then
            refuse
              "%s: the extraction loop over `%s` is not in the schedule, so its span is not compared with \
               the wall time its idle maintenance covers"
              what v)
        c.Expand_maintenance.cc_loops;
      let starts = List.concat_map (fun (_, ((s, _), _)) -> s) !found
      and ends = List.concat_map (fun (_, ((_, e), present)) -> List.map (fun x -> (x, present)) e) !found in
      List.iter
        (fun s ->
          List.iter
            (fun (e, present) ->
              let within e =
                match (fold (Add (s, c.Expand_maintenance.cc_wall)), fold e) with
                | Lit a, Lit b -> a >= b
                | a, b -> Sysc_prove.geq a b
              in
              (* an absent slot (presence 0) ends nothing *)
              let ok = within e || (present <> Lit 1 && within (Add (s, Mul (present, Sub (e, s))))) in
              if not ok then
                refuse
                  "%s: the extraction is scheduled from %s ns to %s ns, more than the %s ns its idle \
                   maintenance covers"
                  what (pp s) (pp e) (pp c.Expand_maintenance.cc_wall))
            ends)
        starts;
      incr cadence_checked)
    !Expand_maintenance.cadence_certs;
  !cadence_checked

(* `cover-overlap`: no two covering blocks that may face one qubit are alive at once in the schedule
   (Sysc_cover_overlap; after P6, whose printed starts it reads; it changes no unit) *)
let covers ({ machine; _ } : t) cover_roles (scheduled : (unit_ * (Sys_ast.prog * idx)) list) : unit =
  match cover_roles with
  | None -> ()
  | Some roles ->
      timed "cover-overlap" (fun () ->
          try
            Sysc_cover_overlap.check ~measure_ns:machine.Sysc_machine.measure_ns
              ~decode_fit:(Service_demand.decode_fit machine) roles
              (List.map (fun ((u : unit_), (body, _)) -> (u.uname, u.uformals, body)) scheduled)
          with Sysc_cover_overlap.Overlap m -> refuse "cover-overlap refused: %s" m);
      Printf.eprintf
        "[sysc] cover-overlap: %d covers in %d units, no two that may face one qubit alive at once; %d pairs \
         alive together face different qubits\n\
         %!"
        !Sysc_cover_overlap.covers
        !Sysc_cover_overlap.units_with_covers
        !Sysc_cover_overlap.together
