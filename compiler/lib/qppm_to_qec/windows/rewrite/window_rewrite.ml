(* Surgery windows, the rewrite: windows in place of trips, with serial loops before, between and after them.
   Their bands are taken from the tail of the unit.  A reader finds the bit of trip r of r1 .. r2 in
   [moved.segs], at `base + slope (r - r1)`. *)

open Qec_ast
open Window_operands
open Window_groups
open Window_plan
open Window_ports

(* The windows of a run that are written as one loop: statements, and how many windows they stand for *)
let run_from (c : Window_context.t) (windows : win array) i : (prog * int) option =
  let m, copies = c.runs.run_at i in
  let first = windows.(i).wr1 in
  let rec covered copies =
    if copies < 2 || Window_selectors.uniform c.selectors first (first + (copies * c.runs.tper) - 1) then
      copies
    else covered (copies - 1)
  in
  let copies = covered copies in
  if copies < 2 then None
  else
    match c.pr.shared with
    | None -> Some (Run_window.write c windows i m copies, m * copies)
    | Some shared ->
        let run (per_period, count) =
          (Shared_port_windows.run c shared windows i m ~per_period ~count, m * per_period * count)
        in
        Option.map run (Shared_port_windows.periods c shared windows i copies)

(* The windows of the product group [g] of a loop over [lo, hi), whose merge a plan has [moved].  `joint-windows`:
   [joint] is asked for each window written alone, and what it returns stands for the window. *)
let emit ?(joint : win -> prog option = fun _ -> None) ?(joined = false) ?(moved : moved list = []) env
    (cur : cursor) v lo hi (g : group) ((pr, _, _, (mv : moved)) as planned) : prog =
  let c = Window_context.create env cur v lo hi ~joined ~moved planned in
  let windows = Array.of_list mv.ws in
  let alone w =
    match (joint w, pr.shared) with
    | Some statements, _ -> statements
    | None, Some shared -> Shared_port_windows.single c shared w
    | None, None -> Single_window.write c w
  in
  let rec from i trip =
    if i >= Array.length windows then [ loop v trip hi g.items ]
    else
      let before = loop v trip windows.(i).wr1 g.items in
      let statements, count =
        match run_from c windows i with Some run -> run | None -> (alone windows.(i), 1)
      in
      before :: statements :: from (i + count) (windows.(i + count - 1).wr2 + 1)
  in
  match pr.shared with
  | Some shared when pr.sread -> Shared_port_windows.readouts c shared
  | _ when pr.serial -> Trip_window.write c
  | _ ->
      let rewritten = seq (from 0 lo) in
      (match c.all_outcomes with Some all -> mv.segs <- [ (lo, hi - 1, all.lo, 1) ] | None -> ());
      rewritten
