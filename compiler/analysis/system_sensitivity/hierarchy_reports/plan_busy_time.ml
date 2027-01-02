(* `export_hierarchy --hrs busy CERT.plan`: each program wire's busy time in a cached plan, the durations of the
   events on it through every loop and call, in ticks.  A wire's events run one after another, so the busiest
   wire bounds the longest path from below; when the two are close, that wire is what the stage waits for. *)

open Walk_costs

let add table key n =
  Hashtbl.replace table key (Z.add n (Option.value ~default:Z.zero (Hashtbl.find_opt table key)))

(* ---- how many times each unit runs ---- *)

(* The shared calls a plan makes, the last one first; [bodies] receives each call's plan. *)
let calls_of bodies plan =
  let rec collect calls = function
    | Plan_empty | Plan_charges _ -> calls
    | Plan_seq (a, b) | Plan_envelope (a, b) | Plan_parallel (a, b) -> collect (collect calls a) b
    | Plan_repeat (_, body) | Plan_parallel_repeat (_, body) -> collect calls body
    | Plan_shared (call, body) ->
        if not (Hashtbl.mem bodies call) then Hashtbl.add bodies call body;
        call :: calls
  in
  collect [] plan

(* the shared calls reached from [roots], every caller before its callees *)
let callers_first bodies roots =
  let order = ref [] and seen = Hashtbl.create 1024 in
  let rec visit call =
    if not (Hashtbl.mem seen call) then begin
      Hashtbl.add seen call ();
      List.iter visit (calls_of bodies (Hashtbl.find bodies call));
      order := call :: !order
    end
  in
  List.iter visit roots;
  !order

(* From the root, then through the shared calls. *)
let runs_of_units plan =
  let runs = Hashtbl.create 4096 and calls = Hashtbl.create 1024 and bodies = Hashtbl.create 1024 in
  let rec visit times = function
    | Plan_empty -> ()
    | Plan_charges charges -> List.iter (fun unit -> add runs unit times) (Cached_plan.units_of_leaf charges)
    | Plan_seq (a, b) | Plan_envelope (a, b) | Plan_parallel (a, b) ->
        visit times a;
        visit times b
    | Plan_repeat (trips, body) | Plan_parallel_repeat (trips, body) -> visit (Z.mul times trips) body
    | Plan_shared (call, body) ->
        add calls call times;
        if not (Hashtbl.mem bodies call) then Hashtbl.add bodies call body
  in
  visit Z.one plan;
  let roots = Hashtbl.fold (fun call _ roots -> call :: roots) calls [] in
  List.iter
    (fun call ->
      Option.iter (fun times -> visit times (Hashtbl.find bodies call)) (Hashtbl.find_opt calls call))
    (callers_first bodies roots);
  runs

(* ---- the figures ---- *)

(* The unit forms the walk applies most: an application is one unit the walk computes or memoizes. *)
let print_forms (units : Longest_path.snapshot) runs =
  let by_form = Hashtbl.create 64 in
  Hashtbl.iter
    (fun unit times ->
      add by_form (Hashtbl.find units.s_forms (Hashtbl.find units.s_instances unit).form).label times)
    runs;
  let forms = Cached_plan.largest_first by_form in
  Printf.printf "%d unit forms, %s applications; the most applied:\n" (List.length forms)
    (Z.to_string (Cached_plan.sum forms));
  Cached_plan.print_first 12 (fun (label, n) -> Printf.printf "  %s: %s\n" label (Z.to_string n)) forms

(* D_max, the longest any form takes alone: shared calls and loop bodies are memoized only once their wires are
   past it. *)
let print_longest (units : Longest_path.snapshot) =
  let alone (form : Unit_forms.form) =
    let no_record = Array.make form.nrecords 0 in
    let _, _, _, _, latest, _ =
      Unit_schedule.schedule form
        ~entry:(Array.make (Array.length form.globals) 0)
        ~seed_w:no_record ~seed_a:no_record ~given:None
    in
    (form.label, latest, Array.length form.events)
  in
  Printf.printf "the longest forms alone (ticks, events):\n";
  Hashtbl.fold (fun _ form rows -> alone form :: rows) units.s_forms []
  |> List.sort (fun (_, a, _) (_, b, _) -> compare b a)
  |> Cached_plan.print_first 6 (fun (label, ticks, events) ->
         Printf.printf "  %s: %d, %d\n" label ticks events)

(* the busy ticks of each of a form's wires *)
let busy_ticks (form : Unit_forms.form) =
  let position = Hashtbl.create 64 in
  Array.iteri (fun k wire -> Hashtbl.replace position wire k) form.globals;
  let busy = Array.make (Array.length form.globals) 0 in
  Array.iteri
    (fun i (event : Prog_events.event) ->
      Array.iter
        (fun wire ->
          Option.iter (fun k -> busy.(k) <- busy.(k) + form.dur.(i)) (Hashtbl.find_opt position wire))
        event.quantum)
    form.events;
  busy

let print_wires (units : Longest_path.snapshot) runs =
  let of_form = Hashtbl.create 64 and total = Hashtbl.create 1024 in
  let busy_of form =
    match Hashtbl.find_opt of_form form with
    | Some busy -> busy
    | None ->
        let busy = busy_ticks (Hashtbl.find units.s_forms form) in
        Hashtbl.add of_form form busy;
        busy
  in
  Hashtbl.iter
    (fun unit times ->
      let (i : Unit_forms.instance) = Hashtbl.find units.s_instances unit in
      let busy = busy_of i.form in
      Array.iteri
        (fun k wire -> if busy.(k) > 0 then add total wire (Z.mul times (Z.of_int busy.(k))))
        i.wires)
    runs;
  let wires = Cached_plan.largest_first total in
  Printf.printf "%d program wires, %s busy ticks in all; the busiest (ticks):\n" (List.length wires)
    (Z.to_string (Cached_plan.sum wires));
  Cached_plan.print_first 12 (fun (wire, n) -> Printf.printf "  wire %d: %s\n" wire (Z.to_string n)) wires

let print path =
  let units, planned = Cached_plan.read path in
  let runs = runs_of_units planned.p_plan in
  print_forms units runs;
  print_longest units;
  print_wires units runs
