(* `export_hierarchy --hrs count CERT.plan`: the unit applications a cached plan will walk, its loops multiplied
   out, and the repeated bodies with the most of them. *)

open Walk_costs

type loop = { applications : Z.t; trips : Z.t; first_unit : string option }

let most_applied = List.sort (fun a b -> Z.compare b.applications a.applications)

let print path =
  let units, planned = Cached_plan.read path in
  let label unit =
    match Hashtbl.find_opt units.s_instances unit with
    | Some (i : Unit_forms.instance) ->
        let form = Hashtbl.find units.s_forms i.form in
        Printf.sprintf "%s (%d program wires)" form.label (Array.length i.wires)
    | None -> "unknown instance"
  in
  let rec first_unit = function
    | Plan_charges ((_, unit) :: _) -> Some (label (Z.to_int unit))
    | Plan_seq (a, b) | Plan_envelope (a, b) | Plan_parallel (a, b) -> (
        match first_unit a with None -> first_unit b | found -> found)
    | Plan_repeat (_, body) | Plan_parallel_repeat (_, body) | Plan_shared (_, body) -> first_unit body
    | Plan_empty | Plan_charges [] -> None
  in
  let shared = Hashtbl.create 1024 and loops = ref [] in
  let rec count = function
    | Plan_empty -> Z.zero
    | Plan_charges charges -> Z.of_int (List.length (Cached_plan.units_of_leaf charges))
    | Plan_seq (a, b) | Plan_envelope (a, b) | Plan_parallel (a, b) -> Z.add (count a) (count b)
    | Plan_repeat (trips, body) | Plan_parallel_repeat (trips, body) ->
        let applications = Z.mul trips (count body) in
        loops := { applications; trips; first_unit = first_unit body } :: !loops;
        if List.length !loops > 4096 then loops := List.filteri (fun i _ -> i < 64) (most_applied !loops);
        applications
    | Plan_shared (call, body) -> (
        match Hashtbl.find_opt shared call with
        | Some applications -> applications
        | None ->
            let applications = count body in
            Hashtbl.add shared call applications;
            applications)
  in
  Printf.printf "unit applications: %s\n" (Z.to_string (count planned.p_plan));
  (* a loop counts once per plan node; a node inside a shared call is counted for one visit *)
  Cached_plan.print_first 20
    (fun loop ->
      Printf.printf "  repeat %s x body = %s, first unit %s\n" (Z.to_string loop.trips)
        (Z.to_string loop.applications)
        (Option.value ~default:"none" loop.first_unit))
    (most_applied !loops)
