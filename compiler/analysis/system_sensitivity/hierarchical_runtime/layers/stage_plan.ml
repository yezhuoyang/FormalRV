(* The plan of a stage, tried until every unit fits one event list and every source cell has its own name. *)

open Layer_messages

(* A planned stage: its plan and the summary fields of planning. The units are in the walk. *)
type t = { p_plan : Walk_costs.execution_plan; p_extra : (string * Yojson.Safe.t) list }

(* A unit found too large for one event list is planned as its loops and calls. A run found too large walks one
   more loop level of its owner ([split] holds the depth), up to [max_split]. *)
let rec with_decomposition ~settings ~max_split attempt =
  let decompose, split = !settings in
  let again settings' =
    settings := settings';
    with_decomposition ~settings ~max_split attempt
  in
  match attempt ~decompose ~split with
  | plan -> (plan, List.rev decompose)
  | exception Unit_keys.Unit_too_large label when Unit_keys.is_run_label label ->
      let owner = Unit_keys.unit_of_label label in
      let depth = 1 + Option.value ~default:0 (List.assoc_opt owner split) in
      if depth > max_split then fail ("a loop-free run is too large in " ^ owner);
      Printf.eprintf "run %s is larger than one unit; %d loop level(s) of %s are walked\n%!" label depth owner;
      again (decompose, (owner, depth) :: List.remove_assoc owner split)
  | exception Unit_keys.Unit_too_large gadget when not (List.mem gadget decompose) ->
      Printf.eprintf "unit %s is larger than one unit; its loops and calls become units\n%!" gadget;
      again (gadget :: decompose, split)

(* Plan the stage of [table] with the planner [attempt]. [restart] empties what the layer keeps besides the
   table, [data] and [checks] give the layer's own summary fields. *)
let make (table : _ Unit_table.t) ?(restart = ignore) ?(data = fun () -> []) ?(checks = []) ~decompose
    ?(split = []) ~max_split attempt =
  (* what one round of planning found too large stays decomposed in the next *)
  let settings = ref (decompose, split) in
  let (plan, decomposed), fixed, still, relocated =
    Source_cells.plan_cells table.cells (fun ~fixed ~still ->
        table.fixed <- fixed;
        let (plan : Unit_plan.t), decomposed =
          with_decomposition ~settings ~max_split (fun ~decompose ~split ->
              Unit_table.restart table;
              restart ();
              attempt ~decompose ~split ~fixed_cells:fixed ~no_relocate:still)
        in
        ((plan, decomposed), plan.interpreted.relocated, plan.interpreted.repeated))
  in
  let names l = `List (List.map (fun name -> `String name) l) in
  {
    p_plan = plan.plan;
    p_extra =
      [ ("unit_gadgets", names plan.unit_gadgets); ("decomposed", names decomposed) ]
      @ data ()
      @ [ ("unresolved_branches", `Int plan.interpreted.stats.unknown_branches) ]
      @ checks
      @ Source_cells.cells_summary table.cells ~fixed ~still ~relocated;
  }

(* [cache] (file, key) stores the plan with the walk's units after planning, and reloads both when the key
   matches, so a restart or a later check does not plan again. The key is the caller's digest of the executable,
   program, inputs and services. *)
let load lp (path, key) =
  if not (Sys.file_exists path) then None
  else
    In_channel.with_open_bin path @@ fun channel ->
    let (stored : string) = Marshal.from_channel channel in
    if stored <> key then None
    else begin
      let (units : Longest_path.snapshot) = Marshal.from_channel channel in
      let (plan : t) = Marshal.from_channel channel in
      Longest_path.restore lp units;
      Printf.eprintf "plan loaded from %s\n%!" path;
      Some plan
    end

let store lp (path, key) (plan : t) =
  let written = path ^ ".tmp" in
  Out_channel.with_open_bin written (fun channel ->
      Marshal.to_channel channel key [];
      Marshal.to_channel channel (Longest_path.snapshot lp) [];
      Marshal.to_channel channel plan []);
  (try Sys.remove path with _ -> ());
  Sys.rename written path

let cached ?cache lp plan_stage =
  match Option.bind cache (load lp) with
  | Some plan -> plan
  | None ->
      let plan = plan_stage () in
      Option.iter (fun cache -> store lp cache plan) cache;
      plan
