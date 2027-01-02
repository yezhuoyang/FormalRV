(* The runtime of a .qppm stage: every event takes the service of its kind. *)

open Formalrv_compile
open Layer_messages
module Names = One_record.Names

(* The service of each kind of event; a prepared |AutoCCZ> is a |CCZ>. *)
let services_of_kinds =
  [
    ("M", "joint_pauli_product_measurement");
    ("M1", "single_qubit_measurement");
    ("settle", "measured_outcome_reaction");
    ("prep:CCZ", "ccz_state_preparation");
    ("prep:T", "t_state_preparation");
    ("prep:Y", "y_state_preparation");
    ("rot:T", "rotation_t_step");
  ]

let classify (prices : Layer_prices.t) = function
  | "frame" | "parity" -> 0
  | "prep:AutoCCZ" -> prices.index "ccz_state_preparation"
  | kind -> (
      match List.assoc_opt kind services_of_kinds with
      | Some service -> prices.index service
      | None -> fail ("unpriced PPM event kind " ^ kind))

(* Extract the unit of [call] and register it. *)
let register units prices ~events unit (call : Qppm_plan.unit_call) placement =
  let cells = Event_index.cell_table () in
  let (x : Prog_events.extraction) =
    Unit_table.extract units ~label:call.label ~limit:"source events: PPM event limit exceeded" (fun () ->
        events ~cells call)
  in
  extracted call.gadget (Array.length x.events);
  Unit_table.register units ~label:call.label ~needs:cells.cell_needs
    ~durations:(Layer_prices.durations prices x.events)
    ~is_local:Event_services.ppm_ancilla
    ~record_id:(Qppm_records.name ~owner:(Unit_keys.owner unit call.label) x.events)
    ~cell_of:(Qppm_records.cell cells) placement x.events

(* `walk one-record <root>` is checked before planning (One_record.check). *)
let check_one_record ~point ~arrays ~unknown_tables file gadgets root =
  let calls, compared = One_record.check ~point ~arrays ~unknown_tables file root in
  Printf.eprintf "one-record %s: %d gadgets, %d calls from outside, %d outside record indices apart\n%!" root
    (Names.cardinal gadgets) calls compared;
  let gadgets = List.map (fun name -> `String name) (Names.elements gadgets) in
  ( "one_record",
    `Assoc
      [
        ("root", `String root);
        ("gadgets", `List gadgets);
        ("calls", `Int calls);
        ("outside_record_indices", `Int compared);
      ] )

(* The magic states and rotations of the walk are those of the independent census. *)
let check_census ?free_table_indices ~point ~arrays ~unknown_tables file counts =
  let census = Ppm_census.census ?free_table_indices ~point ~arrays ~unknown_tables file in
  let get name counts = Option.value ~default:Z.zero (List.assoc_opt name counts) in
  List.iter
    (fun kind ->
      let expected = get kind census and scheduled = get (List.assoc kind services_of_kinds) counts in
      if not (Z.equal expected scheduled) then
        fail
          (Printf.sprintf "%s: census %s, scheduled %s" kind (Z.to_string expected) (Z.to_string scheduled)))
    [ "prep:T"; "rot:T" ];
  if
    not
      (Z.equal
         (Z.add (get "prep:CCZ" census) (get "prep:AutoCCZ" census))
         (get "ccz_state_preparation" counts))
  then fail "CCZ preparations differ from the census";
  [ ("census", `Assoc (List.map (fun (kind, n) -> (kind, `String (Z.to_string n))) census)) ]

(* [wide_parity]: `walk wide-parities` (Ppm_events.ppm_extract). [one_record]: `walk one-record <root>`
   (One_record.gadgets). Two variations serve the regressions and nothing else: [one_record_skip] leaves one
   gadget of the subtree out of the merge (a broken merge, which must be caught), and [one_record_keep_cut]
   plans as without the option (the subtree's formals still place records) while the extraction merges, so the
   merged walk and the exact walk have the same cut. *)
let run ?cache ?wide_parity ?free_table_indices ?(decompose = []) ?split ?one_record ?one_record_skip
    ?(one_record_keep_cut = false) ~lp ~services ~timed ~point ~arrays ~unknown_tables
    (file : Qppm_ast.qppm_file) =
  let subtree = Option.fold ~none:Names.empty ~some:(One_record.gadgets file) one_record in
  let prices = Layer_prices.make services (List.map snd services_of_kinds) in
  let merged = Option.fold ~none:subtree ~some:(fun name -> Names.remove name subtree) one_record_skip in
  let merges = Option.map (fun _ name -> Names.mem (Unit_keys.unit_of_label name) merged) one_record in
  let units = Unit_table.create lp ~is_run:Unit_keys.is_run in
  let globals = Unit_table.globals ~point ~unknown_tables file.params in
  let with_runs = ref file in
  let events ~cells (call : Qppm_plan.unit_call) =
    Ppm_events.ppm_extract ~globals ?wide_parity ?one_record:merges ~cells ~rotations:true
      ~event_limit:8_000_000 ~unknown_tables ~arrays ~classify:(classify prices) !with_runs
      ~gadget:call.gadget ~arguments:call.arguments
  in
  let charge unit (call : Qppm_plan.unit_call) placement =
    Unit_table.charge units ~unit ~slots:call.arguments
      ~relocation:call.relocation (* data qubit q is wire 2q *)
      ~moved:(fun instance by -> Unit_forms.translate lp instance (2 * (by + call.shift)))
      placement
      (fun () -> register units prices ~events unit call placement)
  in
  let plan ~decompose ~split ~fixed_cells ~no_relocate =
    Qppm_plan.plan ~decompose ~split ~fixed_cells ~no_relocate
      ~one_record:(if one_record_keep_cut then Names.empty else merged)
      ~on_segments:(fun runs -> with_runs := { file with gadgets = file.gadgets @ runs })
      ~point ~arrays ~unknown_tables ~timed file ~register:charge
  in
  let planned =
    Stage_plan.cached ?cache lp (fun () ->
        let checks =
          Option.to_list
            (Option.map (check_one_record ~point ~arrays ~unknown_tables file subtree) one_record)
        in
        Stage_plan.make units ~checks ~decompose ?split ~max_split:16 plan)
  in
  let statements label =
    match List.find_opt (fun (g : Qppm_ast.gadget) -> g.gname = label) !with_runs.gadgets with
    | Some g -> ( try Ppmc.render_body 0 g.gbody with _ -> [])
    | None -> []
  in
  Stage_walk.run lp planned ~record:Qppm_records.text ~statements ~name:(Layer_prices.name prices)
    ~also:(fun counts -> check_census ?free_table_indices ~point ~arrays ~unknown_tables !with_runs counts)
