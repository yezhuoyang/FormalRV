(* The runtime of a .prog stage: each Toffoli takes the service of the timed macro around it, and every other
   gate takes no time. *)

open Formalrv_compile
open Layer_messages

(* The gadget a compiled name was made from. *)
let base_name name = List.hd (String.split_on_char '@' (Unit_keys.unit_of_label name))

(* The service number of a gate, by the innermost timed macro on the gadget stack; a Toffoli under none is
   counted in [uncovered]. *)
let classify (prices : Layer_prices.t) ~macros ~uncovered ~stack gate =
  if gate <> "CCX" then 0
  else
    match List.find_map (fun gadget -> List.assoc_opt (base_name gadget) macros) stack with
    | Some service -> prices.index service
    | None ->
        incr uncovered;
        0

let call_text (call : Prog_plan.unit_call) =
  let argument = function
    | Event_index.Value n -> string_of_int n
    | Withheld_argument -> "?"
    | Record_origin -> "o"
    | Placed _ -> "c"
    | Rebased _ -> "b"
  in
  Printf.sprintf "%s(%s)" call.gadget (String.concat "," (List.map argument call.arguments))

(* Extract the unit of [call] and register it. Every record of a program is a source cell; the record of a wide
   parity names none, and only an extraction with [wide] parities emits it. *)
let register units prices ~wide ~events (call : Prog_plan.unit_call) placement =
  let cells = Event_index.cell_table () in
  let (x : Prog_events.extraction) =
    Unit_table.extract units ~label:call.label ~limit:"source events: event limit exceeded" (fun () ->
        events ~cells call)
  in
  let all_records r = wide && r = Event_index.prog_all_records in
  extracted (call_text call) (Array.length x.events);
  Unit_table.register units ~label:call.label ~needs:cells.cell_needs
    ~durations:(Layer_prices.durations prices x.events)
    ~is_local:(fun _ -> false)
    ~record_id:(fun r -> if all_records r then Unit_forms.Program_all else Program r)
    ~cell_of:(fun r ->
      if all_records r then None
      else Some (0, Event_index.cell_form cells ~moved_base:Event_index.prog_moved_base r))
    placement x.events

(* [macros]: the timed macros with their services. [wide_parity]: `walk wide-parities` (Prog_events.extract). *)
let run ?cache ?wide_parity ?(decompose = []) ?(split = []) ~lp ~services ~macros ~point ~arrays
    ~unknown_tables (file : Prog.prog_file) =
  let prices = Layer_prices.make services (List.sort_uniq compare (List.map snd macros)) in
  let uncovered = ref 0 in
  let options =
    {
      Prog_events.unknown_tables;
      unitary_only = false;
      event_limit = 8_000_000;
      classify = classify prices ~macros ~uncovered;
    }
  in
  let units = Unit_table.create lp ~is_run:Unit_keys.is_run_label in
  let globals = Unit_table.globals ~point ~unknown_tables file.fparams in
  let with_runs = ref file in
  let events ~cells (call : Prog_plan.unit_call) =
    Prog_events.extract ~globals ~cells ~probe:call.probe ?wide_parity options ~arrays !with_runs
      ~gadget:call.gadget ~arguments:call.arguments
  in
  let charge (call : Prog_plan.unit_call) placement =
    Unit_table.charge units ~unit:call.gadget ~slots:call.arguments ~relocation:None
      ~moved:(fun instance _ -> Unit_forms.translate lp instance call.shift)
      placement
      (fun () -> register units prices ~wide:(wide_parity <> None) ~events call placement)
  in
  (* a run found too large has every loop level walked; a split the stage writes, its depth *)
  let depth (gadget, n) = (gadget, if List.mem_assoc gadget split then n else max_int) in
  let plan ~decompose ~split ~fixed_cells ~no_relocate =
    Prog_plan.plan ~decompose ~split:(List.map depth split) ~fixed_cells ~no_relocate
      ~on_segments:(fun runs -> with_runs := { file with fgadgets = file.fgadgets @ runs })
      ~point ~arrays ~unknown_tables ~timed:(List.map fst macros) file ~register:charge
  in
  let planned =
    Stage_plan.cached ?cache lp (fun () ->
        let planned = Stage_plan.make units ~decompose ~split ~max_split:1 plan in
        if !uncovered > 0 then
          fail (Printf.sprintf "%d Toffolis outside the timed macros have no service" !uncovered);
        planned)
  in
  Stage_walk.run lp planned ~name:(Layer_prices.name prices)
