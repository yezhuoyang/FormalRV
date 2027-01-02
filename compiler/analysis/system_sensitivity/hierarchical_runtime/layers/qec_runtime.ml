(* The runtime of a .qec stage: merges and extractions take their rounds, readouts their rounds, decodes the
   reaction, magic-state production its latency; requests, preparations, frames and parities take no time. *)

(* The kind and rounds of a QEC gate name `kind:CODE[/PHASE]:ROUNDS`. *)
let kind_and_rounds gate =
  match String.split_on_char ':' gate with
  | [ kind; _; rounds ] -> (kind, int_of_string rounds)
  | [ kind; rounds ] -> (kind, Option.value ~default:0 (int_of_string_opt rounds))
  | _ -> (gate, 0)

let services = [ "syndrome_round"; "readout_round"; "decode_reaction"; "magic_state_production" ]

let duration (prices : Layer_prices.t) =
  let round = Layer_prices.ticks prices in
  let syndrome = round "syndrome_round" and readout = round "readout_round" in
  let decode = round "decode_reaction" and magic = round "magic_state_production" in
  fun gate ->
    match kind_and_rounds gate with
    | ("merge" | "extract"), rounds -> rounds * syndrome
    | "readout", rounds -> rounds * readout
    | "decode", _ -> decode
    | "magic", _ -> magic
    | _ -> 0

(* Events are counted by kind; a CCZ or AutoCCZ request is its own class, so the requests can be compared with
   the source Toffoli census. *)
let classes =
  [|
    "ideal_events";
    "syndrome_or_merge_rounds_events";
    "readout_events";
    "decode_events";
    "magic_requests_other";
    "magic_requests_ccz";
  |]

let classify ~template:_ gate =
  match fst (kind_and_rounds gate) with
  | "merge" | "extract" -> 1
  | "readout" -> 2
  | "decode" -> 3
  | "magic" -> if gate = "magic:CCZ" || gate = "magic:AutoCCZ" then 5 else 4
  | _ -> 0

let run ?cache ?wide_parity ?wide_inputs ?(decompose = []) ?loop_runs ?shared_calls ~lp ~services:declared
    ~timed ~point ~arrays ~unknown_tables (file : Formalrv_compile.Qec_ast.qec_file) =
  let prices = Layer_prices.make declared services in
  let globals = Unit_table.globals ~point ~unknown_tables file.params in
  let events (names : Qec_units.names) segment gadget slots =
    Qec_events.qec_extract ?wide_parity ?wide_inputs ~event_limit:8_000_000 ~intern_data:true
      ~data_names:names.data ~outside:names.outside ~record_names:names.records ~cell_needs:names.needs
      ?segment
      ?call_values:(if Option.is_none segment then Some slots else None)
      ~globals ~unknown_tables ~arrays ~classify file ~gadget ~arguments:[]
  in
  let units = Qec_units.create lp ~duration:(duration prices) ~events file in
  let plan ~decompose ~split:_ ~fixed_cells ~no_relocate =
    Qec_plan.plan ~decompose ?loop_runs ?shared_calls ~fixed_cells ~no_relocate ~point ~arrays ~unknown_tables
      ~timed file ~register:(Qec_units.charge units)
  in
  let planned =
    Stage_plan.cached ?cache lp (fun () ->
        Stage_plan.make units.table ~decompose ~max_split:0 plan
          ~restart:(fun () -> Block_wires.restart units.blocks)
          ~data:(fun () -> [ ("data_blocks", `Int (Block_wires.count units.blocks)) ]))
  in
  Stage_walk.run lp planned ~record:Qec_units.record_text ~statements:(Qec_units.statements units)
    ~name:(Array.get classes)
