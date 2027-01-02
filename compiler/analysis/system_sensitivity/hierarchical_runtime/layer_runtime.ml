(* The longest path of a complete stage under its written services: plan the
   stage into units, extract each unit's events with the layer's extractor,
   price them by the services (durations only: finite limits belong to the
   System layer), and compose with Longest_path. One driver per layer. *)

open Formalrv_compile
open Runtime_units
open Source_cells

(* [local_ticks]: the summed lifetime of the wires private to their unit (the
   fresh PPM qubits; the logical ancilla blocks of a QEC program). *)
type result = {
  ticks : int;
  counts : (string * Z.t) list;
  local_ticks : Z.t;
  json : Yojson.Safe.t;
  plan : Walk_costs.execution_plan;
}

(* A planned stage: its plan and the summary fields of planning; the units are
   in the walker. [cache] (file, key) stores it after planning and reloads it
   when the key matches, so a restart or a later check does not plan again; the
   key is the caller's digest of the executable, program, inputs and services. *)
type planned = { p_plan : Walk_costs.execution_plan; p_extra : (string * Yojson.Safe.t) list }

let planned ?cache (lp : Unit_forms.t) (plan_stage : unit -> planned) =
  let load (path, key) =
    if not (Sys.file_exists path) then None
    else
      let ch = open_in_bin path in
      Fun.protect
        ~finally:(fun () -> close_in ch)
        (fun () ->
          let (k : string) = Marshal.from_channel ch in
          if k <> key then None
          else begin
            let (s : Longest_path.snapshot) = Marshal.from_channel ch in
            let (p : planned) = Marshal.from_channel ch in
            Longest_path.restore lp s;
            Printf.eprintf "plan loaded from %s\n%!" path;
            Some p
          end)
  in
  match Option.bind cache load with
  | Some p -> p
  | None ->
      let p = plan_stage () in
      (match cache with
      | Some (path, key) ->
          let ch = open_out_bin (path ^ ".tmp") in
          Marshal.to_channel ch key [];
          Marshal.to_channel ch (Longest_path.snapshot lp) [];
          Marshal.to_channel ch p [];
          close_out ch;
          (try Sys.remove path with _ -> ());
          Sys.rename (path ^ ".tmp") path
      | None -> ());
      p

(* Walk a planned stage. A plan refused because a gadget calls itself between
   two uses of a record of its frame (Frame_checks.check_frames) is refused in
   the layer's words: [record] names a record of a frame, and [statements]
   gives the statements of a run of statements, where the stage was planned
   here (a plan loaded from a file has the runs' labels only). *)
let walk_planned ?record ?statements lp (pl : planned) =
  try Longest_path.run lp pl.p_plan
  with Frame_checks.Frame_crossed c -> fail (Frame_checks.crossing_text ?record ?statements c)

let summary (lp : Unit_forms.t) extra =
  `Assoc
    ([
       ("unit_forms", `Int (Hashtbl.length lp.forms));
       ("unit_instances", `Int (Hashtbl.length lp.instances));
       ("unit_applications_computed", `Int lp.applied);
       ("memo_hits", `Int lp.memo_hits);
       ("certificates_checked", `Int lp.checked);
       ("certificates", `Int (Hashtbl.length lp.certificates));
       ("longest_unit_alone_ticks", `Int lp.d_max);
     ]
    @ extra)

(* .prog: Toffoli services by timed macro (innermost on the gadget stack). *)
(* The program's declared parameters: their input values, hidden when the input
   does not fit the machine integers. *)
let program_globals ~point ~unknown_tables params =
  List.filter_map
    (fun v ->
      match List.assoc_opt v point with
      | Some n -> Some (v, Event_index.Known (Event_index.const n))
      | None -> if List.mem v unknown_tables then Some (v, Event_index.Hidden) else None)
    params

(* [wide_parity]: `walk wide-parities` (Prog_events.extract). *)
let prog ?cache ?wide_parity ?(decompose = []) ?(split = []) ~(lp : Unit_forms.t)
    ~(services : Runtime_spec.services) ~(macros : (string * string) list) ~point ~arrays ~unknown_tables
    (file : Prog.prog_file) =
  let names = List.sort_uniq compare (List.map snd macros) in
  let contract, index = pure_contract services names in
  let extended = ref file in
  let uncovered = ref 0 in
  let classify ~stack gate =
    if gate <> "CCX" then 0
    else
      match List.find_map (fun g -> List.assoc_opt (base_name g) macros) stack with
      | Some s -> index s
      | None ->
          incr uncovered;
          0
  in
  let options = { Prog_events.unknown_tables; unitary_only = false; event_limit = 8_000_000; classify } in
  let registered = Hashtbl.create 1024 in
  let cells = new_cells () and fixed_units = ref [] in
  let globals = program_globals ~point ~unknown_tables file.fparams in
  let register (call : Prog_plan.unit_call) placement =
    let k = unit_key (call.gadget, call.arguments) in
    let iid =
      match Hashtbl.find_opt registered k with
      | Some i -> i
      | None ->
          let unit = unit_of call.label in
          let fixed = List.mem unit !fixed_units in
          let table = Event_index.cell_table () in
          let x =
            movable ~unit ~fixed @@ fun () ->
            try
              Prog_events.extract ~globals ~cells:table ~probe:call.probe ?wide_parity options ~arrays
                !extended ~gadget:call.gadget ~arguments:call.arguments
            with Invalid_argument m when m = "source events: event limit exceeded" ->
              raise (Unit_keys.Unit_too_large call.label)
          in
          (* every record of a program is a source cell; a wide parity's names none,
         and only an extraction with [wide_parity] emits it *)
          let wide r = wide_parity <> None && r = Event_index.prog_all_records in
          let cell_of r =
            if wide r then None
            else
              Some
                ( 0,
                  match Hashtbl.find_opt table.cell_forms (r - Event_index.prog_moved_base) with
                  | Some form when r >= Event_index.prog_moved_base -> form
                  | _ -> ([], r) )
          in
          traced
            (call.gadget ^ "("
            ^ String.concat ","
                (List.map
                   (function
                     | Event_index.Value n -> string_of_int n
                     | Withheld_argument -> "?"
                     | Record_origin -> "o"
                     | Placed _ -> "c"
                     | Rebased _ -> "b")
                   call.arguments)
            ^ ")")
            (Array.length x.events);
          let iid =
            register_placed cells lp ~label:call.label ~unit ~fixed ~needs:table.cell_needs
              ~durations:(durations contract x.events)
              ~is_local:(fun _ -> false)
              ~record_id:(fun r -> if wide r then Unit_forms.Program_all else Unit_forms.Program r)
              ~cell_of placement x.events
          in
          Hashtbl.add registered k iid;
          iid
    in
    id_charge (place cells lp ~base:iid (Unit_forms.translate lp iid call.shift) placement)
  in
  let timed = List.map fst macros in
  let pl =
    planned ?cache lp (fun () ->
        (* A run found too large has every loop level walked; a written split, its depth. *)
        let written = split in
        let seen = ref (decompose, split) in
        let (plan, decomposed), fixed, still, relocated =
          plan_cells cells (fun ~fixed ~still ->
              fixed_units := fixed;
              let (plan : Unit_plan.t), decomposed =
                with_decomposition ~seen ~decompose:(fst !seen) ~split:(snd !seen) ~max_split:1
                  (fun ~decompose ~split ->
                    let split =
                      List.map (fun (g, d) -> (g, if List.mem_assoc g written then d else max_int)) split
                    in
                    keep_gadget_units registered ~is_run:(fun g -> String.contains g '#');
                    reset_cells cells;
                    Prog_plan.plan ~decompose ~split ~fixed_cells:fixed ~no_relocate:still
                      ~on_segments:(fun segs -> extended := { file with fgadgets = file.fgadgets @ segs })
                      ~point ~arrays ~unknown_tables ~timed file ~register)
              in
              ((plan, decomposed), plan.interpreted.relocated, plan.interpreted.repeated))
        in
        if !uncovered > 0 then
          fail (Printf.sprintf "%d Toffolis outside the timed macros have no service" !uncovered);
        {
          p_plan = plan.plan;
          p_extra =
            [
              ("unit_gadgets", `List (List.map (fun s -> `String s) plan.unit_gadgets));
              ("decomposed", `List (List.map (fun s -> `String s) decomposed));
              ("unresolved_branches", `Int plan.interpreted.stats.unknown_branches);
            ]
            @ cells_summary cells ~fixed ~still ~relocated;
        })
  in
  let ticks, counts = walk_planned lp pl in
  let counts, local_ticks = Unit_forms.split_local counts in
  let counts = List.map (fun (k, v) -> (contract.services.(k).name, v)) counts in
  { ticks; counts; local_ticks; plan = pl.p_plan; json = summary lp pl.p_extra }

(* .qppm: every event priced by its kind. *)
let qppm_services =
  [
    "joint_pauli_product_measurement";
    "single_qubit_measurement";
    "measured_outcome_reaction";
    "ccz_state_preparation";
    "t_state_preparation";
    "y_state_preparation";
    "rotation_t_step";
  ]

let qppm_service = function
  | "M" -> Some "joint_pauli_product_measurement"
  | "M1" -> Some "single_qubit_measurement"
  | "settle" -> Some "measured_outcome_reaction"
  | "prep:CCZ" | "prep:AutoCCZ" -> Some "ccz_state_preparation"
  | "prep:T" -> Some "t_state_preparation"
  | "prep:Y" -> Some "y_state_preparation"
  | "rot:T" -> Some "rotation_t_step"
  | "frame" | "parity" -> None
  | g -> fail ("unpriced PPM event kind " ^ g)

(* PPM records (Ppm_events.ppm_extract): a source record is the program's;
   an outcome of the call frame a run of statements belongs to (frame 1 of the
   run) is a record of its gadget's frame, fresh at each call, and the run's
   outcomes are named in runs of consecutive indices, each run as one record
   (naming several records alike only adds dependencies; a table write's row
   then names two runs, not two records per cell); an outcome of a unit
   gadget's frames lives inside the unit; the frame record of a data wire is
   that wire's (moved with it), an ancilla's is local. *)
let ppm_record_id ~owner (events : Prog_events.event array) =
  let index r = (r lsr 3) land ((1 lsl 33) - 1) and reg r = if r land 7 = 3 then 1 else 0 in
  let own r = (r land 7 = 2 || r land 7 = 3) && Event_services.record_frame r = Some 1 in
  let runs = Hashtbl.create 64 in
  if owner <> None then begin
    let seen = [| Hashtbl.create 64; Hashtbl.create 64 |] in
    let see r = if own r then Hashtbl.replace seen.(reg r) (index r) () in
    Array.iter
      (fun (e : Prog_events.event) ->
        Array.iter see e.reads;
        Array.iter see e.writes)
      events;
    Array.iteri
      (fun g t ->
        let rec go = function
          | [] -> ()
          | lo :: rest ->
              let rec extend hi = function
                | k :: rest when k = hi -> extend (hi + 1) rest
                | rest -> (hi, rest)
              in
              let hi, rest = extend (lo + 1) rest in
              for k = lo to hi - 1 do
                Hashtbl.replace runs (g, k) (lo, hi)
              done;
              go rest
        in
        go (List.sort Int.compare (Hashtbl.fold (fun k () acc -> k :: acc) t [])))
      seen
  end;
  fun r ->
    match r land 7 with
    | 0 | 1 -> Unit_forms.Program r
    | 2 | 3 -> (
        match owner with
        | Some o when own r ->
            let lo, hi = Hashtbl.find runs (reg r, index r) in
            Unit_forms.Run (o, reg r, lo, hi)
        | _ -> Unit_forms.Local)
    | 4 ->
        let w = r lsr 3 in
        if w land 1 = 0 then Unit_forms.Wire_frame w else Unit_forms.Local
    | 5 -> Unit_forms.Program_all
    | _ -> fail "an unknown PPM record kind"

(* [wide_parity]: `walk wide-parities` (Ppm_events.ppm_extract). [one_record]:
   `walk one-record <root>` (One_record.gadgets), checked before
   planning (One_record.check). Two variations serve the
   regressions and nothing else: [one_record_skip] leaves one gadget of the
   subtree out of the merge (a broken merge, which must be caught), and
   [one_record_keep_cut] plans as without the option (the subtree's formals
   still place records) while the extraction merges, so the merged walk and
   the exact walk have the same cut. *)
let qppm ?cache ?wide_parity ?free_table_indices ?(decompose = []) ?(split = []) ?one_record ?one_record_skip
    ?(one_record_keep_cut = false) ~(lp : Unit_forms.t) ~(services : Runtime_spec.services) ~timed ~point
    ~arrays ~unknown_tables (file : Qppm_ast.qppm_file) =
  let merged =
    match one_record with Some root -> One_record.gadgets file root | None -> One_record.Names.empty
  in
  (* a run's label is its owner's name and '#' *)
  let owner_of g = match String.index_opt g '#' with Some i -> String.sub g 0 i | None -> g in
  let used = match one_record_skip with Some g -> One_record.Names.remove g merged | None -> merged in
  let one_record_of =
    if one_record = None then None else Some (fun g -> One_record.Names.mem (owner_of g) used)
  in
  let contract, index = pure_contract services qppm_services in
  let classify g = match qppm_service g with Some n -> index n | None -> 0 in
  let extended = ref file in
  let registered = Hashtbl.create 1024 in
  (* Runs extracted once per relocation key (marshalled, so the hash reads all
     of it): the instance and its lowest data qubit. *)
  let relocated = Hashtbl.create 1024 in
  let cells = new_cells () and fixed_units = ref [] in
  let relocation_key (call : Qppm_plan.unit_call) k = (call.gadget, Marshal.to_string k []) in
  let globals = program_globals ~point ~unknown_tables file.params in
  let register key (call : Qppm_plan.unit_call) placement =
    let base, on =
      match call.relocation with
      | Some (k, low) when Hashtbl.mem relocated (relocation_key call k) ->
          let iid, low0 = Hashtbl.find relocated (relocation_key call k) in
          (iid, Unit_forms.translate lp iid (2 * (low - low0 + call.shift)))
      | _ ->
          let owner =
            match key with
            | Unit_keys.Unit_segment _ -> Some (String.sub call.label 0 (String.rindex call.label '#'))
            | Unit_keys.Unit_gadget _ -> None
          in
          let k = unit_key (call.gadget, call.arguments) in
          let iid =
            match Hashtbl.find_opt registered k with
            | Some i -> i
            | None ->
                let unit = unit_of call.label in
                let fixed = List.mem unit !fixed_units in
                let table = Event_index.cell_table () in
                let x =
                  movable ~unit ~fixed @@ fun () ->
                  try
                    Ppm_events.ppm_extract ~globals ?wide_parity ?one_record:one_record_of ~cells:table
                      ~rotations:true ~event_limit:8_000_000 ~unknown_tables ~arrays ~classify !extended
                      ~gadget:call.gadget ~arguments:call.arguments
                  with Invalid_argument m when m = "source events: PPM event limit exceeded" ->
                    raise (Unit_keys.Unit_too_large call.label)
                in
                traced call.gadget (Array.length x.events);
                (* a source record, raw or settled (Event_services.source_record): its cell *)
                let cell_of r =
                  if r land 7 > 1 then None
                  else begin
                    let payload = r lsr 3 in
                    let index = payload lsr 1 and kind = (r land 1) + (2 * (payload land 1)) in
                    Some
                      ( kind,
                        match Hashtbl.find_opt table.cell_forms (index - Event_index.ppm_moved_base) with
                        | Some form when index >= Event_index.ppm_moved_base -> form
                        | _ -> ([], index) )
                  end
                in
                let iid =
                  register_placed cells lp ~label:call.label ~unit ~fixed ~needs:table.cell_needs
                    ~durations:(durations contract x.events) ~is_local:Event_services.ppm_ancilla
                    ~record_id:(ppm_record_id ~owner x.events) ~cell_of placement x.events
                in
                Hashtbl.add registered k iid;
                iid
          in
          Option.iter
            (fun (k, low) -> Hashtbl.replace relocated (relocation_key call k) (iid, low))
            call.relocation;
          (* Data qubit q is wire 2q: a shift of s qubits moves wires by 2s. *)
          (iid, Unit_forms.translate lp iid (2 * call.shift))
    in
    id_charge (place cells lp ~base on placement)
  in
  let pl =
    planned ?cache lp (fun () ->
        let checked =
          Option.map
            (fun root ->
              let calls, compared = One_record.check ~point ~arrays ~unknown_tables file root in
              Printf.eprintf
                "one-record %s: %d gadgets, %d calls from outside, %d outside record indices apart\n%!" root
                (One_record.Names.cardinal merged) calls compared;
              ( "one_record",
                `Assoc
                  [
                    ("root", `String root);
                    ("gadgets", `List (List.map (fun g -> `String g) (One_record.Names.elements merged)));
                    ("calls", `Int calls);
                    ("outside_record_indices", `Int compared);
                  ] ))
            one_record
        in
        let seen = ref (decompose, split) in
        let (plan, decomposed), fixed, still, moved =
          plan_cells cells (fun ~fixed ~still ->
              fixed_units := fixed;
              let (plan : Unit_plan.t), decomposed =
                with_decomposition ~seen ~decompose:(fst !seen) ~split:(snd !seen) ~max_split:16
                  (fun ~decompose ~split ->
                    keep_gadget_units registered ~is_run:(fun g -> String.contains g '#');
                    Hashtbl.reset relocated;
                    reset_cells cells;
                    Qppm_plan.plan ~decompose ~split ~fixed_cells:fixed ~no_relocate:still
                      ~one_record:(if one_record_keep_cut then One_record.Names.empty else used)
                      ~on_segments:(fun segs -> extended := { file with gadgets = file.gadgets @ segs })
                      ~point ~arrays ~unknown_tables ~timed file ~register)
              in
              ((plan, decomposed), plan.interpreted.relocated, plan.interpreted.repeated))
        in
        {
          p_plan = plan.plan;
          p_extra =
            [
              ("unit_gadgets", `List (List.map (fun s -> `String s) plan.unit_gadgets));
              ("decomposed", `List (List.map (fun s -> `String s) decomposed));
              ("unresolved_branches", `Int plan.interpreted.stats.unknown_branches);
            ]
            @ Option.to_list checked
            @ cells_summary cells ~fixed ~still ~relocated:moved;
        })
  in
  (* an outcome of a run's frame: register 0 as measured, register 1 as settled *)
  let record : Unit_forms.record_key -> string option = function
    | K_run (_, reg, lo, hi) ->
        Some
          (Printf.sprintf "%s %s"
             (if hi = lo + 1 then Printf.sprintf "m[%d]" lo else Printf.sprintf "m[%d] to m[%d]" lo (hi - 1))
             (if reg = 1 then "as settled" else "as measured"))
    | _ -> None
  in
  let statements label =
    match List.find_opt (fun (g : Qppm_ast.gadget) -> g.gname = label) !extended.gadgets with
    | Some g -> ( try Ppmc.render_body 0 g.gbody with _ -> [])
    | None -> []
  in
  let ticks, counts = walk_planned ~record ~statements lp pl in
  let counts, local_ticks = Unit_forms.split_local counts in
  let counts = List.map (fun (k, v) -> (contract.services.(k).name, v)) counts in
  let census = Ppm_census.census ?free_table_indices ~point ~arrays ~unknown_tables !extended in
  let get k l = Option.value ~default:Z.zero (List.assoc_opt k l) in
  List.iter
    (fun (kind, service) ->
      if not (Z.equal (get kind census) (get service counts)) then
        fail
          (Printf.sprintf "%s: census %s, scheduled %s" kind
             (Z.to_string (get kind census))
             (Z.to_string (get service counts))))
    [ ("prep:T", "t_state_preparation"); ("rot:T", "rotation_t_step") ];
  if
    not
      (Z.equal
         (Z.add (get "prep:CCZ" census) (get "prep:AutoCCZ" census))
         (get "ccz_state_preparation" counts))
  then fail "CCZ preparations differ from the census";
  {
    ticks;
    counts;
    local_ticks;
    plan = pl.p_plan;
    json =
      summary lp
        (pl.p_extra @ [ ("census", `Assoc (List.map (fun (k, v) -> (k, `String (Z.to_string v))) census)) ]);
  }

(* .qec: merges and extractions take their rounds, readouts their rounds,
   decodes the reaction, magic-state production its latency; requests,
   preparations, frames and parities take no time. Data blocks are program
   wires, and their Pauli frame records move with them; a source cell is the
   program's; the bands of a run of statements are its gadget's frame's
   (Qec_events.qec_extract ~record_names); every other record and every
   logical ancilla lives inside its unit. A logical ancilla used in one unit
   and allocated in another is refused: nothing would order the two. *)
let qec_names = [ "syndrome_round"; "readout_round"; "decode_reaction"; "magic_state_production" ]

let qec ?cache ?wide_parity ?wide_inputs ?(decompose = []) ?(loop_runs = false) ?(shared_calls = false)
    ~(lp : Unit_forms.t) ~(services : Runtime_spec.services) ~timed ~point ~arrays ~unknown_tables
    (file : Qec_ast.qec_file) =
  let contract, index = pure_contract services qec_names in
  let tick name = contract.services.(index name).ticks in
  let duration gate =
    let kind, _, _, r = Qec_plan.gate_parts gate in
    match kind with
    | "merge" | "extract" -> r * tick "syndrome_round"
    | "readout" -> r * tick "readout_round"
    | "decode" -> tick "decode_reaction"
    | "magic" -> tick "magic_state_production"
    | _ -> 0
  in
  (* Events are counted by kind; a CCZ or AutoCCZ request is its own class, so
     the requests can be compared with the source Toffoli census. *)
  let classify ~template:_ gate =
    let kind, _, _, _ = Qec_plan.gate_parts gate in
    match kind with
    | "merge" | "extract" -> 1
    | "readout" -> 2
    | "decode" -> 3
    | "magic" -> if gate = "magic:CCZ" || gate = "magic:AutoCCZ" then 5 else 4
    | _ -> 0
  in
  (* The program's parameters at the point, for gadget bodies that name them; a
     parameter without a value (Beverland2022's 2,048-bit N) is hidden, as at
     the other layers, and its predicates take both alternatives. *)
  let globals = program_globals ~point ~unknown_tables file.params in
  let blocks = Hashtbl.create 4096 and block_of = Hashtbl.create 4096 in
  let global (fam, block) =
    match Hashtbl.find_opt blocks (fam, block) with
    | Some g -> g
    | None ->
        let g = Hashtbl.length blocks in
        Hashtbl.add blocks (fam, block) g;
        Hashtbl.add block_of g (fam, block);
        g
  in
  (* Runs extracted once per relocation key (marshalled, so the hash reads all
     of it): the instance and its lowest data block; and the instances moved. *)
  let relocated = Hashtbl.create 1024 and moved = Hashtbl.create 1024 in
  let relocation_key key k =
    ((match key with Unit_keys.Unit_segment i -> i | Unit_gadget _ -> -1), Marshal.to_string k [])
  in
  let move iid d =
    if d = 0 then iid
    else
      match Hashtbl.find_opt moved (iid, d) with
      | Some j -> j
      | None ->
          let j =
            Unit_forms.relabel lp iid (fun w ->
                let fam, block = Hashtbl.find block_of (w / 2) in
                2 * global (fam, block + d))
          in
          Hashtbl.add moved (iid, d) j;
          j
  in
  let cells = new_cells () and fixed_units = ref [] in
  let registered = Hashtbl.create 1024 in
  (* A unit gadget with calls inside (a lookup and its table writes) is walked
     through its loops and calls once it has been extracted for more than
     [repeats] distinct arguments at more than [composite_limit] events each:
     its large callees then depend on fewer arguments than it does (not on the
     window's address register), so they are extracted once and shared by every
     window instead of once per window. A large unit extracted for few
     arguments stays whole. *)
  let composite = Hashtbl.create 64 in
  let rec calls (p : Qec_ast.prog) =
    match p with
    | Qec_ast.Call _ -> true
    | Seq (a, b) -> calls a || calls b
    | ForRange (_, _, _, b) | Guard (_, b) -> calls b
    | Skip | Stmt _ -> false
  in
  List.iter
    (fun (g : Qec_ast.gadget) -> if calls g.gbody then Hashtbl.replace composite g.gname ())
    file.gadgets;
  let composite_limit = 1_000_000 and repeats = 16 in
  let large = Hashtbl.create 16 in
  (* the statements of each run of statements, for a refusal that names it *)
  let run_bodies = Hashtbl.create 64 in
  let register key slots segment relocation placement =
    let base, on =
      match relocation with
      | Some (k, low) when Hashtbl.mem relocated (relocation_key key k) ->
          let iid, low0 = Hashtbl.find relocated (relocation_key key k) in
          (iid, move iid (low - low0))
      | _ ->
          let k = unit_key (key, slots) in
          let iid =
            match Hashtbl.find_opt registered k with
            | Some i -> i
            | None ->
                let names = Hashtbl.create 64
                and outside = Hashtbl.create 16
                and record_names = Hashtbl.create 64 in
                let cell_needs = ref [] in
                (* the unit a refusal of its cells names: the gadget, or the gadget that owns the run *)
                let unit =
                  match (key, segment) with
                  | Unit_keys.Unit_gadget n, _ -> n
                  | _, Some (name, _, _) -> unit_of name
                  | _ -> "program"
                in
                let fixed = List.mem unit !fixed_units in
                let label, x =
                  movable ~unit ~fixed @@ fun () ->
                  try
                    match (key, segment) with
                    | _, Some ((name, _, body) as seg) ->
                        Hashtbl.replace run_bodies name body;
                        ( name,
                          Qec_events.qec_extract ?wide_parity ?wide_inputs ~event_limit:8_000_000
                            ~intern_data:true ~data_names:names ~outside ~record_names ~cell_needs
                            ~segment:seg ~globals ~unknown_tables ~arrays ~classify file ~gadget:name
                            ~arguments:[] )
                    | Unit_keys.Unit_gadget n, None ->
                        let x =
                          Qec_events.qec_extract ?wide_parity ?wide_inputs ~event_limit:8_000_000
                            ~intern_data:true ~data_names:names ~outside ~record_names ~cell_needs
                            ~call_values:slots ~globals ~unknown_tables ~arrays ~classify file ~gadget:n
                            ~arguments:[]
                        in
                        if Hashtbl.mem composite n && Array.length x.events > composite_limit then begin
                          let c = 1 + Option.value ~default:0 (Hashtbl.find_opt large n) in
                          Hashtbl.replace large n c;
                          if c > repeats then raise (Unit_keys.Unit_too_large n)
                        end;
                        (n, x)
                    | Unit_keys.Unit_segment _, None -> fail "segment unit without its statements"
                  with
                  | Invalid_argument why
                  when why = "source events: QEC event limit exceeded"
                       && match key with Unit_keys.Unit_gadget _ -> true | _ -> false
                  ->
                    raise
                      (Unit_keys.Unit_too_large
                         (match key with Unit_keys.Unit_gadget n -> n | _ -> "segment"))
                in
                if Hashtbl.length outside > 0 then
                  fail
                    (Printf.sprintf "%s uses %d logical ancillas allocated in another unit" label
                       (Hashtbl.length outside));
                let data w =
                  match Hashtbl.find_opt names w with
                  | Some fb -> 2 * global fb
                  | None -> fail ("unnamed data wire in " ^ label)
                in
                let events =
                  Array.map
                    (fun (e : Prog_events.event) ->
                      { e with quantum = Array.map (fun w -> if w land 1 = 0 then data w else w) e.quantum })
                    x.events
                in
                (* The gadget whose frame a run of statements runs in. *)
                let owner =
                  match key with
                  | Unit_keys.Unit_segment _ -> Some (String.sub label 0 (String.rindex label '#'))
                  | Unit_keys.Unit_gadget _ -> None
                in
                let reg_index = function Qec_ast.CSyn -> 0 | Qec_ast.CRec -> 1 in
                let record_id r : Unit_forms.record_id =
                  match Hashtbl.find_opt record_names r with
                  | Some (Qec_events.Qec_frame w) -> if w land 1 = 0 then Wire_frame (data w) else Local
                  | Some (Qec_band_read (reg, lo, hi)) -> Band_read (Option.get owner, reg_index reg, lo, hi)
                  | Some (Qec_band_write (reg, lo, hi)) -> Band_write (Option.get owner, reg_index reg, lo, hi)
                  | Some Qec_all_sources -> Program_all
                  | Some (Qec_source _ | Qec_cell _) | None -> Local
                in
                (* a source cell: its register and whether it is origin-relative, its form *)
                let cell_of r =
                  match Hashtbl.find_opt record_names r with
                  | Some (Qec_events.Qec_source (c, o, b)) ->
                      Some (((if c then 1 else 0) + if o then 2 else 0), ([], b))
                  | Some (Qec_cell (c, coefficients, zero)) ->
                      Some ((if c then 1 else 0), (coefficients, zero))
                  | _ -> None
                in
                traced label (Array.length events);
                let durations = Array.map (fun (e : Prog_events.event) -> duration e.gate) events in
                let iid =
                  register_placed cells lp ~label ~unit ~fixed ~needs:!cell_needs ~durations
                    ~is_local:(fun w -> w land 1 = 1)
                    ~record_id ~cell_of placement events
                in
                (* A run with a relocation key is found again by that key, which its
         slots decide, and both tables are emptied together when a plan
         restarts: keyed by its slots as well it only takes memory (the
         textbook transform's 2.1 million rotation runs, a third of the
         planner's heap at Textbook's QEC row). *)
                if relocation = None then Hashtbl.add registered k iid;
                iid
          in
          Option.iter (fun (k, low) -> Hashtbl.replace relocated (relocation_key key k) (iid, low)) relocation;
          (iid, iid)
    in
    id_charge (place cells lp ~base on placement)
  in
  let seen = ref (decompose, []) in
  let pl =
    planned ?cache lp (fun () ->
        let (plan, decomposed), fixed, still, relocated =
          plan_cells cells (fun ~fixed ~still ->
              fixed_units := fixed;
              let (plan : Unit_plan.t), decomposed =
                with_decomposition ~seen ~decompose:(fst !seen) ~max_split:0 (fun ~decompose ~split:_ ->
                    keep_gadget_units registered ~is_run:(function
                      | Unit_keys.Unit_segment _ -> true
                      | _ -> false);
                    Hashtbl.reset relocated;
                    Hashtbl.reset moved;
                    reset_cells cells;
                    Qec_plan.plan ~decompose ~loop_runs ~shared_calls ~fixed_cells:fixed ~no_relocate:still
                      ~point ~arrays ~unknown_tables ~timed file ~register)
              in
              ((plan, decomposed), plan.interpreted.relocated, plan.interpreted.repeated))
        in
        {
          p_plan = plan.plan;
          p_extra =
            [
              ("unit_gadgets", `List (List.map (fun s -> `String s) plan.unit_gadgets));
              ("decomposed", `List (List.map (fun s -> `String s) decomposed));
              ("data_blocks", `Int (Hashtbl.length blocks));
              ("unresolved_branches", `Int plan.interpreted.stats.unknown_branches);
            ]
            @ cells_summary cells ~fixed ~still ~relocated;
        })
  in
  let record : Unit_forms.record_key -> string option = function
    | K_band_read (_, reg, lo, hi) | K_band_write (_, reg, lo, hi) ->
        Some (Printf.sprintf "%s[%d,%d)" (if reg = 0 then "syndrome" else "c") lo hi)
    | _ -> None
  in
  let statements label =
    match Hashtbl.find_opt run_bodies label with
    | Some body -> ( try Qec_print.prog_lines "" 0 body with _ -> [])
    | None -> []
  in
  let ticks, counts = walk_planned ~record ~statements lp pl in
  let counts, local_ticks = Unit_forms.split_local counts in
  let counts =
    List.map
      (fun (k, v) ->
        ( (match k with
          | 1 -> "syndrome_or_merge_rounds_events"
          | 2 -> "readout_events"
          | 3 -> "decode_events"
          | 4 -> "magic_requests_other"
          | 5 -> "magic_requests_ccz"
          | _ -> "ideal_events"),
          v ))
      counts
  in
  { ticks; counts; local_ticks; plan = pl.p_plan; json = summary lp pl.p_extra }
