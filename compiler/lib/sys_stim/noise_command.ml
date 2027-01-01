(* The subcommands of `sys_stim`, installed as `formalrv noise`. *)

type subcommand = {
  name : string;
  help : string;
  switches : string list;
  options : string list;
  run : Command_line.t -> unit;
}

let logical (given : Command_line.t) =
  let file = Qppm_parse.parse_file (Artifact_io.read_file (Command_line.source given ~suffix:".qppm")) in
  let report = Fault_locations.json file (Command_line.bindings given "--bind") in
  match Command_line.value given "--summary" with
  | Some path -> Noise_experiment.write path report
  | None -> print_string report

let distance (given : Command_line.t) =
  let model = Dem_distance.parse (Artifact_io.read_file (Command_line.source given ~suffix:".dem")) in
  print_endline
    (Json_text.Spaced.record
       [
         ("detectors", string_of_int model.detectors);
         ("observables", string_of_int model.observables);
         ("components", string_of_int (List.length model.components));
         ("hyperedges", string_of_int model.hyperedges);
         ("graphlike_distance", Json_text.option string_of_int (Dem_distance.distance model));
       ])

let circuit_help =
  "\n\
  \  --bind NAME=K         the value of a parameter; may be given again\n\
  \  --drop ORIGIN         without the noise of one origin; may be given again\n\
  \  --codes-from FILE     more codes, from a .qec file\n\
  \  --summary FILE        the summary as JSON; without it, on the error output\n\
  \  --allow-incomplete-detectors   write the circuit also when detectors are missing\n"

let subcommands =
  [
    {
      name = "logical";
      help =
        "logical FILE.qppm [--bind NAME=K]... [--summary OUT.json]\n\n\
         Where a .qppm can fail, and what each Pauli fault there does to the later outcomes and the final \
         state.\n";
      switches = [];
      options = [ "--bind"; "--summary" ];
      run = logical;
    };
    {
      name = "memory";
      help =
        "memory LISTING.sysprog --gadget NAME --code NAME --distance D --rounds R --basis Z|X --noise \
         PROFILE [-o OUT.stim]\n\n\
         A noisy Stim circuit of a memory experiment: a block goes through R rounds of a gadget.\n\n\
        \  --period NS           the time from one round to the next (default: the span of the gadget)"
        ^ circuit_help;
      switches = Noise_experiment.switches;
      options = Noise_experiment.memory_options;
      run = Noise_experiment.(run "memory" memory);
    };
    {
      name = "program";
      help =
        "program LISTING.sysprog --block BASE:CODE:DISTANCE:Z|X... --noise PROFILE [-o OUT.stim]\n\n\
         A noisy Stim circuit of the program, between a preparation and a readout of the blocks.\n\n\
        \  --call GADGET(K,...)  one call of a gadget in place of the program\n\
        \  --logical K,K...      an observable: the product of the logicals of these blocks\n\
        \  --outcome REG[I],...  an observable: the parity of these records\n\
        \  --maintain            idle blocks are maintained; --no-maintenance: they are not\n\
        \  --maintain-with FILE  take missing round gadgets from another listing" ^ circuit_help;
      switches = Noise_experiment.program_switches;
      options = Noise_experiment.program_options;
      run = Noise_experiment.(run "program" program);
    };
    {
      name = "census";
      help =
        "census LISTING.sysprog [--units NAME,NAME...]\n\n\
         For each round gadget, the intervals at which the listing calls it again on the same block.\n";
      switches = [];
      options = Interval_report.options;
      run = Interval_report.run;
    };
    {
      name = "distance";
      help =
        "distance MODEL.dem\n\n\
         The graph-like distance of an error model of `stim analyze_errors --decompose_errors`.\n";
      switches = [];
      options = [];
      run = distance;
    };
    {
      name = "fit";
      help =
        "fit STATS.csv [OPTION]...\n\n\
         Logical error rates and bounds from the samples that sinter collected.\n\n\
        \  --confidence C        of the upper bounds (default 0.999)\n\
        \  --target-distance D   the rates at this distance\n\
        \  --circuit-distance D  the bound whose exponent is pinned to this distance\n\
        \  --volume V            block-rounds of a run: the term V * eps of the location bound\n\
        \  --term NAME:VOLUME:KEY=VALUE,...   one volume at the rate of its contexts; may be given again\n\
        \  --premise A,LAMBDA    compare with the law A / LAMBDA^((d+1)/2)\n";
      switches = [];
      options = Fit_report.options;
      run = Fit_report.run;
    };
  ]

let help () =
  let first_line text = List.hd (String.split_on_char '\n' text) in
  "usage: sys_stim SUBCOMMAND INPUT [OPTION]...\n\n"
  ^ String.concat "" (List.map (fun s -> "  " ^ first_line s.help ^ "\n") subcommands)
  ^ "\n`sys_stim SUBCOMMAND --help` explains one of them.\n"

let run (words : string list) =
  match words with
  | [] -> failwith "the subcommand is missing; `--help` lists them"
  | name :: words -> (
      match List.find_opt (fun s -> s.name = name) subcommands with
      | Some s when Command_line.asks_for_help words -> print_string ("usage: sys_stim " ^ s.help)
      | Some s -> s.run (Command_line.parse words ~switches:s.switches ~options:s.options)
      | None when Command_line.asks_for_help [ name ] -> print_string (help ())
      | None ->
          failwith
            (Printf.sprintf "there is no subcommand `%s`: %s" name
               (String.concat ", " (List.map (fun s -> s.name) subcommands))))

(* What a refusal says; the exceptions of the exporter carry a line or need a word of context. *)
let message (error : exn) : string =
  match error with
  | Sys_text_input.Parse_error (line, text) -> Printf.sprintf "line %d of the listing: %s" line text
  | Sys_expand.Unsupported text -> "unsupported: " ^ text
  | Record_tracker.Not_deterministic text -> "observable not deterministic: " ^ text
  | error -> Refusal.message error
