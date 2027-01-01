(* `cat-labels` (Expand_checks.labelled_members, label_runs, the labelled branch of expand_merge; off by default) and
   `literal-families` (Surgery_windows_pass.literal_families).

   A word's fan-out from one control onto W wires of a code with several logicals a block: the toy canonical
   lifted-product code [[100, 26, 4]] on a layout of 20 wires a block.  `fuse-fanout` makes it one family merge
   whose members are wire (W - j) of the register, block (W - j)/20 and label (W - j)%20.  Checked:
   - the members of a family as literals, and their runs by label;
   - `literal-families` writes a gadget's family without rv_database only where every call passes it from 0;
   - the compiled merge: without the option a member is a helper call on the check qubit, one after another; with
     it the family goes through a cat, the round's period does not depend on W, and C2 simulates the emitted
     merge with members sharing a block;
   - a family of more cat qubits than the simulation takes is simulated at its first members and its whole
     emission is read gate by gate;
   - controls: a contact dropped from the emission and a run put on the wrong blocks are refused, by the
     simulation where the family is simulated whole and by the reading where it is not. *)
open Formalrv_compile

let fails = ref 0

let check what ok =
  if ok then Printf.printf "ok   %s\n%!" what
  else (
    incr fails;
    Printf.printf "FAIL %s\n%!" what)

let has = Prog.contains_sub

let cx_row w =
  let t = Printf.sprintf "%d-j" w in
  String.concat "\n"
    [
      "arrays  T\n\ngadget fan():";
      Printf.sprintf "  for 0 <= j < %d:\n    if (T[0] >> j) %% 2 = 1:" w;
      "      prepare |Y+> -> anc[3·j]";
      Printf.sprintf "      measure Z q[0] X q[%s] Z anc[3·j] -> m[6·j]" t;
      "      measure X anc[3·j] -> m[6·j+1]";
      "      when m[6·j]:";
      Printf.sprintf "        frame Z q[0] X q[%s]" t;
      "      when m[6·j+1]:";
      Printf.sprintf "        frame Z q[0] X q[%s]" t;
      "      prepare |Y+> -> anc[3·j+1]";
      "      measure Z q[0] Z anc[3·j+1] -> m[6·j+2]";
      "      measure X anc[3·j+1] -> m[6·j+3]";
      "      when m[6·j+2]:";
      "        frame Z q[0]";
      "      when m[6·j+3]:";
      "        frame Z q[0]";
      "      frame Z q[0]";
      "      prepare |Y+> -> anc[3·j+2]";
      Printf.sprintf "      measure X q[%s] Z anc[3·j+2] -> m[6·j+4]" t;
      "      measure X anc[3·j+2] -> m[6·j+5]";
      "      when m[6·j+4]:";
      Printf.sprintf "        frame X q[%s]" t;
      "      when m[6·j+5]:";
      Printf.sprintf "        frame X q[%s]" t;
      Printf.sprintf "      frame X q[%s]" t;
      "";
      Printf.sprintf "program[q: %d, c: 1]:\n  fan() @ id()\n" (w + 1);
    ]

let toy =
  let c =
    match Lp_canonical.canonical ~pivots:[ 2; 3 ] (Lp_canonical.find_named "toy") with
    | Ok c -> c
    | Error m -> failwith m
  in
  Lp_canonical.block ~name:"Toy" ~d:4 c

(* the fan-out lowered on the toy code, 20 wires a block; with [ground], through `literal-families` *)
let qec_of ?(ground = true) w =
  let source = Qppm_parse.parse_file (cx_row w) in
  let catalog =
    Qec_text_input.parse
      (String.concat "\n"
         (("codes:" :: Qec_print.code_lines toy)
         @ [ ""; "program[LogicData: 1, c: 0, ancilla: 0] (Toy[1] LogicData):"; "  skip"; "" ]))
  in
  let source = { source with Qppm_ast.codes_decl = source.Qppm_ast.codes_decl @ catalog.Qec_ast.codes } in
  let declared = Code.resolve ~declared:source.Qppm_ast.codes_decl "Toy" 4 in
  let cells =
    [
      Optional_passes.fuse_fanout.Optional_passes.cell; Optional_passes.literal_families.Optional_passes.cell;
    ]
  in
  List.iter (fun c -> c := true) cells;
  Lowering_context.wires_per_block := Some 20;
  Fun.protect ~finally:(fun () ->
      List.iter (fun c -> c := false) cells;
      Lowering_context.wires_per_block := None)
  @@ fun () ->
  let r = Qec_lowering.compile_with (Qec_lowering.R1 "test") declared source in
  let file, log =
    if ground then Surgery_windows_pass.literal_families r.Rules1.file else (r.Rules1.file, [])
  in
  (Qec_print.render file, log)

let machine =
  String.concat ""
    [
      "machine { qubits: 100000000 total, factories: 2 total, max_parallel_gates: 100000000 total, decoders: \
       100000 total, ";
      "classical_data_bandwidth: 100000000 bits/us, qubit_routing_bandwidth: 100000000 qubits/us, \
       ancilla_bandwidth: 100000000 qubits/us, ";
      "gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 475 ns, reset_ns: 250 ns, route_latency_ns: 100 ns, ";
      "decoder_latency_ns: 10000 ns, magic_state_latency_ns: 100000 ns, pauli_frame_update_ns: 40 ns }\n";
    ]

let spec_text =
  String.concat ""
    (List.map
       (fun u ->
         Printf.sprintf
           "spec %s:\n\
           \  resource { qubits_min: 1 total, qubits: 100000000 total, runtime_min: 1 ns, runtime: \
            100000000000000 ns%s }\n"
           u
           (if u = "program" then ""
            else
              ", gates: 100000000 total, factories: 2 total, decoders: 100000 total, \
               classical_data_bandwidth: 100000000 bits/us, qubit_routing_bandwidth: 100000000 qubits/us, \
               ancilla_bandwidth: 100000000 qubits/us"))
       [ "fan"; "program" ])

let recipe =
  [
    "pack-calls";
    "pipeline-loops";
    "cat-checks";
    "layered-rounds";
    "route-rounds";
    "colour-rounds";
    "pack-loops";
    "adaptive-pitch";
    "independent-trips";
    "fan-ladders";
    "seam-layer";
  ]

let compile text opts =
  let out =
    Sysc.compile ~maintain:false ~keep_ir:false ~opts:(recipe @ opts) ~machine:(Sysc_machine.of_text machine)
      ~spec_text (Qec_text_input.parse text)
  in
  (Sys_render.render out.Compile_output.file, String.concat "\n" out.Compile_output.report)

let refused text opts = match compile text opts with exception e -> Some (Printexc.to_string e) | _ -> None
let lines s = String.split_on_char '\n' s

(* the literal periods of the merges' round loops (the code's 4 rounds) *)
let periods listing =
  let key = " < 4 every " in
  List.filter_map
    (fun l ->
      if (not (has "rv_s" l)) || not (has key l) then None
      else
        let rec find i =
          if i + String.length key > String.length l then None
          else if String.sub l i (String.length key) = key then Some (i + String.length key)
          else find (i + 1)
        in
        Option.bind (find 0) (fun i ->
            let j = ref i in
            while !j < String.length l && l.[!j] >= '0' && l.[!j] <= '9' do
              incr j
            done;
            if !j + 3 <= String.length l && String.sub l !j 3 = " ns" then
              int_of_string_opt (String.sub l i (!j - i))
            else None))
    (lines listing)

(* the members and their runs *)
let () =
  let open Gexpr in
  let wire = Sub (Lit 45, Var "j") in
  let fan ?(hi = Lit 30) ?(patch = Div (wire, Lit 20)) ?(logical = Mod (wire, Lit 20)) () =
    {
      Qec_ast.fbinder = "j";
      flo = Lit 0;
      fhi = hi;
      fmask = Lit 1;
      finput = false;
      fsrc = None;
      frec = None;
      ffactor =
        { Qec_ast.lfam = "LogicData"; patch; logical; lkind = Qppm_ast.X; bound_depth = 0; lsel = None };
    }
  in
  (match Expand_checks.labelled_members (fan ()) with
  | Some ms ->
      check "wires 45 - j, j < 30: 30 members, the first on block 2 label 5, the last on block 0 label 16"
        (List.length ms = 30 && List.hd ms = (0, 2, 5) && List.nth ms 29 = (29, 0, 16));
      let runs = Expand_checks.label_runs ms in
      check "their runs: every member once, each run from its least block up"
        (List.fold_left (fun c (_, _, _, _, _, n) -> c + n) 0 runs = 30
        && List.for_all (fun (_, _, _, _, db, n) -> n = 1 || db > 0) runs);
      check "label 5 is on blocks 1 and 2: one run of two members, the index falling by 20"
        (List.mem (5, 20, -20, 1, 1, 2) runs)
  | None -> check "the members of a literal family are literals" false);
  check "a symbolic range has no literal members"
    (Expand_checks.labelled_members (fan ~hi:(Var "W") ()) = None);
  check "a block and label named twice has none"
    (Expand_checks.labelled_members (fan ~patch:(Lit 0) ~logical:(Mod (Var "j", Lit 20)) ()) = None);
  check "a member that names rv_database has none"
    (Expand_checks.labelled_members (fan ~patch:(Div (Add (Var "rv_database", wire), Lit 20)) ()) = None);
  check "three members of one label on blocks 2, 1, 0 are one run from block 0"
    (Expand_checks.label_runs [ (0, 2, 5); (20, 1, 5); (40, 0, 5) ] = [ (5, 40, -20, 0, 1, 3) ]);
  check "an uneven step cuts a run"
    (List.length (Expand_checks.label_runs [ (0, 0, 5); (20, 1, 5); (30, 3, 5) ]) = 2)

(* the compiled fan-out *)
let () =
  try
    let raw, _ = qec_of ~ground:false 30 in
    let w30, log = qec_of 30 and w50, _ = qec_of 50 in
    check "the fan-out in a gadget is one family merge that names rv_database"
      (has "PROD j from 0 to 30" raw && has "rv_database + " raw);
    check "literal-families writes it without rv_database, and says so"
      (has "X[LogicData[(30 - j)/20][(30 - j)%20]]" w30 && List.exists (has "1 family merges") log);
    (* a member loop of the merge's checks with a period: its members one after another (the frame loops after the
       merge, `rv_fan_g`, are not the merge's) *)
    let serial l =
      List.exists
        (fun x -> has "for 0 <= rv_fan" x && (not (has "rv_fan_g" x)) && not (has "every 0 ns" x))
        (lines l)
    in
    let off, _ = compile w30 [] in
    check "off: a member is a helper call on the check qubit, one after another"
      (has "call fanLadderX" off && serial off);
    let ungrounded, _ = compile raw [ "cat-labels" ] in
    check "on, the family naming rv_database: unchanged" (has "call fanLadderX" ungrounded);
    let on30, report = compile w30 [ "cat-labels" ] and on50, _ = compile w50 [ "cat-labels" ] in
    check "on: the family goes through a cat and no member is a helper call"
      (has "rv_cat" on30 && not (has "call fanLadderX" on30));
    check "on: C2 simulates the emitted merge, members sharing a block"
      (has "with members sharing a block" report && not (has "simulated at their first members" report));
    let off50, _ = compile w50 [] in
    let top l = List.fold_left max 0 (periods l) in
    check
      (Printf.sprintf "on: the fan-out's round is shorter (%d ns against %d ns off at W = 30)" (top on30)
         (top off))
      (top on30 > 0 && top on30 < top off);
    check
      (Printf.sprintf "on: 20 more members cost a round %d ns, against %d ns off"
         (top on50 - top on30)
         (top off50 - top off))
      (4 * (top on50 - top on30) < top off50 - top off);
    (* controls on a family simulated whole *)
    let plant n = Unix.putenv "SYSC_LABELLED_PLANT" (string_of_int n) in
    plant 1;
    check "control: a contact dropped from the emission is refused by the simulation"
      (refused w30 [ "cat-labels" ] <> None);
    plant 2;
    check "control: a run on the wrong blocks is refused by the simulation"
      (refused w30 [ "cat-labels" ] <> None);
    plant 0;
    (* a family too large to simulate whole: here, more than 8 cat qubits *)
    Unix.putenv "FORMALRV_LABELLED_SIM_CELLS" "8";
    Fun.protect ~finally:(fun () ->
        Unix.putenv "FORMALRV_LABELLED_SIM_CELLS" "";
        plant 0)
    @@ fun () ->
    let small, report = compile w30 [ "cat-labels" ] in
    check "a larger family: the same rounds" (periods small = periods on30);
    check "a larger family: simulated at its first members, its whole emission read"
      (has "1 families of more than 8 cat qubits simulated at their first members" report
      && has "contacts of their whole emissions read" report);
    plant 1;
    check "control: a contact dropped from the whole emission is refused by the reading"
      (match refused w30 [ "cat-labels" ] with
      | Some m -> has "contacts under its source cell" m
      | None -> false);
    plant 2;
    check "control: a run on the wrong blocks is refused by the reading"
      (match refused w30 [ "cat-labels" ] with
      | Some m -> has "contacts under its source cell" m
      | None -> false)
  with e -> check ("compile: " ^ Printexc.to_string e) false

let () = if !fails > 0 then exit 1
