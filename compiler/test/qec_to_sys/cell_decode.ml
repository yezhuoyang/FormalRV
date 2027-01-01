(* `cell-decode` (staged option, with `parallel-decode`) and `Code.decode_cells`.

   `parallel-decode` cuts an extraction's decode by parent block: a block's syndrome comes from its
   own qubits.  The same holds inside a block whose extracted checks fall into runs that share no
   qubit: the inner patches of a concatenated or yoked block, taken without the outer checks that
   join them.  `Code.decode_cells` finds that run length from the declared checks, and with the
   option each cell has its own decode job, which reads the cell's bits of every round.

   The yoked fixture [[144,2,12]]: 16 patches of 8 checks (the inner phase) and 14 outer checks.
   A two-family layout, Cold (the fixture) on wires [0, 4) and Hot (surface d=3) on [4, 16); the
   program measures Z of a cold logical with Z of a hot one.  Checked:
   - the cells: 8 for the inner phase, none for the whole code (the outer checks join the
     patches), none for a surface patch; runs that are not consecutive, of unequal length, or
     joined, have none;
   - with `merge-phase` the merge extracts the inner phase: without the option its 12 rounds of
     128 + 8 checks are one job of 1,632 bits; with it the block's part is a loop of 16 jobs, each
     reading 12 bands of 8 bits, and the patch's part one job of 96 bits; the same bits in all;
   - the option changes nothing without `parallel-decode`, and nothing where the block has no
     cells (the merge without `merge-phase`, every check of the block);
   - with `stream-decodes` each of these jobs states the window of its own block's rounds: the
     rounds times the span of the round helper that wrote its bits, where the one job states the
     rounds times the shortest round helper's span (compiled with a d = 5 hot patch and without
     `colour-rounds`, so that the two rounds differ: the patch's 24 checks one after another, the
     block's 16 patches of 8 checks side by side);
   - with `pipeline-loops` the cells' jobs overlap, each for more trips' time than the loop has
     trips; the trip-order check (C6) compares a trip with the trips the loop reaches only, and
     proves the loop (the band of round r + 1 of cell v is the band of round r of cell v + 16,
     which is no cell);
   - the compile's own checks pass (the record discipline tiles the cells' bands by the rounds'
     writes; the decoded bits equal the `.qec`'s demand). *)
open Formalrv_compile
open Sys_ast
open Sys_render

let check label ok =
  if not ok then (
    Printf.printf "FAIL cell decode: %s\n" label;
    exit 1)

let machine_text =
  String.concat ""
    [
      "machine { qubits: 1000000 total, factories: 1 total, max_parallel_gates: 100000 total, ";
      "decoders: 64 total, classical_data_bandwidth: 100000 bits/us, qubit_routing_bandwidth: 10000 \
       qubits/us, ";
      "ancilla_bandwidth: 10000 qubits/us, gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: \
       250 ns, ";
      "route_latency_ns: 1000 ns, decoder_latency_ns: 10000 ns, magic_state_latency_ns: 135000 ns, ";
      "pauli_frame_update_ns: 25 ns }\n";
    ]

let spec_text =
  "spec program:\n\
  \  resource { qubits_min: 1 total, qubits: 1000000 total, runtime_min: 1 ns, runtime: 100000000000000 ns }\n"

let src = Printf.sprintf "code surface d=%d\nprogram[q: 16, c: 1]:\n  measure Z data[1] Z data[5] -> c[0]\n"

let layout_text =
  Printf.sprintf "Cold YokedSurface2D_d3_w4 d=12 wires=[0, 4)\nHot surface d=%d wires=[4, 16)\n"

let prepare ?(hot = 3) ~phase yoked =
  let src = { (Qppm_parse.parse_file (src hot)) with Qppm_ast.codes_decl = yoked } in
  let layout = Code_layout.parse ~declared:yoked (layout_text hot) in
  let surface = Code.resolve ~declared:yoked "surface" hot in
  let cell = Optional_passes.merge_phase.Optional_passes.cell in
  let was = !cell in
  cell := phase;
  Fun.protect ~finally:(fun () -> cell := was) @@ fun () ->
  let r = Qec_lowering.compile_with Qec_lowering.Chain ~layout surface src in
  check "the layout lowers without drops" (r.Rules1.refusals = [] && Qec_ast.drops_lost r.Rules1.drops = 0);
  Qec_print.render (Qec_families.carry_obligations r.Rules1.file).Qec_families.file

let compile opts text =
  let text =
    String.concat "\n"
      (List.filter
         (fun l -> not (String.starts_with ~prefix:"resource {" (String.trim l)))
         (String.split_on_char '\n' text))
  in
  Sysc.compile ~maintain:false ~keep_ir:false ~opts ~machine:(Sysc_machine.of_text machine_text) ~spec_text
    (Qec_text_input.parse text)

let lit label (e : Gexpr.idx) : int =
  match Gexpr.fold e with
  | Gexpr.Lit n -> n
  | e ->
      Printf.printf "FAIL cell decode: %s is not a number: %s\n" label (Gexpr.pp e);
      exit 1

(* the syndrome decodes of the program: (trips of the enclosing loops, widths of the bands read) *)
let decodes (f : sys_file) : (int * int list) list =
  let rec go trips : prog -> (int * int list) list = function
    | Skip | Call _ -> []
    | Seq (a, b) -> go trips a @ go trips b
    | ForRange (_, lo, hi, _, b) -> go (trips * (lit "a loop bound" hi - lit "a loop bound" lo)) b
    | Guard (_, b) | GuardNot (_, b) -> go trips b
    | Case (_, arms) -> List.concat_map (fun (_, b) -> go trips b) arms
    | Op o -> (
        match o.kind with
        | DecodeSyndrome _ | DecodeSyndromeInput _ | DecodeSyndromeStreamed _ ->
            let syn = List.filter (fun (r : rec_band) -> r.rreg = CSyn) o.reads in
            if syn = [] then []
            else [ (trips, List.map (fun (r : rec_band) -> lit "a band's width" r.rlen) syn) ]
        | _ -> [])
  in
  go 1 f.body

let bits ds = List.fold_left (fun a (trips, ws) -> a + (trips * List.fold_left ( + ) 0 ws)) 0 ds

(* the streamed syndrome decodes of the program: (trips of the enclosing loops, window in ns a
   round) *)
let windows (f : sys_file) : (int * int) list =
  let rec go trips : prog -> (int * int) list = function
    | Skip | Call _ -> []
    | Seq (a, b) -> go trips a @ go trips b
    | ForRange (_, lo, hi, _, b) -> go (trips * (lit "a loop bound" hi - lit "a loop bound" lo)) b
    | Guard (_, b) | GuardNot (_, b) -> go trips b
    | Case (_, arms) -> List.concat_map (fun (_, b) -> go trips b) arms
    | Op o -> (
        match o.kind with
        | DecodeSyndromeStreamed (r, _, w) when List.exists (fun (r : rec_band) -> r.rreg = CSyn) o.reads ->
            let r = lit "a decode's rounds" r and w = lit "a window" w in
            check "a window is whole rounds" (r > 0 && w mod r = 0);
            [ (trips, w / r) ]
        | _ -> [])
  in
  go 1 f.body

(* the span of the one round helper whose name ends with [suffix] *)
let round_span (f : sys_file) (suffix : string) : int =
  match
    List.filter
      (fun (g : gadget) -> Expand_env.is_round_helper g.gname && String.ends_with ~suffix g.gname)
      f.gadgets
  with
  | [ g ] -> lit "a round helper's span" g.gspan
  | gs ->
      Printf.printf "FAIL cell decode: %d round helpers named *%s\n" (List.length gs) suffix;
      exit 1

let z a b = Code.uniform Code.PZ [ a; b ]

let has (l : string) (s : string) : bool =
  let n = String.length s in
  let rec at i = i + n <= String.length l && (String.sub l i n = s || at (i + 1)) in
  at 0

(* the period of the one loop of cell jobs, and how long one of its jobs holds its decoder *)
let cell_loop (f : sys_file) (m : Sysc_machine.t) : int * int =
  let rec go : prog -> (int * int) list = function
    | Skip | Call _ | Op _ -> []
    | Seq (a, b) -> go a @ go b
    | ForRange
        (_, lo, hi, per, Op { kind = DecodeSyndrome _ | DecodeSyndromeInput _ | DecodeSyndromeStreamed _; _ })
      when lit "a loop bound" hi - lit "a loop bound" lo = 16 ->
        [ (lit "a loop's period" per, m.Sysc_machine.decoder_ns) ]
    | ForRange (_, _, _, _, b) | Guard (_, b) | GuardNot (_, b) -> go b
    | Case (_, arms) -> List.concat_map (fun (_, b) -> go b) arms
  in
  match go f.body with
  | [ x ] -> x
  | l ->
      Printf.printf "FAIL cell decode: %d loops of 16 decode jobs\n" (List.length l);
      exit 1

let () =
  let fixture =
    match Sys.argv with [| _; f |] | [| _; f; _ |] -> f | _ -> failwith "usage: cell_decode FIXTURE.qec"
  in
  let codes = (Qec_text_input.parse (Artifact_io.read_file fixture)).Qec_ast.codes in
  let yoked = List.find (fun (c : Code.block) -> c.Code.phases <> []) codes in
  let surface = Code.resolve ~declared:codes "surface" 3 in
  (* the cells *)
  check "the inner phase's cells are the patches' 8 checks"
    (Code.decode_cells (Code.phase_checks yoked (Some "inner")) = Some 8);
  check "with the outer checks the block has no cells" (Code.decode_cells yoked.Code.stabs = None);
  check "a surface patch has no cells" (Code.decode_cells surface.Code.stabs = None);
  check "two checks on disjoint qubits are two cells of one" (Code.decode_cells [ z 0 1; z 2 3 ] = Some 1);
  check "two runs of two" (Code.decode_cells [ z 0 1; z 1 2; z 3 4; z 4 5 ] = Some 2);
  check "a class that is not a run has no cells" (Code.decode_cells [ z 0 1; z 2 3; z 1 4; z 5 6 ] = None);
  check "runs of unequal length have no cells" (Code.decode_cells [ z 0 1; z 1 2; z 3 4 ] = None);
  check "runs joined by one check have no cells" (Code.decode_cells [ z 0 1; z 1 2; z 2 3; z 3 4 ] = None);
  check "one check has no cells" (Code.decode_cells [ z 0 1 ] = None);
  (* the decode of the merge *)
  let phased = prepare ~phase:true codes and whole = prepare ~phase:false codes in
  let base = [ "route-rounds"; "colour-rounds"; "parallel-decode" ] in
  let one = compile base phased and cells = compile (base @ [ "cell-decode" ]) phased in
  if Array.length Sys.argv > 2 then print_endline (render cells.Compile_output.file);
  check "without the option the merge's syndrome is one job of 1,632 bits"
    (decodes one.Compile_output.file = [ (1, [ 1632 ]) ]);
  check "with it: 16 jobs of 12 bands of 8 bits for the block, one job of 96 bits for the patch"
    (decodes cells.Compile_output.file = [ (16, List.init 12 (fun _ -> 8)); (1, [ 96 ]) ]);
  check "the same bits are decoded"
    (bits (decodes cells.Compile_output.file) = 1632 && bits (decodes one.Compile_output.file) = 1632);
  (* where it does not apply *)
  check "the option alone, without `parallel-decode`, changes nothing"
    (render (compile [ "route-rounds"; "colour-rounds"; "cell-decode" ] phased).Compile_output.file
    = render (compile [ "route-rounds"; "colour-rounds" ] phased).Compile_output.file);
  check "a merge that extracts every check of the block has no cells: nothing changes"
    (render (compile (base @ [ "cell-decode" ]) whole).Compile_output.file
    = render (compile base whole).Compile_output.file);
  (* the trips of the cells' loop, overlapping *)
  let piped = compile (base @ [ "pipeline-loops"; "cell-decode" ]) phased in
  let period, hold = cell_loop piped.Compile_output.file (Sysc_machine.of_text machine_text) in
  check
    (Printf.sprintf "a cell's job (%d ns) outlasts the loop's 16 trips (%d ns apart)" hold period)
    (period > 0 && hold > 16 * period);
  let trips = List.filter (fun l -> has l "C6 trips:") piped.Compile_output.report in
  check
    (Printf.sprintf "the trip-order check proves the cells' loop (%s)" (String.concat " | " trips))
    (trips <> [] && List.for_all (fun l -> has l ", 0 not proved, 0 overlapping loops unverified") trips);
  (* a streamed job's window *)
  let phased5 = prepare ~hot:5 ~phase:true codes in
  let serial = [ "parallel-decode"; "stream-decodes" ] in
  let own = compile (serial @ [ "cell-decode" ]) phased5 and shortest = compile serial phased5 in
  let block = round_span own.Compile_output.file "__inner"
  and patch = round_span own.Compile_output.file "__Surface" in
  check (Printf.sprintf "the block's round and the patch's differ (%d ns, %d ns)" block patch) (block <> patch);
  check "without the option the one job states the window of the shortest round"
    (windows shortest.Compile_output.file = [ (1, min block patch) ]);
  check "with it each job states the window of its own block's rounds"
    (windows own.Compile_output.file = [ (16, block); (1, patch) ]);
  Printf.printf
    "cell decode: the inner phase of the yoked block has cells of 8 checks; with the option the merge's \
     decode is 16 jobs of the block's cells and one of the patch, the same 1,632 bits; a streamed job states \
     the window of its own block's rounds (%d ns a round for a cell, %d ns for a d = 5 patch); the compile's \
     checks pass\n"
    block patch
