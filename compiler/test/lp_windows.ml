(* Tests of the window pass under `lp-windows` (Surgery_windows_pass with Lp_surgery): a loop of CCZ-style
   teleports is lowered to windows over a data block and its port blocks, admitted (operand families, scalar
   scope, the surgery certificate with its statement checks) and compiled by the staged compiler. On a code with
   residual pairs a window is refused while a wire of the file may sit on a residual label; laid out on the
   canonical labels (`--wires-per-block`, Rules1.wires_per_block) it is built, and names the residual rows it also
   measures among its products. With `window-runs` the windows of a run of blocks that repeat are one loop over the
   run, and a loop that reads their outcomes is not cut. Every windowed stage is compared with its serial stage
   (Qec_window_trace): the same logical operations on every qubit and outcome; a window on other labels, on
   another block or over another block's trips, and a reader of another bit, are refused. *)
open Formalrv_compile

let failures = ref 0
let check name ok = if not ok then (incr failures; Printf.printf "FAIL %s\n%!" name) else Printf.printf "ok   %s\n%!" name
let has s sub = let n = String.length sub in
  let rec go i = i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in go 0

(* a gadget of [trips] teleports: `Z q[k] Z anc[3k]` and `X q[trips + k] Z anc[3k + 1]`, the ports read out in X,
   a frame on each outcome *)
let program trips = String.concat "\n" [
    "gadget toyAdd():"; Printf.sprintf "  for 0 <= k < %d:" trips;
    "    prepare |CCZ> -> anc[3·k]";
    "    measure Z q[k] Z anc[3·k] -> m[6·k]"; Printf.sprintf "    measure X q[%d+k] Z anc[3·k+1] -> m[6·k+1]" trips;
    "    measure X anc[3·k] -> m[6·k+2]"; "    measure X anc[3·k+1] -> m[6·k+3]";
    "    when m[6·k+2]:"; "      frame Z q[k]"; Printf.sprintf "    when m[6·k]:\n      frame Z q[%d+k]" trips; "";
    Printf.sprintf "program[q: %d, c: 1]:" (2 * trips); "  toyAdd()"; "" ]

(* [trips] teleports on every third wire: `Z q[3k] Z anc[3k]`, the port read out in X, a frame on each outcome *)
let strided trips = String.concat "\n" [
    "gadget toyAdd():"; Printf.sprintf "  for 0 <= k < %d:" trips;
    "    prepare |CCZ> -> anc[3·k]";
    "    measure Z q[3·k] Z anc[3·k] -> m[6·k]";
    "    measure X anc[3·k] -> m[6·k+2]";
    "    when m[6·k+2]:"; "      frame Z q[3·k]"; "    when m[6·k]:"; "      frame Z q[3·k+1]"; "";
    Printf.sprintf "program[q: %d, c: 1]:" (3 * trips); "  toyAdd()"; "" ]

(* [trips] teleports in a loop from 1: R1 writes the trip's bands `(k - 1)*P + c` *)
let from_one trips = String.concat "\n" [
    "gadget toyAdd():"; Printf.sprintf "  for 1 <= k < %d:" (trips + 1);
    "    prepare |CCZ> -> anc[3·k]";
    "    measure Z q[k+1] Z anc[3·k] -> m[6·k]";
    "    measure X anc[3·k] -> m[6·k+2]";
    "    when m[6·k+2]:"; "      frame Z q[k+1]"; "    when m[6·k]:"; Printf.sprintf "      frame Z q[%d+k]" (trips + 2); "";
    Printf.sprintf "program[q: %d, c: 1]:" (2 * trips + 4); "  toyAdd()"; "" ]

(* [trips] teleports, each beside a parity of four source cells that guards a frame *)
let with_parity trips = String.concat "\n" [
    "arrays  T"; ""; "gadget toyAdd():"; Printf.sprintf "  for 0 <= k < %d:" trips;
    "    parity m[6·k+4] <- ⊕ i < 4 . (c[i] ∧ (T[i] >> k) % 2 = 1)";
    "    prepare |CCZ> -> anc[3·k]";
    "    measure Z q[k] Z anc[3·k] -> m[6·k]";
    "    measure X anc[3·k] -> m[6·k+2]";
    "    when m[6·k+2]:"; "      frame Z q[k]"; Printf.sprintf "    when m[6·k+4]:\n      frame Z q[%d+k]" trips; "";
    Printf.sprintf "program[q: %d, c: 4]:" (2 * trips); "  toyAdd()"; "" ]

(* a gadget of [trips] single-body measurements `Z q[k]`, a frame on each outcome *)
let readout trips = String.concat "\n" [
    "gadget toyAdd():"; Printf.sprintf "  for 0 <= k < %d:" trips;
    "    measure Z q[k] -> m[k]"; Printf.sprintf "    when m[k]:\n      frame X q[%d+k]" trips; "";
    Printf.sprintf "program[q: %d, c: 1]:" (2 * trips); "  toyAdd()"; "" ]

let machine n = String.concat "" [
    "machine { qubits: 1000000000 total, factories: 8 total, max_parallel_gates: 1000000000 total, decoders: 1000000000 total, ";
    "classical_data_bandwidth: 1000000000 bits/us, qubit_routing_bandwidth: 1000000000 qubits/us, ancilla_bandwidth: 1000000000 qubits/us, ";
    "gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: 250 ns, route_latency_ns: 1000 ns, decoder_latency_ns: 10000 ns, ";
    "magic_state_latency_ns: 135000 ns, pauli_frame_update_ns: 25 ns }\n\n";
    Printf.sprintf "spec factory:\n  resource { output_qubits: %d total, workspace_qubits: 10 total, latency: 100000 ns, gates: 1 total, decoders: 1 total, classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us }\n\n" n;
    Printf.sprintf "spec factory_ccz:\n  resource { output_qubits: %d total, workspace_qubits: 10 total, latency: 100000 ns, gates: 1 total, decoders: 1 total, classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us }\n" (3 * n) ]
let spec_text = String.concat "" [
    "spec program:\n  resource { qubits_min: 1 total, qubits: 1000000000 total, runtime_min: 1 ns, runtime: 100000000000000 ns }\n";
    "spec toyAdd:\n  resource { qubits: 1000000000 total, runtime: 100000000000 ns, gates: 999990000 total, factories: 8 total, decoders: 999990000 total, ";
    "classical_data_bandwidth: 1000000000 bits/us, qubit_routing_bandwidth: 1000000000 qubits/us, ancilla_bandwidth: 1000000000 qubits/us }\n" ]

let admit text =
  let f = Qec_text_input.parse text in
  match Qec_operand_families.validate f with
  | Error m -> Error ("operand families: " ^ m)
  | Ok () -> (match Qec_scalar_scope.validate f with
      | Error m -> Error ("scalar scope: " ^ m)
      | Ok () -> Qec_surgery_certificate.validate f)

(* the windowed stage against its serial stage: every gadget with a window does the same logical operations *)
let trace serial windowed =
  match Qec_window_trace.compare_files ~serial:(Qec_text_input.parse serial) ~windowed:(Qec_text_input.parse windowed) with
  | Error m -> Error m
  | Ok [] -> Error "no gadget with a window"
  | Ok vs -> (match List.find_opt (fun (v : Qec_window_trace.verdict) -> v.Qec_window_trace.result <> Ok ()) vs with
      | Some v -> Error (v.Qec_window_trace.unit_name ^ ": " ^ (match v.Qec_window_trace.result with Error m -> m | Ok () -> ""))
      | None -> Ok ())
let same_trace label serial windowed = match trace serial windowed with
  | Ok () -> check (label ^ ": the windowed stage does the serial stage's logical operations") true
  | Error m -> check (label ^ ": the windowed stage does the serial stage's logical operations: " ^ m) false
(* the first [a] of a text replaced by [b] *)
let replace a b text = let n = String.length a in
  let rec go i = if i + n > String.length text then text
    else if String.sub text i n = a then String.sub text 0 i ^ b ^ String.sub text (i + n) (String.length text - i - n) else go (i + 1) in go 0
let refused_trace label serial windowed changed =
  check (label ^ " is refused") (changed <> windowed && (match trace serial changed with Error _ -> true | Ok () -> false))

(* the declaration of a canonical code as a catalog: its rows and its shift symmetry *)
let catalog_text (code : Code.block) sym = String.concat "\n" (
    ("codes:" :: Qec_print.code_lines code) @ Qec_print.surgery_decl_lines (Qec_ast.SSym sym)
    @ [ ""; Printf.sprintf "program[LogicData: 1, c: 0, ancilla: 0] (%s[1] LogicData):" code.Code.name; "  skip"; "" ])

(* lower [trips] teleports on [code] with the given options on; the rendered stage and the pass's log, or the
   refusal *)
let lower_with ?(source = program) (code : Code.block) sym ~trips options =
  let catalog = Qec_text_input.parse (catalog_text code sym) in
  let source = Qppm_parse.parse_file (source trips) in
  let source = { source with Qppm_ast.codes_decl = source.Qppm_ast.codes_decl @ catalog.Qec_ast.codes } in
  let declared = Code.resolve ~declared:source.Qppm_ast.codes_decl code.Code.name code.Code.d in
  let syms = List.filter (function Qec_ast.SSym _ -> true | _ -> false) catalog.Qec_ast.fsurgery in
  let lower ~quiet:_ = Qec_lowering.compile_with (Qec_lowering.R1 "test") declared source in
  let serial = Qec_print.render (lower ~quiet:false).Rules1.file in
  List.iter (fun (o : Optional_passes.t) -> o.Optional_passes.cell := true) options;
  let result =
    Fun.protect ~finally:(fun () -> List.iter (fun (o : Optional_passes.t) -> o.Optional_passes.cell := false) options)
      (fun () -> try let r, log = Surgery_windows_pass.lower_with_windows ~lower ~syms in Ok (Qec_print.render r.Rules1.file, log)
        with Lp_surgery.Refused m -> Error m) in
  (serial, result)

let staged label n text =
  match Sysc.compile ~maintain:false ~keep_ir:false ~opts:[] ~machine:(Sysc_machine.of_text (machine n)) ~spec_text (Qec_text_input.parse text) with
  | out -> out.Sysc.report
  | exception e -> check (label ^ " compiles: " ^ (match e with Failure m -> m | e -> Printexc.to_string e)) false; []

let () =
  (* two layers and two parallel bridge copies: the windows have flux rows and bridge qubits *)
  Unix.putenv "FORMALRV_LP_LAYERS" "2"; Unix.putenv "FORMALRV_LP_COPIES" "2";
  let canonical ?pivots nm = match Lp_canonical.canonical ?pivots (Lp_canonical.find_named nm) with Ok c -> c | Error m -> failwith m in
  let windows = [ Optional_passes.surgery_windows; Optional_passes.lp_windows ] in
  (* the [[468, 36, 20]] code: no residual pair, so a window's products are a family over the trips *)
  let c36 = canonical ~pivots:[ 0; 1 ] "C36" in
  let b36 = Lp_canonical.block ~name:"LP36" ~d:20 c36 in
  let s36 = Lp_canonical.symmetry ~name:"sigma" ~code:"LP36" c36 in
  let serial, r = lower_with b36 s36 ~trips:4 windows in
  (match r with
   | Error m -> check ("LP36: the windows are built: " ^ m) false
   | Ok (out, log) ->
       check "LP36: two windows, one for each letter" (List.mem "surgery-windows: 2 windows of 2 shapes" log);
       check "LP36: a window's products are a family over the trips, each with its port"
         (has out " = surgery ALL k from 0 to 4 . Z[LogicData[0][k]] Z[LogicalAncilla[k*3 + "
          && has out " = surgery ALL k from 0 to 4 . X[LogicData[0][k + 4]] Z[LogicalAncilla[k*3 + ");
       check "LP36: a thickened window's system declares flux rows on its bridge qubits" (has out "  flux[" && has out " bridge[");
       (match admit out with Ok () -> check "LP36: the windowed stage is admitted" true | Error m -> check ("LP36: the windowed stage is admitted: " ^ m) false);
       same_trace "LP36" serial out;
       refused_trace "LP36: a window on other labels" serial out (replace ". Z[LogicData[0][k]] Z[LogicalAncilla[" ". Z[LogicData[0][3 - k]] Z[LogicalAncilla[" out);
       refused_trace "LP36: a window on another block" serial out (replace ". Z[LogicData[0][k]] Z[LogicalAncilla[" ". Z[LogicData[1][k]] Z[LogicalAncilla[" out);
       refused_trace "LP36: a frame on another bit than its product's" serial out (replace "frame on c[k + " "frame on c[k + 1 + " out);
       ignore (staged "LP36: the serial stage" 468 serial);
       check "LP36: the staged compiler lowers the windows into round units"
         (List.exists (fun l -> has l "C2 surgery windows:") (staged "LP36: the windowed stage" 468 out)));
  (* the toy code [[100, 26, 4]]: 20 canonical and 6 residual pairs *)
  let toy = canonical ~pivots:[ 2; 3 ] "toy" in
  let bt = Lp_canonical.block ~name:"Toy" ~d:4 toy in
  let st = Lp_canonical.symmetry ~name:"sigma" ~code:"Toy" toy in
  let wide, refused = lower_with bt st ~trips:3 windows in
  check "toy: on a layout of 26 wires a block a window that also measures residual rows is refused"
    (match refused with Error m -> has m "names the label (rv_database + k)%26 of a LogicData block" && has m "--wires-per-block 20" | Ok _ -> false);
  let idle text kc = Surgery_windows_pass.residual_idle (Qec_text_input.parse text) ~families:[ "LogicData"; "LogicalAncilla" ] ~kc in
  check "toy: the residual labels are not idle in that stage" (match idle wide 20 with Error _ -> true | Ok () -> false);
  Rules1.wires_per_block := Some 27;
  check "toy: a layout of more wires than the block's labels is refused"
    (match lower_with bt st ~trips:3 [] with exception Failure m -> has m "--wires-per-block 27" | _ -> false);
  Rules1.wires_per_block := Some 20;
  let serial, r = lower_with bt st ~trips:3 windows in
  check "toy: laid out on the 20 canonical labels, a wire's label is a remainder by 20" (has serial "Z[LogicData[(rv_database + k)/20][(rv_database + k)%20]]");
  check "toy: the residual labels are idle in that stage, and not when 19 labels are canonical"
    (idle serial 20 = Ok () && (match idle serial 19 with Error _ -> true | Ok () -> false));
  (match r with
   | Error m -> check ("toy: on that layout the windows are built: " ^ m) false
   | Ok (out, log) ->
       check "toy: two windows" (List.mem "surgery-windows: 2 windows of 2 shapes" log);
       check "toy: a window lists its trips' products one by one"
         (has out " = surgery Z[LogicData[0][0]] Z[LogicalAncilla[" && has out "][0]] & Z[LogicData[0][1]] Z[LogicalAncilla["
          && not (has out " = surgery ALL "));
       check "toy: then the residual rows of the data block's two columns, and of its two rows in the X window, each a product of its own"
         (has out "][0]] & Z[LogicData[0][20]] & Z[LogicData[0][21]] & Z[LogicalAncilla[" && has out "][0]] & X[LogicData[0][22]] & X[LogicData[0][23]] & Z[LogicalAncilla[");
       check "toy: then the residual row of each port block's column"
         (has out "][20]] & Z[LogicalAncilla[" && has out "][20]] on LogicData[0], LogicalAncilla[");
       (match admit out with Ok () -> check "toy: the windowed stage is admitted" true | Error m -> check ("toy: the windowed stage is admitted: " ^ m) false);
       same_trace "toy (the residual rows left out)" serial out;
       refused_trace "toy: a residual row measured on a wire's label" serial out (replace "& Z[LogicData[0][20]] &" "& Z[LogicData[0][19]] &" out);
       ignore (staged "toy: the serial stage" 100 serial);
       check "toy: the staged compiler lowers the windows into round units"
         (List.exists (fun l -> has l "C2 surgery windows:") (staged "toy: the windowed stage" 100 out)));
  (* single-body measurements: one window on the data block alone, its two residual rows after the trips *)
  let serial, r = lower_with ~source:readout bt st ~trips:3 windows in
  (match r with
   | Error m -> check ("toy, single-body: the window is built: " ^ m) false
   | Ok (out, log) ->
       check "toy, single-body: one window" (List.mem "surgery-windows: 1 windows of 1 shapes" log);
       check "toy, single-body: the window lists its three products and the residual rows of their two columns, on the data block alone"
         (has out " = surgery Z[LogicData[0][0]] & Z[LogicData[0][1]] & Z[LogicData[0][2]] & Z[LogicData[0][20]] & Z[LogicData[0][21]] on LogicData[0] with ");
       (match admit out with Ok () -> check "toy, single-body: the windowed stage is admitted" true | Error m -> check ("toy, single-body: the windowed stage is admitted: " ^ m) false);
       same_trace "toy, single-body" serial out;
       ignore (staged "toy, single-body: the serial stage" 100 serial);
       check "toy, single-body: the staged compiler lowers the window into a round unit"
         (List.exists (fun l -> has l "C2 surgery windows:") (staged "toy, single-body: the windowed stage" 100 out)));
  (* 13 teleports are 26 wires: on the layout of 20 a block they fill two blocks, and the X products fall in both *)
  let serial, r = lower_with bt st ~trips:13 windows in
  (match r with
   | Error m -> check ("toy, two blocks: the windows are built: " ^ m) false
   | Ok (out, log) ->
       check "toy, two blocks: a window for the Z products and one in each block for the X products"
         (List.mem "surgery-windows: 3 windows of 3 shapes" log);
       check "toy, two blocks: the second block's window is on labels 0 to 5 of block 1" (has out "X[LogicData[1][0]] Z[LogicalAncilla[" && has out "X[LogicData[1][5]] Z[LogicalAncilla[");
       (match admit out with Ok () -> check "toy, two blocks: the windowed stage is admitted" true | Error m -> check ("toy, two blocks: the windowed stage is admitted: " ^ m) false);
       same_trace "toy, two blocks" serial out);
  Rules1.wires_per_block := None;
  (* a block of fewer wires than canonical labels: a trip is in the block of its wire, never in an earlier one *)
  check "four wires a block of 36 labels: the trips of a block are those of its four wires"
    (Surgery_windows.block_runs { Surgery_windows.k = 4; ell = 6; nfree = 6 } ~c:0 ~a:1 ~lo:0 ~hi:12 = [ (0, 0, 3); (1, 4, 7); (2, 8, 11) ]
     && Surgery_windows.block_runs { Surgery_windows.k = 4; ell = 6; nfree = 6 } ~c:2 ~a:3 ~lo:1 ~hi:5 = [ (1, 1, 1); (2, 2, 3); (3, 4, 4) ]);
  (* runs of blocks: 12 teleports on LP36 laid out four wires a block are three blocks for each letter *)
  Unix.putenv "FORMALRV_LP_LAYERS" "1"; Unix.putenv "FORMALRV_LP_COPIES" "1";
  Rules1.wires_per_block := Some 4;
  let count sub text = let n = String.length sub in
    let rec go i acc = if i + n > String.length text then acc else go (i + 1) (if String.sub text i n = sub then acc + 1 else acc) in go 0 0 in
  let serial, block_by_block = lower_with b36 s36 ~trips:12 windows in
  (match block_by_block with
   | Error m -> check ("runs: block by block, the windows are built: " ^ m) false
   | Ok (out, log) ->
       same_trace "runs: block by block" serial out;
       (* a block's window over the trips of the block before it: every product listed is measured (the
          certificate's question), on wires of other trips *)
       refused_trace "runs: block by block, a window over another block's trips" serial out
         (replace " = surgery ALL k from 4 to 8 . Z[LogicData[1][k - 4]] Z[LogicalAncilla[k*3 + " " = surgery ALL k from 0 to 4 . Z[LogicData[1][k]] Z[LogicalAncilla[k*3 + " out);
       check "runs: block by block, six windows of two shapes, and each loop that reads them cut in three"
         (List.mem "surgery-windows: 6 windows of 2 shapes" log && count " = surgery " out = 6
          && has out " = surgery ALL k from 4 to 8 . Z[LogicData[1][k - 4]] Z[LogicalAncilla[k*3 + " && has out "  for 4 <= k < 8:"));
  let _, r = lower_with b36 s36 ~trips:12 (Optional_passes.window_runs :: windows) in
  (match r with
   | Error m -> check ("runs: the windows are built: " ^ m) false
   | Ok (out, log) ->
       check "runs: the six windows are two statements, each in a loop over its three blocks"
         (List.mem "surgery-windows: 6 windows of 2 shapes, written as 2 statements" log && count " = surgery " out = 2
          && count "  for 0 <= rv_run_k < 3:" out >= 2);
       check "runs: a window binds the block of its trip of the run, the labels are the same literals in every trip, the ports and bands move with the trip"
         (has out " = surgery ALL k from 0 to 4 . Z[LogicData[rv_run_k][k]] Z[LogicalAncilla[k*3 + rv_run_k*12 + "
          && has out " = surgery ALL k from 0 to 4 . X[LogicData[rv_run_k + 3][k]] Z[LogicalAncilla[k*3 + rv_run_k*12 + "
          && has out " on LogicData[rv_run_k + 3], ALL k from 0 to 4 . LogicalAncilla[k*3 + rv_run_k*12 + " && has out ") -> c[rv_run_k*4 + ");
       check "runs: no loop that reads the outcomes is cut" (not (has out "  for 4 <= k < 8:") && not (has out "  for 0 <= k < 4:"));
       (match admit out with Ok () -> check "runs: the windowed stage is admitted" true | Error m -> check ("runs: the windowed stage is admitted: " ^ m) false);
       same_trace "runs" serial out;
       refused_trace "runs: a run on the blocks one further" serial out (replace ". Z[LogicData[rv_run_k][k]] Z[LogicalAncilla[" ". Z[LogicData[rv_run_k + 1][k]] Z[LogicalAncilla[" out);
       (* two slots of a statement in a loop must be a literal apart: blocks that print differently are not enough *)
       let apart = replace ", ALL k from 0 to 4 . LogicalAncilla[k*3 + rv_run_k*12 + " ", ALL k from 0 to 4 . LogicalAncilla[k*rv_run_k + " out in
       check "runs: port blocks that are not a literal apart are refused"
         (apart <> out && (match admit apart with Error m -> has m "are not a literal apart" | Ok () -> false));
       check "runs: the staged compiler lowers the looped windows into round units"
         (List.exists (fun l -> has l "C2 surgery windows:") (staged "runs: the windowed stage" 468 out)));
  (* a stride that does not divide the wires of a block: the labels come back every four trips, three blocks on *)
  let serial, r = lower_with ~source:strided b36 s36 ~trips:12 (Optional_passes.window_runs :: windows) in
  (match r with
   | Error m -> check ("runs, stride 3: the windows are built: " ^ m) false
   | Ok (out, log) ->
       check "runs, stride 3: nine windows, the three of a period in one loop over the three periods"
         (List.mem "surgery-windows: 9 windows of 3 shapes, written as 3 statements" log && count "  for 0 <= rv_run_k < 3:" out = 1);
       check "runs, stride 3: the blocks of a period are three apart from one trip of the run to the next, the labels literal"
         (has out " = surgery ALL k from 0 to 2 . Z[LogicData[3*rv_run_k][3*k]] Z[LogicalAncilla[k*3 + rv_run_k*12 + "
          && has out " = surgery ALL k from 0 to 1 . Z[LogicData[rv_run_k*3 + 1][k*3 + 2]] Z[LogicalAncilla["
          && has out " = surgery ALL k from 0 to 1 . Z[LogicData[rv_run_k*3 + 2][k*3 + 1]] Z[LogicalAncilla[");
       (match admit out with Ok () -> check "runs, stride 3: the windowed stage is admitted" true | Error m -> check ("runs, stride 3: the windowed stage is admitted: " ^ m) false);
       same_trace "runs, stride 3" serial out);
  (* a loop from 1: the frames on the windows' outcomes read the windows' bits, not the merges' old bands (R1 writes
     those `(k - 1)*P + c`, which is not `P k + (c - P)` at k = 0) *)
  List.iter (fun (label, options) ->
      let serial, r = lower_with ~source:from_one b36 s36 ~trips:12 options in
      match r with
      | Error m -> check (label ^ ": the windows are built: " ^ m) false
      | Ok (out, _) ->
          let moved = "frame on c[(k - 1)*80 + 38,(k - 1)*80 + 40) Z[LogicData[(rv_database + k + 14)/4]" in
          check (label ^ ": the serial stage's frame reads the merge's outcome in the trip's band") (has serial moved);
          check (label ^ ": the windowed stage's frame reads the window's bit of its trip") (not (has out moved) && has out "frame on c[k - 1 + ");
          (* the frame left on the merge's old band, which nothing writes once the merge is in a window *)
          refused_trace (label ^ ": a frame left on the moved merge's band") serial out
            (replace "frame on c[k - 1 + " "frame on c[(k - 1)*80 + 38,(k - 1)*80 + 40) Z[LogicData[(rv_database + k + 14)/4][(rv_database + k + 14)%4]]\n    frame on c[k - 1 + " out);
          same_trace label serial out)
    [ ("a loop from 1", windows); ("a loop from 1, runs", Optional_passes.window_runs :: windows) ];
  Rules1.wires_per_block := None;
  (* a record parity beside the windows: the stage comparison reads it as an operation of its own *)
  Rules1.wires_per_block := Some 4;
  (match lower_with ~source:with_parity b36 s36 ~trips:8 windows with
   | serial, Ok (out, _) ->
       check "a parity beside windows: the stage has both" (has out "surgery" && has out "parity c[");
       same_trace "a parity beside windows" serial out;
       refused_trace "a parity beside windows: another mask" serial out (replace "T[i]" "T[i + 1]" out)
   | _, Error m -> check ("a parity beside windows: the windows are built: " ^ m) false);
  Rules1.wires_per_block := None;
  (* `unroll-levels`: the levels of a copy tree, for k < 2: for i < 2^k: a frame on wire 2^(k + 1) - 1 + i.  Written
     out, level 0 is one statement on wire 1 and level 1 a loop over i on wires 3 + i *)
  (let open Gexpr in
   let open Qec_ast in
   let factor patch = { lfam = "LogicData"; patch; logical = Lit 0; lkind = Qppm_ast.Z; bound_depth = 0; lsel = None } in
   let level = ForRange ("i", Lit 0, Pow (Lit 2, Var "k"),
       Stmt (Frame [ factor (Add (Sub (Pow (Lit 2, Add (Var "k", Lit 1)), Lit 1), Var "i")) ])) in
   let rec loops = function ForRange (v, _, _, b) -> v :: loops b | Seq (a, b) -> loops a @ loops b | _ -> [] in
   let rec wires = function
     | Stmt (Frame [ f ]) -> [ Gexpr.pp f.patch ] | ForRange (_, _, _, b) -> wires b | Seq (a, b) -> wires a @ wires b | _ -> [] in
   let out = Surgery_windows_pass.unroll_levels (ForRange ("k", Lit 0, Lit 2, level)) in
   check "unroll-levels: a level loop indexed in an exponent is written out, its inner loops kept"
     (loops out = [ "i" ] && wires out = [ "1"; "3 + i" ]);
   let plain = ForRange ("k", Lit 0, Lit 2, Stmt (Frame [ factor (Add (Var "k", Lit 3)) ])) in
   check "unroll-levels: a loop whose index is in no exponent stays" (Surgery_windows_pass.unroll_levels plain = plain);
   let long = ForRange ("k", Lit 0, Lit 65, level) in
   check "unroll-levels: a loop of more than 64 trips stays" (loops (Surgery_windows_pass.unroll_levels long) = [ "k"; "i" ]);
   let symbolic = ForRange ("k", Lit 0, Var "d", level) in
   check "unroll-levels: a loop of a symbolic count stays" (Surgery_windows_pass.unroll_levels symbolic = symbolic);
   (* the rows of a grid layer: a body taken on rows 0 and 1, another on rows 2 and 3 *)
   let low = Sub (Lit 1, Sub (Var "r", Lit 1)) and high = Sub (Lit 1, Sub (Lit 1, Sub (Var "r", Lit 1))) in
   let taken bound wire = ForRange ("g", Lit 0, bound, Stmt (Frame [ factor (Add (Var "r", Lit wire)) ])) in
   let ranges p = let rec go = function
       | ForRange (v, lo, hi, _) -> [ Printf.sprintf "%s in [%s, %s)" v (Gexpr.pp lo) (Gexpr.pp hi) ] | Seq (a, b) -> go a @ go b | _ -> [] in go p in
   let rows = Surgery_windows_pass.unroll_levels (ForRange ("r", Lit 0, Lit 4, Seq (taken low 10, taken high 20))) in
   check "unroll-levels: bodies taken on one interval of the trips after another are the loops over those intervals"
     (ranges rows = [ "r in [0, 2)"; "r in [2, 4)" ] && wires rows = [ "r + 10"; "r + 20" ]);
   let swapped = ForRange ("r", Lit 0, Lit 4, Seq (taken high 20, taken low 10)) in
   check "unroll-levels: intervals in the other order would reorder the trips: written out trip by trip instead"
     (ranges (Surgery_windows_pass.unroll_levels swapped) = [] && wires (Surgery_windows_pass.unroll_levels swapped) = [ "10"; "11"; "22"; "23" ]));
  if !failures > 0 then (Printf.printf "%d failure(s)\n" !failures; exit 1) else print_endline "lp_windows: all checks passed"
